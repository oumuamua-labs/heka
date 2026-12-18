// SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
// SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
// SPDX-License-Identifier: MIT OR Apache-2.0

mod harness;

use std::fmt::Write as _;
use std::fs;
use std::io::{self, Write as _};
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};

use heka_rt::field::Tower;

use crate::diag::Diagnostic;
use crate::emit::{self, File};
use crate::eval::assembly::vectors::{self, Fill};
use crate::eval::assembly::{Assembly, Misfit};
use crate::eval::value::Value;
use crate::eval::{Interpreter, Limits, RunError};
use crate::project::{Instance, Listed, Project, Target, Vector};
use crate::source::SourceMap;

/// Packages the harness reads beside those the emitted Rust takes.
const DEPENDENCIES: [&str; 6] = [
    "hekate-crypto",
    "hekate-prover-sys",
    "hekate-scribble",
    "hekate-sdk",
    "hekate-testkit",
    "hekate-verifier",
];

/// Choices of one `hkc test` run.
pub struct Options {
    /// Instances to test, every listed one where empty.
    pub instances: Vec<String>,

    /// Vectors drawn per instance beside zeros, ones and its own.
    pub vectors: u32,

    /// Seed each instance's drawn vectors mix with its name.
    pub seed: u64,

    /// `stage-run`, the Lean run of the staged graph, which must
    /// accept and publish as the evaluator on every vector.
    pub stage_run: Option<PathBuf>,
}

/// Vector of one instance, its inputs as their types, the values
/// its hints took, and the values `run` published, none where the
/// evaluator refuses it.
pub struct Case {
    data: String,
    inputs: Vec<Value>,
    hinted: Vec<Value>,
    published: Option<Vec<Value>>,
}

/// Outcome the manifest lists a vector under,
/// which the evaluator must give it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Listing {
    Accepted,
    Refused,
}

impl Listing {
    fn key(self) -> &'static str {
        match self {
            Self::Accepted => "accepted",
            Self::Refused => "refused",
        }
    }

    fn of(self, instance: &Instance) -> &Listed {
        match self {
            Self::Accepted => &instance.accepted,
            Self::Refused => &instance.refused,
        }
    }
}

/// Report `evaluate` prints for its instances, beside the count
/// of listed vectors whose outcome departs from their listing
/// and the error of each instance that does not load.
pub struct Evaluated {
    pub report: String,
    pub departures: usize,
    pub failures: Vec<String>,
}

/// Prints the harness `hkc test` writes to `tests/heka.rs` over
/// the instances `options` picks, every vector run by the evaluator.
///
/// # Errors
/// Package or harness file `hkc test` refuses, instance failing
/// to compile, vector the evaluator cannot run, evaluator
/// refusing every vector, or `stage-run` departing from it.
pub fn harness(project: &Project, options: &Options) -> Result<File, String> {
    let Some(target) = project.target() else {
        return Err(String::from(
            "error: virtual manifest names no package to test\n",
        ));
    };

    let manifest = target.dir().join("Cargo.toml");

    let plan = emit::plan(project, &[])?;

    let mut pending = plan.pending().peekable();

    if pending.peek().is_some() {
        let mut message = String::from(
            "error: `hkc build` would change these files, and `hkc test` tests them as written:\n",
        );

        for path in pending {
            message.push_str(&format!("  {}\n", path.display()));
        }

        return Err(message);
    }

    let missing: Vec<&str> = DEPENDENCIES
        .into_iter()
        .filter(|name| !target.depends_on(name))
        .collect();

    if !missing.is_empty() {
        return Err(format!(
            "error: {} lacks the dependencies the harness reads: {}\n",
            manifest.display(),
            missing.join(", ")
        ));
    }

    let module = module(target, &manifest)?;
    let instances = picked(target, &options.instances, &manifest)?;

    let lock = target.dir().join("heka.lock");
    let text = fs::read_to_string(&lock)
        .map_err(|error| format!("error: cannot read {}: {error}\n", lock.display()))?;

    let (hasher, pins) = emit::locked(&text).ok_or_else(|| {
        format!(
            "error: {} departs from the form `hkc build` writes\n",
            lock.display()
        )
    })?;

    let mut blocks = Vec::new();
    let mut refused = false;
    let mut tests = String::new();

    for instance in &instances {
        let pinned = pins
            .iter()
            .find(|(name, _)| *name == instance.name)
            .map(|&(_, id)| id)
            .ok_or_else(|| {
                format!(
                    "error: {} pins no id for instance `{}`\n",
                    lock.display(),
                    instance.name
                )
            })?;

        let path = format!("{module}::{}", instance.name);
        let printed = instance_tests(
            project,
            instance,
            &path,
            pinned,
            options,
            &mut blocks,
            &mut refused,
        )
        .map_err(|error| format!("{error}note: in instance `{}`\n", instance.name))?;

        tests.push_str(&printed);
    }

    let printed = harness::file(hasher, &blocks, refused, &tests);
    let text = emit::rustfmt(target, &printed)?;
    let path = target.dir().join("tests").join("heka.rs");

    match fs::read_to_string(&path) {
        Ok(existing) if !emit::marked(&existing) => {
            return Err(format!(
                "error: {} carries no `@generated by hkc` mark, and `hkc test` \
                 writes over its own harness alone\n",
                path.display()
            ));
        }
        Ok(_) => {}
        Err(error) if error.kind() == io::ErrorKind::NotFound => {}
        Err(error) => {
            return Err(format!("error: cannot read {}: {error}\n", path.display()));
        }
    }

    Ok(File {
        path,
        bytes: text.into_bytes(),
    })
}

/// Runs `vector` through the evaluator, its inputs coerced to their
/// parameters' types, holding a listed vector to its listing.
///
/// # Errors
/// Vector that does not fit the parameters, that the evaluator
/// cannot run, or whose outcome departs from its listing.
pub fn case(
    interp: &mut Interpreter,
    sources: &SourceMap,
    assembly: &Assembly,
    circuit: &str,
    statics: &[Value],
    vector: Vector,
    listed: Option<(Listing, usize)>,
) -> Result<Case, String> {
    let Vector { data, inputs } = vector;

    let inputs = assembly
        .coerce(interp, &inputs)
        .map_err(|error| format!("{}note: in vector {data}\n", error.display(sources)))?;

    let (published, hinted) = match (interp.run(circuit, statics, &inputs), listed) {
        (Ok(_), Some((Listing::Refused, at))) => {
            return Err(format!(
                "error: the evaluator accepts `refused` vector {at}, {data}\n"
            ));
        }
        (Ok(run), _) => (Some(run.published), run.hinted),
        (Err(RunError::Assertion { diagnostic, .. }), Some((Listing::Accepted, at))) => {
            return Err(format!(
                "error: the evaluator refuses `accepted` vector {at}, {data}\n{}",
                diagnostic.display(sources)
            ));
        }
        (Err(RunError::Assertion { hinted, .. }), _) => (None, hinted),
        (Err(RunError::Error(error)), _) => {
            return Err(format!(
                "{}note: the evaluator cannot run vector {data}\n",
                error.display(sources)
            ));
        }
    };

    Ok(Case {
        data,
        inputs,
        hinted,
        published,
    })
}

/// Runs each vector through `stage-run` on the staged graph
/// and holds every outcome to the evaluator's, byte for byte.
///
/// # Errors
/// `stage-run` fails, refuses its input, or disagrees.
pub fn fourth_way(
    interp: &Interpreter,
    sources: &SourceMap,
    assembly: &Assembly,
    cases: &[Case],
    lean: &Path,
) -> Result<(), String> {
    let shown = |diagnostic: Diagnostic| diagnostic.display(sources).to_string();

    let mut input = assembly.staged().render(interp, sources).map_err(shown)?;
    input.push('\n');

    let mut expected = String::new();
    let mut leaves = Vec::new();

    for case in cases {
        print_leaves(interp, &case.inputs, Value::leaves, &mut leaves, &mut input)
            .map_err(shown)?;

        input.push(' ');

        print_leaves(
            interp,
            &case.hinted,
            Value::numbers,
            &mut leaves,
            &mut input,
        )
        .map_err(shown)?;

        input.push('\n');

        let Some(published) = &case.published else {
            expected.push_str("[:refuse]\n");
            continue;
        };

        let publics = assembly.public_inputs(&case.inputs).ok_or_else(|| {
            format!(
                "error: vector {} holds other than one value per parameter\n",
                case.data
            )
        })?;

        expected.push_str("[:accept ");
        print_leaves(
            interp,
            publics.chain(published),
            Value::numbers,
            &mut leaves,
            &mut expected,
        )
        .map_err(shown)?;
        expected.push_str("]\n");
    }

    let printed = run_lean(lean, &input)?;

    let mut outcomes = printed.lines();
    for (case, expected) in cases.iter().zip(expected.lines()) {
        match outcomes.next() {
            Some(got) if got == expected => {}
            Some(got) => {
                return Err(format!(
                    "error: on vector {} the Lean run of the staged graph gives\n  {got}\n\
                     where the evaluator gives\n  {expected}\n",
                    case.data
                ));
            }
            None => {
                return Err(format!(
                    "error: {} stops before vector {}\n",
                    lean.display(),
                    case.data
                ));
            }
        }
    }

    match outcomes.next() {
        Some(extra) => Err(format!(
            "error: {} gives an outcome past the last vector: {extra}\n",
            lean.display()
        )),
        None => Ok(()),
    }
}

/// Runs the listed vectors of the instances `names`, every
/// instance when `names` is empty, through the evaluator alone,
/// keeping the error of each instance that does not load.
///
/// # Errors
/// Virtual manifest, package that lists no instance, or name of no listed instance.
pub fn evaluate(project: &Project, names: &[String]) -> Result<Evaluated, String> {
    let Some(target) = project.target() else {
        return Err(String::from(
            "error: virtual manifest names no package to evaluate\n",
        ));
    };

    let manifest = target.dir().join("Cargo.toml");

    let mut evaluated = Evaluated {
        report: String::new(),
        departures: 0,
        failures: Vec::new(),
    };

    for instance in picked(target, names, &manifest)? {
        if let Err(error) = evaluate_instance(project, instance, &mut evaluated) {
            evaluated
                .failures
                .push(format!("{error}note: in instance `{}`\n", instance.name));
        }
    }

    Ok(evaluated)
}

fn module(target: &Target, manifest: &Path) -> Result<String, String> {
    let Some((name, root)) = target.library() else {
        return Err(format!(
            "error: {} builds no library, which the harness reaches the instances through\n",
            manifest.display()
        ));
    };

    let Ok(path) = target.out().strip_prefix(root) else {
        return Err(format!(
            "error: `out` {} lies outside the library's root {}, where the harness \
             reaches the instances\n",
            target.out().display(),
            root.display()
        ));
    };

    let mut module = String::from(name);
    for part in path.components() {
        module.push_str("::");
        module.push_str(&part.as_os_str().to_string_lossy());
    }

    Ok(module)
}

fn picked<'t>(
    target: &'t Target,
    names: &[String],
    manifest: &Path,
) -> Result<Vec<&'t Instance>, String> {
    if target.instances().is_empty() {
        return Err(format!(
            "error: {} lists no `[[package.metadata.heka.instance]]`\n",
            manifest.display()
        ));
    }

    if names.is_empty() {
        return Ok(target.instances().iter().collect());
    }

    let mut picked: Vec<&Instance> = Vec::with_capacity(names.len());
    for name in names {
        let instance = target
            .instances()
            .iter()
            .find(|instance| instance.name == *name)
            .ok_or_else(|| {
                format!(
                    "error: `--instance {name}` names no instance of {}\n",
                    manifest.display()
                )
            })?;

        if !picked.iter().any(|seen| seen.name == instance.name) {
            picked.push(instance);
        }
    }

    Ok(picked)
}

fn instance_tests(
    project: &Project,
    instance: &Instance,
    path: &str,
    pinned: &str,
    options: &Options,
    blocks: &mut Vec<Tower>,
    refused: &mut bool,
) -> Result<String, String> {
    let mut sources = SourceMap::default();

    let shown =
        |diagnostic: Diagnostic, sources: &SourceMap| diagnostic.display(sources).to_string();

    let mut interp = Interpreter::new(Limits::default()).map_err(|error| shown(error, &sources))?;

    let statics: Vec<Value> = project
        .load_circuit(
            &mut interp,
            &mut sources,
            &instance.circuit,
            &instance.statics,
        )
        .map_err(|error| shown(error, &sources))?
        .into_iter()
        .map(|arg| arg.value)
        .collect();

    let assembly = interp
        .assemble(&sources, &instance.circuit, &statics)
        .map_err(|error| shown(error, &sources))?;

    let drawn =
        (0..options.vectors).map(|at| Fill::Drawn(vectors::seed(options.seed, &instance.name, at)));

    let mut texts = Vec::new();
    for fill in [Fill::Zeros, Fill::Ones].into_iter().chain(drawn) {
        let vector = vectors::vector(&assembly, &interp, fill)
            .map_err(|at| format!("error: input {at} has a type `hkc test` draws no value of\n"))?;

        if !texts.contains(&vector) {
            texts.push(vector);
        }
    }

    let draws = project
        .load_vectors(&mut interp, &mut sources, &Listed::Sources(texts), "drawn")
        .map_err(|error| shown(error, &sources))?;

    let listed = listed(project, &mut interp, &mut sources, instance)?;

    let runs = draws.into_iter().map(|vector| (vector, None)).chain(
        listed
            .into_iter()
            .map(|(listing, at, vector)| (vector, Some((listing, at)))),
    );

    let mut cases = Vec::new();
    let mut failures = String::new();

    for (vector, listing) in runs {
        let ran = case(
            &mut interp,
            &sources,
            &assembly,
            &instance.circuit,
            &statics,
            vector,
            listing,
        );

        match ran {
            Ok(case) => cases.push(case),
            Err(failure) => failures.push_str(&failure),
        }
    }

    if !failures.is_empty() {
        return Err(failures);
    }

    let Some(first) = cases.iter().position(|case| case.published.is_some()) else {
        return Err(String::from(
            "error: the evaluator refuses every vector, and none proves; \
             list one it accepts under `accepted`\n",
        ));
    };

    if let Some(lean) = &options.stage_run {
        fourth_way(&interp, &sources, &assembly, &cases, lean)?;
    }

    let rust = assembly
        .rust(&interp)
        .map_err(|error| shown(error, &sources))?;

    let natives = assembly.native_chiplets();

    *refused |= cases.iter().any(|case| case.published.is_none());

    let mut tests = String::new();
    for (at, case) in cases.iter().enumerate() {
        let (witness, called) = rust
            .calls(path, &case.inputs, case.published.as_deref(), blocks)
            .map_err(|found| misfit(found, &case.data))?;

        tests.push_str(&harness::test(
            &instance.name,
            path,
            at,
            &case.data,
            &witness,
            called.as_deref(),
            (at == first).then_some((pinned, &natives)),
        ));
    }

    Ok(tests)
}

fn listed(
    project: &Project,
    interp: &mut Interpreter,
    sources: &mut SourceMap,
    instance: &Instance,
) -> Result<Vec<(Listing, usize, Vector)>, String> {
    let mut listed = Vec::new();
    for listing in [Listing::Accepted, Listing::Refused] {
        let vectors = project
            .load_vectors(interp, sources, listing.of(instance), listing.key())
            .map_err(|error| error.display(sources).to_string())?;

        listed.extend(
            vectors
                .into_iter()
                .enumerate()
                .map(|(at, vector)| (listing, at, vector)),
        );
    }

    Ok(listed)
}

fn evaluate_instance(
    project: &Project,
    instance: &Instance,
    evaluated: &mut Evaluated,
) -> Result<(), String> {
    let mut sources = SourceMap::default();

    let shown =
        |diagnostic: Diagnostic, sources: &SourceMap| diagnostic.display(sources).to_string();

    let mut interp = Interpreter::new(Limits::default()).map_err(|error| shown(error, &sources))?;

    let statics: Vec<Value> = project
        .load_circuit(
            &mut interp,
            &mut sources,
            &instance.circuit,
            &instance.statics,
        )
        .map_err(|error| shown(error, &sources))?
        .into_iter()
        .map(|arg| arg.value)
        .collect();

    let listed = listed(project, &mut interp, &mut sources, instance)?;

    let _ = writeln!(evaluated.report, "instance `{}`", instance.name);

    if listed.is_empty() {
        evaluated.report.push_str("  lists no vectors\n");
    }

    for (listing, at, vector) in listed {
        let ran = interp.run(&instance.circuit, &statics, &vector.inputs);

        let (outcome, departs, detail) = match (ran, listing) {
            (Ok(run), _) => {
                let mut detail = String::new();
                for value in &run.published {
                    let printed = interp
                        .print(value)
                        .map_err(|error| shown(error, &sources))?;

                    let _ = writeln!(detail, "publishes {printed}");
                }

                match listing {
                    Listing::Accepted => ("accepted, as listed", false, detail),
                    Listing::Refused => (
                        "accepted, where the manifest lists it refused",
                        true,
                        detail,
                    ),
                }
            }
            (Err(RunError::Assertion { diagnostic, .. }), Listing::Refused) => {
                let shown = diagnostic.display(&sources).to_string();
                let reason = shown.lines().next().unwrap_or_default();

                ("refused, as listed", false, format!("{reason}\n"))
            }
            (Err(RunError::Assertion { diagnostic, .. }), Listing::Accepted) => (
                "refused, where the manifest lists it accepted",
                true,
                diagnostic.display(&sources).to_string(),
            ),
            (Err(RunError::Error(diagnostic)), _) => (
                "the evaluator cannot run it",
                true,
                diagnostic.display(&sources).to_string(),
            ),
        };

        evaluated.departures += usize::from(departs);

        let _ = writeln!(
            evaluated.report,
            "  {} {at}, {}: {outcome}",
            listing.key(),
            vector.data
        );

        for line in detail.lines() {
            let _ = writeln!(evaluated.report, "    {line}");
        }
    }

    Ok(())
}

fn print_leaves<'v>(
    interp: &Interpreter,
    values: impl IntoIterator<Item = &'v Value>,
    walk: fn(&'v Value, &mut Vec<&'v Value>),
    leaves: &mut Vec<&'v Value>,
    out: &mut String,
) -> Result<(), Diagnostic> {
    leaves.clear();

    for value in values {
        walk(value, leaves);
    }

    out.push('[');

    for (at, leaf) in leaves.iter().enumerate() {
        if at > 0 {
            out.push(' ');
        }

        out.push_str(&interp.print(leaf)?);
    }

    out.push(']');

    Ok(())
}

fn run_lean(lean: &Path, input: &str) -> Result<String, String> {
    let failed = |error: io::Error| format!("error: cannot run {}: {error}\n", lean.display());

    let mut child = Command::new(lean)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .map_err(failed)?;

    let written = child
        .stdin
        .take()
        .map_or(Ok(()), |mut stdin| stdin.write_all(input.as_bytes()));

    let output = child.wait_with_output().map_err(failed)?;

    if !output.status.success() {
        return Err(format!(
            "error: {} refuses its input: {}",
            lean.display(),
            String::from_utf8_lossy(&output.stderr)
        ));
    }

    written.map_err(failed)?;

    String::from_utf8(output.stdout)
        .map_err(|_| format!("error: {} prints other than UTF-8\n", lean.display()))
}

fn misfit(found: Misfit, data: &str) -> String {
    match found {
        Misfit::Input(at) => {
            format!("error: input {at} of vector {data} fits no Rust form of its parameter\n")
        }
        Misfit::Published(at) => format!(
            "error: on vector {data} the evaluator publishes value {at} in a form `instance()` \
             does not take, and the compiled publishes disagree with the evaluator\n"
        ),
        Misfit::Count { published, slots } => format!(
            "error: on vector {data} the evaluator publishes {published} values and `instance()` \
             takes {slots}, and the compiled publishes disagree with the evaluator\n"
        ),
    }
}
