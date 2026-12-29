// SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
// SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
// SPDX-License-Identifier: MIT OR Apache-2.0

use std::env;
use std::ffi::OsString;
use std::fmt::Write as _;
use std::fs;
use std::io::{self, Write as _};
use std::path::{Path, PathBuf};
use std::process::{self, ExitCode};

use clap::{Parser, Subcommand, ValueEnum};
use hkc::diag::Diagnostic;
use hkc::emit::{self, Change, File, Recheck};
use hkc::eval::value::Value;
use hkc::eval::{Interpreter, Limits};
use hkc::fmt::format;
use hkc::project::{Project, Static};
use hkc::source::SourceMap;
use hkc::test::{self, Options};
use tempfile::NamedTempFile;

const TEST_PROFILE: [&str; 10] = [
    "--config",
    "profile.hkc-test.inherits = \"release\"",
    "--config",
    "profile.hkc-test.overflow-checks = true",
    "--config",
    "profile.hkc-test.lto = false",
    "--config",
    "profile.hkc-test.codegen-units = 16",
    "--profile",
    "hkc-test",
];

#[derive(Parser)]
#[command(name = "hkc", version, about)]
struct Cli {
    #[command(subcommand)]
    command: Command,
}

#[derive(Subcommand)]
enum Command {
    /// Rewrites Heka files in the canonical layout.
    Fmt {
        /// Lists the files that are not in the canonical layout, changing none.
        #[arg(long)]
        check: bool,

        /// Files to format; a directory stands for every .hk file
        /// under it, skipping target and hidden files and directories.
        #[arg(default_value = ".")]
        paths: Vec<PathBuf>,
    },

    /// Prints the circuit `namespace/name` after one compiler pass.
    Ir {
        /// The pass whose result is printed.
        #[arg(long, value_enum)]
        pass: Pass,

        /// The Cargo manifest of the package the circuit belongs to.
        #[arg(long, default_value = "Cargo.toml")]
        manifest_path: PathBuf,

        /// The instance of the manifest whose circuit
        /// and statics, files included, the pass reads.
        #[arg(long, conflicts_with_all = ["circuit", "statics"])]
        instance: Option<String>,

        /// The circuit, as `namespace/name`.
        #[arg(required_unless_present = "instance")]
        circuit: Option<String>,

        /// Its static arguments in parameter order,
        /// each evaluated as Heka source.
        statics: Vec<String>,
    },

    /// Writes the Rust and data files of each listed
    /// instance and `heka.lock` pinning their ids.
    Build {
        /// Writes nothing into the package or its artifacts,
        /// reruns heka-check on every instance, records each
        /// acceptance, and fails when any file would change.
        #[arg(long)]
        check: bool,

        /// Pins the program id this instance now computes,
        /// which `hkc build` refuses to move unasked.
        #[arg(long, value_name = "INSTANCE")]
        repin: Vec<String>,

        /// Cargo manifest of package whose instances are built.
        #[arg(long, default_value = "Cargo.toml")]
        manifest_path: PathBuf,
    },

    /// Prints each listed instance's tables with rows, bytes
    /// per row, expander entries, roots, pins and public slots.
    Report {
        /// Cargo manifest of package whose instances are reported.
        #[arg(long, default_value = "Cargo.toml")]
        manifest_path: PathBuf,
    },

    /// Runs each listed instance through the evaluator, its compiled
    /// witness, preflight and, given `--stage-run`, the Lean run of
    /// its staged graph, then proves, scribbles and forges it.
    Test {
        /// Instance to test, every listed one when none is named.
        #[arg(long, value_name = "NAME")]
        instance: Vec<String>,

        /// Vectors drawn per instance beside zeros, ones and its own.
        #[arg(long, default_value_t = 4)]
        vectors: u32,

        /// Seed each instance's drawn vectors mix with its name.
        #[arg(long, default_value_t = 0)]
        seed: u64,

        /// `stage-run`, the Lean run of the staged graph, which
        /// must accept and publish as the evaluator on every vector.
        #[arg(long, value_name = "PATH")]
        stage_run: Option<PathBuf>,

        /// Cargo manifest of package whose instances are tested.
        #[arg(long, default_value = "Cargo.toml")]
        manifest_path: PathBuf,
    },

    /// Evaluates an expression in a namespace of the package, or runs
    /// listed vectors through the evaluator alone, compiling nothing.
    Eval {
        /// Instance whose vectors run, every listed one when none is named.
        #[arg(long, value_name = "NAME", conflicts_with = "namespace")]
        instance: Vec<String>,

        /// Cargo manifest of package whose namespaces and instances are read.
        #[arg(long, default_value = "Cargo.toml")]
        manifest_path: PathBuf,

        /// Namespace of the package the expression is evaluated in.
        #[arg(requires = "expression")]
        namespace: Option<String>,

        /// Heka forms, the last one's value printed as Heka data.
        #[arg(allow_hyphen_values = true)]
        expression: Option<String>,
    },
}

/// The compiler pass `ir` prints.
#[derive(Clone, Copy, ValueEnum)]
enum Pass {
    /// The loops the check found.
    Check,

    /// The staged graph.
    Stage,

    /// The rows of every table and the ranks of every call.
    Schedule,

    /// The columns of every table and the
    /// expander entries that commit them.
    Layout,

    /// The roots, fixed columns, boundaries and
    /// public slots of every table, each root's degree.
    Assembly,

    /// Assembly with its columns by name and the formula of each root.
    Constraints,
}

fn main() -> ExitCode {
    match Cli::parse().command {
        Command::Fmt { check, paths } => format_paths(check, &paths),
        Command::Ir {
            pass,
            manifest_path,
            instance,
            circuit,
            statics,
        } => print(pass_text(
            pass,
            &manifest_path,
            instance.as_deref(),
            circuit.as_deref(),
            &statics,
        )),
        Command::Build {
            check,
            repin,
            manifest_path,
        } => build(check, &repin, &manifest_path),
        Command::Report { manifest_path } => print(report_text(&manifest_path)),
        Command::Test {
            instance,
            vectors,
            seed,
            stage_run,
            manifest_path,
        } => test(
            &Options {
                instances: instance,
                vectors,
                seed,
                stage_run,
            },
            &manifest_path,
        ),
        Command::Eval {
            instance,
            manifest_path,
            namespace,
            expression,
        } => match (namespace, expression) {
            (Some(namespace), Some(expression)) => {
                print(eval_text(&manifest_path, &namespace, &expression))
            }
            _ => evaluate(&instance, &manifest_path),
        },
    }
}

fn format_paths(check: bool, paths: &[PathBuf]) -> ExitCode {
    let mut files = Vec::new();
    let mut failed = false;

    for path in paths {
        failed |= !collect(path, &mut files);
    }

    files.sort();
    files.dedup();

    let mut stdout = io::stdout().lock();
    let mut unformatted = false;

    for path in &files {
        match format_file(path, check) {
            Ok(false) => {}
            Ok(true) if check => {
                unformatted = true;

                if let Err(error) = writeln!(stdout, "{}", path.display()) {
                    eprintln!("error: cannot write to stdout: {error}");
                    return ExitCode::FAILURE;
                }
            }
            Ok(true) => {}
            Err(message) => {
                eprint!("{message}");

                failed = true;
            }
        }
    }

    if failed || unformatted {
        ExitCode::FAILURE
    } else {
        ExitCode::SUCCESS
    }
}

fn format_file(path: &Path, check: bool) -> Result<bool, String> {
    let name = path.display().to_string();
    let bytes = fs::read(path).map_err(|error| format!("error: {name}: {error}\n"))?;

    let mut sources = SourceMap::default();

    let file = sources
        .load(&name, bytes)
        .map_err(|diagnostic| diagnostic.display(&sources).to_string())?;

    let text =
        format(&sources, file).map_err(|diagnostic| diagnostic.display(&sources).to_string())?;

    if text == sources.text(file) {
        return Ok(false);
    }

    if !check {
        write(path, text.as_bytes()).map_err(|error| format!("error: {name}: {error}\n"))?;
    }

    Ok(true)
}

fn write(path: &Path, bytes: &[u8]) -> io::Result<()> {
    let target = match fs::canonicalize(path) {
        Ok(target) => target,
        Err(error) if error.kind() == io::ErrorKind::NotFound => path.to_path_buf(),
        Err(error) => return Err(error),
    };

    let Some(directory) = target.parent() else {
        return Err(io::Error::new(
            io::ErrorKind::InvalidInput,
            "the path names no file",
        ));
    };

    fs::create_dir_all(directory)?;

    let kept = match fs::metadata(&target) {
        Ok(metadata) => Some(metadata.permissions()),
        Err(error) if error.kind() == io::ErrorKind::NotFound => None,
        Err(error) => return Err(error),
    };

    let mut temp = temporary(directory)?;

    temp.write_all(bytes)?;

    if let Some(permissions) = kept {
        temp.as_file().set_permissions(permissions)?;
    }

    temp.as_file().sync_all()?;
    temp.persist(&target)?;

    Ok(())
}

#[cfg(unix)]
fn temporary(directory: &Path) -> io::Result<NamedTempFile> {
    tempfile::Builder::new()
        .permissions(std::os::unix::fs::PermissionsExt::from_mode(0o666))
        .tempfile_in(directory)
}

#[cfg(not(unix))]
fn temporary(directory: &Path) -> io::Result<NamedTempFile> {
    NamedTempFile::new_in(directory)
}

fn collect(path: &Path, files: &mut Vec<PathBuf>) -> bool {
    match fs::metadata(path) {
        Ok(metadata) if metadata.is_dir() => walk(path, files),
        Ok(_) => {
            files.push(path.to_path_buf());
            true
        }
        Err(error) => {
            eprintln!("error: {}: {error}", path.display());
            false
        }
    }
}

fn walk(directory: &Path, files: &mut Vec<PathBuf>) -> bool {
    let entries = match fs::read_dir(directory) {
        Ok(entries) => entries,
        Err(error) => {
            eprintln!("error: {}: {error}", directory.display());
            return false;
        }
    };

    let mut complete = true;
    for entry in entries {
        let entry = match entry {
            Ok(entry) => entry,
            Err(error) => {
                eprintln!("error: {}: {error}", directory.display());

                complete = false;

                continue;
            }
        };

        let path = entry.path();
        let name = entry.file_name();

        if name == "target" || name.as_encoded_bytes().starts_with(b".") {
            continue;
        }

        match entry.file_type() {
            Ok(kind) if kind.is_dir() => complete &= walk(&path, files),
            Ok(kind) if kind.is_file() && path.extension().is_some_and(|ext| ext == "hk") => {
                files.push(path);
            }
            Ok(_) => {}
            Err(error) => {
                eprintln!("error: {}: {error}", path.display());
                complete = false;
            }
        }
    }

    complete
}

fn print(text: Result<String, String>) -> ExitCode {
    let text = match text {
        Ok(text) => text,
        Err(message) => {
            eprint!("{message}");
            return ExitCode::FAILURE;
        }
    };

    match io::stdout().lock().write_all(text.as_bytes()) {
        Ok(()) => ExitCode::SUCCESS,
        Err(error) => {
            eprintln!("error: cannot write to stdout: {error}");

            ExitCode::FAILURE
        }
    }
}

fn pass_text(
    pass: Pass,
    manifest: &Path,
    instance: Option<&str>,
    circuit: Option<&str>,
    statics: &[String],
) -> Result<String, String> {
    let mut sources = SourceMap::default();

    let shown =
        |diagnostic: Diagnostic, sources: &SourceMap| diagnostic.display(sources).to_string();

    let project = Project::discover(manifest).map_err(|diagnostic| shown(diagnostic, &sources))?;

    let (circuit, statics, note) = match (instance, circuit) {
        (Some(name), None) => {
            let instance = project
                .target()
                .and_then(|target| {
                    target
                        .instances()
                        .iter()
                        .find(|instance| instance.name == name)
                })
                .ok_or_else(|| {
                    let manifest = project.target().map_or_else(
                        || manifest.to_path_buf(),
                        |target| target.dir().join("Cargo.toml"),
                    );

                    format!(
                        "error: `--instance {name}` names no instance of {}\n",
                        manifest.display()
                    )
                })?;

            (
                instance.circuit.as_str(),
                instance.statics.clone(),
                format!("note: in instance `{name}`\n"),
            )
        }
        (None, Some(circuit)) => (
            circuit,
            statics.iter().cloned().map(Static::Source).collect(),
            String::new(),
        ),
        _ => {
            return Err(String::from(
                "error: `hkc ir` takes a circuit or `--instance`, one of the two\n",
            ));
        }
    };

    let noted = |diagnostic: Diagnostic, sources: &SourceMap| {
        format!("{}{note}", diagnostic.display(sources))
    };

    let mut interp =
        Interpreter::new(Limits::default()).map_err(|diagnostic| shown(diagnostic, &sources))?;

    let values: Vec<Value> = project
        .load_circuit(&mut interp, &mut sources, circuit, &statics)
        .map_err(|diagnostic| noted(diagnostic, &sources))?
        .into_iter()
        .map(|arg| arg.value)
        .collect();

    let text = match pass {
        Pass::Check => interp
            .check(circuit, &values)
            .map(|checked| checked.render(&sources).to_string()),
        Pass::Stage => interp
            .stage(circuit, &values)
            .and_then(|staged| staged.render(&interp, &sources)),
        Pass::Schedule => interp
            .schedule(circuit, &values)
            .map(|schedule| schedule.render(&interp).to_string()),
        Pass::Layout => interp
            .layout(circuit, &values)
            .map(|layout| layout.render(&interp).to_string()),
        Pass::Assembly => interp
            .assemble(&sources, circuit, &values)
            .map(|assembly| assembly.render().to_string()),
        Pass::Constraints => interp
            .assemble(&sources, circuit, &values)
            .and_then(|assembly| assembly.formulas(&interp).map(|text| text.to_string())),
    };

    text.map_err(|diagnostic| noted(diagnostic, &sources))
}

fn build(check: bool, repin: &[String], manifest: &Path) -> ExitCode {
    let recheck = match check {
        true => Recheck::Every,
        false => Recheck::Unaccepted,
    };

    let changes = Project::discover(manifest)
        .map_err(|diagnostic| diagnostic.display(&SourceMap::default()).to_string())
        .and_then(|project| emit::plan(&project, repin))
        .and_then(|plan| {
            if let Some(warning) = plan.warning() {
                eprint!("{warning}");
            }

            plan.gate(recheck)
        });

    let (changes, artifacts) = match changes {
        Ok(gated) => gated,
        Err(message) => {
            eprint!("{message}");
            return ExitCode::FAILURE;
        }
    };

    if !check && let Err(message) = artifacts.write() {
        eprint!("{message}");
        return ExitCode::FAILURE;
    }

    let mut stdout = io::stdout().lock();
    let mut failed = false;

    for change in &changes {
        if check {
            failed = true;

            if let Err(error) = writeln!(stdout, "{}", change.path().display()) {
                eprintln!("error: cannot write to stdout: {error}");
                return ExitCode::FAILURE;
            }

            continue;
        }

        let made = match change {
            Change::Write(File { path, bytes }) => write(path, bytes),
            Change::Remove(path) if path.is_dir() => fs::remove_dir(path),
            Change::Remove(path) => fs::remove_file(path),
        };

        if let Err(error) = made {
            eprintln!("error: {}: {error}", change.path().display());
            return ExitCode::FAILURE;
        }
    }

    match failed {
        true => ExitCode::FAILURE,
        false => ExitCode::SUCCESS,
    }
}

fn test(options: &Options, manifest: &Path) -> ExitCode {
    let harness = Project::discover(manifest)
        .map_err(|diagnostic| diagnostic.display(&SourceMap::default()).to_string())
        .and_then(|project| {
            let plan = emit::plan(&project, &[])?;

            if let Some(warning) = plan.warning() {
                eprint!("{warning}");
            }

            test::harness(&project, &plan, options)
        });

    let harness = match harness {
        Ok(harness) => harness,
        Err(message) => {
            eprint!("{message}");
            return ExitCode::FAILURE;
        }
    };

    if options.stage_run.is_none() {
        eprintln!("note: without `--stage-run`, hkc test skips the Lean run of the staged graph");
    }

    let current = fs::read(&harness.path).is_ok_and(|bytes| bytes == harness.bytes);

    if !current && let Err(error) = write(&harness.path, &harness.bytes) {
        eprintln!("error: {}: {error}", harness.path.display());
        return ExitCode::FAILURE;
    }

    let cargo = env::var_os("CARGO").unwrap_or_else(|| OsString::from("cargo"));

    let ran = process::Command::new(cargo)
        .arg("test")
        .args(TEST_PROFILE)
        .arg("--manifest-path")
        .arg(manifest)
        .args(["--test", "heka", "--", "--test-threads=1", "--nocapture"])
        .status();

    match ran {
        Ok(status) if status.success() => ExitCode::SUCCESS,
        Ok(_) => ExitCode::FAILURE,
        Err(error) => {
            eprintln!("error: cannot run cargo: {error}");
            ExitCode::FAILURE
        }
    }
}

fn evaluate(names: &[String], manifest: &Path) -> ExitCode {
    let evaluated = Project::discover(manifest)
        .map_err(|diagnostic| diagnostic.display(&SourceMap::default()).to_string())
        .and_then(|project| test::evaluate(&project, names));

    let evaluated = match evaluated {
        Ok(evaluated) => evaluated,
        Err(message) => {
            eprint!("{message}");
            return ExitCode::FAILURE;
        }
    };

    if let Err(error) = io::stdout().lock().write_all(evaluated.report.as_bytes()) {
        eprintln!("error: cannot write to stdout: {error}");
        return ExitCode::FAILURE;
    }

    for failure in &evaluated.failures {
        eprint!("{failure}");
    }

    match evaluated.departures {
        0 if evaluated.failures.is_empty() => ExitCode::SUCCESS,
        0 => ExitCode::FAILURE,
        1 => {
            eprintln!("error: 1 listed vector departs from its listing");
            ExitCode::FAILURE
        }
        count => {
            eprintln!("error: {count} listed vectors depart from their listings");
            ExitCode::FAILURE
        }
    }
}

fn eval_text(manifest: &Path, namespace: &str, expression: &str) -> Result<String, String> {
    let mut sources = SourceMap::default();

    let shown =
        |diagnostic: Diagnostic, sources: &SourceMap| diagnostic.display(sources).to_string();

    let project = Project::discover(manifest).map_err(|diagnostic| shown(diagnostic, &sources))?;

    let mut interp =
        Interpreter::new(Limits::default()).map_err(|diagnostic| shown(diagnostic, &sources))?;

    project
        .load_namespace(&mut interp, &mut sources, namespace)
        .map_err(|diagnostic| shown(diagnostic, &sources))?;

    let file = sources
        .load("expression", expression.as_bytes().to_vec())
        .map_err(|diagnostic| shown(diagnostic, &sources))?;

    let printed = interp
        .evaluate_in(&sources, file, namespace)
        .and_then(|value| interp.print(&value))
        .map_err(|diagnostic| shown(diagnostic, &sources))?;

    Ok(format!("{printed}\n"))
}

fn report_text(manifest: &Path) -> Result<String, String> {
    let shown =
        |diagnostic: Diagnostic, sources: &SourceMap| diagnostic.display(sources).to_string();
    let unwritten = |_| String::from("error: cannot write the report\n");

    let project = Project::discover(manifest)
        .map_err(|diagnostic| shown(diagnostic, &SourceMap::default()))?;

    let Some(target) = project.target() else {
        return Err(format!(
            "error: {} names no package to list instances\n",
            manifest.display()
        ));
    };

    if target.instances().is_empty() {
        return Err(format!(
            "error: {} lists no `[[package.metadata.heka.instance]]`\n",
            manifest.display()
        ));
    }

    let mut text = String::new();
    for instance in target.instances() {
        let mut sources = SourceMap::default();
        let mut interp = Interpreter::new(Limits::default())
            .map_err(|diagnostic| shown(diagnostic, &sources))?;

        let assembly = project
            .load_circuit(
                &mut interp,
                &mut sources,
                &instance.circuit,
                &instance.statics,
            )
            .and_then(|loaded| {
                let values: Vec<Value> = loaded.into_iter().map(|arg| arg.value).collect();

                interp.assemble(&sources, &instance.circuit, &values)
            })
            .map_err(|diagnostic| {
                format!(
                    "{}note: in instance `{}`\n",
                    shown(diagnostic, &sources),
                    instance.name
                )
            })?;

        write!(text, "{} = {}", instance.name, instance.circuit).map_err(unwritten)?;

        for value in &instance.statics {
            write!(text, " {value}").map_err(unwritten)?;
        }

        writeln!(text).map_err(unwritten)?;
        write!(text, "{}", assembly.report(&interp)).map_err(unwritten)?;
    }

    Ok(text)
}
