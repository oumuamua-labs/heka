// SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
// SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
// SPDX-License-Identifier: MIT OR Apache-2.0

use std::fmt::Write as _;

use heka_rt::field::Tower;

use crate::emit::GENERATED;

/// Checks every test of the harness calls, after its imports.
const CHECKS: &str = r#"type F = Block256;

type Statement = (ProgramInstance<F>, ProgramWitness<F>);

const LABEL: &[u8] = b"hkc test";

const SEED: [u8; 32] = [7; 32];

fn id(hex: &str) -> ProgramId {
    let mut id = ProgramId::ZERO;
    for (byte, pair) in id.as_mut().iter_mut().zip(hex.as_bytes().chunks(2)) {
        *byte = u8::from_str_radix(std::str::from_utf8(pair).unwrap(), 16).unwrap();
    }

    id
}

fn accepted(
    vector: &str,
    program: &CircuitProgram<F>,
    (instance, witness): &Statement,
    claimed: &ProgramInstance<F>,
) {
    assert_eq!(
        instance.public_inputs(),
        claimed.public_inputs(),
        "vector {vector}: witness() publishes other values than the evaluator"
    );

    let report = preflight(program, instance, witness).unwrap();

    assert!(report.is_clean(), "vector {vector}:\n{report}");
}

fn proves(
    name: &str,
    pinned: &str,
    exported: &ProgramId,
    natives: &[usize],
    program: &CircuitProgram<F>,
    (instance, witness): &Statement,
    claimed: &ProgramInstance<F>,
) {
    assert_eq!(
        default_hasher_name(),
        HASHER,
        "{name}: the package hashes with another hasher than heka.lock records"
    );

    assert_eq!(
        *exported,
        id(pinned),
        "{name}: PROGRAM_ID is another id than heka.lock pins"
    );

    assert_eq!(
        program_id::<F, _>(program).unwrap(),
        *exported,
        "{name}: program() gives another id than PROGRAM_ID"
    );

    for zero_knowledge in [true, false] {
        let config = Config {
            zero_knowledge,
            ..Config::prod()
        };

        let proof = prove(LABEL, program, instance, witness, &config, SEED, None).unwrap();

        println!(
            "{name}, zero knowledge {zero_knowledge}: {} bytes",
            serialize_proof_bytes(&proof).len()
        );

        let mut transcript = Transcript::<DefaultHasher>::new(LABEL);
        HekateVerifier::<F, DefaultHasher>::verify(
            exported,
            program,
            claimed,
            &proof,
            &mut transcript,
            &config,
        )
        .unwrap();
    }

    let chiplets = (0..witness.chiplet_traces.len()).map(Target::Chiplet);
    for target in std::iter::once(Target::Main).chain(chiplets) {
        let config = match target {
            Target::Chiplet(at) if natives.contains(&at) => {
                ScribbleConfig::default().mutations([MutationKind::FlipSelector])
            }
            _ => ScribbleConfig::default(),
        };

        assert_all_caught(program, instance, witness, config.cases(128).target(target));
    }

    let Some((tampered, tables)) = flipped(program, instance, witness) else {
        panic!("{name}: no flipped bit breaks the constraints alone, and no tampered trace is checked");
    };

    let fault = Fault {
        constraint_tables: &tables,
        ..Fault::NONE
    };

    assert_rejected(program, (instance, witness), (instance, &tampered), fault, &Config::prod());
}

fn flipped(
    program: &CircuitProgram<F>,
    instance: &ProgramInstance<F>,
    witness: &ProgramWitness<F>,
) -> Option<(ProgramWitness<F>, Vec<TableId>)> {
    let mut tampered =
        ProgramWitness::new(witness.trace.clone()).with_chiplets(witness.chiplet_traces.clone());

    let chiplets = (0..witness.chiplet_traces.len()).map(Target::Chiplet);
    for target in std::iter::once(Target::Main).chain(chiplets) {
        let trace = match target {
            Target::Main => &witness.trace,
            Target::Chiplet(at) => &witness.chiplet_traces[at],
        };

        let rows = trace.columns.first().map_or(0, |column| column.len());

        for row in 0..rows {
            for col in 0..trace.columns.len() {
                let flip = Mutation::BitFlip {
                    target,
                    col,
                    row,
                    mask: 1,
                };

                apply_mutation(&mut tampered, &flip);

                let report = preflight(program, instance, &tampered).unwrap();

                let alone = !report.constraint_violations.is_empty()
                    && report.boundary_violations.is_empty()
                    && report.fixed_column_violations.is_empty()
                    && report.bus_diagnostics.is_empty();

                if alone {
                    let tables: BTreeSet<TableId> = report
                        .constraint_violations
                        .iter()
                        .map(|violation| violation.table)
                        .collect();

                    return Some((tampered, tables.into_iter().collect()));
                }

                apply_mutation(&mut tampered, &flip);
            }
        }
    }

    None
}
"#;

/// Check the test of every vector the evaluator refuses calls.
const REFUSED: &str = r#"
fn refused<E>(vector: &str, program: &CircuitProgram<F>, filled: Result<Statement, E>) {
    let Ok((instance, witness)) = filled else {
        return;
    };

    let report = preflight(program, &instance, &witness).unwrap();

    assert!(
        !report.is_clean(),
        "vector {vector}: the evaluator refuses it, and preflight passes its trace"
    );
}
"#;

/// Prints the harness for `hasher`, the one `heka.lock` records,
/// importing the blocks of `blocks` and holding the checks, the
/// refusal check where `refused` is set, and then `tests`.
pub(super) fn file(hasher: &str, blocks: &[Tower], refused: bool, tests: &str) -> String {
    let mut text = format!(
        "// {GENERATED}{} for `hkc test`. Do not edit.\n\n",
        env!("CARGO_PKG_VERSION")
    );

    text.push_str(
        "use std::collections::BTreeSet;\n\n\
         use hekate_core::config::Config;\n\
         use hekate_crypto::transcript::Transcript;\n\
         use hekate_crypto::{DefaultHasher, Digest, default_hasher_name};\n\
         use hekate_math::{",
    );

    let mut widths: Vec<u32> = blocks
        .iter()
        .filter(|&&tower| tower != Tower::B256)
        .map(|tower| tower.bits())
        .collect();

    widths.sort_unstable();

    for width in widths {
        let _ = write!(text, "Block{width}, ");
    }

    text.push_str(
        "Block256};\n\
         use hekate_program::circuit::CircuitProgram;\n\
         use hekate_program::digest::{ProgramId, program_id};\n\
         use hekate_program::{ProgramInstance, ProgramWitness};\n\
         use hekate_prover_sys::prove;\n\
         use hekate_scribble::{\n\
         Mutation, MutationKind, ScribbleConfig, Target, apply_mutation, assert_all_caught,\n\
         };\n\
         use hekate_sdk::preflight::{TableId, preflight};\n\
         use hekate_sdk::serialize_proof_bytes;\n\
         use hekate_testkit::fault::Fault;\n\
         use hekate_testkit::verdict::assert_rejected;\n\
         use hekate_verifier::HekateVerifier;\n",
    );

    let _ = writeln!(text, "\nconst HASHER: &str = {hasher:?};\n");

    text.push_str(CHECKS);

    if refused {
        text.push_str(REFUSED);
    }

    text.push_str(tests);

    text
}

/// Prints the test of vector `at` of instance `name` at `path`, `data`
/// naming it in messages, calling `witness`, then on an accepted vector
/// `instance` and, where `pinned` holds its id, the checks that prove.
pub(super) fn test(
    name: &str,
    path: &str,
    at: usize,
    data: &str,
    witness: &str,
    instance: Option<&str>,
    pinned: Option<(&str, &[usize])>,
) -> String {
    let mut text = format!(
        "\n#[test]\nfn {name}_{at}() {{\n\
         let vector = {data:?};\n\
         let program = {path}::program::<F>().unwrap();\n"
    );

    let Some(instance) = instance else {
        let _ = writeln!(text, "\nrefused(vector, &program, {witness});\n}}");
        return text;
    };

    let _ = writeln!(
        text,
        "let statement = {witness}\n\
         .unwrap_or_else(|error| panic!(\"vector {{vector}}: witness() refuses it: {{error}}\"));\n\
         let claimed = {instance}.unwrap();\n\n\
         accepted(vector, &program, &statement, &claimed);"
    );

    if let Some((pinned, natives)) = pinned {
        let _ = writeln!(
            text,
            "proves({name:?}, {pinned:?}, &{path}::PROGRAM_ID, &{natives:?}, &program, \
             &statement, &claimed);"
        );
    }

    text.push_str("}\n");

    text
}
