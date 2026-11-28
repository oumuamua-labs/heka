// SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
// SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
// SPDX-License-Identifier: MIT OR Apache-2.0

use hekate_core::config::Config;
use hekate_core::trace::{ColumnTrace, TraceColumn};
use hekate_keccak::{
    KeccakCall, KeccakChiplet, KeccakColumns, KeccakWitness, PhysKeccakColumns,
    generate_keccak_trace, sha3_256, sha3_512, shake256,
};
use hekate_math::{Bit, Block64, Block256, TowerField};
use hekate_program::expander::VirtualExpander;
use hekate_program::{Air, Program, ProgramInstance, ProgramWitness};
use hekate_sdk::preflight::TableId;
use hekate_testkit::cell;
use hekate_testkit::fault::{Check, Fault};
use hekate_testkit::verdict::assert_rejected;
use hkc::eval::assembly::Assembly;
use hkc::eval::value::Value;
use hkc::eval::{Interpreter, Limits};
use hkc::source::SourceMap;

const KECCAK: &str = include_str!("programs/lib/keccak.hk");
const SPONGE: &str = include_str!("programs/hekate/sponge.hk");

const CIRCUITS: &str = "(ns app.kat (:require [hekate.sponge :as sponge] [lib.keccak :as k]))\n\
     (defcircuit f [^:secret ^[u64 25] a] (publish (k/keccak-f a)))\n\
     (defcircuit two [^:secret ^[[u64 25] 2] states] (publish (mapv k/keccak-f states)))\n\
     (defcircuit three [^:secret ^[[u64 25] 3] states] (publish (mapv k/keccak-f states)))\n\
     (defcircuit wide [^:secret ^[[u64 17] 1] blocks]\n\
       (publish ((sponge/sponge k/keccak-f {:rate 17 :width 25 :out 4}) blocks)))\n\
     (defcircuit narrow [^:secret ^[[u64 9] 1] blocks]\n\
       (publish ((sponge/sponge k/keccak-f {:rate 9 :width 25 :out 8}) blocks)))";

const BUS: &str = "lib.keccak/keccak-f::pair";
const TWIN: TableId = TableId::Chiplet(0);

struct Session {
    sources: SourceMap,
    interp: Interpreter,
}

impl Session {
    fn new() -> Self {
        let mut session = Self {
            sources: SourceMap::default(),
            interp: Interpreter::new(Limits::default()).unwrap(),
        };

        for (name, text) in [
            ("keccak.hk", KECCAK),
            ("sponge.hk", SPONGE),
            ("kat.hk", CIRCUITS),
        ] {
            session.value(name, text);
        }

        session
    }

    fn value(&mut self, name: &str, text: &str) -> Value {
        let file = self.sources.load(name, text.as_bytes().to_vec()).unwrap();

        self.interp
            .load(&self.sources, file)
            .unwrap_or_else(|diagnostic| panic!("{}", diagnostic.display(&self.sources)))
    }

    fn assembly(&mut self, name: &str) -> Assembly {
        self.interp
            .assemble(&self.sources, name, &[])
            .unwrap_or_else(|diagnostic| panic!("{}", diagnostic.display(&self.sources)))
    }

    fn statement(
        &mut self,
        assembly: &Assembly,
        input: &str,
    ) -> (ProgramInstance<Block256>, ProgramWitness<Block256>) {
        let inputs = [self.value("input.hk", input)];

        assembly
            .witness::<Block256>(&mut self.interp, &inputs)
            .unwrap_or_else(|diagnostic| panic!("{}", diagnostic.display(&self.sources)))
    }
}

fn config() -> Config {
    Config {
        num_queries: 2,
        fold_arity_log: 1,
        early_stop_vars: 1,
        ..Config::dev()
    }
}

fn known_answer(
    session: &mut Session,
    circuit: &str,
    rate: usize,
    (digest, calls): (&[u8], &[KeccakCall]),
    hex: &str,
) {
    assert_eq!(digest, bytes(hex).as_slice());
    assert_eq!(calls.len(), 1);

    let (input, _) = calls[0];
    let assembly = session.assembly(circuit);
    let (instance, witness) =
        session.statement(&assembly, &format!("[{}]", vector(&input[..rate])));

    assert_eq!(instance.public_inputs(), publics(&lanes(digest)).as_slice());

    parity(&witness.chiplet_traces[0], &[input]);
}

fn phantom(stub: bool) {
    let mut session = Session::new();
    let assembly = session.assembly("app.kat/three");
    let program = assembly.build::<Block256>(&session.interp).unwrap();

    // Three calls take 75 of the twin's 128 rows, which leaves room
    // past them for phantom_block.rs's unannounced block and stub
    let inputs = [input(0), input(1), input(2)];
    let honest = session.statement(&assembly, &states(&inputs));
    let (instance, mut witness) = session.statement(&assembly, &states(&inputs));

    let mut publics = instance.public_inputs().to_vec();

    let twin = &mut witness.chiplet_traces[0];
    let (block, past) = (KeccakChiplet::BLOCK_ROWS, 3 * KeccakChiplet::BLOCK_ROWS);

    for row in 0..block {
        cell::copy_row(twin, 0..twin.columns.len(), row, past + row);
    }

    cell::set_bit(twin, PhysKeccakColumns::P_S_IN_OUT, past, Bit::ZERO);

    if stub {
        // phantom_block.rs's stub: a lone round-23 row from free state 0x11
        let seed = [0x11; 25];
        let image = KeccakWitness::keccak_f_round(seed, KeccakChiplet::ROUND_CONSTANTS[23]);
        let (head, tail) = (past + block, past + block + 1);

        for lane in 0..25 {
            cell::set_b64(twin, PhysKeccakColumns::P_LANES + lane, head, seed[lane]);
            cell::set_b64(twin, PhysKeccakColumns::P_LANES + lane, tail, image[lane]);
        }

        cell::set_b32(twin, PhysKeccakColumns::P_ROUND, head, 1 << 23);
        cell::set_bit(twin, PhysKeccakColumns::P_S_ROUND, head, Bit::ONE);
        cell::set_bit(twin, PhysKeccakColumns::P_S_IN_OUT, tail, Bit::ONE);

        for (&output, &forged) in keccak_f(inputs[0]).iter().zip(&image) {
            trade(&mut witness.trace, &mut publics, output, forged);
        }
    }

    // The twin's lane pins, which hekate's chiplet lacks, fail there too
    let forged = ProgramInstance::new(instance.num_rows(), publics);
    let fault = Fault {
        constraint_tables: &[TWIN],
        pin_tables: &[TWIN],
        buses: &[BUS],
        first_check: Some(Check::FixedColumn),
        ..Fault::NONE
    };

    assert_rejected(
        &program,
        (&honest.0, &honest.1),
        (&forged, &witness),
        fault,
        &config(),
    );
}

fn parity(twin: &ColumnTrace, calls: &[[u64; 25]]) {
    let calls: Vec<_> = calls.iter().map(|state| state.map(Block64)).collect();
    let reference = generate_keccak_trace(&calls, 1 << twin.num_vars).unwrap();

    assert_eq!(twin.columns.len(), reference.columns.len());

    for (at, (ours, theirs)) in twin.columns.iter().zip(&reference.columns).enumerate() {
        let row = match (ours, theirs) {
            (TraceColumn::Bit(ours), TraceColumn::Bit(theirs)) => apart(ours, theirs),
            (TraceColumn::B32(ours), TraceColumn::B32(theirs)) => apart(ours, theirs),
            (TraceColumn::B64(ours), TraceColumn::B64(theirs)) => apart(ours, theirs),
            _ => Some(0),
        };

        assert_eq!(row, None, "column {at}");
    }
}

fn apart<T: PartialEq>(ours: &[T], theirs: &[T]) -> Option<usize> {
    match ours.len() == theirs.len() {
        true => ours
            .iter()
            .zip(theirs)
            .position(|(ours, theirs)| ours != theirs),
        false => Some(ours.len().min(theirs.len())),
    }
}

fn trade(trace: &mut ColumnTrace, publics: &mut [Block256], first: u64, second: u64) {
    for column in 0..trace.columns.len() {
        if !matches!(trace.columns[column], TraceColumn::B64(_)) {
            continue;
        }

        for row in 0..1 << trace.num_vars {
            match cell::b64_at(trace, column, row) {
                value if value == first => cell::set_b64(trace, column, row, second),
                value if value == second => cell::set_b64(trace, column, row, first),
                _ => {}
            }
        }
    }

    let (first, second) = (public(first), public(second));

    for value in publics {
        match *value {
            held if held == first => *value = second,
            held if held == second => *value = first,
            _ => {}
        }
    }
}

// output_pairing.rs's inputs, whose first is phantom_block.rs's
fn input(call: usize) -> [u64; 25] {
    core::array::from_fn(|i| ((25 * call + i) as u64).wrapping_mul(0x9E37_79B9) | 1)
}

fn keccak_f(mut state: [u64; 25]) -> [u64; 25] {
    keccak::Keccak::new().with_f1600(|f1600| f1600(&mut state));

    state
}

fn vector(lanes: &[u64]) -> String {
    let lanes: Vec<String> = lanes.iter().map(u64::to_string).collect();

    format!("[{}]", lanes.join(" "))
}

fn states(states: &[[u64; 25]]) -> String {
    let states: Vec<String> = states.iter().map(|state| vector(state)).collect();

    format!("[{}]", states.join(" "))
}

fn bytes(hex: &str) -> Vec<u8> {
    (0..hex.len())
        .step_by(2)
        .map(|at| u8::from_str_radix(&hex[at..at + 2], 16).unwrap())
        .collect()
}

fn lanes(bytes: &[u8]) -> Vec<u64> {
    let (lanes, _) = bytes.as_chunks::<8>();

    lanes.iter().map(|&lane| u64::from_le_bytes(lane)).collect()
}

fn publics(lanes: &[u64]) -> Vec<Block256> {
    lanes.iter().map(|&lane| public(lane)).collect()
}

fn public(lane: u64) -> Block256 {
    Block256::from(u128::from(lane))
}

#[test]
fn twin_layout() {
    let mut session = Session::new();
    let assembly = session.assembly("app.kat/f");
    let program = assembly.build::<Block256>(&session.interp).unwrap();
    let defs = program.chiplet_defs().unwrap();

    let expander = KeccakChiplet::expand_into(VirtualExpander::new(), 0)
        .build()
        .unwrap();
    let virtuals = Air::<Block256>::virtual_expander(&defs[0]).map(VirtualExpander::virtual_layout);

    assert_eq!(
        Air::<Block256>::column_layout(&defs[0]),
        PhysKeccakColumns::build_layout().as_slice()
    );
    assert_eq!(virtuals, Some(expander.virtual_layout()));
    assert_eq!(
        Air::<Block256>::num_columns(&defs[0]),
        KeccakColumns::NUM_COLUMNS
    );
}

#[test]
fn fips202_traces() {
    let mut session = Session::new();

    // fips202_kat.rs's known answers, each one permutation of hekate's sponge
    let (digest, calls) = sha3_256(b"");
    let hex = "a7ffc6f8bf1ed76651c14756a061d662f580ff4de43b49fa82d80a4b80f8434a";

    known_answer(&mut session, "app.kat/wide", 17, (&digest, &calls), hex);

    let (digest, calls) = sha3_256(b"abc");
    let hex = "3a985da74fe225b2045c172d6bd390bd855f086e3e9d525b46bfe24511431532";

    known_answer(&mut session, "app.kat/wide", 17, (&digest, &calls), hex);

    let (digest, calls) = sha3_512(b"");
    let hex = "a69f73cca23a9ac5c8b567dc185a756e97c982164fe25859e0d1dcc1475c80a6\
               15b2123af1f5f94c11e3e9402c3ac558f500199d95b6d3e301758586281dcd26";

    known_answer(&mut session, "app.kat/narrow", 9, (&digest, &calls), hex);

    let (digest, calls) = sha3_512(b"abc");
    let hex = "b751850b1a57168a5693cd924b6b096e08f621827444f70d884f5d0240d2712e\
               10e116e9192af3c91a7ec57647e3934057340b4cf408d5a56592f8274eec53f0";

    known_answer(&mut session, "app.kat/narrow", 9, (&digest, &calls), hex);

    let (digest, calls) = shake256(b"", 32);
    let hex = "46b9dd2b0ba88d13233b3feb743eeb243fcd52ea62b81b82b50c27646ed5762f";

    known_answer(&mut session, "app.kat/wide", 17, (&digest, &calls), hex);
}

#[test]
fn canonical_states_trace() {
    let mut session = Session::new();
    let assembly = session.assembly("app.kat/f");

    // fips202_kat.rs's canonical states: zero, all ones, alternating bits
    let alternating = core::array::from_fn(|i| match i % 2 {
        0 => 0x5555_5555_5555_5555,
        _ => 0xaaaa_aaaa_aaaa_aaaa,
    });

    for state in [[0; 25], [u64::MAX; 25], alternating] {
        let (instance, witness) = session.statement(&assembly, &vector(&state));

        assert_eq!(
            instance.public_inputs(),
            publics(&keccak_f(state)).as_slice()
        );

        parity(&witness.chiplet_traces[0], &[state]);
    }
}

#[test]
fn two_calls_trace() {
    let mut session = Session::new();

    let assembly = session.assembly("app.kat/two");
    let inputs = [input(0), input(1)];
    let (_, witness) = session.statement(&assembly, &states(&inputs));

    parity(&witness.chiplet_traces[0], &inputs);
}

#[test]
fn three_calls_trace() {
    let mut session = Session::new();

    let assembly = session.assembly("app.kat/three");
    let inputs = [input(0), input(1), input(2)];
    let (_, witness) = session.statement(&assembly, &states(&inputs));

    parity(&witness.chiplet_traces[0], &inputs);
}

#[test]
fn traded_outputs_rejected() {
    let mut session = Session::new();

    let assembly = session.assembly("app.kat/two");
    let program = assembly.build::<Block256>(&session.interp).unwrap();

    let inputs = [input(0), input(1)];
    let outputs = inputs.map(keccak_f);
    let honest = session.statement(&assembly, &states(&inputs));
    let fault = Fault {
        buses: &[BUS],
        ..Fault::NONE
    };

    // output_pairing.rs's block orders: the twin's blocks as called, then swapped
    for swapped in [false, true] {
        let (instance, mut witness) = session.statement(&assembly, &states(&inputs));

        let mut publics = instance.public_inputs().to_vec();
        for (&first, &second) in outputs[0].iter().zip(&outputs[1]) {
            trade(&mut witness.trace, &mut publics, first, second);
        }

        if swapped {
            let twin = &mut witness.chiplet_traces[0];
            for column in 0..twin.columns.len() {
                for row in 0..KeccakChiplet::BLOCK_ROWS {
                    cell::swap_rows(twin, column, row, KeccakChiplet::BLOCK_ROWS + row);
                }
            }
        }

        let forged = ProgramInstance::new(instance.num_rows(), publics);

        assert_rejected(
            &program,
            (&honest.0, &honest.1),
            (&forged, &witness),
            fault,
            &config(),
        );
    }
}

#[test]
fn unannounced_block_rejected() {
    phantom(false);
}

#[test]
fn phantom_output_rejected() {
    phantom(true);
}

#[test]
fn swapped_clock_rejected() {
    let mut session = Session::new();

    let assembly = session.assembly("app.kat/f");
    let program = assembly.build::<Block256>(&session.interp).unwrap();

    let state = input(0);
    let honest = session.statement(&assembly, &vector(&state));
    let (instance, mut witness) = session.statement(&assembly, &vector(&state));

    // Rounds 5 and 6 trade their clock bits, and the lanes from row 6
    // on follow the traded constants to the output the host trades in.
    let constants = KeccakChiplet::ROUND_CONSTANTS;
    let twin = &mut witness.chiplet_traces[0];

    cell::set_b32(twin, PhysKeccakColumns::P_ROUND, 5, 1 << 6);
    cell::set_b32(twin, PhysKeccakColumns::P_ROUND, 6, 1 << 5);

    let mut lanes = state;
    for (round, &constant) in constants.iter().enumerate() {
        let constant = match round {
            5 => constants[6],
            6 => constants[5],
            _ => constant,
        };

        lanes = KeccakWitness::keccak_f_round(lanes, constant);

        for (lane, &value) in lanes.iter().enumerate() {
            cell::set_b64(twin, PhysKeccakColumns::P_LANES + lane, round + 1, value);
        }
    }

    let mut publics = instance.public_inputs().to_vec();
    for (&output, &forged) in keccak_f(state).iter().zip(&lanes) {
        trade(&mut witness.trace, &mut publics, output, forged);
    }

    // Preflight reads pinned columns from their pins, honest under the forged
    // lanes; the verifier reads the committed bits, and only their pins refuse.
    let forged = ProgramInstance::new(instance.num_rows(), publics);
    let fault = Fault {
        constraint_tables: &[TWIN],
        pin_tables: &[TWIN],
        first_check: Some(Check::FixedColumn),
        ..Fault::NONE
    };

    assert_rejected(
        &program,
        (&honest.0, &honest.1),
        (&forged, &witness),
        fault,
        &config(),
    );
}

#[test]
fn padded_lane_rejected() {
    let mut session = Session::new();

    let assembly = session.assembly("app.kat/f");
    let program = assembly.build::<Block256>(&session.interp).unwrap();

    let honest = session.statement(&assembly, &vector(&input(0)));
    let (instance, mut witness) = session.statement(&assembly, &vector(&input(0)));

    // Row 25 pads the twin's 32 rows past its block of 25, where the step
    // and the port both hold 0 and their product pin alone reads lane 0.
    cell::set_b64(
        &mut witness.chiplet_traces[0],
        PhysKeccakColumns::P_LANES,
        25,
        1,
    );

    let fault = Fault {
        constraint_rows: &[(TWIN, 25, Some("pin keccak.hk:35:15"))],
        ..Fault::NONE
    };

    assert_rejected(
        &program,
        (&honest.0, &honest.1),
        (&instance, &witness),
        fault,
        &config(),
    );
}
