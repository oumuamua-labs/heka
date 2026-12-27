// SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
// SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
// SPDX-License-Identifier: MIT OR Apache-2.0

use hekate_math::{Block128, Block256};
use hekate_program::Air;
use hekate_program::constraint::{ConstraintExpr, ExprId};
use hkc::eval::assembly::Assembly;
use hkc::eval::assembly::vectors::{self, Fill};
use hkc::eval::value::Value;
use hkc::eval::{Interpreter, Limits};
use hkc::source::SourceMap;

const BLAKE3: &str = include_str!("programs/lib/blake3.hk");
const FIB: &str = include_str!("programs/app/fib.hk");
const KECCAK: &str = include_str!("programs/lib/keccak.hk");

const COMPRESS: &str = "(ns app.b3 (:require [lib.blake3 :as b3]))\n\
                        (defcircuit compress [^:secret ^[u32 8] h ^:secret ^[u32 16] m ^:secret ^u64 t\n\
                                              ^:secret ^u32 len ^:secret ^u32 flags]\n\
                          (publish (b3/compress h m t len flags)))";

const PERMUTE: &str = "(ns app.keccak (:require [lib.keccak :as k]))\n\
                       (defcircuit f [^:secret ^[u64 25] A] (publish (k/keccak-f A)))";

struct Session {
    sources: SourceMap,
    interp: Interpreter,
}

impl Session {
    fn new(files: &[(&str, &str)]) -> Self {
        let mut session = Self {
            sources: SourceMap::default(),
            interp: Interpreter::new(Limits::default()).unwrap(),
        };

        for &(name, text) in files {
            session
                .loaded(name, text)
                .unwrap_or_else(|rendered| panic!("{rendered}"));
        }

        session
    }

    fn loaded(&mut self, name: &str, text: &str) -> Result<Value, String> {
        let file = self.sources.load(name, text.as_bytes().to_vec()).unwrap();

        self.interp
            .load(&self.sources, file)
            .map_err(|diagnostic| diagnostic.display(&self.sources).to_string())
    }

    fn assemble(&mut self, name: &str, statics: &[&str]) -> Result<Assembly, String> {
        let statics: Vec<Value> = statics
            .iter()
            .map(|text| {
                self.loaded("static.hk", text)
                    .unwrap_or_else(|rendered| panic!("{rendered}"))
            })
            .collect();

        self.interp
            .assemble(&self.sources, name, &statics)
            .map_err(|diagnostic| diagnostic.display(&self.sources).to_string())
    }

    fn assembled(&mut self, name: &str, statics: &[&str]) -> String {
        match self.assemble(name, statics) {
            Ok(assembly) => assembly.render().to_string(),
            Err(rendered) => rendered,
        }
    }
}

#[test]
fn fib_report() {
    let mut session = Session::new(&[("fib.hk", FIB)]);

    // `+%` of two u32 holds one root per carry out of bits 0 to 30.
    let carries = "[:root \"+% fib.hk:10:24\" :entry :always 2]\n".repeat(31);

    // Columns 0 to 63 hold the states' bits, 64 to 95 the carry arena,
    // 96 and 97 the states' words and 98 the gate of rows 0 to 14.
    assert_eq!(
        session.assembled("app.fib/fib", &["10"]),
        format!(
            "[:table app.fib/fib 11 1 16]\n\
             {carries}\
             [:root \"tail app.fib/fib\" :tail :always 1]\n\
             [:root \"transition fib.hk:8:3\" :transition (bit 98) 2]\n\
             [:root \"transition fib.hk:8:3\" :transition (bit 98) 2]\n\
             [:fix 98 (cadence 1 15 0 [1])]\n\
             [:boundary 96 0 0]\n\
             [:boundary 97 0 1]\n\
             [:slot 0 97 10]\n"
        )
    );
}

#[test]
fn fib_builds() {
    let mut session = Session::new(&[("fib.hk", FIB)]);

    let assembly = session.assemble("app.fib/fib", &["10"]).unwrap();
    let program = assembly.build::<Block256>(&session.interp).unwrap();

    assert_eq!(program.num_columns(), 99);
    assert_eq!(program.constraint_ast().roots.len(), 34);
}

#[test]
fn keccak_twin_round() {
    let mut session = Session::new(&[("keccak.hk", KECCAK), ("test.hk", PERMUTE)]);

    let report = session.assembled("app.keccak/f", &[]);
    let table = report
        .split("[:table lib.keccak/keccak-f")
        .nth(1)
        .unwrap_or_else(|| panic!("{report}"));

    let count = |kind: &str| table.lines().filter(|line| line.contains(kind)).count();

    // 25 lanes of 64 bits step bit by bit; the lanes open on the arguments
    // the response binds, and each lane is pinned where it is dead.
    assert_eq!(
        (count(":transition"), count(":seed"), count(":pin")),
        (1600, 0, 25),
        "{table}"
    );
    assert_eq!(count("[:root "), 1625, "{table}");
}

#[test]
fn table_publish_refused() {
    let mut session = Session::new(&[(
        "test.hk",
        "(defn ^:table f [^u32 v] (publish v) (+% v 1))\n\
         (defcircuit c [^:secret ^u32 x] (publish (f x)))",
    )]);

    assert_eq!(
        session.assembled("c", &[]),
        "test.hk:1:26: error: `publish` expects the circuit's body, outside every table \
         function\n"
    );
}

#[test]
fn published_slots() {
    let mut session = Session::new(&[(
        "view.hk",
        "(ns view) (defcircuit c [^:secret ^gf128 x] (publish (bit x 100)))",
    )]);

    assert_eq!(
        session.assembled("view/c", &[]),
        "[:table view/c 1 1 16]\n\
         [:root \"pin view.hk:1:42\" :pin :always 2]\n\
         [:fix 128 (sparse [0] [1])]\n\
         [:slot 0 100 0]\n"
    );

    let mut session = Session::new(&[(
        "leaf.hk",
        "(ns leaf) (defcircuit c [^:public ^u32 p ^:secret ^u32 x] (publish x))",
    )]);

    assert_eq!(
        session.assembled("leaf/c", &[]),
        "[:table leaf/c 1 1 16]\n\
         [:root \"pin leaf.hk:1:40\" :pin :always 2]\n\
         [:root \"pin leaf.hk:1:56\" :pin :always 2]\n\
         [:fix 2 (sparse [0] [1])]\n\
         [:slot 0 0 0]\n\
         [:slot 1 1 0]\n"
    );
}

#[test]
fn call_buses() {
    let mut session = Session::new(&[(
        "test.hk",
        "(defn ^:table f [^u32 x] (+% x 1))\n\
         (defn ^:table ^{:protocol :pair} g [^u32 v]\n\
           (loop [i 0, v v] (if (< i 1) (recur (inc i) (+% v 1)) v)))\n\
         (defcircuit c [^:secret ^u32 x] (publish (f x)) (publish (g x)))",
    )]);

    let report = session.assembled("c", &[]);
    let buses: Vec<&str> = report
        .lines()
        .filter(|line| line.starts_with("[:bus "))
        .collect();

    // `c` holds `x`, `(f x)` and the port of `(g x)` in columns 0 to 2,
    // its call row's bit in 3 and the pair's two rows in 4; `f` hold
    // its result and input in 64 and 65, `g` its state in 64.
    assert_eq!(
        buses,
        [
            "[:bus user/f::args :request 3 [0]]",
            "[:bus user/f::ret :request 3 [1]]",
            "[:bus user/g::pair :request 4 [2]]",
            "[:bus user/f::args :response 66 [65]]",
            "[:bus user/f::ret :response 66 [64]]",
            "[:bus user/g::pair :response 66 [64]]",
        ],
        "{report}"
    );
}

#[test]
fn entry_roots_gated_apart() {
    let mut session = Session::new(&[(
        "test.hk",
        "(defcircuit c [^:secret ^u32 x]\n\
           (publish (loop [i 0, ^u32 a x] (if (< i 2) (recur (inc i) (+ a 1)) a))))",
    )]);

    let report = session.assembled("c", &[]);
    let roots: Vec<&str> = report
        .lines()
        .filter(|line| line.starts_with("[:root \"+ "))
        .collect();

    assert!(
        roots.iter().any(|line| line.contains(":entry :always")),
        "{report}"
    );
    assert!(
        roots.iter().any(|line| line.contains(":entry (bit")),
        "{report}"
    );
}

#[test]
fn published_leaves_print() {
    let mut session = Session::new(&[(
        "view.hk",
        "(ns view)\n\
         (defcircuit c [^:secret ^gf128 x ^:secret ^gf64 y]\n\
           (publish (bit x 100)) (publish x) (publish y))",
    )]);

    let assembly = session.assemble("view/c", &[]).unwrap();
    let rust = assembly.rust(&session.interp).unwrap().to_string();

    let printed = [
        "(published_0: bool, published_1: Block128, published_2: Block64, )",
        "vec![F::from(u128::from(published_0)), F::from(published_1.0), \
         F::from(u128::from(published_2.0)), ]",
        "leaves.push(x.to_hardware().into_raw().0);",
        "leaves.push(u128::from(y.to_hardware().into_raw().0));",
    ];

    for line in printed {
        assert!(rust.contains(line), "{line}\n{rust}");
    }

    let mut session = Session::new(&[(
        "arrays.hk",
        "(ns arrays) (defcircuit c [^:secret ^[gf64 2] ys] (publish ys))",
    )]);

    let assembly = session.assemble("arrays/c", &[]).unwrap();
    let rust = assembly.rust(&session.interp).unwrap().to_string();

    let printed = [
        "for x0 in published_0 {\npublics.push(F::from(u128::from(x0.0)));\n}\n",
        "for x0 in ys {\nleaves.push(u128::from(x0.to_hardware().into_raw().0));\n}\n",
    ];

    for line in printed {
        assert!(rust.contains(line), "{line}\n{rust}");
    }
}

#[test]
fn published_values_typed() {
    let mut session = Session::new(&[(
        "typed.hk",
        "(ns typed)\n\
         (defstruct Pair {:lo u32 :hi u32})\n\
         (defcircuit c [^:secret ^[u32 4] xs ^:secret ^Pair p]\n\
           (publish xs) (publish p) (publish [xs xs]))",
    )]);

    let assembly = session.assemble("typed/c", &[]).unwrap();
    let rust = assembly.rust(&session.interp).unwrap().to_string();

    let printed = [
        "(published_0: &[u32; 4], published_1: &types::Pair, published_2: &[[u32; 4]; 2], )",
        "for x0 in published_0 {\npublics.push(F::from(u128::from(*x0)));\n}\n",
        "publics.push(F::from(u128::from(published_1.lo)));\n\
         publics.push(F::from(u128::from(published_1.hi)));\n",
        "for x0 in published_2 {\nfor x1 in x0 {\npublics.push(F::from(u128::from(*x1)));\n}\n}\n",
    ];

    for line in printed {
        assert!(rust.contains(line), "{line}\n{rust}");
    }

    let mut session = Session::new(&[(
        "mixed.hk",
        "(ns mixed) (defcircuit c [^:secret ^u32 x ^:secret ^u64 y] (publish [x y]))",
    )]);

    let assembly = session.assemble("mixed/c", &[]).unwrap();
    let refused = assembly.rust(&session.interp).err().unwrap();

    assert_eq!(
        refused.display(&session.sources).to_string(),
        "mixed.hk:1:60: error: published value has no Rust form for `hkc build` to print\n"
    );
}

#[test]
fn rust_names() {
    let mut session = Session::new(&[(
        "names.hk",
        "(ns names) (defcircuit c [^:secret ^u32 A ^:secret ^u32 keccak-f] (publish (+% A keccak-f)))",
    )]);

    let assembly = session.assemble("names/c", &[]).unwrap();
    let rust = assembly.rust(&session.interp).unwrap().to_string();

    assert!(
        rust.contains("pub fn witness<F: TowerField>(a: u32, keccak_f: u32, )"),
        "{rust}"
    );

    let clash = "prints as a Rust name another name of the emitted file takes";
    let refusals = [
        (
            "[^:secret ^u32 a ^:secret ^u32 A] (publish a)",
            "names.hk:1:87",
            "`A`",
            clash,
        ),
        (
            "[^:secret ^u32 leaves] (publish leaves)",
            "names.hk:1:71",
            "`leaves`",
            clash,
        ),
        ("[^:secret ^P p] (publish p)", "names.hk:1:69", "`A`", clash),
        (
            "[^:secret ^u32 x?] (publish x?)",
            "names.hk:1:71",
            "`x?`",
            "has no Rust name",
        ),
    ];

    for (body, site, name, refusal) in refusals {
        let source = format!("(ns names) (defstruct P {{:a u32 :A u32}}) (defcircuit c {body})");
        let mut session = Session::new(&[("names.hk", source.as_str())]);

        let assembly = session.assemble("names/c", &[]).unwrap();
        let refused = assembly
            .rust(&session.interp)
            .err()
            .unwrap()
            .display(&session.sources)
            .to_string();

        assert!(
            refused.starts_with(&format!("{site}: error: {name} {refusal}")),
            "{refused}"
        );
    }

    let mut session = Session::new(&[(
        "records.hk",
        "(ns records) (defstruct Circuit {:x gf64}) (defstruct Block64 {:c Circuit})\n\
         (defcircuit c [^:secret ^Block64 p] (publish p))",
    )]);

    let assembly = session.assemble("records/c", &[]).unwrap();
    let rust = assembly.rust(&session.interp).unwrap().to_string();

    let printed = [
        "pub mod types {\n",
        "pub struct Circuit {\npub x: hekate_math::Block64,\n}\n",
        "pub struct Block64 {\npub c: Circuit,\n}\n",
        "pub fn witness<F: TowerField>(p: &types::Block64, )",
    ];

    for line in printed {
        assert!(rust.contains(line), "{line}\n{rust}");
    }

    let mut session = Session::new(&[(
        "selfish.hk",
        "(ns selfish) (defstruct self {:a u32}) (defcircuit c [^:secret ^self p] (publish p))",
    )]);

    let assembly = session.assemble("selfish/c", &[]).unwrap();
    let refused = assembly
        .rust(&session.interp)
        .err()
        .unwrap()
        .display(&session.sources)
        .to_string();

    assert!(
        refused.starts_with("selfish.hk:1:70: error: `self` has no Rust name"),
        "{refused}"
    );
}

#[test]
fn loop_publishes_grouped() {
    let mut session = Session::new(&[(
        "runs.hk",
        "(ns runs)\n\
         (defcircuit c [^:secret ^u32 x]\n\
           (loop [i 0, ^u32 a x]\n\
             (if (< i 3) (do (publish a) (recur (inc i) (+% a 1))) (publish a))))",
    )]);

    let assembly = session.assemble("runs/c", &[]).unwrap();
    let rust = assembly.rust(&session.interp).unwrap().to_string();

    let printed = [
        "(published_0: &[u32; 3], published_1: u32, )",
        "for x0 in published_0 {\npublics.push(F::from(u128::from(*x0)));\n}\n\
         publics.push(F::from(u128::from(published_1)));\n",
    ];

    for line in printed {
        assert!(rust.contains(line), "{line}\n{rust}");
    }
}

#[test]
fn many_arguments_allowed() {
    let params: Vec<String> = (0..8).map(|at| format!("^:secret ^u32 p{at}")).collect();
    let source = format!(
        "(ns wide) (defcircuit c [{}] (publish (+% p0 p7)))",
        params.join(" ")
    );

    let mut session = Session::new(&[("wide.hk", source.as_str())]);

    let assembly = session.assemble("wide/c", &[]).unwrap();
    let rust = assembly.rust(&session.interp).unwrap().to_string();

    assert!(
        rust.contains("#[allow(clippy::too_many_arguments)]\npub fn witness"),
        "{rust}"
    );
    assert!(
        !rust.contains("#[allow(clippy::too_many_arguments)]\npub fn instance"),
        "{rust}"
    );
}

#[test]
fn full_table_keeps_cadence() {
    let mut session = Session::new(&[(
        "full.hk",
        "(ns full)\n\
         (defn ^:table ^{:protocol :pair} g [^u32 v]\n\
           (loop [r 0, v v] (if (< r 3) (recur (inc r) (bit-xor v (nth [0 5 0] r))) v)))\n\
         (defcircuit c [^:secret ^u32 x]\n\
           (loop [i 0, ^u32 a x] (if (< i 16) (recur (inc i) (g a)) (publish a))))",
    )]);

    let report = session.assembled("full/c", &[]);

    // 16 calls of 4 rows fill all 64 rows of `g`. The clock bit of 5 sits on
    // row 1 of each call, where a cadence would end one row past the table.
    assert!(report.contains("[:table full/g 4 16 64]"), "{report}");
    assert!(
        report.contains("[:fix 0 (cadence 4 16 0 [0 1 0 0])]"),
        "{report}"
    );
}

#[test]
fn main_ending_on_empty_row_holds_its_height() {
    let mut session = Session::new(&[(
        "quiet.hk",
        "(ns quiet)\n\
         (defcircuit c [^:secret ^[[u8 2] 8] m]\n\
           (loop [i 0, ^u32 done (as u32 0)]\n\
             (if (< i 8)\n\
               (do (assert= ((m i) 0) ((m i) 1)) (recur (inc i) (+% done 1)))\n\
               done)))",
    )]);

    let report = session.assembled("quiet/c", &[]);

    assert!(report.contains("[:table quiet/c 9 1 16]"), "{report}");
    assert!(report.contains("(cadence 1 9 0 [1])]"), "{report}");
}

#[test]
fn table_function_on_no_bus_holds_its_height() {
    let mut session = Session::new(&[(
        "lone.hk",
        "(ns lone)\n\
         (defn ^:table matched [^[u8 2] pair]\n\
           (assert= (nth pair 0) (nth pair 1))\n\
           (as u32 1))\n\
         (defcircuit c [^:secret ^[[u8 2] 8] m]\n\
           (loop [i 0, ^u32 done (as u32 0)]\n\
             (if (< i 8) (recur (inc i) (+% done (matched (nth m i)))) (publish done))))",
    )]);

    let report = session.assembled("lone/c", &[]);
    let table = report
        .split("[:table lone/matched 1 8 8]")
        .nth(1)
        .and_then(|rest| rest.split("[:table ").next());

    // `matched` takes both inputs by tape and returns no node, which leaves it
    // no bus. Its 8 one-row blocks fill its table, where no gate keeps the bit
    // of a selector, and the selector hkc adds on every row holds its height.
    assert!(!report.contains("[:bus "), "{report}");
    assert!(
        table.is_some_and(|rows| rows.contains("(cadence 1 8 0 [1])]")),
        "{report}"
    );
}

#[test]
fn vectors_read_back() {
    let mut session = Session::new(&[(
        "vectors.hk",
        "(ns vectors)\n\
         (defstruct Pair {:lo (u 3) :hi gf8})\n\
         (defcircuit c [^:static n ^:secret ^bit b ^:secret ^[u16 2] xs ^:secret ^Pair p\n\
                        ^:secret ^gf128 g]\n\
           (publish xs))",
    )]);

    let assembly = session.assemble("vectors/c", &["2"]).unwrap();
    let vector = |fill| vectors::vector(&assembly, &session.interp, fill).unwrap();

    assert_eq!(vector(Fill::Zeros), ["0", "[0 0]", "{:lo 0 :hi 0}", "0"]);

    // Every leaf at its width's maximum: 1, 16, 3, 8 and 128 bits
    assert_eq!(
        vector(Fill::Ones),
        [
            "1",
            "[65535 65535]",
            "{:lo 7 :hi 255}",
            "340282366920938463463374607431768211455",
        ]
    );

    let seed = vectors::seed(0, "c", 0);
    let drawn = vector(Fill::Drawn(seed));

    assert_eq!(drawn, vector(Fill::Drawn(seed)));
    assert_ne!(drawn, vector(Fill::Drawn(vectors::seed(0, "c", 1))));
    assert_ne!(seed, vectors::seed(0, "d", 0));
    assert_ne!(seed, vectors::seed(1, "c", 0));

    let inputs: Vec<Value> = drawn
        .iter()
        .map(|text| session.loaded("vector.hk", text).unwrap())
        .collect();

    assembly
        .coerce(&mut session.interp, &inputs)
        .unwrap_or_else(|diagnostic| panic!("{}", diagnostic.display(&session.sources)));
}

#[test]
fn drawn_vectors_independent() {
    let mut session = Session::new(&[(
        "drawn.hk",
        "(ns drawn) (defcircuit c [^:secret ^[gf128 4] xs] (publish xs))",
    )]);

    let assembly = session.assemble("drawn/c", &[]).unwrap();

    let mut leaves = Vec::new();
    for at in 0..4 {
        let fill = Fill::Drawn(vectors::seed(0, "c", at));
        let vector = vectors::vector(&assembly, &session.interp, fill).unwrap();

        leaves.extend(
            vector[0]
                .trim_matches(['[', ']'])
                .split(' ')
                .map(str::to_owned),
        );
    }

    leaves.sort_unstable();
    leaves.dedup();

    // Four drawn vectors of four 128-bit leaves,
    // distinct unless two streams overlap.
    assert_eq!(leaves.len(), 16);
}

#[test]
fn dead_nodes_pruned() {
    let mut session = Session::new(&[
        ("fib.hk", FIB),
        // 0x00bc is one FFT twiddle, and the multiply takes it as constant
        // operand, the shape whose bit nodes no field operation reads.
        (
            "twiddle.hk",
            "(ns twiddle)\n\
             (defcircuit c [^:secret ^gf16 x] (publish (* x (as gf16 0x00bc))))",
        ),
    ]);

    for (name, statics) in [("app.fib/fib", &["10"][..]), ("twiddle/c", &[])] {
        let assembly = session.assemble(name, statics).unwrap();
        let program = assembly.build::<Block256>(&session.interp).unwrap();
        let ast = program.constraint_ast();

        let mut seen = vec![false; ast.arena.len()];
        let mut stack: Vec<ExprId> = ast.roots.clone();

        while let Some(id) = stack.pop() {
            if std::mem::replace(&mut seen[id.0 as usize], true) {
                continue;
            }

            match ast.arena.get(id) {
                ConstraintExpr::Add(x, y) | ConstraintExpr::Mul(x, y) => stack.extend([*x, *y]),
                ConstraintExpr::Scale(_, x) => stack.push(*x),
                ConstraintExpr::Sum(parts) => stack.extend(parts.iter().copied()),
                ConstraintExpr::Cell(_) | ConstraintExpr::Const(_) => {}
            }
        }

        assert!(seen.iter().all(|&seen| seen), "{name}");
    }
}

#[test]
fn tape_plan_size() {
    let mut session = Session::new(&[(
        "flat.hk",
        "(ns flat)\n\
         (defcircuit c [^:static n ^:secret ^[u32 (* 3 n)] xs]\n\
           (loop [i 0, ^u32 a 0]\n\
             (if (< i n)\n\
               (recur (inc i) (+% a (+% (nth xs (* 3 i)) (+% (nth xs (+ (* 3 i) 1)) (nth xs (+ (* 3 i) 2))))))\n\
               (publish a))))",
    )]);

    let mut rust = |n: &str| {
        let assembly = session.assemble("flat/c", &[n]).unwrap();

        assembly.rust(&session.interp).unwrap().to_string()
    };

    let (small, large) = (rust("2"), rust("64"));

    assert_eq!(small.matches("plan::Strided {").count(), 3);
    assert_eq!(large.matches("plan::Strided {").count(), 3);
    assert_eq!(small.lines().count(), large.lines().count());
}

#[test]
fn compress_carries_h() {
    let mut session = Session::new(&[("blake3.hk", BLAKE3), ("test.hk", COMPRESS)]);

    let report = session.assembled("app.b3/compress", &[]);
    let table = report
        .split("[:table lib.blake3/compress")
        .nth(1)
        .unwrap_or_else(|| panic!("{report}"));

    let count = |kind: &str| table.lines().filter(|line| line.contains(kind)).count();

    // The 16 words of `v` and the 16 of `m` seed and step, as do the
    // 8 of the captured `h` the exit row reads, each its own state.
    assert_eq!((count(":seed"), count(":transition")), (40, 40), "{table}");
}

#[test]
fn pair_override_seeded() {
    let seeds = |store: &str| {
        let source = format!(
            "(defn ^:table ^{{:protocol :pair}} twice [{store}^u32 x]\n\
               (loop [i 0, x x] (if (< i 2) (recur (inc i) (+% x x)) x)))\n\
             (defcircuit c [^:secret ^u32 x] (publish (twice x)))"
        );

        let mut session = Session::new(&[("test.hk", source.as_str())]);
        let report = session.assembled("c", &[]);
        let table = report
            .split("[:table user/twice")
            .nth(1)
            .unwrap_or_else(|| panic!("{report}"));

        table.lines().filter(|line| line.contains(":seed")).count()
    };

    // The argument opens on the state's cells, or keeps
    // its column and its seed where an override stores it.
    assert_eq!((seeds(""), seeds("^{:store b32} ")), (0, 1));
}

#[test]
fn rider_zeros_dropped() {
    let mut session = Session::new(&[(
        "test.hk",
        "(defcircuit c [^:secret ^gf32 x]\n\
           (loop [i 0, ^gf32 a x]\n\
             (if (< i 2)\n\
               (recur (inc i)\n\
                 (loop [j 0, ^gf32 b a]\n\
                   (if (< j 1)\n\
                     (recur (inc j) (* b (nth [(as gf32 5) (as gf32 6) (as gf32 7) (as gf32 8)] j)))\n\
                     (if (< j 3)\n\
                       (recur (inc j) (* b (nth [(as gf32 9) (as gf32 10) (as gf32 11) (as gf32 12)] j)))\n\
                       (* b (nth [(as gf32 5) (as gf32 6) (as gf32 7) (as gf32 8)] j))))))\n\
               (publish a))))",
    )]);

    let assembly = session.assemble("c", &[]).unwrap();
    let program = assembly.build::<Block256>(&session.interp).unwrap();
    let ast = program.constraint_ast();

    // The exit arm's constant shares its loop's clock with the middle arm's
    // and holds zero on that arm's rows 1 and 2, which its word leaves out.
    let zero = Block256::from(0u128);
    let zeros = (0..ast.arena.len() as u32)
        .filter(|&at| {
            matches!(ast.arena.get(ExprId(at)), ConstraintExpr::Scale(coeff, _) if *coeff == zero)
        })
        .count();

    assert_eq!(zeros, 0);
}

#[test]
fn gf256_constant_whole() {
    let mut session = Session::new(&[(
        "wide.hk",
        "(ns wide)\n\
         (defcircuit c [^:secret ^gf256 x]\n\
           (publish (* x (as gf256 [(as gf128 3) (as gf128 5)]))))",
    )]);

    let assembly = session.assemble("wide/c", &[]).unwrap();
    let program = assembly.build::<Block256>(&session.interp).unwrap();
    let ast = program.constraint_ast();

    let constant = Block256::new(Block128(3), Block128(5));
    let whole = (0..ast.arena.len() as u32).any(|at| match ast.arena.get(ExprId(at)) {
        ConstraintExpr::Const(value) | ConstraintExpr::Scale(value, _) => *value == constant,
        _ => false,
    });

    assert!(whole);

    let rust = assembly.rust(&session.interp).unwrap().to_string();
    let values = rust
        .lines()
        .find(|line| line.starts_with("values: Cow::Borrowed(&["))
        .unwrap();

    assert!(values.contains("[3, 5], "), "{values}");
}

#[test]
fn gf256_leaves_print() {
    let mut session = Session::new(&[(
        "wide.hk",
        "(ns wide)\n\
         (defcircuit c [^:secret ^gf256 x ^:public ^gf256 z] (publish (* x z)))",
    )]);

    let assembly = session.assemble("wide/c", &[]).unwrap();
    let rust = assembly.rust(&session.interp).unwrap().to_string();

    let printed = [
        "(z: Block256, published_0: Block256, )",
        "vec![F::from(z.0[0]), F::from(z.0[1]), \
         F::from(published_0.0[0]), F::from(published_0.0[1]), ]",
        "leaves.extend(x.to_hardware().into_raw().0);",
        "leaves.extend(z.to_hardware().into_raw().0);",
    ];

    for line in printed {
        assert!(rust.contains(line), "{line}\n{rust}");
    }

    let assembled = session.assembled("wide/c", &[]);

    // Columns 0 and 1 hold `x`, 2 and 3 `z`,
    // 4 and 5 the product, each low half first.
    assert!(
        assembled.contains("[:slot 0 2 0]\n[:slot 1 3 0]\n[:slot 2 4 0]\n[:slot 3 5 0]\n"),
        "{assembled}"
    );
}
