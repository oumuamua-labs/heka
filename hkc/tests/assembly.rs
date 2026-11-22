// SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
// SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
// SPDX-License-Identifier: MIT OR Apache-2.0

use hekate_math::Block128;
use hekate_program::Air;
use hkc::eval::assembly::Assembly;
use hkc::eval::value::Value;
use hkc::eval::{Interpreter, Limits};
use hkc::source::SourceMap;

const FIB: &str = include_str!("programs/examples/fib.hk");
const KECCAK: &str = include_str!("programs/bench/keccak.hk");

const PERMUTE: &str = "(ns app.keccak (:require [bench.keccak :as k]))\n\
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
        session.assembled("examples.fib/fib", &["10"]),
        format!(
            "[:table examples.fib/fib 11 1 16]\n\
             {carries}\
             [:root \"tail examples.fib/fib\" :tail :always 1]\n\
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

    let assembly = session.assemble("examples.fib/fib", &["10"]).unwrap();
    let program = assembly.build::<Block128>().unwrap();

    assert_eq!(program.num_columns(), 99);
    assert_eq!(program.constraint_ast().roots.len(), 34);
}

#[test]
fn keccak_twin_round() {
    let mut session = Session::new(&[("keccak.hk", KECCAK), ("test.hk", PERMUTE)]);

    let report = session.assembled("app.keccak/f", &[]);
    let table = report
        .split("[:table bench.keccak/keccak-f")
        .nth(1)
        .unwrap_or_else(|| panic!("{report}"));

    let count = |kind: &str| table.lines().filter(|line| line.contains(kind)).count();

    // 25 lanes of 64 bits step bit by bit; each lane seeds from its
    // argument, and each argument and lane is pinned where it is dead.
    assert_eq!(
        (count(":transition"), count(":seed"), count(":pin")),
        (1600, 25, 50),
        "{table}"
    );
    assert_eq!(count("[:root "), 1675, "{table}");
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
        "[:table view/c 1 1 1]\n[:slot 0 100 0]\n"
    );

    let mut session = Session::new(&[(
        "leaf.hk",
        "(ns leaf) (defcircuit c [^:public ^u32 p ^:secret ^u32 x] (publish x))",
    )]);

    assert_eq!(
        session.assembled("leaf/c", &[]),
        "[:table leaf/c 1 1 1]\n[:slot 0 0 0]\n[:slot 1 1 0]\n"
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
    // its result and input in 64 and 65, `g` its state in 65.
    assert_eq!(
        buses,
        [
            "[:bus user/f::args :request 3 [0]]",
            "[:bus user/f::ret :request 3 [1]]",
            "[:bus user/g::pair :request 4 [2]]",
            "[:bus user/f::args :response 66 [65]]",
            "[:bus user/f::ret :response 66 [64]]",
            "[:bus user/g::pair :response 67 [65]]",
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
