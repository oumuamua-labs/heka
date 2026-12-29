// SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
// SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
// SPDX-License-Identifier: MIT OR Apache-2.0

mod terms;

use hekate_core::trace::ColumnType;
use hekate_math::Block256;
use hekate_program::Air;
use hekate_program::expander::VirtualExpander;
use hkc::eval::layout::{Expansion, Storage};
use hkc::eval::value::Value;
use hkc::eval::{Interpreter, Limits};
use hkc::source::SourceMap;
use terms::measure;

const BLAKE3: &str = include_str!("programs/lib/blake3.hk");
const FIB: &str = include_str!("programs/app/fib.hk");
const GF256: &str = include_str!("programs/app/gf256.hk");
const ITYPE: &str = include_str!("programs/lib/itype.hk");
const KECCAK: &str = include_str!("programs/lib/keccak.hk");
const MATRIX: &str = include_str!("programs/app/matrix.hk");
const MERKLE: &str = include_str!("programs/lib/merkle.hk");
const SPONGE: &str = include_str!("programs/hekate/sponge.hk");

const COMPRESS: &str = "(ns app.b3 (:require [lib.blake3 :as b3]))\n\
                        (defcircuit compress [^:secret ^[u32 8] h ^:secret ^[u32 16] m ^:secret ^u64 t\n\
                                              ^:secret ^u32 len ^:secret ^u32 flags]\n\
                          (publish (b3/compress h m t len flags)))";

const ROOT: &str = "(ns app.root (:require [lib.merkle :as merkle]))\n\
                    (defcircuit root [^:static depth ^:secret ^[u32 8] leaf ^:secret ^(merkle/Path depth) path]\n\
                      (publish (merkle/root leaf path)))";

const PERMUTE: &str = "(ns app.keccak (:require [lib.keccak :as k]))\n\
                       (defcircuit f [^:secret ^[u64 25] A] (publish (k/keccak-f A)))";

const HASH: &str = "(ns app.sponge (:require [hekate.sponge :as sponge] [lib.keccak :as k]))\n\
                    (defcircuit hash [^:secret ^[[u64 17] 2] blocks]\n\
                      (publish ((sponge/sponge k/keccak-f {:rate 17 :width 25 :out 4}) blocks)))";

const ROUND_TRIP: &str = "(ns app.itype (:require [lib.itype :as it]))\n\
                          (defcircuit c [^:secret ^u32 w] (assert= (it/encode (it/decode w)) w))";

const OVERRIDES: &str = "(defn f [^{:store b64} x] x)\n\
                         (defcircuit wide [^:secret ^{:store b64 :views #{:bits :word}} ^u32 x] (publish x))\n\
                         (defcircuit kept [^:secret ^u32 x] (publish (commit (+% x 1))))\n\
                         (defcircuit narrow [^:secret ^{:store b8} ^u32 x] (publish x))\n\
                         (defcircuit unpinned [^:secret ^{:store b64} ^u32 x] (publish x))\n\
                         (defcircuit faces [^:secret ^{:views #{:word}} ^u32 x] (publish (bit x 3)))\n\
                         (defcircuit plain [^:secret ^u64 y] (publish (f y)))\n\
                         (defcircuit order [^:secret ^{:views #{:bits :word} :store b8} ^u32 x] (publish x))";

const SHARED: &str = "(defn- shared [a b c d e f g h] (+ (+ (* a b) (* c d)) (+ (* e f) (* g h))))\n\
                      (defcircuit ^{:budget {:terms-per-cell 1}} taken\n\
                        [^:secret ^gf64 a ^:secret ^gf64 b ^:secret ^gf64 c ^:secret ^gf64 d\n\
                         ^:secret ^gf64 e ^:secret ^gf64 f ^:secret ^gf64 g ^:secret ^gf64 h]\n\
                        (let [s (shared a b c d e f g h)] (publish (* s a)) (publish (* s b)) (publish (* s c))))\n\
                      (defcircuit ^{:budget {:terms-per-cell 4}} kept\n\
                        [^:secret ^gf64 a ^:secret ^gf64 b ^:secret ^gf64 c ^:secret ^gf64 d\n\
                         ^:secret ^gf64 e ^:secret ^gf64 f ^:secret ^gf64 g ^:secret ^gf64 h]\n\
                        (let [s (shared a b c d e f g h)] (publish (* s a)) (publish (* s b)) (publish (* s c))))\n\
                      (defcircuit ^{:budget {:bytes-per-row 96 :terms-per-cell 1}} wide\n\
                        [^:secret ^gf64 a ^:secret ^gf64 b ^:secret ^gf64 c ^:secret ^gf64 d\n\
                         ^:secret ^gf64 e ^:secret ^gf64 f ^:secret ^gf64 g ^:secret ^gf64 h]\n\
                        (let [s (shared a b c d e f g h)] (publish (* s a)) (publish (* s b)) (publish (* s c))))";

const CHAINS: &str = "(ns test.chains (:require [app.matrix :as matrix]))\n\
                      (defcircuit ^{:budget {:terms-per-cell 1}} taken\n\
                        [^:static n ^:static m ^:secret ^[[gf128 n] n] a ^:secret ^[[gf128 n] n] b]\n\
                        (matrix/chained n m a b))\n\
                      (defcircuit ^{:budget {:terms-per-cell 1000000}} none\n\
                        [^:static n ^:static m ^:secret ^[[gf128 n] n] a ^:secret ^[[gf128 n] n] b]\n\
                        (matrix/chained n m a b))";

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

    fn layout(&mut self, name: &str, statics: &[&str]) -> String {
        let statics: Vec<Value> = statics
            .iter()
            .map(|text| {
                self.loaded("static.hk", text)
                    .unwrap_or_else(|rendered| panic!("{rendered}"))
            })
            .collect();

        match self.interp.layout(name, &statics) {
            Ok(layout) => layout.render(&self.interp).to_string(),
            Err(diagnostic) => diagnostic.display(&self.sources).to_string(),
        }
    }

    fn expanders(&mut self, name: &str, statics: &[&str], tables: usize) -> Vec<VirtualExpander> {
        let statics: Vec<Value> = statics
            .iter()
            .map(|text| self.loaded("static.hk", text).unwrap())
            .collect();

        let layout = self.interp.layout(name, &statics).unwrap();

        (0..tables)
            .map(|table| expander(layout.expansions(table).unwrap()))
            .collect()
    }

    fn terms(&mut self, name: &str, statics: &[&str]) -> u64 {
        let statics: Vec<Value> = statics
            .iter()
            .map(|text| self.loaded("static.hk", text).unwrap())
            .collect();

        let assembly = self
            .interp
            .assemble(&self.sources, name, &statics)
            .unwrap_or_else(|diagnostic| panic!("{}", diagnostic.display(&self.sources)));

        let program = assembly.build::<Block256>(&self.interp).unwrap();

        measure(&program.constraint_ast())
            .iter()
            .map(|form| u64::from(form.count()))
            .sum()
    }
}

fn laid_out(source: &str, name: &str) -> String {
    let mut session = Session::new(&[("test.hk", source)]);

    session.layout(name, &[])
}

fn expander(expansions: &[Expansion]) -> VirtualExpander {
    let mut expander = VirtualExpander::new();
    for &expansion in expansions {
        expander = match expansion {
            Expansion::PassThrough { count, storage } => {
                expander.pass_through(count as usize, column(storage))
            }
            Expansion::ExpandBits { count, storage } => {
                expander.expand_bits(count as usize, column(storage))
            }
            Expansion::ReusePassThrough { start, count } => {
                expander.reuse_pass_through(start as usize, count as usize)
            }
            Expansion::ControlBits { count } => expander.control_bits(count as usize),
        };
    }

    expander
}

fn column(storage: Storage) -> ColumnType {
    match storage {
        Storage::B8 => ColumnType::B8,
        Storage::B16 => ColumnType::B16,
        Storage::B32 => ColumnType::B32,
        Storage::B64 => ColumnType::B64,
        Storage::B128 => ColumnType::B128,
    }
}

#[test]
fn fib_lays_out_in_thirteen_bytes_and_lists_every_column() {
    let mut session = Session::new(&[("fib.hk", FIB)]);

    assert_eq!(
        session.layout("app.fib/fib", &["10"]),
        "[:table app.fib/fib 13 4 99]\n\
         [:expand-bits 2 b32 [0 u32 :both] [1 u32 :both]]\n\
         [:expand-bits 1 b32 [2 :cells 31] [:tail 1]]\n\
         [:reuse-pass-through 0 2]\n\
         [:control-bits 1 [:gate [nil :every 0 14]]]\n"
    );
}

#[test]
fn keccak_twin_lays_out_lanes_round_constant_and_step_as_hekate_keccak() {
    let mut session = Session::new(&[("keccak.hk", KECCAK), ("test.hk", PERMUTE)]);
    let text = session.layout("app.keccak/f", &[]);

    let lanes: Vec<String> = (76..101)
        .map(|node| format!("[{node} u64 :both]"))
        .collect();
    let expanded = format!("[:expand-bits 25 b64 {}]\n", lanes.join(" "));

    assert!(
        text.contains("[:table lib.keccak/keccak-f 206 28 1659]\n"),
        "{text}"
    );
    assert!(text.contains(&expanded), "{text}");
    assert!(
        text.contains("[:expand-bits 1 b32 [:loop 0 :clock 24] [:zero 8]]\n"),
        "{text}"
    );
    assert!(text.contains("[:reuse-pass-through 0 25]\n"), "{text}");
    assert!(
        text.contains(
            "[:control-bits 2 [:gate [0 (marked 1) 0 0]] \
             [:gate [nil :every 0 0] [nil :every 24 24]]]\n"
        ),
        "{text}"
    );
}

#[test]
fn every_corpus_layout_builds_in_hekate_expander() {
    let mut root = Session::new(&[
        ("blake3.hk", BLAKE3),
        ("merkle.hk", MERKLE),
        ("test.hk", ROOT),
    ]);
    let mut compress = Session::new(&[("blake3.hk", BLAKE3), ("test.hk", COMPRESS)]);
    let mut permute = Session::new(&[("keccak.hk", KECCAK), ("test.hk", PERMUTE)]);
    let mut hash = Session::new(&[
        ("keccak.hk", KECCAK),
        ("sponge.hk", SPONGE),
        ("test.hk", HASH),
    ]);
    let mut fib = Session::new(&[("fib.hk", FIB)]);
    let mut horner = Session::new(&[("gf256.hk", GF256)]);

    let corpus: [(&mut Session, &str, &[&str], usize); 6] = [
        (&mut fib, "app.fib/fib", &["10"], 1),
        (&mut root, "app.root/root", &["2"], 2),
        (&mut compress, "app.b3/compress", &[], 2),
        (&mut permute, "app.keccak/f", &[], 2),
        (&mut hash, "app.sponge/hash", &[], 2),
        (&mut horner, "app.gf256/horner", &[], 1),
    ];

    for (session, name, statics, tables) in corpus {
        let text = session.layout(name, statics);
        let headers: Vec<Vec<&str>> = text
            .lines()
            .filter(|line| line.starts_with("[:table "))
            .map(|line| line.trim_end_matches(']').rsplit(' ').take(3).collect())
            .collect();

        assert_eq!(headers.len(), tables, "{name}");

        for (expander, header) in session
            .expanders(name, statics, tables)
            .into_iter()
            .zip(&headers)
        {
            let built = expander
                .build()
                .unwrap_or_else(|error| panic!("{name}: {error:?}"));

            let counts = [
                built.num_virtual_columns(),
                built.num_physical_columns(),
                built.physical_row_bytes(),
            ];

            let printed: Vec<String> = counts.iter().map(ToString::to_string).collect();

            assert_eq!(printed, *header, "{name}");
        }

        for line in text
            .lines()
            .filter(|line| line.starts_with("[:pass-through"))
        {
            assert!(
                !line.contains("(u ") && !line.contains(" bit :"),
                "{name}: {line}"
            );
        }
    }
}

#[test]
fn gf128_read_through_bits_takes_two_b64_words() {
    let text = laid_out(
        "(defcircuit c [^:secret ^gf128 x] (publish (bit x 100)))",
        "c",
    );

    assert!(
        text.contains("[:expand-bits 2 b64 [0 gf128 :bits]]\n"),
        "{text}"
    );
}

#[test]
fn gf256_read_through_bits_takes_four_b64_words() {
    let text = laid_out(
        "(defcircuit c [^:secret ^gf256 x] (publish (bit x 200)))",
        "c",
    );

    assert!(
        text.contains("[:expand-bits 4 b64 [0 gf256 :bits]]\n"),
        "{text}"
    );
}

#[test]
fn gf256_read_whole_takes_two_b128_columns() {
    let text = laid_out(
        "(defcircuit c [^:secret ^gf256 x ^:secret ^gf256 y] (publish (* x y)))",
        "c",
    );

    // Two halves each for `x`, `y` and their published product
    assert!(
        text.contains("[:pass-through 6 b128 [0 gf256 :word] [1 gf256 :word] [2 gf256 :word]]\n"),
        "{text}"
    );
}

#[test]
fn arena_holds_carries_comparison_and_narrow_word_with_pinned_tail() {
    let text = laid_out(
        "(defcircuit c [^:secret ^u32 x ^:secret ^u32 y ^:secret ^(u 7) n]\n\
           (assert (< (+% x y) (as u32 n))))",
        "c",
    );

    assert!(
        text.contains("[:expand-bits 2 b32 [0 u32 :bits] [1 u32 :bits]]\n"),
        "{text}"
    );
    assert!(
        text.contains(
            "[:expand-bits 3 b32 [2 (u 7) :bits] [3 :cells 31] [5 :cells 31] [:tail 27]]\n"
        ),
        "{text}"
    );
}

#[test]
fn product_past_degree_budget_commits_its_heaviest_operand() {
    let text = laid_out(
        "(defcircuit c [^:secret ^gf64 x ^:secret ^gf64 y ^:secret ^gf64 z ^:secret ^gf64 w]\n\
           (publish (* (* (* x y) z) w)))",
        "c",
    );

    assert!(
        text.contains(
            "[:pass-through 6 b64 [0 gf64 :word] [1 gf64 :word] [2 gf64 :word] [3 gf64 :word] \
             [5 gf64 :word] [6 gf64 :word]]\n"
        ),
        "{text}"
    );
}

#[test]
fn itype_round_trip_commits_only_its_word() {
    let mut session = Session::new(&[("itype.hk", ITYPE), ("test.hk", ROUND_TRIP)]);

    assert_eq!(
        session.layout("app.itype/c", &[]),
        "[:table app.itype/c 5 2 34]\n\
         [:expand-bits 1 b32 [0 u32 :both]]\n\
         [:reuse-pass-through 0 1]\n\
         [:control-bits 1 [:gate [nil :every 0 0]]]\n"
    );
}

#[test]
fn published_narrow_word_reads_its_bits_and_takes_packed_column() {
    let text = laid_out("(defcircuit c [^:secret ^(u 7) n] (publish n))", "c");

    assert_eq!(
        text,
        "[:table user/c 6 3 34]\n\
         [:expand-bits 1 b32 [0 (u 7) :word] [:tail 25]]\n\
         [:pass-through 1 b8 [0 :packed]]\n\
         [:control-bits 1 [:gate [nil :every 0 0]]]\n"
    );
}

#[test]
fn overrides_place_values_and_refusals_land_at_their_spans() {
    let mut session = Session::new(&[("over.hk", OVERRIDES)]);

    assert_eq!(
        session.layout("wide", &[]),
        "[:table user/wide 9 2 66]\n\
         [:expand-bits 1 b64 [0 u32 :both :override] [:tail 32]]\n\
         [:reuse-pass-through 0 1]\n\
         [:control-bits 1 [:gate [nil :every 0 0]]]\n"
    );

    let kept = session.layout("kept", &[]);

    assert!(
        kept.contains("[:pass-through 1 b32 [2 u32 :word :override]]\n"),
        "{kept}"
    );

    let refusals = [
        (
            "narrow",
            "over.hk:4:32: error: `:store` expects column as wide as its value or wider",
        ),
        (
            "unpinned",
            "over.hk:5:34: error: `:store` expects `:bits` in `:views` where wider than its value",
        ),
        (
            "faces",
            "over.hk:6:31: error: `:views` expects `:bits`, which readers take",
        ),
        (
            "plain",
            "over.hk:1:12: error: `:store` expects name of circuit or table parameter, or of loop binding",
        ),
        (
            "order",
            "over.hk:8:53: error: `:store` expects column as wide as its value or wider",
        ),
    ];

    for (name, refusal) in refusals {
        let text = session.layout(name, &[]);
        assert!(text.contains(refusal), "{text}");
    }
}

#[test]
fn override_on_for_clause_is_refused() {
    let mut session = Session::new(&[]);
    let source = "(defcircuit c [^:secret ^u32 x] (publish (for [^{:store b8} i (range 2)] x)))";

    let refused = session.loaded("test.hk", source).unwrap_err();

    assert!(
        refused.contains("`:store` expects name of circuit or table parameter, or of loop binding"),
        "{refused}"
    );
}

#[test]
fn public_leaves_take_whole_columns_read_or_not() {
    let text = laid_out(
        "(defcircuit c [^:public ^u64 t ^:secret ^u64 b ^:public ^u32 p ^:public ^(u 7) n]\n\
           (assert (< b t)))",
        "c",
    );

    assert!(
        text.contains("[:expand-bits 2 b64 [0 u64 :both] [1 u64 :bits]]\n"),
        "{text}"
    );
    assert!(
        text.contains("[:pass-through 1 b8 [3 :packed]]\n"),
        "{text}"
    );
    assert!(
        text.contains("[:pass-through 1 b32 [2 u32 :word]]\n"),
        "{text}"
    );
    assert!(text.contains("[:reuse-pass-through 0 1]\n"), "{text}");
}

#[test]
fn pinned_circuit_runs_through_evaluator() {
    let mut session = Session::new(&[("over.hk", OVERRIDES)]);
    let input = session.loaded("input.hk", "(as u32 5)").unwrap();

    assert!(session.interp.run("wide", &[], &[input]).is_ok());
}

#[test]
fn field_values_read_through_bits_expand_in_their_tower() {
    let inverse = laid_out(
        "(defcircuit c [^:secret ^gf8 x] (publish (bit (inv x) 3)))",
        "c",
    );
    let product = laid_out(
        "(defcircuit c [^:secret ^gf8 x ^:secret ^gf8 y] (publish (bit (* x y) 3)))",
        "c",
    );

    assert_eq!(
        inverse,
        "[:table user/c 3 3 10]\n\
         [:expand-bits 1 b8 [1 gf8 :bits]]\n\
         [:pass-through 1 b8 [0 gf8 :word]]\n\
         [:control-bits 1 [:gate [nil :every 0 0]]]\n"
    );
    assert!(
        product.contains("[:expand-bits 1 b8 [2 gf8 :bits]]\n"),
        "{product}"
    );
}

#[test]
fn value_read_from_sibling_loop_on_later_row_commits() {
    let text = laid_out(
        "(defcircuit c [^:secret ^u32 x]\n\
           (let [a (loop [i 0, ^u32 s x] (if (< i 2) (recur (inc i) (+% s 1)) (+% s 7)))\n\
                 b (loop [j 0, ^u32 t x] (if (< j 5) (recur (inc j) (+% t 3)) t))]\n\
             (publish (+% a b))))",
        "c",
    );

    assert!(
        text.contains("[:expand-bits 3 b32 [1 u32 :both] [3 u32 :both] [4 u32 :both]]\n"),
        "{text}"
    );
}

#[test]
fn nested_loop_run_selector_takes_control_bit() {
    let text = laid_out(
        "(defcircuit c [^:secret ^u32 x]\n\
           (loop [i 0, ^u32 a x]\n\
             (if (< i 4)\n\
               (recur (inc i) (if (= (rem i 2) 0)\n\
                                (loop [j 0, ^u32 b a] (if (< j 2) (recur (inc j) (+% b 1)) b))\n\
                                a))\n\
               (publish a))))",
        "c",
    );

    assert!(
        text.contains(
            "[:control-bits 8 [:column 0] [:gate [0 (marked 1) 2 2]] [:gate [nil :every 0 0]] \
             [:gate [1 (marked 2) 0 0]] [:gate [0 (marked 0) 0 0]] [:gate [0 :every 0 1]] \
             [:gate [0 :every 0 2]] [:gate [1 :every 0 0]]]\n"
        ),
        "{text}"
    );
}

#[test]
fn untyped_pinned_accumulator_settles_as_witness() {
    let text = laid_out(
        "(defcircuit c [^:secret ^u32 x]\n\
           (loop [i 0, ^{:store b32} acc (as u32 0)] (if (< i 4) (recur (inc i) (+% acc x)) (publish acc))))",
        "c",
    );

    assert!(
        text.contains("[:expand-bits 2 b32 [1 u32 :both] [2 u32 :both :override]]\n"),
        "{text}"
    );
}

#[test]
fn streamed_parameter_override_lands_on_its_stream() {
    let mut session = Session::new(&[(
        "test.hk",
        "(defcircuit c [^:secret ^{:store b64 :views #{:bits :word}} ^[u32 4] xs]\n\
           (loop [i 0, ^u32 acc 0] (if (< i 4) (recur (inc i) (+% acc (nth xs i))) (publish acc))))",
    )]);

    let text = session.layout("c", &[]);
    let built = session.expanders("c", &[], 1).remove(0).build().unwrap();

    let header = format!(
        "[:table user/c {} {} {}]\n",
        built.physical_row_bytes(),
        built.num_physical_columns(),
        built.num_virtual_columns(),
    );

    assert!(text.starts_with(&header), "{text}");
    assert!(
        text.contains("[:expand-bits 1 b64 [1 u32 :both :override] [:tail 32]]\n"),
        "{text}"
    );
    assert!(text.contains("[:reuse-pass-through 1 1]\n"), "{text}");
}

#[test]
fn stream_takes_override_past_skipped_pass() {
    let mut session = Session::new(&[(
        "test.hk",
        "(defcircuit named [^:secret ^{:store b64 :views #{:bits :word}} ^[u32 2] v]\n\
           (publish v)\n\
           (loop [i 0, ^u32 a 0] (if (< i 1) (recur (inc i) (+% a (nth v i))) (publish a))))\n\
         (defcircuit unnamed [^:secret ^{:store b64 :views #{:bits :word}} ^[u32 2] v]\n\
           (publish v)\n\
           (loop [i 0, ^u32 a 0]\n\
             (if (< i 3) (recur (inc i) (if (> i 0) (+% a (nth v (- i 1))) a)) (publish a))))",
    )]);

    for (name, stream) in [("named", 3), ("unnamed", 4)] {
        let text = session.layout(name, &[]);
        assert!(
            text.contains(&format!("[{stream} u32 :both :override]")),
            "{name}: {text}"
        );
    }
}

#[test]
fn overrides_without_witness_column_are_refused() {
    let refused = |source: &str| Session::new(&[]).loaded("test.hk", source).unwrap_err();

    let bound =
        refused("(defcircuit c [^:secret ^u32 x] (let [^{:store b64} t (+% x 1)] (publish t)))");
    let destructured = refused(
        "(defcircuit c [^:secret ^u32 x] (let [[^{:store b64} a b] [x x]] (publish (+% a b))))",
    );
    let empty = refused("(defcircuit c [^:secret ^{:views #{}} ^u32 x] (publish x))");

    for refusal in [bound, destructured] {
        assert!(
            refusal.contains(
                "`:store` expects name of circuit or table parameter, or of loop binding"
            ),
            "{refusal}"
        );
    }

    assert!(
        empty.contains("`:views` expects set of `:bits` and `:word`"),
        "{empty}"
    );

    let mut session = Session::new(&[(
        "test.hk",
        "(defcircuit counter [^:secret ^u32 x]\n\
           (loop [^{:store b8} i 0, ^u32 a x] (if (< i 3) (recur (inc i) (+% a 1)) (publish a))))\n\
         (defcircuit fixed [^:static ^{:store b8} n ^:secret ^u32 x] (publish x))\n\
         (defcircuit concrete [^:secret ^u32 x]\n\
           (publish (+% x (loop [^{:store b8} i 0] (if (< i 3) (recur (inc i)) i)))))",
    )]);

    let cases = [
        ("counter", &[][..]),
        ("fixed", &["3"][..]),
        ("concrete", &[][..]),
    ];

    for (name, statics) in cases {
        let text = session.layout(name, statics);

        assert!(text.contains("`:store` expects witness binding"), "{text}");
    }
}

#[test]
fn committed_product_splits_inside_its_argument() {
    let text = laid_out(
        "(defcircuit c [^:secret ^gf64 x ^:secret ^gf64 y ^:secret ^gf64 z ^:secret ^gf64 w]\n\
           (publish (commit (* (* (* x y) z) w))))",
        "c",
    );

    assert!(
        text.contains(
            "[:pass-through 6 b64 [0 gf64 :word] [1 gf64 :word] [2 gf64 :word] [3 gf64 :word] \
             [5 gf64 :word] [7 gf64 :word :override]]\n"
        ),
        "{text}"
    );
}

#[test]
fn fixed_bus_key_keeps_its_own_column() {
    let text = laid_out(
        "(def K [10 20 30])\n\
         (defn ^:table f [^u64 v] (+% v 1))\n\
         (defcircuit c [^:secret ^u64 x]\n\
           (loop [r 0, ^u64 a x] (if (< r 3) (recur (inc r) (+% a (f (K r)))) (publish a))))",
        "c",
    );

    assert!(
        text.contains("[:pass-through 2 b64 [0 u64 :word] [:column 1]]\n"),
        "{text}"
    );
}

#[test]
fn gather_takes_one_hot_index_and_commits_when_published() {
    let text = laid_out(
        "(defcircuit c [^:secret ^[u32 4] xs]\n\
           (loop [i (as u8 0), ^u32 acc 0]\n\
             (if (< i 2)\n\
               (recur (inc i) (loop [j (as u8 0), ^u32 b acc] (if (< j 2) (recur (inc j) (publish (nth xs (as u8 (+ i j))))) b)))\n\
               (publish acc))))",
        "c",
    );

    assert!(
        text.contains("[:expand-bits 1 b32 [:column 0 :one-hot 2] [:zero 30]]\n"),
        "{text}"
    );

    // Node 15 is the published gather
    assert!(
        text.contains(
            "[:pass-through 15 b32 [0 u32 :word] [1 u32 :word] [2 u32 :word] [3 u32 :word] \
             [4 u32 :word] [5 u32 :word] [6 u32 :word] [7 u32 :word] [8 u32 :word] \
             [10 u32 :word] [11 u32 :word] [12 u32 :word] [13 u32 :word] [14 u32 :word] \
             [15 u32 :word]]\n"
        ),
        "{text}"
    );
}

#[test]
fn values_read_one_way_take_one_entry() {
    let whole = laid_out("(defcircuit c [^:secret ^u32 x] (publish x))", "c");
    let bits = laid_out(
        "(defcircuit c [^:secret ^u32 x ^:secret ^u32 y] (assert (< x y)))",
        "c",
    );

    assert_eq!(
        whole,
        "[:table user/c 5 2 2]\n\
         [:pass-through 1 b32 [0 u32 :word]]\n\
         [:control-bits 1 [:gate [nil :every 0 0]]]\n"
    );
    assert_eq!(
        bits,
        "[:table user/c 13 4 97]\n\
         [:expand-bits 2 b32 [0 u32 :bits] [1 u32 :bits]]\n\
         [:expand-bits 1 b32 [2 :cells 31] [:tail 1]]\n\
         [:control-bits 1 [:gate [nil :every 0 0]]]\n"
    );
}

#[test]
fn committed_gather_past_degree_budget_commits_its_heaviest_element() {
    let text = laid_out(
        "(defcircuit c [^:secret ^gf64 x]\n\
           (loop [i (as u8 0), ^gf64 a x]\n\
             (if (< i 2)\n\
               (recur (inc i) (loop [j (as u8 0), ^gf64 b a] (if (< j 2) (recur (inc j) (publish (nth [(* (* b b) b) (* b b) b x] (as u8 (+ i j))))) b)))\n\
               (publish a))))",
        "c",
    );

    // Node 7 is the heaviest element, (* (* b b) b), and node 9 the published gather
    assert!(
        text.contains(
            "[:pass-through 7 b64 [0 gf64 :word] [1 gf64 :word] [2 gf64 :word] [4 gf64 :word] \
             [5 gf64 :word] [7 gf64 :word] [9 gf64 :word]]\n"
        ),
        "{text}"
    );
}

#[test]
fn top_level_loop_start_past_degree_budget_commits() {
    let text = laid_out(
        "(defcircuit c [^:secret ^gf64 x ^:secret ^gf64 y ^:secret ^gf64 z]\n\
           (loop [i 0, ^gf64 a (* (* x y) z)] (if (< i 2) (recur (inc i) (+ a x)) (publish a))))",
        "c",
    );

    assert!(
        text.contains(
            "[:pass-through 6 b64 [0 gf64 :word] [1 gf64 :word] [2 gf64 :word] [4 gf64 :word] \
             [5 gf64 :word] [6 gf64 :word]]\n"
        ),
        "{text}"
    );
}

#[test]
fn path_next_value_ready_before_transition_row_commits() {
    let text = laid_out(
        "(defcircuit c [^:secret ^u32 x]\n\
           (loop [i 0, ^u32 a x, ^u32 c x]\n\
             (if (< i 2)\n\
               (recur (inc i) (+% a 1) (loop [j 0, ^u32 b c] (if (< j 3) (recur (inc j) (+% b a)) b)))\n\
               (publish (+% a c)))))",
        "c",
    );

    assert!(
        text.contains("[:pass-through 3 b32 [0 u32 :word] [3 u32 :word] [7 u32 :word]]\n"),
        "{text}"
    );
}

#[test]
fn public_leaf_read_through_stream_makes_stream_whole() {
    for elements in ["[a b]", "[b a]"] {
        let source = format!(
            "(defcircuit c [^:secret ^u32 a ^:public ^u32 b ^:secret ^u32 x]\n\
               (loop [i 0, ^u32 m x]\n\
                 (if (< i 2) (recur (inc i) (bit-and m (nth {elements} i))) (publish m))))"
        );

        let text = laid_out(&source, "c");

        assert_eq!(
            text,
            "[:table user/c 15 6 70]\n\
             [:expand-bits 2 b32 [3 u32 :both] [4 u32 :both]]\n\
             [:pass-through 1 b32 [2 u32 :word]]\n\
             [:reuse-pass-through 0 2]\n\
             [:control-bits 3 [:gate [0 (marked 0) 0 0]] [:gate [nil :every 0 0]] \
             [:gate [0 :every 0 0]]]\n"
        );
    }
}

#[test]
fn input_read_by_two_sibling_streams_commits_no_column() {
    let siblings = laid_out(
        "(defcircuit c [^:secret ^[u32 2] xs]\n\
           (let [p (loop [i 0, ^u32 acc 0] (if (< i 2) (recur (inc i) (+% acc (nth xs i))) acc))\n\
                 q (loop [j 0, ^u32 acc 1] (if (< j 2) (recur (inc j) (bit-xor acc (nth xs j))) acc))]\n\
             (publish (+% p q))))",
        "c",
    );

    assert_eq!(
        siblings,
        "[:table user/c 30 9 167]\n\
         [:expand-bits 3 b32 [0 u32 :both] [1 u32 :both] [3 u32 :both]]\n\
         [:expand-bits 2 b32 [2 :cells 31] [6 :cells 31] [:tail 2]]\n\
         [:pass-through 2 b32 [4 u32 :word] [6 u32 :word]]\n\
         [:reuse-pass-through 0 3]\n\
         [:control-bits 2 [:gate [0 (marked 0) 0 0]] [:gate [0 :every 0 0]]]\n"
    );
}

#[test]
fn input_held_on_several_stream_rows_commits_its_own_column() {
    let nested = laid_out(
        "(defcircuit c [^:secret ^[u32 2] xs ^:secret ^u32 x]\n\
           (loop [i 0, ^u32 acc x]\n\
             (if (< i 2)\n\
               (recur (inc i) (loop [j 0, ^u32 b acc] (if (< j 2) (recur (inc j) (+% b (nth xs j))) b)))\n\
               (publish acc))))",
        "c",
    );

    assert!(
        nested.contains(
            "[:pass-through 4 b32 [0 u32 :word] [1 u32 :word] [2 u32 :word] [3 u32 :word]]\n"
        ),
        "{nested}"
    );
}

#[test]
fn second_top_level_loop_start_ready_earlier_commits() {
    let text = laid_out(
        "(defcircuit c [^:secret ^u32 x]\n\
           (let [a (loop [i 0, ^u32 s x] (if (< i 3) (recur (inc i) (+% s 1)) s))\n\
                 b (loop [j 0, ^u32 t a, ^u32 u (+% x 5)] (if (< j 2) (recur (inc j) (+% t u) u) t))]\n\
             (publish b)))",
        "c",
    );

    assert!(
        text.contains("[:pass-through 1 b32 [3 u32 :word]]\n"),
        "{text}"
    );
}

#[test]
fn stream_element_from_enclosing_scope_commits() {
    let text = laid_out(
        "(defcircuit c [^:secret ^u32 x]\n\
           (let [y (+% x 1)]\n\
             (loop [i 0, ^u32 acc 0] (if (< i 2) (recur (inc i) (+% acc (nth [x y] i))) (publish acc)))))",
        "c",
    );

    assert!(
        text.contains("[:pass-through 1 b32 [1 u32 :word]]\n"),
        "{text}"
    );
}

#[test]
fn loop_exit_value_ready_before_exit_row_commits() {
    let text = laid_out(
        "(defcircuit c [^:secret ^u32 x]\n\
           (let [r (loop [i 0, ^u32 a x, ^u32 c x]\n\
                     (if (< i 2)\n\
                       (recur (inc i) a (loop [j 0, ^u32 b c] (if (< j 3) (recur (inc j) (+% b 1)) b)))\n\
                       (+% a 5)))]\n\
             (publish (+% r 1))))",
        "c",
    );

    assert!(
        text.contains("[:expand-bits 2 b32 [1 u32 :both] [2 u32 :both]]\n"),
        "{text}"
    );
}

#[test]
fn override_lands_on_its_own_binding_alone() {
    let mut session = Session::new(&[(
        "test.hk",
        "(defcircuit carried [^:secret ^{:store b64 :views #{:bits :word}} ^u32 x]\n\
           (let [y (+% x 1)] (loop [i 0, ^u32 acc 0] (if (< i 2) (recur (inc i) (+% acc y)) (publish acc)))))\n\
         (defcircuit widened [^:secret ^{:store b32} ^u32 x]\n\
           (let [y (as u64 x)] (loop [i 0, ^u64 acc 0] (if (< i 2) (recur (inc i) (+% acc y)) (publish acc)))))\n\
         (defcircuit mixed [^:secret ^{:store b64 :views #{:bits :word}} ^u32 x ^:secret ^u32 z]\n\
           (let [y (+% z 1)] (loop [i 0, ^u32 acc 0] (if (< i 2) (recur (inc i) (+% acc (nth [y x] i))) (publish acc)))))",
    )]);

    let carried = session.layout("carried", &[]);
    let widened = session.layout("widened", &[]);
    let mixed = session.layout("mixed", &[]);

    assert!(
        carried.contains("[:expand-bits 1 b64 [0 u32 :both :override] [:tail 32]]\n"),
        "{carried}"
    );
    assert!(
        carried.contains("[:expand-bits 2 b32 [2 u32 :both] [3 u32 :both]]\n"),
        "{carried}"
    );
    assert!(
        widened.contains("[:pass-through 1 b32 [0 u32 :word :override]]\n"),
        "{widened}"
    );
    assert!(
        mixed.contains("`:store` expects stream that reads its binding alone"),
        "{mixed}"
    );
}

#[test]
fn stream_element_read_on_its_own_row_stays_virtual() {
    let text = laid_out(
        "(defcircuit c [^:secret ^u32 x]\n\
           (let [y (+% x 1)]\n\
             (loop [i 0, ^u32 acc 0] (if (< i 2) (recur (inc i) (+% acc (nth [y x] i))) (publish acc)))))",
        "c",
    );

    assert_eq!(
        text,
        "[:table user/c 24 9 167]\n\
         [:expand-bits 3 b32 [0 u32 :both] [2 u32 :both] [3 u32 :both]]\n\
         [:expand-bits 2 b32 [1 :cells 31] [4 :cells 31] [:tail 2]]\n\
         [:reuse-pass-through 0 3]\n\
         [:control-bits 4 [:gate [0 (marked 0) 0 0]] [:gate [nil :every 0 0]] \
         [:gate [nil :every 1 1]] [:gate [0 :every 0 0]]]\n"
    );
}

#[test]
fn streamed_only_input_takes_no_column_of_its_own() {
    let text = laid_out(
        "(defcircuit c [^:secret ^[u32 3] xs ^:secret ^u32 x]\n\
           (loop [i 0, ^u32 acc x] (if (< i 3) (recur (inc i) (+% acc (nth xs i))) (publish acc))))",
        "c",
    );

    assert_eq!(
        text,
        "[:table user/c 19 7 102]\n\
         [:expand-bits 2 b32 [1 u32 :both] [2 u32 :both]]\n\
         [:expand-bits 1 b32 [3 :cells 31] [:tail 1]]\n\
         [:pass-through 1 b32 [0 u32 :word]]\n\
         [:reuse-pass-through 0 2]\n\
         [:control-bits 3 [:gate [0 (marked 0) 0 0]] [:gate [nil :every 0 0]] \
         [:gate [0 :every 0 0]]]\n"
    );
}

#[test]
fn leaf_past_stream_reach_commits_only_when_public() {
    let source = |kind: &str| {
        format!(
            "(defcircuit c [^:{kind} ^[u32 4] p ^:secret ^u32 x]\n\
               (loop [i 0, ^u32 acc x] (if (< i 2) (recur (inc i) (+% acc (nth p i))) (publish acc))))"
        )
    };

    assert_eq!(
        laid_out(&source("public"), "c"),
        "[:table user/c 27 9 104]\n\
         [:expand-bits 2 b32 [5 u32 :both] [6 u32 :both]]\n\
         [:expand-bits 1 b32 [7 :cells 31] [:tail 1]]\n\
         [:pass-through 3 b32 [2 u32 :word] [3 u32 :word] [4 u32 :word]]\n\
         [:reuse-pass-through 0 2]\n\
         [:control-bits 3 [:gate [0 (marked 0) 0 0]] [:gate [nil :every 0 0]] \
         [:gate [0 :every 0 0]]]\n"
    );
    assert_eq!(
        laid_out(&source("secret"), "c"),
        "[:table user/c 19 7 102]\n\
         [:expand-bits 2 b32 [2 u32 :both] [3 u32 :both]]\n\
         [:expand-bits 1 b32 [4 :cells 31] [:tail 1]]\n\
         [:pass-through 1 b32 [1 u32 :word]]\n\
         [:reuse-pass-through 0 2]\n\
         [:control-bits 3 [:gate [0 (marked 0) 0 0]] [:gate [nil :every 0 0]] \
         [:gate [0 :every 0 0]]]\n"
    );
}

#[test]
fn selector_gating_two_rows_takes_control_bit_per_row() {
    let text = laid_out(
        "(defcircuit c [^:secret ^u32 x]\n\
           (loop [i 0, ^u32 a x]\n\
             (if (< i 2)\n\
               (recur (inc i) (loop [j 0, ^u32 b a] (if (< j 3) (recur (inc j) (+% b 1)) b)))\n\
               (publish a))))",
        "c",
    );

    assert!(
        text.contains(
            "[:control-bits 6 [:gate [0 (marked 0) 3 3]] [:gate [nil :every 0 0]] \
             [:gate [1 (marked 1) 0 0]] [:gate [0 (marked 0) 0 0]] [:gate [0 :every 0 2]] \
             [:gate [0 :every 0 3]]]\n"
        ),
        "{text}"
    );
}

#[test]
fn fixed_gf128_read_through_bits_and_whole_keeps_own_column() {
    let text = laid_out(
        "(def K [3 5 7])\n\
         (defn ^:table sq [^gf128 v] (* v v))\n\
         (defcircuit c [^:secret ^gf128 x ^:secret ^u8 s]\n\
           (loop [r 0, ^gf128 a x, ^bit b 0]\n\
             (if (< r 3)\n\
               (recur (inc r) (+ a (sq (as gf128 (K r))))\n\
                      (publish (bit (if (= s 1) (as gf128 (K r)) a) 3)))\n\
               (publish a))))",
        "c",
    );

    assert!(
        text.contains("[:expand-bits 2 b64 [:column 0]]\n"),
        "{text}"
    );
    assert!(
        text.contains(
            "[:pass-through 4 b128 [0 gf128 :word] [4 :packed] [5 gf128 :word] [:column 0]]\n"
        ),
        "{text}"
    );
}

#[test]
fn second_store_or_views_on_one_binding_is_refused() {
    let refused = |source: &str| Session::new(&[]).loaded("test.hk", source).unwrap_err();

    let sources = [
        "(defcircuit c [^:secret ^{:store b8} ^{:store b64} ^u32 x] (publish x))",
        "(defcircuit c [^:secret ^{:store b8 :store b64} ^u32 x] (publish x))",
        "(defcircuit c [^:secret ^{:views #{:word} :views #{:bits :word}} ^u32 x] (publish x))",
    ];

    for source in sources {
        let refusal = refused(source);

        assert!(
            refusal.contains("expects one value per binding"),
            "{refusal}"
        );
    }
}

#[test]
fn product_chain_commits_only_links_its_roots_need() {
    let text = laid_out(
        "(defcircuit c [^:secret ^gf64 x ^:secret ^gf64 y ^:secret ^gf64 z\n\
                        ^:secret ^gf64 w ^:secret ^gf64 v ^:secret ^gf64 u]\n\
           (publish (* (* (* (* (* x y) z) w) v) u)))",
        "c",
    );

    assert_eq!(
        text,
        "[:table user/c 73 10 10]\n\
         [:pass-through 9 b64 [0 gf64 :word] [1 gf64 :word] [2 gf64 :word] [3 gf64 :word] \
         [4 gf64 :word] [5 gf64 :word] [7 gf64 :word] [9 gf64 :word] [10 gf64 :word]]\n\
         [:control-bits 1 [:gate [nil :every 0 0]]]\n"
    );
}

#[test]
fn views_refusal_names_missing_face() {
    let text = laid_out(
        "(defcircuit c [^:secret ^{:views #{:bits}} ^u32 x]\n\
           (loop [i 0, ^u32 acc 0] (if (< i 2) (recur (inc i) (bit-and acc x)) (publish acc))))",
        "c",
    );

    assert!(
        text.contains(
            "`:views` expects `:word`, which readers, loop transitions, pins and buses take"
        ),
        "{text}"
    );
}

#[test]
fn budget_bounds_bytes_per_row() {
    let body =
        "(loop [i 0, ^u32 a 0, ^u32 b 1] (if (< i n) (recur (inc i) b (+% a b)) (publish b)))";
    let source = format!(
        "(defcircuit ^{{:budget {{:bytes-per-row 13}}}} fits [^:static n] {body})\n\
         (defcircuit ^{{:budget {{:bytes-per-row 12}}}} past [^:static n] {body})"
    );

    let mut session = Session::new(&[("budget.hk", source.as_str())]);

    let fits = session.layout("fits", &["10"]);

    assert!(fits.starts_with("[:table user/fits 13 "), "{fits}");
    assert_eq!(
        session.layout("past", &["10"]),
        "budget.hk:2:15: error: table takes 13 bytes per row, past its `:budget` of 12\n"
    );
}

#[test]
fn budget_forms_refused_at_their_spans() {
    let refusals = [
        (
            "(defcircuit ^{:budget {:bytes-per-row 0}} c [] (publish 1))",
            "test.hk:1:39: error: `:budget` expects `{:bytes-per-row count :terms-per-cell \
             count}`, either key or both, count 1 or more",
        ),
        (
            "(defcircuit ^{:budget {:terms-per-cell 0}} c [] (publish 1))",
            "test.hk:1:40: error: `:budget` expects `{:bytes-per-row count :terms-per-cell \
             count}`, either key or both, count 1 or more",
        ),
        (
            "(defcircuit ^{:budget {:rows 5}} c [] (publish 1))",
            "test.hk:1:24: error: `:budget` expects `{:bytes-per-row count :terms-per-cell \
             count}`, either key or both, count 1 or more",
        ),
        (
            "(defcircuit ^{:budget 5} c [] (publish 1))",
            "test.hk:1:23: error: `:budget` expects `{:bytes-per-row count :terms-per-cell \
             count}`, either key or both, count 1 or more",
        ),
        (
            "(defcircuit ^:budget c [] (publish 1))",
            "test.hk:1:14: error: `:budget` expects `{:bytes-per-row count :terms-per-cell \
             count}`, either key or both, count 1 or more",
        ),
        (
            "(defn ^{:budget {:bytes-per-row 5}} f [x] x)",
            "test.hk:1:9: error: `:budget` expects `defcircuit`, `^:table` or `^:mount` on its \
             definition",
        ),
        (
            "(defcircuit ^{:budget {:bytes-per-row 5}} ^{:budget {:bytes-per-row 6}} c [] (publish 1))",
            "test.hk:1:45: error: `:budget` expects one value per definition",
        ),
    ];

    for (source, refusal) in refusals {
        let mut session = Session::new(&[]);
        let refused = session.loaded("test.hk", source).unwrap_err();

        assert!(refused.starts_with(refusal), "{refused}");
    }
}

#[test]
fn shared_products_cut() {
    let mut session = Session::new(&[("test.hk", SHARED)]);

    // s at node 14 sums four products, and three multiplies read it: its cut
    // saves 3·4 - (4 + 1) - 3 = 4 terms, past a cell worth 1 and not past 4.
    assert_eq!(
        session.layout("taken", &[]),
        "[:table user/taken 97 13 13]\n\
         [:pass-through 12 b64 [0 gf64 :word] [1 gf64 :word] [2 gf64 :word] [3 gf64 :word] \
         [4 gf64 :word] [5 gf64 :word] [6 gf64 :word] [7 gf64 :word] [14 gf64 :word] \
         [15 gf64 :word] [16 gf64 :word] [17 gf64 :word]]\n\
         [:control-bits 1 [:gate [nil :every 0 0]]]\n"
    );
    assert_eq!(
        session.layout("kept", &[]),
        "[:table user/kept 89 12 12]\n\
         [:pass-through 11 b64 [0 gf64 :word] [1 gf64 :word] [2 gf64 :word] [3 gf64 :word] \
         [4 gf64 :word] [5 gf64 :word] [6 gf64 :word] [7 gf64 :word] [15 gf64 :word] \
         [16 gf64 :word] [17 gf64 :word]]\n\
         [:control-bits 1 [:gate [nil :every 0 0]]]\n"
    );
}

#[test]
fn linear_shares_fold() {
    let text = laid_out(
        "(defcircuit ^{:budget {:terms-per-cell 1}} c\n\
           [^:secret ^gf64 a ^:secret ^gf64 b ^:secret ^gf64 c ^:secret ^gf64 d]\n\
           (let [s (+ (+ a b) (+ c d))]\n\
             (publish (* s a)) (publish (* s b)) (publish (* s c)) (publish (* s d))))",
        "c",
    );

    // Inputs 0 to 3 and the four published products 7 to 10, with
    // the linear sum s at node 6 left folded into its four readers.
    assert_eq!(
        text,
        "[:table user/c 65 9 9]\n\
         [:pass-through 8 b64 [0 gf64 :word] [1 gf64 :word] [2 gf64 :word] [3 gf64 :word] \
         [7 gf64 :word] [8 gf64 :word] [9 gf64 :word] [10 gf64 :word]]\n\
         [:control-bits 1 [:gate [nil :every 0 0]]]\n"
    );
}

#[test]
fn budget_names_cuts() {
    let mut session = Session::new(&[("test.hk", SHARED)]);

    assert_eq!(
        session.layout("wide", &[]),
        "test.hk:10:15: error: table takes 97 bytes per row, past its `:budget` of 96, \
         with cuts in 1 of its values, fewer under a higher `:terms-per-cell`\n"
    );
}

#[test]
fn chain_terms() {
    let mut session = Session::new(&[("matrix.hk", MATRIX), ("test.hk", CHAINS)]);

    // Cut, the n² entries of x·b define at n + 1 terms and 6n² roots hold one,
    // n³ + 7n². Folded, n² transitions hold n² + 1 and 5n² roots one, n⁴ + 6n².
    // None's 1000000 terms per cell passes every saving, 238 at n = 16.
    for (n, taken, none) in [(4, 176, 352), (8, 960, 4_480), (16, 5_888, 67_072)] {
        let n = n.to_string();

        assert_eq!(session.terms("test.chains/taken", &[&n, "4"]), taken);
        assert_eq!(session.terms("test.chains/none", &[&n, "4"]), none);
    }
}

#[test]
fn hinted_share_folds() {
    let text = laid_out(
        "(defcircuit ^{:budget {:terms-per-cell 1}} c\n\
           [^:secret ^gf64 a ^:secret ^gf64 b ^:secret ^gf64 c ^:secret ^gf64 d]\n\
           (let [s (+ (+ (* a b) (* c d)) (+ (+ (* a c) (* b d)) (* a d)))]\n\
             (publish (* s a)) (publish ^:unsafe (hint s))))",
        "c",
    );

    // s at node 12 sums five products, and only the multiply copies it: one
    // copy saves 5 - (5 + 1) - 1 < 0 terms, and counting the hint gives 2.
    assert_eq!(
        text,
        "[:table user/c 49 7 7]\n\
         [:pass-through 6 b64 [0 gf64 :word] [1 gf64 :word] [2 gf64 :word] [3 gf64 :word] \
         [13 gf64 :word] [14 gf64 :word]]\n\
         [:control-bits 1 [:gate [nil :every 0 0]]]\n"
    );
}

#[test]
fn flat_read_lays_out_as_blocks() {
    let flat = laid_out(
        "(defcircuit c [^:secret ^[u32 6] xs]\n\
           (loop [i 0, ^u32 a 0]\n\
             (if (< i 2)\n\
               (recur (inc i) (+% a (+% (nth xs (* 3 i)) (+% (nth xs (+ (* 3 i) 1)) (nth xs (+ (* 3 i) 2))))))\n\
               (publish a))))",
        "c",
    );

    let blocks = laid_out(
        "(defcircuit c [^:secret ^[[u32 3] 2] bs]\n\
           (loop [i 0, ^u32 a 0]\n\
             (if (< i 2)\n\
               (let [b (nth bs i)] (recur (inc i) (+% a (+% (nth b 0) (+% (nth b 1) (nth b 2))))))\n\
               (publish a))))",
        "c",
    );

    // The state and three lanes take four words, the three additions three
    // cell words, and two control bits follow: 30 bytes in 9 columns.
    assert!(flat.starts_with("[:table user/c 30 9 230]\n"), "{flat}");
    assert_eq!(flat, blocks);
}

#[test]
fn live_union_sum() {
    let text = laid_out(
        "(defn ^:table thrice [^u32 x]\n\
           (loop [i 0, ^u32 a x] (if (< i 2) (recur (inc i) (+% a x)) a)))\n\
         (defcircuit c [^:secret ^u32 x] (publish (thrice x)))",
        "c",
    );

    // Its step on rows 0 and 1 and its `ret` on row 2 hold the
    // states live on rows 0 to 2 of 4, which take no bit of their own
    assert!(
        text.contains(
            "[:control-bits 3 [:gate [0 (marked 0) 0 0]] [:gate [nil :every 0 0]] \
             [:gate [nil :every 2 2]]]\n"
        ),
        "{text}"
    );
}

#[test]
fn live_union_product() {
    let text = laid_out(
        "(defn ^:table ^{:protocol :pair} cube [^gf64 v]\n\
           (loop [i 0, v v] (if (< i 2) (recur (inc i) (* (* v v) v)) v)))\n\
         (defcircuit c [^:secret ^gf64 v] (publish (cube v)))",
        "c",
    );

    // The step and the port overlap on row 0, and the cube's transition
    // already holds degree 3, which takes the pin's product
    assert!(
        text.contains(
            "[:control-bits 2 [:gate [0 (marked 0) 0 0]] \
             [:gate [nil :every 0 0] [nil :every 2 2]]]\n"
        ),
        "{text}"
    );
}

#[test]
fn live_bit_kept() {
    let text = laid_out(
        "(defn ^:table ^{:protocol :pair} twice [^u32 x]\n\
           (loop [i 0, x x] (if (< i 2) (recur (inc i) (+% x x)) x)))\n\
         (defcircuit c [^:secret ^u32 x] (publish (twice x)))",
        "c",
    );

    // The step and the port overlap on row 0, and the product would
    // raise the table past degree 2, which keeps the live bit
    assert!(
        text.contains(
            "[:control-bits 3 [:gate [0 (marked 0) 0 0]] \
             [:gate [nil :every 0 0] [nil :every 2 2]] [:gate [0 :every 0 0]]]\n"
        ),
        "{text}"
    );
}

#[test]
fn clock_shared() {
    let text = laid_out(
        "(def A [3 5 7 11])\n\
         (def B [2 4 6 8])\n\
         (defcircuit c [^:secret ^u32 x]\n\
           (loop [i 0, ^u32 a x] (if (< i 4) (recur (inc i) (+% (+% a (A i)) (B i))) (publish a))))",
        "c",
    );

    // Four rows read both, which one clock of 4 bits holds
    assert!(
        text.contains("[:expand-bits 1 b32 [:loop 0 :clock 4] [:zero 28]]\n"),
        "{text}"
    );
    assert!(!text.contains(":one-hot"), "{text}");
}

#[test]
fn long_loop_keeps_tags() {
    let text = laid_out(
        "(defcircuit c [^:secret ^u64 x]\n\
           (loop [i 0, ^u64 a x] (if (< i 100) (recur (inc i) (+% a (nth [3 5] (rem i 2)))) (publish a))))",
        "c",
    );

    // 100 reading rows would take 4 words of clock, where its two values take one
    assert!(
        text.contains("[:expand-bits 1 b32 [:column 0 :one-hot 2] [:zero 30]]\n"),
        "{text}"
    );
    assert!(!text.contains(":clock"), "{text}");
}
