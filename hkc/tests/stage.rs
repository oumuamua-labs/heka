// SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
// SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
// SPDX-License-Identifier: MIT OR Apache-2.0

use hkc::eval::stage::Staged;
use hkc::eval::value::Value;
use hkc::eval::{Interpreter, Limits};
use hkc::source::SourceMap;

const BLAKE3: &str = include_str!("programs/lib/blake3.hk");
const FIB: &str = include_str!("programs/app/fib.hk");
const GF256: &str = include_str!("programs/app/gf256.hk");
const KECCAK: &str = include_str!("programs/lib/keccak.hk");
const MERKLE: &str = include_str!("programs/lib/merkle.hk");
const SPONGE: &str = include_str!("programs/hekate/sponge.hk");
const BINDING: &str = include_str!("../../heka-std/hk/hekate/keccak.hk");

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

const NATIVE: &str = "(ns app.native (:require [hekate.keccak :as keccak]))\n\
                      (defcircuit f [^:secret ^[u64 25] a] (publish (keccak/f1600 a)))";

const PIECES: &str = "(ns app.pieces)\n\
                      (def LO [(as gf128 3) (as gf128 7)])\n\
                      (def HI [(as gf128 5) (as gf128 9)])\n\
                      (defcircuit c [^:secret ^gf256 x]\n\
                        (loop [i 0, ^gf256 a x]\n\
                          (if (< i 2) (recur (inc i) (+ a (as gf256 [(nth LO i) (nth HI i)]))) (publish a))))";

const FIB_STAGED: &str = "[:version 1]\n\
                          [:files [\"fib.hk\"]]\n\
                          [:consts [(as u32 0) (as u32 1)]]\n\
                          [:column bit 0 (cadence 1 10 0 [1])]\n\
                          [:column bit 0 (sparse [10] [1])]\n\
                          [:table app.fib/fib :args]\n\
                          [0 state u32 :witness [] [0 246 247] [:state a [0 246 247]]]\n\
                          [1 state u32 :witness [] [0 256 257] [:state b [0 256 257]]]\n\
                          [2 (prim +%) u32 :witness [0 1] [0 300 308] [:state a [0 246 247]]]\n\
                          [:loop [0 3] nil :every 10 1 [0 229 329] [[0 (c 0)] [1 (c 1)]] \
                          [[(marked 0) [1 2]]] [1]]\n\
                          [:effect :publish [1] 0 (marked 1) 3 [0 316 327] 0]\n";

const ROUND_CONSTANTS: &str = "[:column u64 0 (dense [1 32898 9223372036854808714 \
                               9223372039002292224 32907 2147483649 9223372039002292353 \
                               9223372036854808585 138 136 2147516425 2147483658 2147516555 \
                               9223372036854775947 9223372036854808713 9223372036854808579 \
                               9223372036854808578 9223372036854775936 32778 \
                               9223372039002259466 9223372039002292353 9223372036854808704 \
                               2147483649 9223372039002292232 9223372039002292232])]\n";

struct Session {
    sources: SourceMap,
    interp: Interpreter,
}

impl Session {
    fn new(files: &[(&str, &str)]) -> Self {
        Self::limited(Limits::default(), files)
    }

    fn limited(limits: Limits, files: &[(&str, &str)]) -> Self {
        let mut session = Self {
            sources: SourceMap::default(),
            interp: Interpreter::new(limits).unwrap(),
        };

        for &(name, text) in files {
            session.load(name, text);
        }

        session
    }

    fn load(&mut self, name: &str, text: &str) -> Value {
        let file = self.sources.load(name, text.as_bytes().to_vec()).unwrap();

        self.interp
            .load(&self.sources, file)
            .unwrap_or_else(|diagnostic| panic!("{}", diagnostic.display(&self.sources)))
    }

    fn staged(&mut self, name: &str, statics: &[&str]) -> Result<Staged, String> {
        let statics: Vec<Value> = statics
            .iter()
            .map(|text| self.load("static.hk", text))
            .collect();

        self.interp
            .stage(name, &statics)
            .map_err(|diagnostic| diagnostic.display(&self.sources).to_string())
    }

    fn stage(&mut self, name: &str, statics: &[&str]) -> String {
        let staged = match self.staged(name, statics) {
            Ok(staged) => staged,
            Err(rendered) => return rendered,
        };

        staged
            .render(&self.interp, &self.sources)
            .unwrap_or_else(|diagnostic| panic!("{}", diagnostic.display(&self.sources)))
    }

    fn reads_back(&mut self, name: &str, statics: &[&str]) {
        let staged = self.staged(name, statics).unwrap();

        let text = staged
            .render(&self.interp, &self.sources)
            .unwrap_or_else(|diagnostic| panic!("{}", diagnostic.display(&self.sources)));

        let read = Staged::read(&mut self.interp, &mut self.sources, &text)
            .unwrap_or_else(|diagnostic| panic!("{}", diagnostic.display(&self.sources)));

        assert_eq!(read, staged, "{name}");
    }
}

fn corpus() -> Vec<(Session, &'static str, &'static [&'static str])> {
    let mut root = Session::new(&[("blake3.hk", BLAKE3), ("merkle.hk", MERKLE)]);
    let mut compress = Session::new(&[("blake3.hk", BLAKE3)]);
    let mut permute = Session::new(&[("keccak.hk", KECCAK)]);
    let mut hash = Session::new(&[("keccak.hk", KECCAK), ("sponge.hk", SPONGE)]);
    let mut native = Session::new(&[("hekate/keccak.hk", BINDING)]);

    root.load("test.hk", ROOT);
    compress.load("test.hk", COMPRESS);
    permute.load("test.hk", PERMUTE);
    hash.load("test.hk", HASH);
    native.load("test.hk", NATIVE);

    vec![
        (Session::new(&[("fib.hk", FIB)]), "app.fib/fib", &["10"]),
        (root, "app.root/root", &["2"]),
        (compress, "app.b3/compress", &[]),
        (permute, "app.keccak/f", &[]),
        (hash, "app.sponge/hash", &[]),
        (native, "app.native/f", &[]),
        (
            Session::new(&[("gf256.hk", GF256)]),
            "app.gf256/horner",
            &[],
        ),
        (Session::new(&[("pieces.hk", PIECES)]), "app.pieces/c", &[]),
    ]
}

fn staged_text(source: &str) -> String {
    let mut session = Session::new(&[]);
    session.load("test.hk", source);

    session.stage("c", &[])
}

#[test]
fn fib_stages_one_table_of_two_word_states() {
    let mut session = Session::new(&[("fib.hk", FIB)]);

    assert_eq!(session.stage("app.fib/fib", &["10"]), FIB_STAGED);
}

#[test]
fn secret_array_read_at_counter_streams_one_element_per_row() {
    let text = staged_text(
        "(defcircuit c [^:secret ^[u32 4] xs]\n\
           (loop [i 0, ^u32 acc 0]\n\
             (if (< i 4)\n\
               (recur (inc i) (+% acc (nth xs i)))\n\
               (publish acc))))",
    );

    assert!(text.contains(" stream u32 :witness [] "), "{text}");
    assert!(text.contains("[:tape 1 0 0 1 4]"), "{text}");
    assert!(!text.contains(" gather "), "{text}");
}

#[test]
fn reduce_over_static_vector_stages_into_one_row() {
    let text = staged_text("(defcircuit c [^:secret ^[u32 4] xs] (publish (reduce +% xs)))");

    assert!(!text.contains("[:loop"), "{text}");
    assert_eq!(text.matches("(prim +%)").count(), 3, "{text}");
}

#[test]
fn remainder_selector_is_cadence_of_stride_four() {
    let text = staged_text(
        "(defcircuit c [^:secret ^u32 x]\n\
           (loop [r 0, ^u32 a x]\n\
             (if (< r 64)\n\
               (recur (inc r) (if (= (rem r 4) 0) (+% a 1) a))\n\
               (publish a))))",
    );

    assert!(
        text.contains("[:column bit 0 (cadence 4 16 0 [1 0 0 0])]\n"),
        "{text}"
    );
}

#[test]
fn fixed_value_steady_over_loop_folds_to_constant() {
    let text = staged_text(
        "(defcircuit c [^:secret ^u32 x]\n\
           (loop [r 0, ^u32 a x]\n\
             (if (< r 8)\n\
               (recur (inc r) (+% a (if (< r 100) 1 2)))\n\
               (publish a))))",
    );

    assert!(text.contains("[:consts [(as u32 1)]]\n"), "{text}");
    assert!(!text.contains("[:column u32"), "{text}");
}

#[test]
fn keccak_twin_steps_rounds_and_reads_round_constants_by_row() {
    let mut session = Session::new(&[("keccak.hk", KECCAK)]);
    session.load("test.hk", PERMUTE);

    let text = session.stage("app.keccak/f", &[]);

    assert!(text.contains(ROUND_CONSTANTS), "{text}");
    assert!(
        text.contains("[:column bit 0 (cadence 1 24 0 [1])]\n"),
        "{text}"
    );
}

#[test]
fn merkle_root_stages_compress_once_with_one_call_per_level() {
    let mut session = Session::new(&[("blake3.hk", BLAKE3), ("merkle.hk", MERKLE)]);
    session.load("test.hk", ROOT);

    let text = session.stage("app.root/root", &["2"]);
    let calls: Vec<&str> = text
        .lines()
        .filter(|line| line.starts_with("[:call "))
        .collect();

    assert_eq!(
        text.matches("[:table lib.blake3/compress :args]").count(),
        1,
        "{text}"
    );
    assert_eq!(calls.len(), 1, "{text}");
    assert!(calls[0].contains(" (marked "), "{text}");
    assert!(text.contains("] nil :every 2 1 ["), "{text}");
}

#[test]
fn blake3_compress_carries_h_across_rounds() {
    let mut session = Session::new(&[("blake3.hk", BLAKE3)]);
    session.load("test.hk", COMPRESS);

    let text = session.stage("app.b3/compress", &[]);

    assert!(
        text.contains("[72 43] [73 44] [74 45] [75 46] [76 47] [77 48] [78 49] [79 50]]"),
        "{text}"
    );
    assert!(text.contains(" 72 73 74 75 76 77 78 79]]] "), "{text}");
}

#[test]
fn every_corpus_program_reads_back_to_equal_graph() {
    for (mut session, name, statics) in corpus() {
        session.reads_back(name, statics);
    }
}

#[test]
fn fresh_interpreters_stage_equal_graphs() {
    let first: Vec<String> = corpus()
        .into_iter()
        .map(|(mut session, name, statics)| session.stage(name, statics))
        .collect();

    let second: Vec<String> = corpus()
        .into_iter()
        .map(|(mut session, name, statics)| session.stage(name, statics))
        .collect();

    assert!(
        first
            .iter()
            .all(|text| text.starts_with("[:version 1]\n[:files "))
    );
    assert_eq!(first, second);
}

#[test]
fn source_file_named_outside_printable_ascii_is_refused() {
    let mut session = Session::new(&[]);
    session.load("café.hk", "(defcircuit c [^:secret ^u8 x] (publish x))");

    let staged = session.staged("c", &[]).unwrap();
    let refused = staged
        .render(&session.interp, &session.sources)
        .unwrap_err();

    assert_eq!(
        refused.display(&session.sources).to_string(),
        "café.hk:1:1: error: source file `café.hk` must be named in printable ASCII without `\"` \
         or `\\`, the names the staged graph's text holds\n"
    );
}

#[test]
fn untyped_table_parameter_is_refused() {
    assert_eq!(
        staged_text(
            "(defn ^:table f [x] x)\n\
             (defcircuit c [^:secret ^u32 x] (publish (f x)))"
        ),
        "test.hk:1:18: error: parameter `x` of table must be typed: tables take their \
         arguments over the bus\n"
    );
}

#[test]
fn nested_loop_whose_trip_changes_is_refused() {
    assert_eq!(
        staged_text(
            "(defcircuit c [^:secret ^u32 x]\n\
               (loop [i 0, ^u32 a x]\n\
                 (if (< i 3)\n\
                   (recur (inc i) (loop [j 0, ^u32 b a] (if (< j i) (recur (inc j) (+% b 1)) b)))\n\
                   (publish a))))"
        ),
        "test.hk:4:16: error: loop in another loop's body runs different numbers of rows \
         from one row to the next\n"
    );
}

#[test]
fn slice_without_exit_runs_out_of_steps() {
    let limits = Limits {
        steps: 1 << 16,
        ..Limits::default()
    };

    let mut session = Session::limited(limits, &[]);
    session.load(
        "test.hk",
        "(defcircuit c [^:secret ^u32 x]\n\
           (loop [i 0, ^u32 a x]\n\
             (if (< i 2)\n\
               (recur (- 1 i) (+% a 1))\n\
               (publish a))))",
    );

    assert_eq!(
        session.stage("c", &[]),
        "test.hk:2:1: error: evaluation exceeded the limit of 65536 steps\n"
    );
}

#[test]
fn fixed_bit_of_counter_stages_as_column() {
    let text = staged_text(
        "(defcircuit c [^:secret ^u32 x]\n\
           (loop [i 0, ^u32 a x]\n\
             (if (< i 8)\n\
               (recur (inc i) (if (bit i 0) (+% a 1) a))\n\
               (publish a))))",
    );

    assert!(
        text.contains("[:column bit 0 (sparse [1 3 5 7 8] [1 1 1 1 1])]\n"),
        "{text}"
    );
}

#[test]
fn witness_bit_reads_back() {
    let mut session = Session::new(&[]);
    session.load(
        "test.hk",
        "(defcircuit c [^:secret ^u32 x] (publish (bit x 3)))",
    );

    let text = session.stage("c", &[]);

    assert!(text.contains(" (prim bit) bit :witness "), "{text}");

    session.reads_back("c", &[]);
}

#[test]
fn fixed_reface_into_field_stages_tower_coordinates() {
    let text = staged_text(
        "(defcircuit c [^:secret ^gf64 x]\n\
           (loop [i (as u64 0), ^gf64 a x]\n\
             (if (< i 4)\n\
               (recur (inc i) (* a (as gf64 (as u64 (+ i 2)))))\n\
               (publish a))))",
    );

    assert!(
        text.contains("[:column gf64 0 (dense [2 3 4 5 5])]\n"),
        "{text}"
    );
}

#[test]
fn field_column_and_constant_read_back() {
    let mut session = Session::new(&[]);
    session.load(
        "test.hk",
        "(defcircuit c [^:secret ^gf64 x]\n\
           (loop [i (as u64 0), ^gf64 a x]\n\
             (if (< i 4)\n\
               (recur (inc i) (* (* a (as gf64 (as u64 7))) (as gf64 (as u64 (+ i 2)))))\n\
               (publish a))))",
    );

    session.reads_back("c", &[]);
}

#[test]
fn nested_loop_under_fixed_gate_runs_on_rows_it_marks() {
    let text = staged_text(
        "(defcircuit c [^:secret ^u32 x]\n\
           (loop [i 0, ^u32 a x]\n\
             (if (< i 4)\n\
               (recur (inc i) (if (= (rem i 2) 0)\n\
                                (loop [j 0, ^u32 b a] (if (< j 2) (recur (inc j) (+% b 1)) b))\n\
                                a))\n\
               (publish a))))",
    );

    assert!(
        text.contains("[:column bit 0 (sparse [0 2] [1 1])]\n"),
        "{text}"
    );
    assert!(text.contains("] 0 (marked "), "{text}");
    assert!(text.contains(") 2 2 ["), "{text}");
}

#[test]
fn stream_read_past_its_vector_is_refused() {
    assert_eq!(
        staged_text(
            "(defcircuit c [^:secret ^[u32 4] xs]\n\
               (loop [i 0, ^u32 acc 0]\n\
                 (let [x (nth xs i)]\n\
                   (if (< i 4)\n\
                     (recur (inc i) (+% acc x))\n\
                     (publish acc)))))"
        ),
        "test.hk:3:9: error: index 4 is past the end of 4 items\n"
    );
}

#[test]
fn fixed_operand_of_dead_arm_stages_as_zero() {
    let text = staged_text(
        "(defcircuit c [^:secret ^u32 x]\n\
           (let [n (loop [i (as u32 0), ^u32 a x] (if (< i 3) (recur (inc i) a) i))]\n\
             (publish (if (= n 5) (+% x (inc n)) x))))",
    );

    assert!(text.contains("[:consts [(as u32 0) false]]\n"), "{text}");
    assert!(
        text.contains("[1 (prim +%) u32 :witness [0 (c 0)] "),
        "{text}"
    );
}

#[test]
fn unread_table_parameter_keeps_its_input() {
    let text = staged_text(
        "(defn ^:table f [^u32 x ^u32 y] x)\n\
         (defcircuit c [^:secret ^u32 x] (publish (f x x)))",
    );

    // The circuit's x takes slot 0 of its tape, and
    // the table's x and y slots 0 and 1 of its own.
    assert_eq!(
        text.matches(" (input 0) u32 :witness ").count(),
        2,
        "{text}"
    );
    assert_eq!(
        text.matches(" (input 1) u32 :witness ").count(),
        1,
        "{text}"
    );
}

#[test]
fn unread_public_parameter_keeps_its_input() {
    let text = staged_text("(defcircuit c [^:public ^u32 p ^:secret ^u32 x] (publish x))");

    assert!(text.contains("[:public p "), "{text}");
}

#[test]
fn table_called_from_two_sites_stages_once_and_reads_back() {
    let mut session = Session::new(&[]);
    session.load(
        "test.hk",
        "(defn ^:table f [^u32 x] (+% x 1))\n\
         (defcircuit c [^:secret ^u32 x ^:secret ^u32 y] (publish (f x)) (publish (f y)))",
    );

    let text = session.stage("c", &[]);

    assert_eq!(text.matches("[:table ").count(), 2, "{text}");
    assert_eq!(text.matches("[:call 1 ").count(), 2, "{text}");

    session.reads_back("c", &[]);
}

#[test]
fn false_fixed_assertion_on_loop_result_is_refused() {
    assert_eq!(
        staged_text(
            "(defcircuit c [^:secret ^u32 x]\n\
               (let [n (loop [i 0, ^u32 a x] (if (< i 3) (recur (inc i) a) i))]\n\
                 (assert (= n 5))\n\
                 (publish x)))"
        ),
        "test.hk:3:1: error: assertion of fixed value fails at compile time\n"
    );
}

#[test]
fn effect_in_loop_without_witness_binding_is_refused() {
    assert_eq!(
        staged_text(
            "(defcircuit c [^:secret ^u32 x]\n\
               (loop [i (as u32 0), ^u32 a x]\n\
                 (if (< i 3)\n\
                   (recur (inc i) (+% a (as u32 (loop [j i] (if (< j (+ i 2)) (do (assert (< j 9)) (recur (inc j))) j)))))\n\
                   (publish a))))"
        ),
        "test.hk:4:64: error: effect or table call in loop with no witness binding: type one \
         of its bindings to give it rows\n"
    );
}

#[test]
fn dense_and_sparse_columns_read_back_to_equal_text() {
    let mut session = Session::new(&[("fib.hk", FIB)]);

    let text = FIB_STAGED.replacen("(cadence 1 10 0 [1])", "(dense [1 1 1 1 1 1 1 1 1 1 0])", 1);

    let staged = Staged::read(&mut session.interp, &mut session.sources, &text)
        .unwrap_or_else(|diagnostic| panic!("{}", diagnostic.display(&session.sources)));

    let shown = staged
        .render(&session.interp, &session.sources)
        .unwrap_or_else(|diagnostic| panic!("{}", diagnostic.display(&session.sources)));

    assert_eq!(shown, text);
}

#[test]
fn staged_text_naming_file_loaded_twice_is_refused() {
    let mut session = Session::new(&[("fib.hk", FIB)]);
    let text = session.stage("app.fib/fib", &["10"]);

    session
        .sources
        .load("fib.hk", FIB.as_bytes().to_vec())
        .unwrap();

    let error = Staged::read(&mut session.interp, &mut session.sources, &text).unwrap_err();

    assert_eq!(
        error.display(&session.sources).to_string(),
        "staged:2:10: error: source file `fib.hk` must be loaded exactly once\n"
    );
}

#[test]
fn staged_text_without_its_version_first_is_refused() {
    let cases = [
        (
            FIB_STAGED.replacen("[:version 1]\n", "", 1),
            "1:1: error: expected `[:version 1]` first",
        ),
        (
            FIB_STAGED.replacen("[:version 1]", "[:version 2]", 1),
            "1:11: error: staged text of version 2, where this hkc reads version 1",
        ),
        (
            FIB_STAGED.replacen("[:version 1]\n", "[:version 1]\n[:version 1]\n", 1),
            "2:1: error: expected record of staged graph",
        ),
        (String::new(), "1:1: error: expected `[:version 1]` first"),
    ];

    for (text, expected) in cases {
        let mut session = Session::new(&[("fib.hk", FIB)]);

        let error = Staged::read(&mut session.interp, &mut session.sources, &text).unwrap_err();

        assert_eq!(
            error.display(&session.sources).to_string(),
            format!("staged:{expected}\n"),
            "{text}"
        );
    }
}

#[test]
fn malformed_staged_text_is_refused_where_it_breaks() {
    let cases = [
        (
            "[0 1] [0 300",
            "[0 2] [0 300",
            "9:30: error: expected node of its table read before it",
        ),
        (
            "[1 (c 1)]",
            "[1 (c 2)]",
            "10:59: error: expected index of constant",
        ),
        (
            "bit 0 (cadence 1 10",
            "bit 1 (cadence 1 10",
            "4:14: error: expected index of record in the text",
        ),
        (
            "(marked 1)",
            "(marked 2)",
            "11:33: error: expected index of column",
        ),
        (
            "(cadence 1 10 0",
            "(cadence 0 10 0",
            "4:16: error: expected well-formed column shape",
        ),
        (
            "10 0 [1]",
            "10 0 [2]",
            "4:33: error: expected value its type holds",
        ),
        (
            "[:loop [0 3]",
            "[:loop [0 4]",
            "10:8: error: expected nodes of its table",
        ),
        (
            "[0 3] nil",
            "[0 3] 0",
            "10:14: error: expected loop of its table read before it",
        ),
        (
            "3 [0 316 327] 0]",
            "3 [0 316 327] 0]\n[:results []]\n[:results []]",
            "13:1: error: expected one results record per table",
        ),
    ];

    for (from, to, expected) in cases {
        let mut session = Session::new(&[("fib.hk", FIB)]);
        let text = FIB_STAGED.replacen(from, to, 1);

        let error = Staged::read(&mut session.interp, &mut session.sources, &text).unwrap_err();

        assert_eq!(
            error.display(&session.sources).to_string(),
            format!("staged:{expected}\n"),
            "{to}"
        );
    }
}

#[test]
fn fixed_assertion_false_on_later_row_is_refused() {
    assert_eq!(
        staged_text(
            "(defcircuit c [^:secret ^u32 x]\n\
               (loop [i 0, ^u32 a x]\n\
                 (if (< i 3)\n\
                   (do (assert (< i 2)) (recur (inc i) (+% a 1)))\n\
                   (publish a))))"
        ),
        "test.hk:4:5: error: assertion of fixed value fails at compile time\n"
    );
}

#[test]
fn fixed_assertion_is_decided_only_where_its_guards_hold() {
    let text = staged_text(
        "(defcircuit c [^:secret ^u32 x]\n\
           (loop [i 0, ^u32 a x]\n\
             (let [ok (<= i 2)]\n\
               (if (< i 3)\n\
                 (do (assert ok) (recur (inc i) (+% a 1)))\n\
                 (publish a)))))",
    );

    assert!(text.starts_with("[:version 1]\n[:files "), "{text}");
}

#[test]
fn zero_result_call_from_table_function_reads_back() {
    let mut session = Session::new(&[]);
    session.load(
        "test.hk",
        "(defn ^:table g [^u32 x ^u32 y] (assert (= x y)) nil)\n\
         (defn ^:table f [^u32 x] (g x (+% x 1)) (+% x 2))\n\
         (defcircuit c [^:secret ^u32 x] (publish (f x)))",
    );

    let text = session.stage("c", &[]);

    assert!(text.contains(" 0] nil :every "), "{text}");

    session.reads_back("c", &[]);
}

#[test]
fn checked_op_in_fixed_arm_stages_its_guard_and_reads_back() {
    let mut session = Session::new(&[]);
    session.load(
        "test.hk",
        "(defcircuit c [^:secret ^u8 x]\n\
           (loop [i 0, ^u8 a x]\n\
             (if (< i 3)\n\
               (recur (inc i) (- a 1))\n\
               (publish a))))",
    );

    let text = session.stage("c", &[]);
    assert!(text.contains("[:guard 2 (marked 0)]\n"), "{text}");

    session.reads_back("c", &[]);
}

#[test]
fn unroll_off_trip_refused() {
    assert_eq!(
        staged_text(
            "(defcircuit c [^:secret ^u32 x]\n\
               (loop ^{:unroll 3} [i 0, ^u32 a x] (if (< i 4) (recur (inc i) (+% a 1)) (publish a))))"
        ),
        "test.hk:2:1: error: loop unrolled by 3 runs a trip count that is no multiple of 3\n"
    );
}

#[test]
fn strided_read_takes_tape() {
    let text = staged_text(
        "(defcircuit c [^:secret ^[u32 6] xs]\n\
           (loop [i 0, ^u32 a 0] (if (< i 2) (recur (inc i) (+% a (nth xs (+ (* 3 i) 1)))) (publish a))))",
    );

    // Node 5 follows four unread inputs and the state, and reads slots 1 and 4
    assert!(text.contains("[:tape 5 0 1 3 2]\n"), "{text}");
    assert!(!text.contains(" gather "), "{text}");
}

#[test]
fn offset_read_takes_tape() {
    let text = staged_text(
        "(defcircuit c [^:secret ^[u32 4] xs]\n\
           (loop [i 0, ^u32 a 0] (if (< i 3) (recur (inc i) (+% a (nth xs (+ i 1)))) (publish a))))",
    );

    // Node 2 follows one unread input and the state, and reads slots 1 to 3
    assert!(text.contains("[:tape 2 0 1 1 3]\n"), "{text}");
}

#[test]
fn published_input_keeps_elements() {
    let text = staged_text(
        "(defcircuit c [^:secret ^[u32 4] xs]\n\
           (publish xs)\n\
           (loop [i 0, ^u32 a 0] (if (< i 4) (recur (inc i) (+% a (nth xs i))) (publish a))))",
    );

    assert!(text.contains(" stream u32 :witness [0 1 2 3] "), "{text}");
    assert!(!text.contains("[:tape "), "{text}");
}

#[test]
fn inner_stream_keeps_elements() {
    let text = staged_text(
        "(defcircuit c [^:secret ^[u32 3] xs]\n\
           (loop [i 0, ^u32 a 0]\n\
             (if (< i 2)\n\
               (recur (inc i) (loop [j 0, ^u32 b a] (if (< j 2) (recur (inc j) (+% b (nth xs j))) b)))\n\
               (publish a))))",
    );

    assert!(text.contains(" stream u32 :witness [0 1 2] "), "{text}");
    assert!(!text.contains("[:tape "), "{text}");
}

#[test]
fn input_on_skipped_pass_stages_as_zero() {
    let text = staged_text(
        "(defcircuit c [^:secret ^u32 a ^:secret ^u32 b ^:secret ^u32 x]\n\
           (loop [i 0, ^u32 m 0]\n\
             (if (< i 5)\n\
               (recur (inc i) (if (< i 3) (+% m (nth [x a b a (+% b 1)] i)) (+% m m)))\n\
               (publish m))))",
    );

    assert!(
        text.contains(" stream u32 :witness [2 0 1 (c 1) 6] "),
        "{text}"
    );
}

#[test]
fn outer_test_guards_checks_inside_loop() {
    let text = staged_text(
        "(defcircuit c [^:secret ^u8 x ^:secret ^u8 y]\n\
           (loop [i 0, ^u8 a x]\n\
             (if (< i 2)\n\
               (recur (inc i)\n\
                 (let [first (< i 1)]\n\
                   (loop [j 0, ^u8 b a] (if (< j 3) (recur (inc j) (if first (+ b y) b)) b))))\n\
               (publish a))))",
    );

    // Three passes of the inner loop's first run, none of its second
    assert!(
        text.contains("[:column bit 1 (cadence 1 3 0 [1])]\n"),
        "{text}"
    );
    assert!(text.contains("[:guard 7 (marked 4)]\n"), "{text}");
}

#[test]
fn false_outer_test_marks_no_pass() {
    let text = staged_text(
        "(defcircuit c [^:secret ^[u32 4] xs ^:secret ^u32 x]\n\
           (let [n (loop [i (as u32 0), ^u32 a x] (if (< i 3) (recur (inc i) a) i))\n\
                 off (< n 3)]\n\
             (loop [j 0, ^u32 b x]\n\
               (if (< j 4)\n\
                 (do (when off (when (< j 2) (assert= (nth xs j) x))) (recur (inc j) (+% b b)))\n\
                 (publish b)))))",
    );

    assert!(text.contains("[:guard 3 :never]\n"), "{text}");
}

#[test]
fn square_index_streams() {
    let text = staged_text(
        "(defcircuit c [^:secret ^[u32 9] xs]\n\
           (loop [i 0, ^u32 a 0] (if (< i 3) (recur (inc i) (+% a (nth xs (* i i)))) (publish a))))",
    );

    assert!(text.contains(" stream u32 :witness [0 1 4] "), "{text}");
    assert!(!text.contains("[:tape "), "{text}");
}

#[test]
fn backward_read_takes_tape() {
    let text = staged_text(
        "(defcircuit c [^:secret ^[u32 4] xs]\n\
           (loop [i 0, ^u32 a 0] (if (< i 4) (recur (inc i) (+% a (nth xs (- 3 i)))) (publish a))))",
    );

    // Node 1 follows the state and reads slots 3, 2, 1 and 0
    assert!(text.contains("[:tape 1 0 3 -1 4]\n"), "{text}");
}

#[test]
fn lagging_read_takes_tape() {
    let text = staged_text(
        "(defcircuit c [^:secret ^[u32 4] xs]\n\
           (loop [i 0, ^u32 a 0]\n\
             (if (< i 4) (recur (inc i) (+% a (if (> i 0) (nth xs (- i 1)) (as u32 0)))) (publish a))))",
    );

    // Node 3 reads slots 0 to 2 from iteration 1 on
    assert!(text.contains("[:tape 3 1 0 1 3]\n"), "{text}");
}

#[test]
fn table_read_streams() {
    let text = staged_text(
        "(def PERM [2 0 3 1])\n\
         (defcircuit c [^:secret ^[u32 4] xs]\n\
           (loop [i 0, ^u32 a 0] (if (< i 4) (recur (inc i) (+% (+% a a) (nth xs (nth PERM i)))) (publish a))))",
    );

    assert!(text.contains(" stream u32 :witness [2 0 3 1] "), "{text}");
}

#[test]
fn wrapped_read_streams() {
    let text = staged_text(
        "(defcircuit c [^:secret ^[u32 3] xs]\n\
           (loop [i 0, ^u32 a 0] (if (< i 6) (recur (inc i) (+% (+% a a) (nth xs (mod i 3)))) (publish a))))",
    );

    assert!(
        text.contains(" stream u32 :witness [0 1 2 0 1 2] "),
        "{text}"
    );
}

#[test]
fn holed_read_streams() {
    let text = staged_text(
        "(defcircuit c [^:secret ^[u32 4] xs]\n\
           (loop [i 0, ^u32 a 0]\n\
             (if (< i 3) (recur (inc i) (+% a (if (= (mod i 2) 0) (nth xs (+ i 0)) (as u32 0)))) (publish a))))",
    );

    // Iteration 1 reads no item, and its place holds constant 0, a zero of u32
    assert!(text.contains(" stream u32 :witness [0 (c 0) 2] "), "{text}");
}

#[test]
fn run_dependent_index_gathers() {
    let text = staged_text(
        "(defcircuit c [^:secret ^[u32 4] xs]\n\
           (loop [i (as u8 0), ^u32 a 0]\n\
             (if (< i 2)\n\
               (recur (inc i) (loop [j (as u8 0), ^u32 b a] (if (< j 2) (recur (inc j) (+% b (nth xs (as u8 (+ i j))))) b)))\n\
               (publish a))))",
    );

    assert!(text.contains(" gather u32 "), "{text}");
}

#[test]
fn index_past_items_reads_none() {
    let text = staged_text(
        "(defcircuit c [^:secret ^[u32 4] xs]\n\
           (loop [i 0, ^u32 a 0]\n\
             (if (< i 3) (let [k (* i 10)] (recur (inc i) (+% a (if (= i 0) (nth xs k) (as u32 0))))) (publish a))))",
    );

    // k runs 0, 10, 20, and only iteration 0 names one of the four items
    assert!(text.contains("[:tape 5 0 0 1 1]\n"), "{text}");
}

#[test]
fn malformed_tape_is_refused() {
    let source = "(defcircuit c [^:secret ^[u32 6] xs]\n\
                    (loop [i 0, ^u32 a 0]\n\
                      (if (< i 2)\n\
                        (recur (inc i) (+% a (+% (nth xs (* 3 i)) (+% (nth xs (+ (* 3 i) 1)) (nth xs (+ (* 3 i) 2))))))\n\
                        (publish a))))";

    let cases = [
        (
            "[:tape 1 0 0 3 2]",
            "[:tape 0 0 0 3 2]",
            "19:8: error: expected stream of no element nodes",
        ),
        (
            "[:tape 2 0 1 3 2]\n[:tape 3 0 2 3 2]",
            "[:tape 3 0 2 3 2]\n[:tape 2 0 1 3 2]",
            "21:8: error: expected node past the last strided one",
        ),
        (
            "[:tape 1 0 0 3 2]",
            "[:tape 1 0 0 0 2]",
            "19:1: error: expected tape of one slot or more, one apart or more",
        ),
        (
            "[:tape 1 0 0 3 2]",
            "[:tape 1 0 0 3 0]",
            "19:1: error: expected tape of one slot or more, one apart or more",
        ),
    ];

    for (from, to, expected) in cases {
        let mut session = Session::new(&[]);
        session.load("test.hk", source);

        let text = session.stage("c", &[]).replacen(from, to, 1);
        let error = Staged::read(&mut session.interp, &mut session.sources, &text).unwrap_err();

        assert_eq!(
            error.display(&session.sources).to_string(),
            format!("staged:{expected}\n"),
            "{to}"
        );
    }
}

#[test]
fn reads_record_refused() {
    let source = "(defcircuit c [^:secret ^u32 x]\n\
                    (loop [i 0, ^u32 a x]\n\
                      (if (< i 2)\n\
                        (recur (inc i)\n\
                          (loop [j 0, ^u32 b a]\n\
                            (if (< j 1)\n\
                              (recur (inc j) (+% b (nth [(as u32 5) (as u32 6) (as u32 7) (as u32 8)] j)))\n\
                              (if (< j 3)\n\
                                (recur (inc j) (bit-xor b (nth [(as u32 9) (as u32 10) (as u32 11) (as u32 12)] j)))\n\
                                (+% b (nth [(as u32 5) (as u32 6) (as u32 7) (as u32 8)] j))))))\n\
                        (publish a))))";

    // Column 0 of the inner loop reads on the rows bit column 4 of that
    // loop marks; column 1 holds a word, column 2 a bit of the outer loop.
    for to in [":every", "(marked 1)", "(marked 2)"] {
        let mut session = Session::new(&[]);
        session.load("test.hk", source);

        let text = session.stage("c", &[]).replacen(
            "[:reads 0 (marked 4)]",
            &format!("[:reads 0 {to}]"),
            1,
        );
        let error = Staged::read(&mut session.interp, &mut session.sources, &text).unwrap_err();

        assert_eq!(
            error.display(&session.sources).to_string(),
            "staged:11:11: error: expected `:never` or `(marked k)` of bit column in its loop\n",
            "{to}"
        );
    }
}
