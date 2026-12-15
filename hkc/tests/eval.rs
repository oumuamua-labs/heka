// SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
// SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
// SPDX-License-Identifier: MIT OR Apache-2.0

use std::{panic, thread};

use hekate_math::{Block8, Block16, Block32, Block64, Block128, Block256, TowerField};
use hkc::eval::value::Value;
use hkc::eval::{Interpreter, Limits, RunError};
use hkc::source::SourceMap;
use hkc::syntax::forest::MAX_DEPTH;
use proptest::prelude::*;

const FIB: &str = include_str!("programs/app/fib.hk");
const ITYPE: &str = include_str!("programs/lib/itype.hk");

const TOWERS: [(&str, u32); 5] = [
    ("gf8", 8),
    ("gf16", 16),
    ("gf32", 32),
    ("gf64", 64),
    ("gf128", 128),
];

struct Session {
    sources: SourceMap,
    interp: Interpreter,
}

impl Session {
    fn new(limits: Limits) -> Self {
        Self {
            sources: SourceMap::default(),
            interp: Interpreter::new(limits).unwrap(),
        }
    }

    fn load(&mut self, text: &str) -> Result<Value, String> {
        let file = self
            .sources
            .load("test.hk", text.as_bytes().to_vec())
            .unwrap();

        self.interp
            .load(&self.sources, file)
            .map_err(|diagnostic| diagnostic.display(&self.sources).to_string())
    }
}

fn outcome(source: &str) -> String {
    let mut session = Session::new(Limits::default());

    match session.load(source) {
        Ok(value) => session.interp.print(&value).unwrap(),
        Err(rendered) => rendered,
    }
}

fn check(cases: &[(&str, &str)]) {
    let failures: Vec<String> = cases
        .iter()
        .filter_map(|&(source, expected)| {
            let got = outcome(source);

            (got != expected).then(|| format!("{source}\n    want: {expected}\n    got:  {got}"))
        })
        .collect();

    assert!(failures.is_empty(), "\n{}", failures.join("\n"));
}

fn mask(bits: u32) -> u128 {
    match bits {
        128 => u128::MAX,
        _ => (1 << bits) - 1,
    }
}

fn elements(name: &str, values: &[u128]) -> String {
    let items: Vec<String> = values
        .iter()
        .map(|value| format!("(as {name} {value})"))
        .collect();

    format!("[{}]", items.join(" "))
}

fn tower_product(bits: u32, a: u128, b: u128) -> u128 {
    match bits {
        8 => u128::from((Block8::from(a) * Block8::from(b)).0),
        16 => u128::from((Block16::from(a) * Block16::from(b)).0),
        32 => u128::from((Block32::from(a) * Block32::from(b)).0),
        64 => u128::from((Block64::from(a) * Block64::from(b)).0),
        _ => (Block128::from(a) * Block128::from(b)).0,
    }
}

fn tower_inverse(bits: u32, a: u128) -> u128 {
    match bits {
        8 => u128::from(Block8::from(a).invert().0),
        16 => u128::from(Block16::from(a).invert().0),
        32 => u128::from(Block32::from(a).invert().0),
        64 => u128::from(Block64::from(a).invert().0),
        _ => Block128::from(a).invert().0,
    }
}

fn gf256(coordinates: [u128; 2]) -> String {
    match coordinates {
        [low, 0] => format!("(as gf256 0x{low:x})"),
        [low, high] => format!("(as gf256 [(as gf128 0x{low:x}) (as gf128 0x{high:x})])"),
    }
}

fn wrapping_fib(n: u32) -> u32 {
    let (mut a, mut b) = (0u32, 1u32);
    for _ in 0..n {
        (a, b) = (b, a.wrapping_add(b));
    }

    b
}

/// Runs `task` on a thread with the 2 MiB stack a spawned thread
/// gets by default: nesting must cost heap, never native frames.
fn on_small_stack<T: Send + 'static>(task: impl FnOnce() -> T + Send + 'static) -> T {
    thread::Builder::new()
        .stack_size(2 << 20)
        .spawn(task)
        .unwrap()
        .join()
        .unwrap_or_else(|payload| panic::resume_unwind(payload))
}

fn check_on_small_stack(cases: Vec<(String, String)>) {
    on_small_stack(move || {
        let cases: Vec<(&str, &str)> = cases
            .iter()
            .map(|(source, expected)| (source.as_str(), expected.as_str()))
            .collect();

        check(&cases);
    });
}

fn nest(open: &str, close: &str, levels: usize) -> String {
    format!(
        "(def xs [1]) (def probe {}0{}) 0",
        open.repeat(levels),
        close.repeat(levels)
    )
}

fn limited(limits: Limits, source: &str) -> String {
    let mut session = Session::new(limits);

    match session.load(source) {
        Ok(value) => session.interp.print(&value).unwrap(),
        Err(rendered) => rendered,
    }
}

#[test]
fn static_integers_are_exact() {
    check(&[
        ("(+ 1 2)", "3"),
        ("(+)", "0"),
        ("(- 5)", "-5"),
        ("(* 2 3 4)", "24"),
        ("(quot -7 2)", "-3"),
        ("(rem -7 2)", "-1"),
        ("(mod -7 2)", "1"),
        ("(mod 7 -2)", "-1"),
        ("(max 3 -9 7)", "7"),
        ("(inc 0xffffffffffffffff)", "18446744073709551616"),
        ("(shl 1 100)", "1267650600228229401496703205376"),
        (
            "(* 0xffffffffffffffffffffffffffffffff 2)",
            "test.hk:1:1: error: `*` leaves the static range of +-(2^128 - 1)\n",
        ),
        ("(quot 1 0)", "test.hk:1:1: error: division by zero\n"),
    ]);
}

#[test]
fn words_wrap_at_their_width() {
    check(&[
        ("(+% (as u32 0xffffffff) 1)", "(as u32 0)"),
        ("(-% (as u8 0) 1)", "(as u8 255)"),
        ("(*% (as u16 300) 300)", "(as u16 24464)"),
        ("(-% (as u8 5))", "(as u8 251)"),
        ("(+% (as (u 3) 7) 1)", "(as (u 3) 0)"),
        ("(quot (as u8 200) 7)", "(as u8 28)"),
        ("(rem (as u8 200) 7)", "(as u8 4)"),
        ("(max (as u8 3) 9)", "(as u8 9)"),
        ("(< (as u8 200) 255)", "true"),
        ("(= (as u32 7) 7)", "true"),
        ("(= [1 (as u8 2)] (list 1 2))", "true"),
        ("(not= 1 2)", "true"),
        (
            "(loop [i 0 ^u8 a 0 ^u8 b 1] (if (< i 20) (recur (inc i) b (+% a b)) b))",
            "(as u8 194)",
        ),
        (
            "(+ (as u32 1) (as u64 1))",
            "test.hk:1:1: error: expected u32, got u64\n",
        ),
        (
            "(+ (as u8 1) 300)",
            "test.hk:1:1: error: 300 does not fit u8\n",
        ),
        (
            "(< (as u8 1) -1)",
            "test.hk:1:1: error: -1 does not fit u8\n",
        ),
        (
            "(as u8 (as u64 7))",
            "test.hk:1:1: error: u64 does not fit u8: take its bits with `slice`\n",
        ),
    ]);
}

#[test]
fn fields_add_by_xor_and_multiply_flat() {
    check(&[
        ("(+ (as gf8 3) (as gf8 5))", "(as gf8 0x6)"),
        ("(- (as gf16 9))", "(as gf16 0x9)"),
        ("(* (as gf8 1) (as gf8 0xc5))", "(as gf8 0xc5)"),
        ("(* (as gf64 12345) (inv (as gf64 12345)))", "(as gf64 0x1)"),
        ("(/ (as gf32 6) (as gf32 6))", "(as gf32 0x1)"),
        ("(+ (as gf8 2) true)", "(as gf8 0x3)"),
        ("(* (as gf8 0x53) false)", "(as gf8 0x0)"),
        ("(as gf128 (as gf8 0x53))", "(as gf128 0x53)"),
        ("(as gf8 true)", "(as gf8 0x1)"),
        ("(as gf8 256)", "test.hk:1:1: error: 256 does not fit gf8\n"),
        (
            "(+ (as gf8 1) (as gf16 1))",
            "test.hk:1:1: error: expected gf8, got gf16\n",
        ),
        (
            "(< (as gf8 1) (as gf8 2))",
            "test.hk:1:1: error: `<` takes integers or words, got gf8\n",
        ),
        ("(inv (as gf8 0))", "test.hk:1:1: error: division by zero\n"),
        (
            "(as gf8 (as gf16 1))",
            "test.hk:1:1: error: gf16 does not fit gf8: take its bits with `slice`\n",
        ),
    ]);
}

#[test]
fn gf256_forms() {
    check(&[
        ("(as gf256 5)", "(as gf256 0x5)"),
        ("(as gf256 (as gf128 0x53))", "(as gf256 0x53)"),
        (
            "(as gf256 [(as gf128 0x1) (as gf128 0x2)])",
            "(as gf256 [(as gf128 0x1) (as gf128 0x2)])",
        ),
        ("(bit (as gf256 [(as gf128 0) (as gf128 1)]) 128)", "true"),
        ("(count (bits (as gf256 1)))", "256"),
        (
            "(let [x (as gf256 [(as gf128 7) (as gf128 9)])] (* x (inv x)))",
            "(as gf256 0x1)",
        ),
        (
            "(as gf128 (as gf256 1))",
            "test.hk:1:1: error: gf256 does not fit gf128: take its bits with `slice`, \
             64 at a time, and join them with `as`\n",
        ),
    ]);
}

#[test]
fn bit_ops_reindex_and_combine_bits() {
    check(&[
        ("(xor (as u8 0xf0) 0x0f)", "(as u8 255)"),
        ("(and (as u8 0xf0) 0x3c)", "(as u8 48)"),
        ("(or 1 2)", "3"),
        ("(bit-or 1 2)", "3"),
        ("(bit-and 6 3)", "2"),
        ("(bit-xor 6 3)", "5"),
        ("(not (as u8 0))", "(as u8 255)"),
        ("(not nil)", "true"),
        (
            "(not 0)",
            "test.hk:1:1: error: number in a condition must be a bit, got static integer\n",
        ),
        ("(xor true true)", "false"),
        ("(and true false)", "false"),
        ("(shl (as u8 0xff) 4)", "(as u8 240)"),
        ("(shr (as u8 0xff) 4)", "(as u8 15)"),
        ("(shl (as u8 1) 8)", "(as u8 0)"),
        ("(bit-shift-left 3 2)", "12"),
        ("(bit-shift-right 256 4)", "16"),
        ("(rotr (as u32 1) 1)", "(as u32 2147483648)"),
        ("(rotl (as u8 0x81) 1)", "(as u8 3)"),
        ("(rotl (as u64 1) 64)", "(as u64 1)"),
        ("(rotr (as (u 3) 1) 1)", "(as (u 3) 4)"),
        ("(bit (as u8 5) 2)", "true"),
        ("(bit (as u8 5) 1)", "false"),
        ("(bit 5 0)", "true"),
        ("(bit (as gf8 0x80) 7)", "true"),
        ("(bits (as (u 3) 5))", "[true false true]"),
        (
            "(slice (as u64 0x1234567890abcdef) 0 32)",
            "(as u32 2427178479)",
        ),
        (
            "(slice (as u64 0x1234567890abcdef) 32 64)",
            "(as u32 305419896)",
        ),
        ("(slice [(as u8 1) (as u8 2)] 4 12)", "(as u8 32)"),
        ("(concat (as u8 1) (as u8 2))", "(as u16 513)"),
        (
            "(concat (as u64 1) (as u8 1))",
            "test.hk:1:1: error: word has 1 to 64 bits\n",
        ),
        ("(words (as u64 0x100000002))", "[(as u32 2) (as u32 1)]"),
        (
            "(rotl 5 1)",
            "test.hk:1:1: error: `rotl` takes word, got static integer\n",
        ),
        (
            "(and -1 1)",
            "test.hk:1:1: error: `and` takes static integers from 0 up\n",
        ),
        (
            "(bit (as u8 1) 8)",
            "test.hk:1:1: error: index 8 is past the end of 8 items\n",
        ),
    ]);
}

#[test]
fn types_coerce_at_binding_names() {
    check(&[
        ("u32", "u32"),
        ("(u 7)", "(u 7)"),
        ("(let [^[u8 2] xs [1 2]] xs)", "[(as u8 1) (as u8 2)]"),
        ("(defn f [^u8 x] x) (f 7)", "(as u8 7)"),
        ("(def ^u16 x 5) x", "(as u16 5)"),
        (
            "(defstruct P {:x u8 :y u8}) (as P {:x 1 :y 2})",
            "(as user/P {:x (as u8 1) :y (as u8 2)})",
        ),
        (
            "(defstruct P {:x u8 :y u8}) (:y (as P {:x 1 :y 2}))",
            "(as u8 2)",
        ),
        (
            "(defstruct P {:x u8 :y u8}) (as u16 (as P {:x 1 :y 2}))",
            "(as u16 513)",
        ),
        (
            "(defstruct P {:x u8 :y u8}) (assoc (as P {:x 1 :y 2}) :x 7)",
            "(as user/P {:x (as u8 7) :y (as u8 2)})",
        ),
        (
            "(defstruct V [n] {:xs [u8 n]}) (as (V 2) {:xs [1 2]})",
            "(as (user/V 2) {:xs [(as u8 1) (as u8 2)]})",
        ),
        (
            "(defstruct P {:x u8}) (let [^P p {:x 3}] (:x p))",
            "(as u8 3)",
        ),
        (
            "(let [^[u8 2] xs [1 2 3]] xs)",
            "test.hk:1:18: error: expected 2 items, got 3\n",
        ),
        (
            "(defstruct P {:x u8}) (as P {:y 1})",
            "test.hk:1:23: error: struct has no field :y\n",
        ),
        (
            "(defstruct P {:x u8 :y u8}) (as P {:x 1})",
            "test.hk:1:29: error: record needs the field :y\n",
        ),
    ]);
}

#[test]
fn core_forms_evaluate() {
    check(&[
        ("(def x 5) x", "5"),
        ("(defn f [x] (* x 2)) (f 21)", "42"),
        ("(defn f \"doubles\" [x] (* x 2)) (f 4)", "8"),
        ("(defn- f [x] x) (f 1)", "1"),
        ("(let [x 1 f (fn [y] (+ x y))] (f 2))", "3"),
        (
            "((fn fact [n] (if (< n 2) 1 (* n (fact (dec n))))) 10)",
            "3628800",
        ),
        ("(#(+ % %2) 1 2)", "3"),
        ("(#(apply + %&) 1 2 3)", "6"),
        ("((fn [& xs] xs))", "nil"),
        (
            "(loop [i 0 acc 0] (if (< i 5) (recur (inc i) (+ acc i)) acc))",
            "10",
        ),
        (
            "(defn down [n] (if (= n 0) :done (recur (dec n)))) (down 3)",
            ":done",
        ),
        ("(if nil 1 2)", "2"),
        ("(if false 1)", "nil"),
        ("(if false 1 2)", "2"),
        ("(do 1 2 3)", "3"),
        ("(when true 1 2)", "2"),
        ("(when-not true 1)", "nil"),
        ("(if-not false 1 2)", "1"),
        ("(cond false 1 nil 2 :else 3)", "3"),
        ("(cond false 1)", "nil"),
        ("(case 2 1 :one 2 :two :many)", ":two"),
        ("(case 9 1 :one :many)", ":many"),
        ("(case 'b (a b) :ab :other)", ":ab"),
        ("(case (as u8 3) 3 :three :other)", ":three"),
        (
            "(for [x (range 3) y (range 2) :when (= x y)] [x y])",
            "([0 0] [1 1])",
        ),
        ("(for [x (range 5) :while (< x 2)] x)", "(0 1)"),
        ("(for [x [1 2] :let [y (* x 10)]] y)", "(10 20)"),
        ("(-> 1 inc (* 10))", "20"),
        ("(->> [1 2 3] (map inc) (reduce +))", "9"),
        ("(comment anything (here))", "nil"),
        ("'(a b)", "(a b)"),
        ("(quote x)", "x"),
        ("(ns a.b) (def x 1) a.b/x", "1"),
        (
            "(defn f [x] (inc x)) (def inc dec) [(f 1) (inc 1)]",
            "[2 0]",
        ),
        ("(def x 1) (defn f [] (+ x 1)) (def x 2) (f)", "3"),
    ]);
}

#[test]
fn destructuring_follows_clojure() {
    check(&[
        (
            "(let [[a b & r :as all] [1 2 3 4]] [a b r all])",
            "[1 2 (3 4) [1 2 3 4]]",
        ),
        ("(let [[a b] [1]] [a b])", "[1 nil]"),
        ("(let [[a & r] nil] [a r])", "[nil nil]"),
        ("(let [[x [y]] [1 [2]]] (+ x y))", "3"),
        (
            "(let [{:keys [a b] :or {b 5} :as m} {:a 1}] [a b m])",
            "[1 5 {:a 1}]",
        ),
        ("(let [{x :x} {:x 3}] x)", "3"),
        ("(let [{a 1} [10 20]] a)", "20"),
        (
            "(defn f [[a b] {:keys [c]}] [a b c]) (f [1 2] {:c 3})",
            "[1 2 3]",
        ),
        ("(reduce (fn [acc [k v]] (+ acc v)) 0 {:a 1 :b 2})", "3"),
    ]);
}

#[test]
fn sequence_library_behaves_as_clojure() {
    check(&[
        ("(seq [])", "nil"),
        ("(seq [1 2])", "(1 2)"),
        ("(seq {:a 1})", "([:a 1])"),
        ("(first [])", "nil"),
        ("(second [1 2])", "2"),
        ("(rest [1])", "()"),
        ("(next [1])", "nil"),
        ("(last [1 2 3])", "3"),
        ("(butlast [1 2 3])", "(1 2)"),
        ("(nth [1 2] 1)", "2"),
        ("(nth [1 2] 5 :none)", ":none"),
        ("(count {:a 1 :b 2})", "2"),
        ("(count \"héllo\")", "5"),
        ("(empty? [])", "true"),
        ("(cons 0 [1 2])", "(0 1 2)"),
        ("(conj [1] 2 3)", "[1 2 3]"),
        ("(conj '(1) 2 3)", "(3 2 1)"),
        ("(conj nil 1)", "(1)"),
        ("(concat [1] '(2) nil [3])", "(1 2 3)"),
        ("(list 1 2)", "(1 2)"),
        ("(vector 1 2)", "[1 2]"),
        ("(vec '(1 2))", "[1 2]"),
        ("(into [] '(1 2))", "[1 2]"),
        ("(into '() [1 2])", "(2 1)"),
        ("(map + [1 2] [10 20 30])", "(11 22)"),
        ("(mapv inc [1 2])", "[2 3]"),
        ("(map-indexed vector [:a :b])", "([0 :a] [1 :b])"),
        ("(mapcat reverse [[1 2] [3]])", "(2 1 3)"),
        ("(filter #(= 1 (mod % 2)) (range 6))", "(1 3 5)"),
        ("(filterv #(< % 2) [0 1 2])", "[0 1]"),
        ("(remove #(< % 2) [0 1 2])", "(2)"),
        ("(reduce + (range 5))", "10"),
        ("(reduce + 100 [1 2])", "103"),
        ("(reduce + [])", "0"),
        ("(reduce + [5])", "5"),
        ("(range 3)", "(0 1 2)"),
        ("(range 1 7 2)", "(1 3 5)"),
        ("(range 5 0 -2)", "(5 3 1)"),
        ("(range 2 2 0)", "()"),
        ("(repeat 3 :x)", "(:x :x :x)"),
        ("(take 2 (range 10))", "(0 1)"),
        ("(take 5 [1])", "(1)"),
        ("(drop 8 (range 10))", "(8 9)"),
        ("(take-while #(< % 3) (range 10))", "(0 1 2)"),
        ("(drop-while #(< % 8) (range 10))", "(8 9)"),
        ("(reverse [1 2 3])", "(3 2 1)"),
        ("(partition 2 [1 2 3 4 5])", "((1 2) (3 4))"),
        ("(partition 2 1 [1 2 3])", "((1 2) (2 3))"),
        ("(partition 2 2 [:p] [1 2 3])", "((1 2) (3 :p))"),
        ("(interleave [1 2] [:a :b :c])", "(1 :a 2 :b)"),
        ("(apply + 1 2 [3 4])", "10"),
        ("(every? #(< % 3) [1 2])", "true"),
        ("(every? #(< % 3) [])", "true"),
        ("(some #(when (> % 1) [%]) [1 2 3])", "[2]"),
        ("(some #(> % 5) [1 2])", "nil"),
        ("(identity 4)", "4"),
        ("((comp inc inc) 1)", "3"),
        ("((comp) 5)", "5"),
        ("((comp str inc) 1)", "\"2\""),
        ("((partial + 1) 2)", "3"),
        ("((constantly 7) 1 2)", "7"),
        (
            "(range)",
            "test.hk:1:1: error: `range` with no bound is an endless sequence\n",
        ),
        (
            "(repeat :x)",
            "test.hk:1:1: error: `repeat` with no bound is an endless sequence\n",
        ),
        (
            "(nth [1] 3)",
            "test.hk:1:1: error: index 3 is past the end of 1 item\n",
        ),
    ]);
}

#[test]
fn maps_and_sets_keep_insertion_order() {
    check(&[
        ("(:a {:a 1})", "1"),
        ("({:a 1} :b 2)", "2"),
        ("(get [10 20] 1)", "20"),
        ("(#{:a} :a)", ":a"),
        ("(get {:a 1} :b 2)", "2"),
        ("(get-in {:a {:b 3}} [:a :b])", "3"),
        ("(get-in {:a 1} [:x :y] :none)", ":none"),
        ("(assoc {:a 1} :b 2 :a 3)", "{:a 3 :b 2}"),
        ("(assoc [1 2] 2 3)", "[1 2 3]"),
        ("(assoc nil :a 1)", "{:a 1}"),
        ("(assoc-in {} [:a :b] 1)", "{:a {:b 1}}"),
        ("(update {:a 1} :a + 10)", "{:a 11}"),
        ("(update [1 2] 0 inc)", "[2 2]"),
        ("(update-in {:a {:b 1}} [:a :b] inc)", "{:a {:b 2}}"),
        ("(dissoc {:a 1 :b 2} :a)", "{:b 2}"),
        ("(keys {:a 1 :b 2})", "(:a :b)"),
        ("(vals {})", "nil"),
        ("(merge {:a 1} nil {:b 2} {:a 3})", "{:a 3 :b 2}"),
        ("(merge)", "nil"),
        ("(contains? [1 2] 1)", "true"),
        ("(contains? {:a nil} :a)", "true"),
        ("(contains? #{1} 2)", "false"),
        ("(zipmap [:b :a] [1 2])", "{:b 1 :a 2}"),
        ("(into {} [[:a 1] [:b 2]])", "{:a 1 :b 2}"),
        ("(conj {:a 1} [:b 2])", "{:a 1 :b 2}"),
        ("(hash-map :a 1 :a 2)", "{:a 2}"),
        ("(hash-set 1 2 1)", "#{1 2}"),
        ("(set [3 1 3])", "#{3 1}"),
        ("(into #{} [1 1 2])", "#{1 2}"),
        ("(conj #{1} 1 2)", "#{1 2}"),
    ]);
}

#[test]
fn macros_expand_before_evaluation() {
    check(&[
        (
            "(defmacro unless [t & body] `(if ~t nil (do ~@body))) (unless false 1 2)",
            "2",
        ),
        ("(defmacro m [x] `(+ ~x 1)) (m 2)", "3"),
        (
            "(defmacro twice [x] `(let [v# ~x] (+ v# v#))) (twice 3)",
            "6",
        ),
        (
            "(defmacro my-or [a b] `(let [x# ~a] (if x# x# ~b))) (let [x 5] (my-or nil x))",
            "5",
        ),
        (
            "(defmacro bad [] (fn [] 1)) (bad)",
            "test.hk:1:29: error: macro expanded to function, which is not Heka data\n",
        ),
        (
            "(macroexpand [inc])",
            "test.hk:1:1: error: `macroexpand` takes Heka data, got function\n",
        ),
    ]);
}

#[test]
fn macro_expansions_print_as_data() {
    check(&[
        (
            "(defmacro m [x] `(+ ~x 1)) (macroexpand-1 '(m 2))",
            "(heka.core/+ 2 1)",
        ),
        ("(macroexpand '(when true 1))", "(if true (do 1))"),
        ("(macroexpand-1 '(-> x f (g y)))", "(g (f x) y)"),
        ("(macroexpand '(cond a b))", "(if a b nil)"),
        ("(macroexpand '(defn f [x] x))", "(def f (fn f [x] x))"),
        ("(macroexpand-1 '(f 1))", "(f 1)"),
        (
            "(defmacro twice [x] `(let [v# ~x] (+ v# v#))) (macroexpand-1 '(twice 3))",
            "(let [v__1__auto__ 3] (heka.core/+ v__1__auto__ v__1__auto__))",
        ),
        ("`(a ~@[1 2] b)", "(user/a 1 2 user/b)"),
        ("`[map ~(+ 1 2) &]", "[heka.core/map 3 &]"),
        (
            "(str \"a\" 1 :k 'sym nil true (as u8 7))",
            "\"a1:ksymtrue7\"",
        ),
        ("(symbol \"ns\" \"x\")", "ns/x"),
        ("(keyword \"k\")", ":k"),
        ("(name :ns/k)", "\"k\""),
        ("(gensym \"g\")", "g1"),
        ("(symbol? 'a)", "true"),
        ("(map? {})", "true"),
        ("(seq? '())", "true"),
        ("(sequential? [1])", "true"),
        ("(word? true)", "true"),
        ("(field? (as gf8 1))", "true"),
        ("(fn? inc)", "true"),
        ("(type? u8)", "true"),
    ]);
}

#[test]
fn errors_point_at_failing_form() {
    check(&[
        (
            "(+ 1 :a)",
            "test.hk:1:1: error: `+` takes numbers, got keyword\n",
        ),
        (
            "(undefined 1)",
            "test.hk:1:2: error: unknown name `undefined`\n",
        ),
        (
            "(let [x 1] (recur 2))",
            "test.hk:1:12: error: `recur` must be the last step of a `loop` or a `fn`\n",
        ),
        (
            "(loop [i 0] (+ 1 (recur i)))",
            "test.hk:1:18: error: `recur` must be the last step of a `loop` or a `fn`\n",
        ),
        (
            "(loop [i 0] (recur))",
            "test.hk:1:13: error: `recur` takes 1 value here, got 0\n",
        ),
        (
            "(defn f [x] x) (f 1 2)",
            "test.hk:1:16: error: expected 1 argument, got 2\n",
        ),
        (
            "(defn f [x] (+ x :k)) (f 1)",
            "test.hk:1:13: error: `+` takes numbers, got keyword\n\
             test.hk:1:23: note: called from here\n",
        ),
        ("(assert false)", "test.hk:1:1: error: assertion failed\n"),
        (
            "(assert (= 1 2) \"one is two\")",
            "test.hk:1:1: error: assertion failed\n\
             test.hk:1:1: note: one is two\n",
        ),
        (
            "(assert= 1 2)",
            "test.hk:1:1: error: `assert=` failed: the values differ\n\
             test.hk:1:1: note: left:  1\n\
             test.hk:1:1: note: right: 2\n",
        ),
        (
            "(assert 1)",
            "test.hk:1:1: error: `assert` takes bit, got static integer\n",
        ),
        (
            "(case 5 1 :one)",
            "test.hk:1:1: error: assertion failed\n\
             test.hk:1:1: note: no clause of `case` matches\n",
        ),
        (
            "(publish 1)",
            "test.hk:1:1: error: `publish` records a public value only while a circuit runs\n",
        ),
        (
            "(ns heka.core)",
            "test.hk:1:5: error: `heka.core` is the prelude's namespace: a file cannot declare it\n",
        ),
        (
            "(defcircuit c [x] x) (c 1)",
            "test.hk:1:22: error: `circuit` expects run, not call\n",
        ),
        (
            "(gensym \"-\")",
            "test.hk:1:1: error: `gensym` takes prefix a symbol can start with, got string\n",
        ),
    ]);
}

#[test]
fn circuit_run_returns_and_publishes_fib() {
    let mut session = Session::new(Limits::default());
    session.load(FIB).unwrap();

    let n = session.load("1000").unwrap();
    let run = session.interp.run("app.fib/fib", &[n], &[]).unwrap();
    let expected = Some((32, u64::from(wrapping_fib(1000))));

    assert_eq!(run.value.word(), expected);
    assert_eq!(run.published.len(), 1);
    assert_eq!(run.published[0].word(), expected);
}

#[test]
fn failed_assertion_ends_run_as_false_statement() {
    let mut session = Session::new(Limits::default());
    session
        .load("(defcircuit check [^u8 x] (assert= x 3) (publish x))")
        .unwrap();

    let three = session.load("3").unwrap();
    let four = session.load("4").unwrap();
    let text = session.load("\"three\"").unwrap();

    let run = session.interp.run("check", &[], &[three]).unwrap();

    assert_eq!(run.published.len(), 1);
    assert!(matches!(
        session.interp.run("check", &[], &[four]),
        Err(RunError::Assertion { .. })
    ));
    assert!(matches!(
        session.interp.run("check", &[], &[text]),
        Err(RunError::Error(_))
    ));
}

#[test]
fn itype_round_trips_through_bit_face() {
    let cases = [
        (
            "(encode (decode (as u32 0x12345678)))",
            "(as u32 305419896)",
        ),
        ("(:op (decode (as u32 0x12345678)))", "(as (u 7) 120)"),
        ("(:imm (decode (as u32 0x12345678)))", "(as (u 12) 291)"),
    ];

    for (call, expected) in cases {
        assert_eq!(outcome(&format!("{ITYPE}\n{call}")), expected);
    }
}

#[test]
fn fresh_interpreters_agree() {
    let program = "(defmacro twice [x] `(let [v# ~x] (+ v# v#))) \
                   [(macroexpand-1 '(twice 3)) (gensym) (map inc (range 3)) {:b 1 :a 2}]";

    assert_eq!(outcome(program), outcome(program));

    let runs: Vec<Option<(u8, u64)>> = (0..2)
        .map(|_| {
            let mut session = Session::new(Limits::default());
            session.load(FIB).unwrap();

            let n = session.load("300").unwrap();

            session
                .interp
                .run("app.fib/fib", &[n], &[])
                .unwrap()
                .value
                .word()
        })
        .collect();

    assert_eq!(runs[0], runs[1]);
}

#[test]
fn limits_stop_runaway_programs() {
    let steps = Limits {
        steps: 10_000,
        ..Limits::default()
    };

    let items = Limits {
        items: 16,
        ..Limits::default()
    };

    let endless = Session::new(steps)
        .load("(loop [i 0] (recur (inc i)))")
        .unwrap_err();

    let long = Session::new(items).load("(vec (range 100))").unwrap_err();
    let doubled = Session::new(items)
        .load("(loop [s \"ab\"] (recur (str s s)))")
        .unwrap_err();

    assert!(endless.contains("evaluation exceeded the limit of 10000 steps"));
    assert!(long.contains("collection exceeded the limit of 16 items"));
    assert!(doubled.contains("collection exceeded the limit of 16 items"));
}

#[test]
fn deep_recursion_stops_at_depth_limit() {
    let shallow = Limits {
        depth: 100,
        ..Limits::default()
    };

    let endless = "(defn f [n] (+ 1 (f n))) (f 1)";
    let deep = "(defn f [n] (if (= n 0) 0 (+ 1 (f (dec n))))) (f 20000)";

    let full = Session::new(Limits::default()).load(endless).unwrap_err();
    let small = Session::new(shallow).load(endless).unwrap_err();

    assert!(full.contains("evaluation nests deeper than 65536 levels"));
    assert!(small.contains("evaluation nests deeper than 100 levels"));
    assert_eq!(outcome(deep), "20000");
}

#[test]
fn forms_nested_to_reader_limit_evaluate() {
    let depth = 250;

    let sum = format!("{}0{}", "(inc ".repeat(depth), ")".repeat(depth));
    let quoted = format!("'{}{}", "[".repeat(depth), "]".repeat(depth));
    let local = format!(
        "(defn f [x] {}x{}) (f 0)",
        "(inc ".repeat(depth - 2),
        ")".repeat(depth - 2)
    );

    assert_eq!(outcome(&sum), depth.to_string());
    assert_eq!(outcome(&quoted), quoted[1..]);
    assert_eq!(outcome(&local), (depth - 2).to_string());
}

#[test]
fn every_form_analyzes_at_reader_depth() {
    let leaf = usize::from(MAX_DEPTH) - 1;
    let bound = leaf - 1;

    let forms = [
        ("(do ", ")", leaf),
        ("(if true ", " 1)", leaf),
        ("(inc ", ")", leaf),
        ("[", "]", leaf),
        ("{:k ", "}", leaf),
        ("(fn [] ", ")", bound),
        ("(let [x 1] ", ")", bound),
        ("(loop [] ", ")", bound),
        ("(for [x xs] ", ")", bound),
    ];

    let cases = forms
        .iter()
        .map(|&(open, close, levels)| (nest(open, close, levels), String::from("0")))
        .collect();

    check_on_small_stack(cases);
}

#[test]
fn expansions_past_nesting_limit_rejected() {
    let deepen = "(defmacro deepen [n] (if (= n 0) 0 (list 'let [] (list 'deepen (dec n)))))";
    let limit = format!("forms nest deeper than {MAX_DEPTH} levels once their macros expand");

    let within = on_small_stack(move || outcome(&format!("{deepen} (deepen {MAX_DEPTH})")));
    let past = on_small_stack(move || outcome(&format!("{deepen} (deepen {})", MAX_DEPTH + 1)));

    assert_eq!(within, "0");
    assert!(past.contains(&limit), "{past}");
}

#[test]
fn patterns_and_templates_nest_to_reader_limit() {
    let depth = usize::from(MAX_DEPTH) - 3;

    let (open, close) = ("[".repeat(depth), "]".repeat(depth));
    let (list, end) = ("(".repeat(depth), ")".repeat(depth));

    let map = format!(
        "(let [{}a :k :or {{a 2}}}}{} '{}{{}}{}] a)",
        "{".repeat(depth),
        " :k}".repeat(depth - 1),
        "{:k ".repeat(depth - 1),
        "}".repeat(depth - 1)
    );

    check_on_small_stack(vec![
        (
            format!("(let [{open}a{close} '{open}1{close}] a)"),
            String::from("1"),
        ),
        (map, String::from("2")),
        (
            format!("(let [x 1] `{list}~x{end})"),
            format!("{list}1{end}"),
        ),
        (format!("`{list}~@[1 2]{end}"), format!("{list}1 2{end}")),
    ]);
}

#[test]
fn runaway_macro_stops_at_nesting_limit() {
    let rendered = on_small_stack(|| outcome("(defmacro deep [] '(let [] (deep))) (deep)"));
    let limit = format!("forms nest deeper than {MAX_DEPTH} levels once their macros expand");

    assert!(rendered.contains(&limit), "{rendered}");
}

#[test]
fn malformed_definitions_and_patterns_rejected() {
    check(&[
        (
            "(defmacro ^u8 m [] 1)",
            "test.hk:1:12: error: `defmacro` expects a name without a type\n",
        ),
        (
            "(defcircuit ^u8 c [x] x)",
            "test.hk:1:14: error: `defcircuit` expects a name without a type\n",
        ),
        (
            "(defstruct ^u8 s {:a u8})",
            "test.hk:1:13: error: `defstruct` expects a name without a type\n",
        ),
        (
            "(let [{a :a :or 5} {:a 1}] a)",
            "test.hk:1:17: error: `:or` expects a map of defaults\n",
        ),
        (
            "(for [:when true x [1]] x)",
            "test.hk:1:1: error: `for` expects a binding first\n",
        ),
        (
            "(let [[a & r b] [1 2 3]] b)",
            "test.hk:1:7: error: `&` expects only `:as` after its binding\n",
        ),
        (
            "(def ^{:private 1} x 1)",
            "test.hk:1:17: error: `:private` expects true or false\n",
        ),
        (
            "(defn f [] (def x 1))",
            "test.hk:1:12: error: `def` defines a var only at the top level of a namespace\n",
        ),
        (
            "(let [y 1] (defstruct s {:a u8}))",
            "test.hk:1:12: error: `defstruct` defines a var only at the top level of a \
             namespace\n",
        ),
        (
            "(defcircuit c [] (defmacro m [] 1))",
            "test.hk:1:18: error: `defmacro` defines a var only at the top level of a \
             namespace\n",
        ),
        (
            "(loop ^{:unroll 0} [i 0] i)",
            "test.hk:1:17: error: `:unroll` expects count of iterations from 1 to 2^31\n",
        ),
        (
            "(loop ^{:unroll :two} [i 0] i)",
            "test.hk:1:17: error: `:unroll` expects count of iterations from 1 to 2^31\n",
        ),
        (
            "(loop ^{:unroll 2147483649} [i 0] i)",
            "test.hk:1:17: error: `:unroll` expects count of iterations from 1 to 2^31\n",
        ),
        (
            "(loop ^{:unroll 2} ^{:unroll 3} [i 0] i)",
            "test.hk:1:22: error: `:unroll` expects one value per loop\n",
        ),
    ]);
}

#[test]
fn shared_values_walk_under_step_and_item_limits() {
    let limits = Limits {
        steps: 100_000,
        items: 10_000,
        ..Limits::default()
    };

    let doubled = "(defn grow [] (loop [v [1] n 0] (if (= n 40) v (recur [v v] (inc n)))))\n\
                   (def v (grow))\n(def w (grow))\n";

    assert_eq!(limited(limits, &format!("{doubled}(= v v)")), "true");

    for walk in ["(= v w)", "(contains? #{v} w)"] {
        let rendered = limited(limits, &format!("{doubled}{walk}"));

        assert!(
            rendered.contains("evaluation exceeded the limit of 100000 steps"),
            "{rendered}"
        );
    }

    let printed = limited(limits, &format!("{doubled}(str v)"));

    assert!(
        printed.contains("collection exceeded the limit of 10000 items"),
        "{printed}"
    );
}

#[test]
fn numbers_compare_alike_as_values_and_keys() {
    check(&[
        ("(= 1 (as u8 1))", "true"),
        ("(contains? #{1} (as u8 1))", "true"),
        ("(get {0x13 :addi} (as (u 7) 0x13))", ":addi"),
        ("(contains? #{300} (as u8 1))", "false"),
        (
            "(= 300 (as u8 1))",
            "test.hk:1:1: error: 300 does not fit u8\n",
        ),
    ]);
}

#[test]
fn record_depth_counts_its_type() {
    let chain = "(defstruct Box [x] {:a u8})\n\
                 (loop [r 0 i 0] (if (= i 200) r (recur (as (Box r) {:a 1}) (inc i))))";

    let rendered = outcome(chain);

    assert!(
        rendered.contains(&format!("values nest deeper than {MAX_DEPTH} levels")),
        "{rendered}"
    );
}

#[test]
fn budgets_charge_builtin_calls_and_live_cells() {
    let steps = Limits {
        steps: 10_000,
        ..Limits::default()
    };

    let cells = Limits {
        cells: 1_000,
        ..Limits::default()
    };

    let summed = limited(
        steps,
        "(defn total [n] (reduce + (range n)))\n(total 100000)",
    );
    let kept = limited(
        cells,
        "(loop [acc [] i 0] (if (= i 2000) (count acc) (recur (conj acc i) (inc i))))",
    );

    assert!(
        summed.contains("evaluation exceeded the limit of 10000 steps"),
        "{summed}"
    );
    assert!(
        kept.contains("evaluation keeps more than 1000 cells alive"),
        "{kept}"
    );
}

#[test]
fn folding_reports_exhaustion_at_folded_call() {
    let steps = Limits {
        steps: 1_000,
        ..Limits::default()
    };

    assert_eq!(
        limited(steps, "(def x (vec (range 100000)))"),
        "test.hk:1:13: error: evaluation exceeded the limit of 1000 steps\n"
    );
}

#[test]
fn cond_and_case_take_hundreds_of_clauses() {
    let cond = format!("(cond {}:else 1)", "false 0 ".repeat(300));
    let constants: String = (0..300).map(|n| format!("{n} :c{n} ")).collect();
    let case = format!("(case 299 {constants}:none)");

    check(&[(cond.as_str(), "1"), (case.as_str(), ":c299")]);
}

#[test]
fn functions_have_no_printed_form() {
    check(&[(
        "(str inc)",
        "test.hk:1:1: error: function has no printed form\n",
    )]);
}

#[test]
fn top_level_macro_expands_to_do() {
    check(&[("(defmacro two [] '(do (defmacro a [] 1) (a))) (two)", "1")]);
}

#[test]
fn markers_and_predicates_answer_by_kind() {
    check(&[
        ("^:unsafe (hint 5)", "5"),
        ("(commit [1 2])", "[1 2]"),
        ("[(nil? nil) (nil? 0)]", "[true false]"),
        ("[(some? 0) (some? nil)]", "[true false]"),
        ("[(true? true) (true? 1)]", "[true false]"),
        ("[(false? false) (false? nil)]", "[true false]"),
        ("[(int? 1) (int? (as u8 1))]", "[true false]"),
        ("[(string? \"a\") (string? :a)]", "[true false]"),
        ("[(keyword? :a) (keyword? 'a)]", "[true false]"),
        ("[(list? '(1)) (list? [1])]", "[true false]"),
        ("[(vector? [1]) (vector? '(1))]", "[true false]"),
        ("[(set? #{1}) (set? {})]", "[true false]"),
        ("[(coll? {}) (coll? 1)]", "[true false]"),
        (
            "(defstruct P {:x u8}) [(record? (as P {:x 1})) (record? {:x 1})]",
            "[true false]",
        ),
        ("[(empty? []) (empty? [1])]", "[true false]"),
    ]);
}

#[test]
fn run_resolves_in_circuit_namespace() {
    let mut session = Session::new(Limits::default());
    session
        .load("(ns geo)\n(defmacro one [] 1)\n(defcircuit c [] (macroexpand '(one)))")
        .unwrap();

    let run = session.interp.run("geo/c", &[], &[]).unwrap();

    assert_eq!(session.interp.print(&run.value).unwrap(), "1");
}

#[test]
fn file_without_ns_loads_into_user() {
    let mut session = Session::new(Limits::default());
    session.load("(ns geo)\n(def x 1)").unwrap();

    let y = session.load("(def y 2)\ny").unwrap();

    assert_eq!(session.interp.print(&y).unwrap(), "2");
    assert_eq!(
        session.load("x").unwrap_err(),
        "test.hk:1:1: error: unknown name `x`\n"
    );
}

#[test]
fn casts_to_zero_width_arrays_charge_steps() {
    let steps = Limits {
        steps: 10_000,
        ..Limits::default()
    };

    let rendered = limited(steps, "(as [[[u8 0] 1024] 1024] [])");

    assert!(
        rendered.contains("evaluation exceeded the limit of 10000 steps"),
        "{rendered}"
    );
}

#[test]
fn copies_and_walks_charge_steps_by_length() {
    let steps = Limits {
        steps: 2_000_000,
        ..Limits::default()
    };

    let values = "(def big (vec (range 100000)))\n\
                  (def text (apply str (repeat 100000 \"a\")))\n";

    let program =
        |walk: &str| format!("{values}(loop [i 0] (if (= i 100) i (do {walk} (recur (inc i)))))");

    assert_eq!(limited(steps, &program("(count big)")), "100");

    for walk in [
        "(apply (fn [& _] 0) big)",
        "(let [[_ & r] big] r)",
        "(count text)",
    ] {
        let rendered = limited(steps, &program(walk));

        assert!(
            rendered.contains("evaluation exceeded the limit of 2000000 steps"),
            "{rendered}"
        );
    }
}

#[test]
fn partial_and_comp_hold_cells() {
    let cells = Limits {
        cells: 1 << 20,
        ..Limits::default()
    };

    let values = "(def big (vec (range 100000)))\n\
                  (def incs (vec (repeat 100000 inc)))\n";

    let program = |build: &str| format!("{values}(count (mapv (fn [_] {build}) (range 100)))");

    assert_eq!(limited(cells, &program("(partial + 1)")), "100");

    for build in ["(apply partial + big)", "(apply comp incs)"] {
        let rendered = limited(cells, &program(build));

        assert!(
            rendered.contains("evaluation keeps more than 1048576 cells alive"),
            "{rendered}"
        );
    }
}

#[test]
fn set_and_map_equality_holds_both_ways() {
    check(&[
        ("(= #{(as u8 1) 2} #{1 2})", "true"),
        ("(= #{(as u8 1) (as u16 1)} #{1 2})", "false"),
        ("(= #{1 2} #{(as u8 1) (as u16 1)})", "false"),
        ("(= {(as u8 1) :a (as u16 1) :a} {1 :a 2 :a})", "false"),
        ("(= {1 :a 2 :a} {(as u8 1) :a (as u16 1) :a})", "false"),
        (
            "(contains? #{{(as u8 1) :a (as u16 1) :a}} {1 :a 2 :a})",
            "false",
        ),
        (
            "(contains? #{{1 :a 2 :a}} {(as u8 1) :a (as u16 1) :a})",
            "false",
        ),
    ]);
}

#[test]
fn cond_and_case_expansions_charge_steps() {
    let steps = Limits {
        steps: 10_000,
        ..Limits::default()
    };

    let cond = format!("(cond {}:else 1)", "false 0 ".repeat(300));
    let constants: String = (0..300).map(|n| format!("{n} :c{n} ")).collect();
    let case = format!("(case 299 {constants}:none)");

    for program in [cond, case] {
        let rendered = limited(steps, &program);

        assert!(
            rendered.contains("evaluation exceeded the limit of 10000 steps"),
            "{rendered}"
        );
    }
}

#[test]
fn run_skips_namespace_whose_load_failed() {
    let mut session = Session::new(Limits::default());
    session
        .load("(ns geo)\n(defcircuit c [] 1)\n(missing)")
        .unwrap_err();

    assert!(matches!(
        session.interp.run("geo/c", &[], &[]),
        Err(RunError::Error(_))
    ));
}

#[test]
fn failed_redefinition_keeps_var_private() {
    let mut session = Session::new(Limits::default());

    session.load("(ns geo)\n(defn- helper [] 1)").unwrap();
    session
        .load("(ns geo)\n(defn helper [x] (missing))")
        .unwrap_err();
    session.load("(ns geo)").unwrap();

    assert_eq!(
        session
            .load("(ns main (:require [geo]))\n(geo/helper)")
            .unwrap_err(),
        "test.hk:2:2: error: `geo/helper` is private to `geo`\n"
    );
}

#[test]
fn data_past_reader_depth_refused_with_reason() {
    let deep = "(def v (loop [v (as u8 1) i 0] (if (= i 256) v (recur [v] (inc i)))))\n";
    let refused = format!(
        "test.hk:2:1: error: vector is data the reader refuses: \
         forms nest deeper than {MAX_DEPTH} levels\n"
    );

    for call in ["(str v)", "(macroexpand v)"] {
        assert_eq!(outcome(&format!("{deep}{call}")), refused);
    }
}

#[test]
fn checked_word_arithmetic_rejects_overflow() {
    check(&[
        (
            "(+ (as u32 0xffffffff) 1)",
            "test.hk:1:1: error: `+` leaves the range of u32: write `+%` to wrap\n",
        ),
        (
            "(- (as u8 0) 1)",
            "test.hk:1:1: error: `-` leaves the range of u8: write `-%` to wrap\n",
        ),
        (
            "(* (as u16 300) 300)",
            "test.hk:1:1: error: `*` leaves the range of u16: write `*%` to wrap\n",
        ),
        (
            "(- (as u8 5))",
            "test.hk:1:1: error: `-` leaves the range of u8: write `-%` to wrap\n",
        ),
        (
            "(inc (as (u 3) 7))",
            "test.hk:1:1: error: `inc` leaves the range of (u 3): write `+%` to wrap\n",
        ),
        (
            "(dec (as u8 0))",
            "test.hk:1:1: error: `dec` leaves the range of u8: write `-%` to wrap\n",
        ),
        ("(+ (as u8 200) 55)", "(as u8 255)"),
        ("(- (as u8 0))", "(as u8 0)"),
        ("(+% (as gf8 3) (as gf8 5))", "(as gf8 0x6)"),
        ("(+% 1 2)", "3"),
    ]);

    let mut session = Session::new(Limits::default());
    session.load("(defcircuit bump [^u8 x] (inc x))").unwrap();

    let top = session.load("(as u8 255)").unwrap();

    assert!(matches!(
        session.interp.run("bump", &[], &[top]),
        Err(RunError::Assertion { .. })
    ));
}

#[test]
fn conditions_take_bits() {
    check(&[
        ("(if false 1 2)", "2"),
        ("(if nil 1 2)", "2"),
        ("(if (bit 2 1) 1 2)", "1"),
        ("(if :k 1 2)", "1"),
        ("(if [] 1 2)", "1"),
        ("(cond false 1 :else 2)", "2"),
        (
            "(if 0 1 2)",
            "test.hk:1:1: error: number in a condition must be a bit, got static integer\n",
        ),
        (
            "(if (as u32 0) 1 2)",
            "test.hk:1:1: error: number in a condition must be a bit, got u32\n",
        ),
        (
            "(when (as gf8 1) 2)",
            "test.hk:1:1: error: number in a condition must be a bit, got gf8\n",
        ),
        (
            "(filter identity [1 2])",
            "test.hk:1:1: error: number in a condition must be a bit, got static integer\n",
        ),
        (
            "(some #{3} [3])",
            "test.hk:1:1: error: number in a condition must be a bit, got static integer\n",
        ),
        (
            "(for [x [1 2] :when x] x)",
            "test.hk:1:21: error: number in a condition must be a bit, got static integer\n",
        ),
    ]);
}

proptest! {
    #[test]
    fn word_arithmetic_matches_rust_wrapping(
        width in 1u8..=64,
        a in any::<u64>(),
        b in any::<u64>(),
        op in 0usize..5,
    ) {
        let mask = mask(u32::from(width)) as u64;
        let (a, b) = (a & mask, b & mask);

        let (name, expected) = match op {
            0 => ("+%", a.wrapping_add(b) & mask),
            1 => ("-%", a.wrapping_sub(b) & mask),
            2 => ("*%", a.wrapping_mul(b) & mask),
            3 => ("quot", a.checked_div(b).unwrap_or(mask)),
            _ => ("rem", a.checked_rem(b).unwrap_or(a)),
        };

        let source = format!("({name} (as (u {width}) {a}) (as (u {width}) {b}))");
        let value = Session::new(Limits::default()).load(&source);

        prop_assert_eq!(value.unwrap().word(), Some((width, expected)));
    }

    #[test]
    fn field_arithmetic_matches_tower_reference(
        tower in 0usize..5,
        a in any::<u128>(),
        b in any::<u128>(),
    ) {
        let (name, bits) = TOWERS[tower];
        let (a, b) = (a & mask(bits), (b & mask(bits)).max(1));

        let product = outcome(&format!("(* (as {name} {a}) (as {name} {b}))"));
        let inverse = outcome(&format!("(inv (as {name} {b}))"));
        let sum = outcome(&format!("(+ (as {name} {a}) (as {name} {b}))"));

        prop_assert_eq!(product, format!("(as {name} 0x{:x})", tower_product(bits, a, b)));
        prop_assert_eq!(inverse, format!("(as {name} 0x{:x})", tower_inverse(bits, b)));
        prop_assert_eq!(sum, format!("(as {name} 0x{:x})", a ^ b));
    }

    #[test]
    fn packed_lanes_match_element_wise_calls(
        tower in 0usize..5,
        op in 0usize..5,
        xs in prop::collection::vec(any::<u128>(), 0..20),
        ys in prop::collection::vec(any::<u128>(), 0..20),
    ) {
        let (name, bits) = TOWERS[tower];
        let xs: Vec<u128> = xs.iter().map(|x| (x & mask(bits)).max(1)).collect();
        let ys: Vec<u128> = ys.iter().map(|y| y & mask(bits)).collect();

        let (xs, ys) = (elements(name, &xs), elements(name, &ys));

        let source = match ["+", "-", "xor", "*", "inv"][op] {
            "inv" => format!("(let [xs {xs}] (= (map inv xs) (for [x xs] (inv x))))"),
            op => format!(
                "(let [xs {xs} ys {ys}] (= (map {op} xs ys) \
                 (for [i (range (min (count xs) (count ys)))] ({op} (xs i) (ys i)))))"
            ),
        };

        prop_assert_eq!(outcome(&source), "true");
    }

    #[test]
    fn checked_word_arithmetic_matches_rust_checked(
        width in 1u8..=64,
        a in any::<u64>(),
        b in any::<u64>(),
        op in 0usize..3,
    ) {
        let mask = mask(u32::from(width)) as u64;
        let (a, b) = (a & mask, b & mask);

        let (name, expected) = match op {
            0 => ("+", a.checked_add(b)),
            1 => ("-", a.checked_sub(b)),
            _ => ("*", a.checked_mul(b)),
        };

        let source = format!("({name} (as (u {width}) {a}) (as (u {width}) {b}))");
        let value = Session::new(Limits::default()).load(&source);

        match expected.filter(|&bits| bits <= mask) {
            Some(bits) => prop_assert_eq!(value.unwrap().word(), Some((width, bits))),
            None => prop_assert!(value.unwrap_err().contains("leaves the range of")),
        }
    }

    #[test]
    fn gf256_arithmetic_matches_block256(a in any::<[u128; 2]>(), b in any::<[u128; 2]>()) {
        let b = match b {
            [0, 0] => [1, 0],
            b => b,
        };

        let product = outcome(&format!("(* {} {})", gf256(a), gf256(b)));
        let inverse = outcome(&format!("(inv {})", gf256(b)));
        let sum = outcome(&format!("(+ {} {})", gf256(a), gf256(b)));

        prop_assert_eq!(product, gf256((Block256(a) * Block256(b)).0));
        prop_assert_eq!(inverse, gf256(Block256(b).invert().0));
        prop_assert_eq!(sum, gf256([a[0] ^ b[0], a[1] ^ b[1]]));
    }

    #[test]
    fn gf256_embedding_commutes(tower in 0usize..5, a in any::<u128>(), b in any::<u128>()) {
        let (name, bits) = TOWERS[tower];
        let (a, b) = (a & mask(bits), b & mask(bits));

        for op in ["+", "*"] {
            let source = format!(
                "(= (as gf256 ({op} (as {name} {a}) (as {name} {b}))) \
                 ({op} (as gf256 (as {name} {a})) (as gf256 (as {name} {b}))))"
            );

            prop_assert_eq!(outcome(&source), "true");
        }
    }
}

#[test]
fn secret_misfit_withheld() {
    let mut session = Session::new(Limits::default());
    session
        .load(
            "(defcircuit c [^:secret ^u8 x ^:secret ^[u8 2] v ^:public ^u8 y] \
             (publish (+% x (+% (nth v 0) y))))",
        )
        .unwrap();

    let mut refused = |inputs: [&str; 3]| {
        let inputs = inputs.map(|text| session.load(text).unwrap());

        let Err(RunError::Error(diagnostic)) = session.interp.run("c", &[], &inputs) else {
            panic!();
        };

        diagnostic.display(&session.sources).to_string()
    };

    assert_eq!(
        refused(["300", "[3 3]", "3"]),
        "test.hk:1:29: error: secret input does not fit u8\n"
    );
    assert_eq!(
        refused(["3", "[3 300]", "3"]),
        "test.hk:1:48: error: secret input does not fit u8\n"
    );
    assert_eq!(
        refused(["3", "[3 3]", "300"]),
        "test.hk:1:63: error: 300 does not fit u8\n"
    );
}

#[test]
fn run_binds_statics_in_declaration_order() {
    let mut session = Session::new(Limits::default());
    session
        .load("(defcircuit c [^:secret ^u32 x ^:static k] (publish (-% x k)))")
        .unwrap();

    let k = session.load("3").unwrap();
    let x = session.load("(as u32 5)").unwrap();

    let run = session.interp.run("c", &[k], &[x]).unwrap();

    assert_eq!(run.published[0].word(), Some((32, 2)));
}

#[test]
fn zero_divisor_ends_run_as_false_statement() {
    let mut session = Session::new(Limits::default());
    session
        .load("(defcircuit c [^:secret ^gf8 x] (publish (inv x)))")
        .unwrap();

    let zero = session.load("(as gf8 0)").unwrap();

    assert!(matches!(
        session.interp.run("c", &[], &[zero]),
        Err(RunError::Assertion { .. })
    ));
}

#[test]
fn defnative_refusals() {
    check(&[
        (
            "(defnative f [^[u64 25] s] -> [u64 25] {:rust nope::Chiplet})",
            "test.hk:1:1: error: `nope::Chiplet` names no native chiplet hkc links, which are \
             `heka_std::keccak::F1600`\n",
        ),
        (
            "(defnative f [^[u64 24] s] -> [u64 25] {:rust heka_std::keccak::F1600})",
            "test.hk:1:1: error: signature of `heka_std::keccak::F1600` gives other leaves than \
             the native, which takes 25 words of 64 bits and returns 25 words of 64 bits\n",
        ),
        (
            "(defnative f [^[u32 25] s] -> [u64 25] {:rust heka_std::keccak::F1600})",
            "test.hk:1:1: error: signature of `heka_std::keccak::F1600` gives other leaves than \
             the native, which takes 25 words of 64 bits and returns 25 words of 64 bits\n",
        ),
        (
            "(defnative f [^[gf64 25] s] -> [gf64 25] {:rust heka_std::keccak::F1600})",
            "test.hk:1:1: error: signature of `heka_std::keccak::F1600` gives other leaves than \
             the native, which takes 25 words of 64 bits and returns 25 words of 64 bits\n",
        ),
        (
            "(defnative f [s] -> [u64 25] {:rust heka_std::keccak::F1600})",
            "test.hk:1:1: error: `defnative` expects symbol with one type annotation and no other \
             metadata for each parameter\n",
        ),
        (
            "(defnative f [^:static ^[u64 25] s] -> [u64 25] {:rust heka_std::keccak::F1600})",
            "test.hk:1:1: error: `defnative` expects symbol with one type annotation and no other \
             metadata for each parameter\n",
        ),
        (
            "(defnative f [^[u64 25] s] [u64 25] {:rust heka_std::keccak::F1600})",
            "test.hk:1:1: error: `defnative` expects name, typed parameter vector, `->`, result \
             type and `{:rust path}`\n",
        ),
        (
            "(defnative f [^[u64 25] s] -> [u64 25] {:path heka_std::keccak::F1600})",
            "test.hk:1:1: error: `defnative` expects `{:rust path}` naming the native's Rust \
             path\n",
        ),
        (
            "(defnative f [^[u64 25] s] -> [u64 25] {:rust heka_std::keccak::F1600})\n\
             (f (vec (repeat 24 0)))",
            "test.hk:2:1: error: expected 25 items, got 24\n",
        ),
    ]);
}

#[test]
fn unsafe_mark_refusals() {
    let unmarked = "error: `hint` leaves its value to the prover: mark the form \
                    `^:unsafe (hint ...)`, or compute the value through a primitive that fixes it\n";
    let stray = "error: `^:unsafe` marks a `hint` form and nothing else\n";

    check(&[
        ("(hint 5)", &format!("test.hk:1:1: {unmarked}")),
        ("(inc (hint 5))", &format!("test.hk:1:6: {unmarked}")),
        ("^:unsafe (+ 1 2)", &format!("test.hk:1:10: {stray}")),
        ("(let [^:unsafe y 1] y)", &format!("test.hk:1:16: {stray}")),
        ("(def ^:unsafe x 1)", &format!("test.hk:1:15: {stray}")),
        ("(loop ^:unsafe [i 0] i)", &format!("test.hk:1:16: {stray}")),
        (
            "(if true 1 ^:unsafe (if false 2 3))",
            &format!("test.hk:1:21: {stray}"),
        ),
        ("(let ^:unsafe [y 1] y)", &format!("test.hk:1:15: {stray}")),
        ("(fn ^:unsafe f [x] x)", &format!("test.hk:1:14: {stray}")),
        ("(fn ^:unsafe [x] x)", &format!("test.hk:1:14: {stray}")),
        ("(^:unsafe let [x 1] x)", &format!("test.hk:1:11: {stray}")),
        ("^:unsafe (when true 1)", &format!("test.hk:1:10: {stray}")),
        ("'^:unsafe (hint 5)", &format!("test.hk:1:11: {stray}")),
        (
            "(defmacro m [] '^:unsafe (hint 5))",
            &format!("test.hk:1:26: {stray}"),
        ),
        (
            "(defmacro m [x] `(inc ^:unsafe (hint ~x)))",
            &format!("test.hk:1:32: {stray}"),
        ),
        (
            "^{:doc ^:unsafe (hint 5)} [1]",
            &format!("test.hk:1:17: {stray}"),
        ),
        (
            "(mapv hint [1 2])",
            "test.hk:1:7: error: `hint` expects to head its own form\n",
        ),
        (
            "^:unsafe (hint 1 2)",
            "test.hk:1:10: error: `hint` expects one form\n",
        ),
    ]);
}
