// SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
// SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
// SPDX-License-Identifier: MIT OR Apache-2.0

use hkc::eval::check::Checked;
use hkc::eval::value::Value;
use hkc::eval::{Interpreter, Limits};
use hkc::source::SourceMap;

const BLAKE3: &str = include_str!("programs/lib/blake3.hk");
const FIB: &str = include_str!("programs/app/fib.hk");
const KECCAK: &str = include_str!("programs/lib/keccak.hk");
const MERKLE: &str = include_str!("programs/lib/merkle.hk");
const SPONGE: &str = include_str!("programs/hekate/sponge.hk");

const COMPRESS_LOOP: &str = "table blake3.hk:36:3\n  \
                             r integer fixed\n  \
                             v [u32 16] witness\n  \
                             m [u32 16] witness\n  \
                             recur when blake3.hk:39:9\n  \
                             exit [u32 16]\n";

const KECCAK_LOOP: &str = "table keccak.hk:35:3\n  \
                           r integer fixed\n  \
                           A [u64 25] witness\n  \
                           recur when keccak.hk:36:9\n  \
                           exit [u64 25]\n";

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

    fn checked(&mut self, name: &str, statics: &[&str]) -> Result<Checked, String> {
        let statics: Vec<Value> = statics
            .iter()
            .map(|text| self.load("static.hk", text))
            .collect();

        self.interp
            .check(name, &statics)
            .map_err(|diagnostic| diagnostic.display(&self.sources).to_string())
    }

    fn check(&mut self, name: &str, statics: &[&str]) -> String {
        match self.checked(name, statics) {
            Ok(checked) => checked.render(&self.sources).to_string(),
            Err(rendered) => rendered,
        }
    }
}

fn rejected(cases: &[(&str, &[&str], &str)]) {
    let failures: Vec<String> = cases
        .iter()
        .filter_map(|&(source, statics, expected)| {
            let mut session = Session::new(&[]);

            session.load("test.hk", source);

            let got = session.check("c", statics);

            (got != expected).then(|| format!("{source}\n    want: {expected}\n    got:  {got}"))
        })
        .collect();

    assert!(failures.is_empty(), "\n{}", failures.join("\n"));
}

fn accepted(sources: &[&str]) {
    let failures: Vec<String> = sources
        .iter()
        .filter_map(|&source| {
            let mut session = Session::new(&[]);
            session.load("test.hk", source);

            let got = session.checked("c", &[]).err()?;

            Some(format!("{source}\n    got:  {got}"))
        })
        .collect();

    assert!(failures.is_empty(), "\n{}", failures.join("\n"));
}

fn blake3_compress() -> Session {
    let mut session = Session::new(&[("blake3.hk", BLAKE3)]);
    session.load(
        "test.hk",
        "(ns app.b3 (:require [lib.blake3 :as b3]))\n\
         (defcircuit compress [^:secret ^[u32 8] h ^:secret ^[u32 16] m ^:secret ^u64 t\n\
                               ^:secret ^u32 len ^:secret ^u32 flags]\n\
           (publish (b3/compress h m t len flags)))",
    );

    session
}

#[test]
fn fib_is_one_table_of_witness_words() {
    let mut session = Session::new(&[("fib.hk", FIB)]);

    assert_eq!(
        session.check("app.fib/fib", &["10"]),
        "table fib.hk:8:3\n  i integer fixed\n  a u32 witness\n  b u32 witness\n  \
         recur when fib.hk:9:9\n  exit u32\n"
    );
}

#[test]
fn merkle_root_calls_compress_once_per_level() {
    let mut session = Session::new(&[("blake3.hk", BLAKE3), ("merkle.hk", MERKLE)]);
    session.load(
        "test.hk",
        "(ns app.root (:require [lib.merkle :as merkle]))\n\
         (defcircuit root [^:static depth ^:secret ^[u32 8] leaf ^:secret ^(merkle/Path depth) path]\n\
           (publish (merkle/root leaf path)))",
    );

    assert_eq!(
        session.check("app.root/root", &["2"]),
        format!(
            "{COMPRESS_LOOP}table merkle.hk:17:5\n  i integer fixed\n  h [u32 8] witness\n  \
             recur when merkle.hk:18:11\n  exit [u32 8]\n"
        )
    );
}

#[test]
fn blake3_compression_takes_secret_counter() {
    let mut session = blake3_compress();

    assert_eq!(session.check("app.b3/compress", &[]), COMPRESS_LOOP);
}

#[test]
fn keccak_twin_streams_round_constants() {
    let mut session = Session::new(&[("keccak.hk", KECCAK)]);
    session.load(
        "test.hk",
        "(ns app.keccak (:require [lib.keccak :as k]))\n\
         (defcircuit f [^:secret ^[u64 25] A] (publish (k/keccak-f A)))",
    );

    assert_eq!(session.check("app.keccak/f", &[]), KECCAK_LOOP);
}

#[test]
fn sponge_absorbs_over_heka_permutation() {
    let mut session = Session::new(&[("keccak.hk", KECCAK), ("sponge.hk", SPONGE)]);
    session.load(
        "test.hk",
        "(ns app.sponge (:require [hekate.sponge :as sponge] [lib.keccak :as k]))\n\
         (defcircuit hash [^:secret ^[[u64 17] 2] blocks]\n\
           (publish ((sponge/sponge k/keccak-f {:rate 17 :width 25 :out 4}) blocks)))",
    );

    assert_eq!(
        session.check("app.sponge/hash", &[]),
        format!(
            "{KECCAK_LOOP}table sponge.hk:9:5\n  i integer fixed\n  s [u64 25] witness\n  \
             recur when sponge.hk:10:11\n  exit [u64 4]\n"
        )
    );
}

#[test]
fn fresh_interpreters_build_same_graph() {
    let first = blake3_compress().checked("app.b3/compress", &[]).unwrap();
    let second = blake3_compress().checked("app.b3/compress", &[]).unwrap();

    let (first, second) = (
        first.render_terms().to_string(),
        second.render_terms().to_string(),
    );

    assert!(!first.is_empty());
    assert_eq!(first, second);
}

#[test]
fn wrapping_twin_of_overflowing_sum_checks_clean() {
    let mut session = Session::new(&[]);
    session.load(
        "test.hk",
        "(defcircuit c [^:secret ^u8 x] (publish (+ x (+% (as u8 255) (as u8 1)))))",
    );

    assert_eq!(session.check("c", &[]), "");
}

#[test]
fn every_rule_rejects_its_program() {
    rejected(&[
        (
            "(defcircuit c [x] x)",
            &[],
            "test.hk:1:16: error: parameter `x` needs one phase: `^:static`, `^:secret` or \
             `^:public`\n",
        ),
        (
            "(defcircuit c [^:static ^:secret x] x)",
            &[],
            "test.hk:1:34: error: parameter `x` needs one phase: `^:static`, `^:secret` or \
             `^:public`\n",
        ),
        (
            "(defcircuit c [^:secret x] (publish x))",
            &[],
            "test.hk:1:25: error: parameter `x` needs a type: secret and public values enter \
             the circuit as cells\n",
        ),
        (
            "(defcircuit c [^:static n] n)",
            &[],
            "test.hk:1:1: error: circuit takes 1 static argument, got 0\n",
        ),
        (
            "(defcircuit c [^:secret ^bit w] (let [x (if w 3 5)] (publish x)))",
            &[],
            "test.hk:1:41: error: width of `x` cannot be inferred: give it a type\n",
        ),
        (
            "(defcircuit c [^:secret ^u32 w] (publish (loop [i 0] (if (< i w) (recur (inc i)) \
             i))))",
            &[],
            "test.hk:1:66: error: `recur` under a witness condition: a secret would decide the \
             circuit's structure\n\
             test.hk:1:58: note: witness: it reads `w`, secret parameter\n",
        ),
        (
            "(defn ^:table f [^u32 x] x)\n\
             (defcircuit c [^:secret ^bit w ^:secret ^u32 x] (publish (if w (f x) x)))",
            &[],
            "test.hk:2:64: error: call of `user/f` under a witness condition: a secret would \
             decide which rows call it\n\
             test.hk:2:30: note: witness: it reads `w`, secret parameter\n",
        ),
        (
            "(defn ^:table f [^u32 x] x)\n\
             (defcircuit c [^:secret ^bit w ^:secret ^u32 x] (publish (if w (f x) (f (inc x)))))",
            &[],
            "test.hk:2:58: error: both arms of a witness `if` call `user/f`, doubling its table: \
             select the arguments, then call once\n\
             test.hk:2:64: note: called here when the condition holds\n\
             test.hk:2:70: note: and here when it does not\n\
             test.hk:2:30: note: witness: it reads `w`, secret parameter\n",
        ),
        (
            "(defnative f [^[u64 25] s] -> [u64 25] {:rust heka_std::keccak::F1600})\n\
             (defcircuit c [^:secret ^bit w ^:secret ^[u64 25] x] (publish (if w (f x) x)))",
            &[],
            "test.hk:2:69: error: call of `user/f` under a witness condition: a secret would \
             decide which rows call it\n\
             test.hk:2:30: note: witness: it reads `w`, secret parameter\n",
        ),
        (
            "(defcircuit c [^:secret ^[u64 25] x]\n\
               (publish ((native 'heka_std::keccak::F1600 [[u64 25]] [u64 25]) x)))",
            &[],
            "test.hk:2:10: error: `defnative` expects calls through the name it binds\n",
        ),
        (
            "(defcircuit c [^:secret ^bit w ^:secret ^u32 x] (if w (publish x) x))",
            &[],
            "test.hk:1:55: error: `publish` under a witness condition: a secret would decide \
             the circuit's structure\n\
             test.hk:1:30: note: witness: it reads `w`, secret parameter\n",
        ),
        (
            "(defcircuit c [^:secret ^bit w ^:secret ^u32 x] (if w (do (assert w) x) x))",
            &[],
            "test.hk:1:59: error: `assert` under a witness condition: a secret would decide \
             the circuit's structure\n\
             test.hk:1:30: note: witness: it reads `w`, secret parameter\n",
        ),
        (
            "(defcircuit c [^:secret ^bit w ^:secret ^u8 x] (publish (if w (+ x 1) x)))",
            &[],
            "test.hk:1:63: error: `+` under a witness condition: the circuit computes both \
             arms, and its check would hold in the arm the condition skips; use `+%` or compute \
             it before the `if`\n\
             test.hk:1:30: note: witness: it reads `w`, secret parameter\n",
        ),
        (
            "(defcircuit c [^:secret ^bit w ^:secret ^gf8 y] (publish (if w y (inv y))))",
            &[],
            "test.hk:1:66: error: `inv` under a witness condition: the circuit computes both \
             arms, and its check would hold in the arm the condition skips; compute it before \
             the `if`\n\
             test.hk:1:30: note: witness: it reads `w`, secret parameter\n",
        ),
        (
            "(defcircuit c [^:secret ^bit w ^:secret ^u8 x] (publish (if w x 146)))",
            &[],
            "test.hk:1:57: error: selecting `if` joins a static integer arm to a u8 one: give \
             the integer its type, `(as u8 ...)`\n",
        ),
        (
            "(defcircuit c [^:secret ^u8 x] (let [z (if (= x (as u8 0)) 0 (as u8 0))] \
             (publish (+% z x))))",
            &[],
            "test.hk:1:40: error: selecting `if` joins a static integer arm to a u8 one: give \
             the integer its type, `(as u8 ...)`\n",
        ),
        (
            "(defcircuit c [^:secret ^u8 x] (loop [i 0, ^u8 acc x] (if (< i 2) \
             (let [y (nth [x 200] i)] (assert (< (+% y 100) 250)) (recur (inc i) acc)) \
             (publish acc))))",
            &[],
            "test.hk:1:75: error: `nth` reads a fixed index of items joining a static integer \
             to u8: give the integer its type, `(as u8 ...)`\n",
        ),
        (
            "(defcircuit c [^:secret ^u8 x ^:secret ^u8 w] (let [y (if (= w (as u8 0)) \
             ^:unsafe (hint (+% x (as u8 1))) ^:unsafe (hint x))] (assert (< y (as u8 200))) \
             (publish y)))",
            &[],
            "test.hk:1:84: error: `hint` under a witness condition: take the hint before the \
             `if`, `(hint (if c a b))`\n\
             test.hk:1:59: note: witness: it reads `w`, secret parameter\n",
        ),
        (
            "(defcircuit c [^:secret ^u8 x] (publish (loop [i 0 a 0] (if (< i 2) \
             (recur (inc i) (+% a x)) a))))",
            &[],
            "test.hk:1:52: error: loop binding `a` joins a static integer to u8: give the \
             integer its type, `(as u8 ...)`\n",
        ),
        (
            "(defcircuit c [^:secret ^bit w ^:secret ^u8 x] (let [r (if w 1 0)] \
             (assert (<= (+% r 255) 255)) (publish (+% x r))))",
            &[],
            "test.hk:1:106: error: source computes this integer exactly, and the circuit would \
             compute it as u8: give the integer its type where it starts, `(as u8 ...)`\n\
             test.hk:1:56: note: the integer starts here\n",
        ),
        (
            "(defcircuit c [^:secret ^bit w ^:secret ^u8 x] (let [r (if w 1 0)] \
             (assert (<= (+% r 255) 255)) (publish (+% x (as u8 r)))))",
            &[],
            "test.hk:1:112: error: source computes this integer exactly, and the circuit would \
             compute it as u8: give the integer its type where it starts, `(as u8 ...)`\n\
             test.hk:1:56: note: the integer starts here\n",
        ),
        (
            "(defcircuit c [^:secret ^bit w ^:secret ^u8 x] (let [r (if w 1 0)] \
             (publish (+% x r)) (assert (<= (+% r 255) 255))))",
            &[],
            "test.hk:1:99: error: source computes this integer exactly, and the circuit would \
             compute it as u8: give the integer its type where it starts, `(as u8 ...)`\n\
             test.hk:1:56: note: the integer starts here\n",
        ),
        (
            "(defcircuit c [^:secret ^bit w ^:secret ^u8 x] (let [r (if w 1 0)] \
             (publish (+% x r)) (publish (+% x (loop [k 0 c r] \
             (if (< k 2) (recur (inc k) (+% c 255)) c))))))",
            &[],
            "test.hk:1:145: error: source computes this integer exactly, and the circuit would \
             compute it as u8: give the integer its type where it starts, `(as u8 ...)`\n\
             test.hk:1:56: note: the integer starts here\n",
        ),
        (
            "(defcircuit c [^:secret ^gf64 x] (publish (loop [i 0 ^gf64 a x] (if (< i 3) \
             (recur (inc i) (* a (as gf64 (as u64 (+ i 2))))) a))))",
            &[],
            "test.hk:1:106: error: source computes this integer exactly, and the circuit would \
             compute it as u64: give the integer its type where it starts, `(as u64 ...)`\n\
             test.hk:1:50: note: the integer starts here\n",
        ),
        (
            "(defcircuit c [^:secret ^u32 h] (publish (loop [i 0 ^u32 a h] (if (< i 2) \
             (recur (inc i) (+% a (+% (nth [1 0xFFFFFFFF] i) 1))) a))))",
            &[],
            "test.hk:1:90: error: source computes this integer exactly, and the circuit would \
             compute it as u32: give the integer its type where it starts, `(as u32 ...)`\n\
             test.hk:1:100: note: the integer starts here\n",
        ),
        (
            "(defcircuit c [^:secret ^u8 x] \
             (let [h ^:unsafe (hint 5)] (assert= h (as u8 5)) (publish (concat h x))))",
            &[],
            "test.hk:1:49: error: `hint` takes words and field elements: give the static integer \
             its type with `as`\n",
        ),
        (
            "(defcircuit c [^:secret ^bit w ^:secret ^u8 x] \
             (let [h ^:unsafe (hint (if w 1 0))] (publish (+% x h))))",
            &[],
            "test.hk:1:65: error: `hint` takes words and field elements: give the static integer \
             its type with `as`\n",
        ),
        (
            "(defcircuit c [^:secret ^bit w ^:secret ^u8 x] (let [s (if w 1 0)] \
             (publish (+% x s)) (publish (concat s x))))",
            &[],
            "test.hk:1:96: error: `concat` takes collection, got witness integer\n\
             test.hk:1:56: note: witness: it reads `w`, secret parameter\n",
        ),
        (
            "(defcircuit c [^:secret ^bit w ^:secret ^gf8 y] (let [z (if w y (inv y))] (publish y)))",
            &[],
            "test.hk:1:65: error: `inv` under a witness condition: the circuit computes both \
             arms, and its check would hold in the arm the condition skips; compute it before \
             the `if`\n\
             test.hk:1:30: note: witness: it reads `w`, secret parameter\n",
        ),
        (
            "(defcircuit c [^:secret ^u32 i] (publish ([1 2 3] i)))",
            &[],
            "test.hk:1:42: error: vector index must be static or fixed, got witness u32: \
             secret indexing goes through RAM\n\
             test.hk:1:30: note: witness: it reads `i`, secret parameter\n",
        ),
        (
            "(defcircuit c [^:secret ^u32 n] (publish (count (range n))))",
            &[],
            "test.hk:1:49: error: `range` takes static integers, got witness u32\n\
             test.hk:1:30: note: witness: it reads `n`, secret parameter\n",
        ),
        (
            "(defcircuit c [^:secret ^u32 x ^:secret ^u32 k] (publish (rotr x k)))",
            &[],
            "test.hk:1:58: error: `rotr` needs a static amount, got witness u32\n\
             test.hk:1:46: note: witness: it reads `k`, secret parameter\n",
        ),
        (
            "(defcircuit c [^:secret ^u32 x] (publish (loop [i 0 ^u32 a x] (if (< i 3) \
             (recur (inc i) (+% a (count (range i)))) a))))",
            &[],
            "test.hk:1:103: error: `range` takes static integers, got fixed integer\n\
             test.hk:1:49: note: fixed: it reads `i`, loop binding the public slice computes\n",
        ),
        (
            "(defcircuit c [^:secret ^u32 x] (publish (if x x 0)))",
            &[],
            "test.hk:1:42: error: number in a condition must be a bit, got witness u32\n\
             test.hk:1:30: note: witness: it reads `x`, secret parameter\n",
        ),
        (
            "(defcircuit c [^:secret ^u8 x] (publish (+ x (+ (as u8 255) (as u8 1)))))",
            &[],
            "test.hk:1:46: error: `+` leaves the range of u8: write `+%` to wrap\n",
        ),
        (
            "(defcircuit c [^:secret ^u32 x] (let [h ^:unsafe (hint (quot x 3))] (publish x)))",
            &[],
            "test.hk:1:50: error: no constraint reads this `hint`\n",
        ),
        (
            "(defcircuit c [^:secret ^u32 x] (let [h ^:unsafe (hint (as u32 7))] (publish x)))",
            &[],
            "test.hk:1:50: error: no constraint reads this `hint`\n",
        ),
        (
            "(defcircuit c [^:static n] (publish n))",
            &["5"],
            "test.hk:1:28: error: `publish` takes a witness value, got a static one: the \
             verifier knows it already\n",
        ),
        (
            "(defcircuit c [^:secret ^u32 x] (publish (+ x (commit 5))))",
            &[],
            "test.hk:1:47: error: `commit` takes a fixed or witness value, got a static one\n",
        ),
        (
            "(defcircuit c [^:secret ^u32 x] (publish (loop [i 0 ^u32 a x v []] (if (< i 3) \
             (recur (inc i) a (conj v a)) a))))",
            &[],
            "test.hk:1:62: error: loop binding `v` changes shape between iterations: build it \
             with `reduce` over a static range\n",
        ),
        (
            "(defcircuit c [^:secret ^u32 x] (publish (bit x 32)))",
            &[],
            "test.hk:1:42: error: index 32 is past the end of 32 items\n",
        ),
        (
            "(defcircuit c [^:secret ^[u32 3] xs] (publish (nth xs 5)))",
            &[],
            "test.hk:1:47: error: index 5 is past the end of 3 items\n",
        ),
        (
            "(defcircuit c [^:secret ^u32 x] (publish (slice x 0 40)))",
            &[],
            "test.hk:1:42: error: index 39 is past the end of 32 items\n",
        ),
        (
            "(defcircuit c [^:secret ^u32 x] (loop [^u32 a x] (recur a)))",
            &[],
            "test.hk:1:33: error: loop never exits: every arm of its body recurs\n",
        ),
        (
            "(defcircuit c [^:secret ^bit w] (publish (if w [w] [w w])))",
            &[],
            "test.hk:1:42: error: arms of a selecting `if` differ in shape\n",
        ),
        (
            "(defcircuit c [^:secret ^bit w] (publish (if w :a :b)))",
            &[],
            "test.hk:1:42: error: selecting `if` cannot choose keyword: its arms hold bits, \
             words, field elements and their collections\n",
        ),
        (
            "(defn f [x n] (if (< n 3) (recur (inc x) (inc n)) x))\n\
             (defcircuit c [^:secret ^u32 x] (publish (f x 0)))",
            &[],
            "test.hk:1:27: error: `recur` to a function from a selecting `if` or with a witness \
             or fixed value: write the recursion as a `loop`\n\
             test.hk:2:42: note: called from here\n",
        ),
        (
            "(defcircuit c [^:secret ^u32 x] (publish (loop [i 0 ^u32 a x] (if (< i 2) \
             (recur (inc i) (+% a (first ([[a] [a a]] i)))) a))))",
            &[],
            "test.hk:1:103: error: elements of a vector read at a fixed index differ in shape\n",
        ),
        (
            "(defcircuit c [^:secret ^bit w] (publish (count (filter identity [w]))))",
            &[],
            "test.hk:1:49: error: condition that decides structure must be static, got witness \
             bit\n\
             test.hk:1:30: note: witness: it reads `w`, secret parameter\n",
        ),
        (
            "(defcircuit c [^:secret ^bit w] (publish (count (for [x [1 2] :when w] x))))",
            &[],
            "test.hk:1:69: error: condition that decides structure must be static, got witness \
             bit\n\
             test.hk:1:30: note: witness: it reads `w`, secret parameter\n",
        ),
        (
            "(defcircuit c [^:secret ^u8 x] (publish (+ x 300)))",
            &[],
            "test.hk:1:41: error: 300 does not fit u8\n",
        ),
        (
            "(defcircuit c [^:secret ^bit w] (let [x (if w 3 5)] (assert= (+ x 300) (as u8 7))))",
            &[],
            "test.hk:1:53: error: source computes this integer exactly, and the circuit would \
             compute it as u8: give the integer its type where it starts, `(as u8 ...)`\n\
             test.hk:1:41: note: the integer starts here\n",
        ),
        (
            "(defcircuit c [^:secret ^bit w ^:secret ^u8 z] (publish (+% z (if w 3 300))))",
            &[],
            "test.hk:1:63: error: 300 does not fit u8\n",
        ),
        (
            "(defcircuit c [^:secret ^gf128 y ^:secret ^bit w ^:secret ^u32 z] \
             (let [s (if w 1 0)] (publish (+ z s)) (publish (+ y s))))",
            &[],
            "test.hk:1:114: error: expected u32, got gf128\n",
        ),
        (
            "(defcircuit c [^:secret ^gf256 y ^:secret ^bit w ^:secret ^u32 z] \
             (let [s (if w 1 0)] (publish (+ z s)) (publish (+ y s))))",
            &[],
            "test.hk:1:114: error: expected u32, got gf256\n",
        ),
        (
            "(defcircuit c [^:secret ^gf256 y ^:secret ^gf128 x] (publish (+ y x)))",
            &[],
            "test.hk:1:62: error: expected witness gf256, got witness gf128\n\
             test.hk:1:32: note: witness: it reads `y`, secret parameter\n",
        ),
        (
            "(defcircuit c [^:secret ^gf256 y] (publish (< y y)))",
            &[],
            "test.hk:1:44: error: `<` takes integers or words, got gf256\n",
        ),
        (
            "(defcircuit c [^:secret ^gf256 y] (publish (as gf128 y)))",
            &[],
            "test.hk:1:44: error: gf256 does not fit gf128: take its bits with `slice`, \
             64 at a time, and join them with `as`\n",
        ),
        (
            "(defcircuit c [^:secret ^bit w ^:secret ^u32 z] \
             (let [x (if w 3 5)] (publish (+ z x)) (publish (bit x 200))))",
            &[],
            "test.hk:1:96: error: index 200 is past the end of 32 items\n",
        ),
        (
            "(defcircuit c [^:secret ^u8 x] (publish (loop [i 0 a 300] \
             (if (< i 3) (recur (inc i) (+% x (as u8 1))) a))))",
            &[],
            "test.hk:1:52: error: loop binding `a` joins a static integer to u8: give the \
             integer its type, `(as u8 ...)`\n",
        ),
        (
            "(defcircuit c [^:secret ^[u32 4] xs] (publish (loop [ys xs ^u32 acc 0] \
             (if (seq ys) (recur (rest ys) (+% acc (first ys))) acc))))",
            &[],
            "test.hk:1:54: error: loop binding `ys` changes shape between iterations: build it \
             with `reduce` over a static range\n",
        ),
        (
            "(defcircuit c [^:secret ^bit w ^:secret ^u64 y] \
             (let [r (if w (as u32 1) (as u32 1))] (publish (+ y r))))",
            &[],
            "test.hk:1:96: error: expected witness u64, got u32\n\
             test.hk:1:46: note: witness: it reads `y`, secret parameter\n",
        ),
        (
            "(defcircuit c [^:secret ^u32 x] (publish (first (loop [i 0 v [x]] \
             (if (< i 2) (recur (inc i) (list (+% (first v) (as u32 1)))) v)))))",
            &[],
            "test.hk:1:60: error: loop binding `v` changes shape between iterations: build it \
             with `reduce` over a static range\n",
        ),
        (
            "(defcircuit c [^:secret ^u32 x] (publish (loop [i 0 ^u32 a x] \
             (if (< i 2) (recur (inc i) a) i))))",
            &[],
            "test.hk:1:33: error: `publish` takes a witness value, got a fixed one: the \
             verifier knows it already\n\
             test.hk:1:49: note: fixed: it reads `i`, loop binding the public slice computes\n",
        ),
        (
            "(defcircuit c [^:secret ^u32 x] (publish (contains? [1 2] x)))",
            &[],
            "test.hk:1:42: error: `contains?` needs a static key, got witness u32\n\
             test.hk:1:30: note: witness: it reads `x`, secret parameter\n",
        ),
        (
            "(defcircuit c [^:secret ^u32 x] (publish (assoc-in [[x x]] [x 0] x)))",
            &[],
            "test.hk:1:42: error: `assoc-in` needs a static key, got witness u32\n\
             test.hk:1:30: note: witness: it reads `x`, secret parameter\n",
        ),
        (
            "(defn ^:table f [x] x)\n\
             (defcircuit c [^:secret ^u32 x] (publish (f x)))",
            &[],
            "test.hk:1:18: error: parameter `x` of table must be typed: tables take their \
             arguments over the bus\n",
        ),
        (
            "(defcircuit c [^:secret ^u32 x] (publish (loop ^{:unroll 2} [i 0, ^u32 a x] \
             (if (< i 4) (recur (inc i) (loop [j 0, ^u32 b a] (if (< j 2) (recur (inc j) b) b))) \
             a))))",
            &[],
            "test.hk:1:104: error: loop runs on rows inside an unrolled loop's body: an \
             unrolled loop holds no loop\n",
        ),
    ]);
}

#[test]
fn recur_paths_carry_their_conditions() {
    let mut session = Session::new(&[]);
    session.load(
        "test.hk",
        "(defcircuit c [^:static n ^:secret ^u32 x]\n\
           (publish (loop [i 0, ^u32 a x]\n\
                      (if (< i n)\n\
                        (if (= i 2) (recur (inc i) (+% a a)) (recur (inc i) (+% a 1)))\n\
                        a))))",
    );

    assert_eq!(
        session.check("c", &["4"]),
        "table test.hk:2:10\n  i integer fixed\n  a u32 witness\n  \
         recur when test.hk:3:5, when test.hk:4:5\n  \
         recur when test.hk:3:5, unless test.hk:4:5\n  \
         exit u32\n"
    );
}

#[test]
fn lawful_programs_check_clean() {
    accepted(&[
        "(defcircuit c [^:secret ^u32 x] (publish (loop [i 0 n 3 ^u32 a x] \
         (if (< i n) (recur (inc i) n (+% a (count (range n)))) a))))",
        "(defcircuit c [^:secret ^u32 x] (publish (loop [i 0 k 3 ^u32 a x] \
         (if (< i 2) (recur (inc i) k (rotr a k)) a))))",
        "(defcircuit c [^:secret ^gf128 y ^:secret ^bit w] (publish (+ y (if w 1 0))))",
        "(defcircuit c [^:secret ^gf128 y ^:secret ^bit w] \
         (let [^gf128 s (if w 1 0)] (publish (+ y s))))",
        "(defcircuit c [^:secret ^gf128 y ^:secret ^bit w] \
         (publish (+ y (as gf128 (if w 1 0)))))",
        "(defcircuit c [^:secret ^bit w ^:secret ^u32 z] \
         (let [x (if w 3 5)] (publish (+ z x)) (publish (as u64 x))))",
        "(defcircuit c [^:secret ^bit w] (let [s (if w 1 0)] (publish (loop [i 0 acc s] \
         (if (< i 4) (recur (inc i) (+% acc (as u32 1))) acc)))))",
        "(defcircuit c [^:secret ^[u32 4] ks ^:secret ^u32 x] (publish (loop [r 0 ^u32 a x] \
         (if (< r 8) (recur (inc r) (+% a (nth ks (rem r 4)))) a))))",
        "(defcircuit c [^:secret ^u32 x] \
         (let [q ^:unsafe (hint (quot x 3))] (assert= (* q 3) x) (publish q)))",
        "(defcircuit c [^:secret ^u32 x] (publish (loop [i 0 ^u32 a ^:unsafe (hint (quot x 3))] \
         (if (< i 2) (recur (inc i) (+% a (as u32 1))) a))))",
        "(defcircuit c [^:secret ^u32 x] (publish (quot x 3)))",
        "(defcircuit c [^:secret ^u32 x] (loop [^u32 q (quot x 3)] (publish q)))",
        "(defcircuit c [^:secret ^u32 x] (publish (commit (quot x 2))))",
        "(defcircuit c [^:secret ^u32 x ^:secret ^bit w] \
         (publish ^:unsafe (hint (if w (quot x 2) x))))",
        "(defcircuit c [^:secret ^u32 x ^:secret ^gf64 f] \
         (publish (rem x 7)) (publish (mod x 7)) (publish (sqrt f)))",
        "(defcircuit c [^:public ^u32 p ^:secret ^u32 x] (assert= (+% x (as u32 1)) p))",
        "(defcircuit c [^{:secret true} ^u32 x] (publish x))",
        "(defcircuit c [^:secret ^bit w ^:secret ^u8 x] (publish (if w (+% x 1) x)))",
        "(defcircuit c [^:secret ^bit w ^:secret ^gf8 y] (publish (if w (+ y y) y)))",
        "(defcircuit c [^:secret ^gf256 y ^:secret ^bit w] (publish (+ y (if w 1 0))))",
        "(defcircuit c [^:secret ^gf256 y ^:secret ^gf128 x] (publish (* y (as gf256 x))))",
        "(defcircuit c [^:secret ^bit w ^:secret ^gf256 y] (publish (if w (+ y y) y)))",
        "(defcircuit c [^:secret ^gf256 y] (let [q (inv y)] (assert= (* q y) 1) (publish q)))",
        "(defcircuit c [^:secret ^u8 lo ^:secret ^u8 hi] (publish (concat lo hi)))",
        "(defcircuit c [^:secret ^bit w ^:secret ^u8 x] (publish (+% x (if w 1 0))))",
        "(defcircuit c [^:secret ^bit w ^:secret ^u8 x] (let [r (if w (as u8 1) (as u8 0))] \
         (assert (<= (+% r 255) 255)) (publish (+% x r))))",
        "(defcircuit c [^:secret ^gf64 x] (publish (loop [i (as u64 0) ^gf64 a x] \
         (if (< i 3) (recur (inc i) (* a (as gf64 (+ i 2)))) a))))",
    ]);
}

#[test]
fn unrolled_recur_paths() {
    let mut session = Session::new(&[]);
    session.load(
        "test.hk",
        "(defcircuit c [^:static n ^:secret ^u32 x]\n\
           (publish (loop ^{:unroll 2} [i 0, ^u32 a x]\n\
                      (if (< i n)\n\
                        (if (= i 2) (recur (inc i) (+% a a)) (recur (inc i) (+% a 1)))\n\
                        a))))",
    );

    // Each of the first copy's two sites runs the second copy,
    // and each of its sites ends one path through both copies.
    assert_eq!(
        session.check("c", &["4"]),
        "table test.hk:2:10\n  i integer fixed\n  a u32 witness\n  \
         recur when test.hk:3:5, when test.hk:4:5, when test.hk:3:5, when test.hk:4:5\n  \
         recur when test.hk:3:5, when test.hk:4:5, when test.hk:3:5, unless test.hk:4:5\n  \
         recur when test.hk:3:5, unless test.hk:4:5, when test.hk:3:5, when test.hk:4:5\n  \
         recur when test.hk:3:5, unless test.hk:4:5, when test.hk:3:5, unless test.hk:4:5\n  \
         exit u32\n"
    );
}

#[test]
fn unrolled_path_budget() {
    let checked = |unroll: u32| {
        let mut session = Session::new(&[]);
        session.load(
            "test.hk",
            &format!(
                "(defcircuit c [^:static n ^:secret ^u32 x]\n\
                   (publish (loop ^{{:unroll {unroll}}} [i 0, ^u32 a x]\n\
                              (if (< i n)\n\
                                (if (= i 2) (recur (inc i) (+% a a)) (recur (inc i) (+% a 1)))\n\
                                a))))"
            ),
        );

        session.check("c", &[&unroll.to_string()])
    };

    // Two sites per copy take 2^10 paths through ten
    // copies, the whole budget, and 2^11 through eleven.
    let within = checked(10);

    assert_eq!(
        within
            .lines()
            .filter(|line| line.starts_with("  recur "))
            .count(),
        1024,
        "{within}"
    );

    assert_eq!(
        checked(11),
        "test.hk:2:10: error: loop unrolled by 11 takes more than 1024 paths through its \
         copies, each one its own gate and transitions\n"
    );
}
