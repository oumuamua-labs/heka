// SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
// SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
// SPDX-License-Identifier: MIT OR Apache-2.0

mod forge;

use std::iter;

use heka_rt::kernel::{Cell, Kernel, Lowering};
use hekate_core::config::Config;
use hekate_core::trace::{ColumnTrace, ColumnType, TraceColumn};
use hekate_math::{Block8, Block16, Block128, Block256, HardwareField};
use hekate_program::{ProgramInstance, ProgramWitness};
use hekate_scribble::{
    Mutation, ScribbleConfig, Target, Verdict, assert_all_caught_all_targets, check_single_mutation,
};
use hekate_sdk::preflight::{self, PreflightReport, TableId};
use hekate_testkit::cell;
use hekate_testkit::fault::{Check, Fault};
use hekate_testkit::verdict::{assert_rejected, assert_verifies};
use hkc::eval::assembly::Assembly;
use hkc::eval::layout::{Expansion, Storage};
use hkc::eval::value::Value;
use hkc::eval::{Interpreter, Limits};
use hkc::source::SourceMap;

use forge::{division, scaled};

const BLAKE3: &str = include_str!("programs/lib/blake3.hk");
const FIB: &str = include_str!("programs/app/fib.hk");
const ITYPE: &str = include_str!("programs/lib/itype.hk");
const KECCAK: &str = include_str!("programs/lib/keccak.hk");
const MERKLE: &str = include_str!("programs/lib/merkle.hk");
const SPONGE: &str = include_str!("programs/hekate/sponge.hk");

const COMPRESS: &str = "(ns app.b3 (:require [lib.blake3 :as b3]))\n\
                        (defcircuit compress [^:secret ^[u32 8] h ^:secret ^[u32 16] m ^:secret ^u64 t\n\
                                              ^:secret ^u32 len ^:secret ^u32 flags]\n\
                          (publish (b3/compress h m t len flags)))";

const ROOT: &str = "(ns app.root (:require [lib.merkle :as merkle]))\n\
                    (defcircuit root [^:static depth ^:secret ^[u32 8] leaf ^:secret ^(merkle/Path depth) path]\n\
                      (publish (merkle/root leaf path)))";

const PATH: &str = "(ns app.path (:require [lib.merkle :as merkle]))\n\
                    (as (merkle/Path 2) {:bits [1 0] :sibs [[1 1 1 1 1 1 1 1] [2 2 2 2 2 2 2 2]]})";

const PERMUTE: &str = "(ns app.keccak (:require [lib.keccak :as k]))\n\
                       (defcircuit f [^:secret ^[u64 25] A] (publish (k/keccak-f A)))";

const HASH: &str = "(ns app.sponge (:require [hekate.sponge :as sponge] [lib.keccak :as k]))\n\
                    (defcircuit hash [^:secret ^[[u64 17] 2] blocks]\n\
                      (publish ((sponge/sponge k/keccak-f {:rate 17 :width 25 :out 4}) blocks)))";

const ROUND_TRIP: &str = "(ns app.itype (:require [lib.itype :as it]))\n\
                          (defcircuit c [^:secret ^u32 w] (assert= (it/encode (it/decode w)) w))";

/// Each reader against the place of the value it reads.
const READERS: [(&str, &[&str]); 53] = [
    (
        "(defcircuit c [^:secret ^u32 x ^:secret ^u32 y] (publish x) (publish y) (publish (+% x y)))",
        &["(as u32 5)", "(as u32 7)"],
    ),
    (
        "(defcircuit c [^:secret ^u32 x]\n\
           (publish x)\n\
           (publish (+% x (loop [i 0, ^u32 a 1] (if (< i 3) (recur (inc i) (+% a a)) a)))))",
        &["(as u32 9)"],
    ),
    (
        "(defcircuit c [^:secret ^u32 x]\n\
           (publish x)\n\
           (loop [i 0, ^u32 a 0] (if (< i 3) (recur (inc i) (+% a x)) (publish a))))",
        &["(as u32 9)"],
    ),
    (
        "(defcircuit c [^:secret ^u32 x]\n\
           (publish x)\n\
           (loop [i 0, ^u32 a x]\n\
             (if (< i 2)\n\
               (recur (inc i) (+% a (loop [j 0, ^u32 b a] (if (< j 2) (recur (inc j) (bit-xor b 5)) b))))\n\
               (publish a))))",
        &["(as u32 9)"],
    ),
    (
        "(defcircuit c [^:secret ^u32 x]\n\
           (publish x)\n\
           (loop [i 0, ^u32 a x] (if (< i 3) (recur (inc i) (+% a 1)) (publish a))))",
        &["(as u32 9)"],
    ),
    (
        "(defcircuit c [^:secret ^u32 x]\n\
           (publish x)\n\
           (loop [i 0, ^u32 a x, ^u32 c x]\n\
             (if (< i 2)\n\
               (recur (inc i) (+% a 1) (loop [j 0, ^u32 b c] (if (< j 3) (recur (inc j) (+% b a)) b)))\n\
               (publish (+% a c)))))",
        &["(as u32 9)"],
    ),
    (
        "(defcircuit c [^:secret ^u32 x]\n\
           (publish x)\n\
           (loop [i 0, ^u32 a 0] (if (< i 3) (recur (inc i) x) (publish a))))",
        &["(as u32 9)"],
    ),
    (
        "(defcircuit c [^:secret ^u32 x]\n\
           (publish x)\n\
           (let [p (loop [i 0, ^u32 a x] (if (< i 2) (recur (inc i) (+% a 1)) a))]\n\
             (publish (loop [j 0, ^u32 b x] (if (< j 2) (recur (inc j) (bit-xor b p)) b)))))",
        &["(as u32 9)"],
    ),
    (
        "(defcircuit c [^:secret ^u32 x]\n\
           (publish x)\n\
           (publish (loop [j 0, ^u32 b (loop [i 0, ^u32 a x] (if (< i 2) (recur (inc i) (+% a 1)) a))]\n\
                      (if (< j 2) (recur (inc j) (+% b b)) b))))",
        &["(as u32 9)"],
    ),
    (
        "(defn ^:table f [^u32 v] (loop [i 0, ^u32 a v] (if (< i 2) (recur (inc i) (+% a 1)) a)))\n\
         (defcircuit c [^:secret ^u32 x] (publish x) (publish (f x)))",
        &["(as u32 9)"],
    ),
    (
        "(defn ^:table f [^u32 v] (loop [i 0, ^u32 a v] (if (< i 1) (recur (inc i) (bit-xor a 3)) a)))\n\
         (defcircuit c [^:secret ^u32 x]\n\
           (publish x)\n\
           (loop [i 0, ^u32 a x] (if (< i 2) (recur (inc i) (f a)) (publish a))))",
        &["(as u32 9)"],
    ),
    (
        "(defcircuit c [^:secret ^[u32 3] xs]\n\
           (publish xs)\n\
           (loop [i 0, ^u32 a 0] (if (< i 3) (recur (inc i) (bit-xor a (nth xs i))) (publish a))))",
        &["[1 2 3]"],
    ),
    (
        "(defcircuit c [^:secret ^u32 x ^:secret ^u32 y] (publish x) (publish y) (assert (< x y)))",
        &["(as u32 3)", "(as u32 9)"],
    ),
    (
        "(defcircuit c [^:secret ^u32 x]\n\
           (publish x)\n\
           (loop [i 0, ^u32 a x]\n\
             (if (< i 3) (do (assert (< a 100)) (recur (inc i) (+% a 1))) (publish a))))",
        &["(as u32 9)"],
    ),
    (
        "(defcircuit c [^:secret ^u32 x]\n\
           (publish x)\n\
           (loop [i 0, ^u32 a x] (if (< i 2) (recur (inc i) ^:unsafe (hint (+% a 1))) (publish a))))",
        &["(as u32 9)"],
    ),
    (
        "(defcircuit c [^:secret ^[u32 3] xs]\n\
           (publish xs)\n\
           (loop [i 0, ^u32 a 0] (if (< i 3) (recur (inc i) (nth xs i)) (publish a))))",
        &["[1 2 3]"],
    ),
    (
        "(defcircuit c [^:secret ^[u32 4] xs]\n\
           (publish xs)\n\
           (loop [i 0, ^u32 a 0] (if (< i 3) (recur (inc i) (nth xs i)) (publish a))))",
        &["[1 2 3 4]"],
    ),
    (
        "(defn ^:table f [^u32 v] (loop [i 0, ^u32 a v] (if (< i 1) (recur (inc i) (+% a 1)) a)))\n\
         (defcircuit c [^:secret ^u32 x]\n\
           (publish x)\n\
           (loop [i 0, ^u32 a x] (if (< i 2) (recur (inc i) (+% a 1)) (publish (f a)))))",
        &["(as u32 9)"],
    ),
    (
        "(defcircuit c [^:secret ^u32 x]\n\
           (publish x)\n\
           (loop [i 0, ^u32 a x] (if (< i 2) (recur (inc i) (+% a 1)) (publish ^:unsafe (hint (+% a 1))))))",
        &["(as u32 9)"],
    ),
    (
        "(defcircuit c [^:secret ^[u32 4] xs]\n\
           (publish xs)\n\
           (loop [i 0, ^u32 a 0] (if (< i 3) (recur (inc i) (+% a 1)) (publish (+% a (nth xs i))))))",
        &["[1 2 3 4]"],
    ),
    (
        "(defcircuit c [^:secret ^u32 x]\n\
           (publish x)\n\
           (loop ^{:unroll 2} [i 0, ^u32 a x]\n\
             (if (< i 4)\n\
               (recur (inc i) (+% a (nth [(as u32 1) (as u32 2) (as u32 3) (as u32 4)] i)))\n\
               (publish a))))",
        &["(as u32 9)"],
    ),
    (
        "(defcircuit c [^:secret ^u32 x]\n\
           (publish x)\n\
           (loop ^{:unroll 2} [i 0, ^u32 a x]\n\
             (if (< i 4)\n\
               (if (= i 2) (recur (inc i) (+% a a)) (do (publish a) (recur (inc i) (bit-xor a 5))))\n\
               (publish a))))",
        &["(as u32 9)"],
    ),
    (
        "(defcircuit c [^:secret ^u32 x]\n\
           (publish x)\n\
           (publish (loop [i 0, ^u32 a 0] (if (< i 3) (recur (inc i) (+% a x)) x))))",
        &["(as u32 9)"],
    ),
    (
        "(defcircuit c [^:secret ^u32 x]\n\
           (publish x)\n\
           (publish (loop [i 0, ^u32 a x]\n\
                      (if (< i 2)\n\
                        (recur (inc i) (+% a 1))\n\
                        (loop [j 0, ^u32 b a] (if (< j 2) (recur (inc j) (bit-xor b 5)) b))))))",
        &["(as u32 9)"],
    ),
    (
        "(defcircuit c [^:secret ^u32 x]\n\
           (publish x)\n\
           (publish (loop [i 0, ^u32 a x]\n\
                      (let [t (+% a 1)\n\
                            u (loop [j 0, ^u32 b a] (if (< j 2) (recur (inc j) (bit-xor b 5)) b))]\n\
                        (if (< i 2) (recur (inc i) u) t)))))",
        &["(as u32 9)"],
    ),
    (
        "(defn ^:table f [^u32 v] (loop [k 0, ^u32 w v] (if (< k 1) (recur (inc k) (+% w 1)) w)))\n\
         (defcircuit c [^:secret ^u32 x]\n\
           (publish x)\n\
           (let [t (+% x 1)]\n\
             (publish (loop [i 0, ^u32 a x] (if (< i 2) (recur (inc i) (+% a 1)) a)))\n\
             (publish (f t))))",
        &["(as u32 9)"],
    ),
    (
        "(defn ^:table f [^u32 v] (loop [k 0, ^u32 w v] (if (< k 1) (recur (inc k) (+% w 1)) w)))\n\
         (defcircuit c [^:secret ^u32 x]\n\
           (publish x)\n\
           (loop [i 0, ^u32 a x] (if (< i 2) (recur (inc i) (bit-xor a (f x))) (publish a))))",
        &["(as u32 9)"],
    ),
    (
        "(defn ^:table f [^u32 v] (loop [k 0, ^u32 w v] (if (< k 1) (recur (inc k) (+% w 1)) w)))\n\
         (defcircuit c [^:secret ^u32 x]\n\
           (publish x)\n\
           (publish (f (loop [i 0, ^u32 a x] (if (< i 2) (recur (inc i) (+% a 1)) a)))))",
        &["(as u32 9)"],
    ),
    (
        "(defcircuit c [^:secret ^u32 x]\n\
           (publish (loop [i 0, ^u32 a x] (if (< i 2) (recur (inc i) (+% a 1)) a)))\n\
           (publish x))",
        &["(as u32 9)"],
    ),
    (
        "(defcircuit c [^:secret ^u32 x]\n\
           (loop [i 0, ^u32 a x] (if (< i 2) (do (publish x) (recur (inc i) (+% a 1))) (publish a))))",
        &["(as u32 9)"],
    ),
    (
        "(defcircuit c [^:secret ^u32 x]\n\
           (publish x)\n\
           (let [t (+% x 1)]\n\
             (publish (loop [i 0, ^u32 a x] (if (< i 2) (recur (inc i) (+% a 1)) a)))\n\
             (assert (< t 100))))",
        &["(as u32 9)"],
    ),
    (
        "(defcircuit c [^:secret ^u32 x]\n\
           (publish x)\n\
           (loop [i 0, ^u32 a x]\n\
             (if (< i 2) (do (assert (< x 100)) (recur (inc i) (+% a 1))) (publish a))))",
        &["(as u32 9)"],
    ),
    (
        "(defcircuit c [^:secret ^u32 x]\n\
           (publish x)\n\
           (assert (< (loop [i 0, ^u32 a x] (if (< i 2) (recur (inc i) (+% a 1)) a)) 100)))",
        &["(as u32 9)"],
    ),
    (
        "(defcircuit c [^:secret ^u32 x ^:secret ^u32 y]\n\
           (publish x) (publish y)\n\
           (loop [i 0, ^u32 a x, ^u32 b y] (if (< i 2) (recur (inc i) (nth [a b] i) a) (publish a))))",
        &["(as u32 9)", "(as u32 4)"],
    ),
    (
        "(defcircuit c [^:secret ^u32 x ^:secret ^u32 y]\n\
           (publish x) (publish y)\n\
           (loop [i 0, ^u32 a x, ^u32 b y]\n\
             (if (< i 2)\n\
               (let [u (loop [j 0, ^u32 d a] (if (< j 2) (recur (inc j) (+% d 1)) d))]\n\
                 (recur (inc i) (nth [a b] i) u))\n\
               (publish a))))",
        &["(as u32 9)", "(as u32 4)"],
    ),
    (
        "(defcircuit c [^:secret ^u32 x]\n\
           (publish x)\n\
           (loop [i 0, ^u32 a x]\n\
             (if (< i 2)\n\
               (recur (inc i) (nth [(loop [j 0, ^u32 d a] (if (< j 2) (recur (inc j) (+% d 1)) d))\n\
                                    (loop [k 0, ^u32 e a] (if (< k 2) (recur (inc k) (bit-xor e 5)) e))]\n\
                                   i))\n\
               (publish a))))",
        &["(as u32 9)"],
    ),
    (
        "(defn ^:table f [^u32 v] (loop [k 0, ^u32 w v] (if (< k 1) (recur (inc k) (+% w 1)) w)))\n\
         (defcircuit c [^:secret ^u32 x]\n\
           (publish x)\n\
           (loop ^{:unroll 2} [i 0, ^u32 a x] (if (< i 4) (recur (inc i) (+% a (f a))) (publish a))))",
        &["(as u32 9)"],
    ),
    (
        "(defcircuit c [^:secret ^[u32 4] xs]\n\
           (loop [i 0, ^u32 a 0] (if (< i 4) (recur (inc i) (+% (+% a a) (nth xs i))) (publish a))))",
        &["[1 2 3 4]"],
    ),
    (
        "(defcircuit c [^:secret ^[u32 4] xs]\n\
           (loop [i 0, ^u32 a 0]\n\
             (let [x (nth xs i)] (if (< i 2) (recur (inc i) (+% (+% a a) x)) (publish (+% a x))))))",
        &["[1 2 3 4]"],
    ),
    (
        "(defcircuit c [^:secret ^[u32 4] xs]\n\
           (loop [i 0, ^u32 a 0] (if (< i 2) (recur (inc i) (+% (+% a a) (nth xs i))) (publish a))))",
        &["[1 2 3 4]"],
    ),
    (
        "(defcircuit c [^:secret ^[u32 6] xs]\n\
           (loop [i 0, ^u32 a 0]\n\
             (if (< i 2) (recur (inc i) (+% (+% a a) (nth xs (+ (* 3 i) 1)))) (publish a))))",
        &["[1 2 3 4 5 6]"],
    ),
    (
        "(defcircuit c [^:secret ^[[u32 3] 2] bs]\n\
           (loop [i 0, ^u32 a 0]\n\
             (if (< i 2)\n\
               (let [b (nth bs i)] (recur (inc i) (+% (+% a a) (bit-xor (nth b 0) (+% (nth b 1) (nth b 2))))))\n\
               (publish a))))",
        &["[[1 2 3] [4 5 6]]"],
    ),
    (
        "(defcircuit c [^:secret ^[u32 6] xs]\n\
           (publish xs)\n\
           (loop [i 0, ^u32 a 0] (if (< i 3) (recur (inc i) (+% (+% a a) (nth xs (* 2 i)))) (publish a))))",
        &["[1 2 3 4 5 6]"],
    ),
    (
        "(defcircuit c [^:secret ^[u32 6] xs]\n\
           (loop [i 0, ^u32 a 0]\n\
             (if (< i 3) (recur (inc i) (+% (+% a a) (nth (mapv (fn [x] (+% x 1)) xs) (* 2 i)))) (publish a))))",
        &["[1 2 3 4 5 6]"],
    ),
    (
        "(defcircuit c [^:secret ^[u32 4] xs]\n\
           (loop [i 0, ^u32 a 0]\n\
             (if (< i 2)\n\
               (recur (inc i) (loop [j 0, ^u32 b a] (if (< j 2) (recur (inc j) (+% (+% b b) (nth xs (+ (* 2 j) 1)))) b)))\n\
               (publish a))))",
        &["[1 2 3 4]"],
    ),
    (
        "(defcircuit c [^:secret ^[u32 4] xs]\n\
           (loop [i 0, ^u32 a 0] (if (< i 4) (recur (inc i) (+% (+% a a) (nth xs (- 3 i)))) (publish a))))",
        &["[1 2 3 4]"],
    ),
    (
        "(defcircuit c [^:secret ^[u32 4] xs]\n\
           (loop [i 0, ^u32 a 0]\n\
             (if (< i 4) (recur (inc i) (+% (+% a a) (if (> i 0) (nth xs (- i 1)) (as u32 0)))) (publish a))))",
        &["[1 2 3 4]"],
    ),
    (
        "(defcircuit c [^:secret ^[u32 9] xs]\n\
           (loop [i 0, ^u32 a 0] (if (< i 3) (recur (inc i) (+% (+% a a) (nth xs (* i i)))) (publish a))))",
        &["[1 2 3 4 5 6 7 8 9]"],
    ),
    (
        "(def PERM [2 0 3 1])\n\
         (defcircuit c [^:secret ^[u32 4] xs]\n\
           (loop [i 0, ^u32 a 0] (if (< i 4) (recur (inc i) (+% (+% a a) (nth xs (nth PERM i)))) (publish a))))",
        &["[1 2 3 4]"],
    ),
    (
        "(defcircuit c [^:secret ^[u32 3] xs]\n\
           (loop [i 0, ^u32 a 0] (if (< i 6) (recur (inc i) (+% (+% a a) (nth xs (mod i 3)))) (publish a))))",
        &["[1 2 3]"],
    ),
    (
        "(defcircuit c [^:secret ^[u32 4] xs]\n\
           (loop [i 0, ^u32 a 0]\n\
             (if (< i 3) (recur (inc i) (+% (+% a a) (if (= (mod i 2) 0) (nth xs (+ i 0)) (as u32 0)))) (publish a))))",
        &["[1 2 3 4]"],
    ),
    (
        "(defcircuit c [^:secret ^[u32 4] xs]\n\
           (loop [i (as u8 0), ^u32 a 0]\n\
             (if (< i 2)\n\
               (recur (inc i) (loop [j (as u8 0), ^u32 b a] (if (< j 2) (recur (inc j) (+% (+% b b) (nth xs (as u8 (+ i j))))) b)))\n\
               (publish a))))",
        &["[1 2 3 4]"],
    ),
    (
        "(defcircuit c [^:secret ^u32 x]\n\
           (loop [i 0, ^u32 a x]\n\
             (if (< i 2)\n\
               (recur (inc i)\n\
                 (loop [j 0, ^u32 b a]\n\
                   (if (< j 1)\n\
                     (recur (inc j) (+% b (nth [(as u32 5) (as u32 6) (as u32 7) (as u32 8)] j)))\n\
                     (if (< j 3)\n\
                       (recur (inc j) (bit-xor b (nth [(as u32 9) (as u32 10) (as u32 11) (as u32 12)] j)))\n\
                       (+% b (nth [(as u32 5) (as u32 6) (as u32 7) (as u32 8)] j))))))\n\
               (publish a))))",
        &["(as u32 9)"],
    ),
];

/// Each way two streams, or stream and direct read, share one secret input.
const SHARED: [(&str, &[&str]); 15] = [
    (
        "(defcircuit c [^:secret ^[[u8 4] 3] m]\n\
           (let [mixed (loop [k 0, ^u8 a (as u8 0)]\n\
                         (if (< k 4)\n\
                           (recur (inc k) (bit-xor (bit-xor a (nth (nth m 0) k))\n\
                                                   (bit-xor (nth (nth m 1) k) (nth (nth m 2) k))))\n\
                           a))]\n\
             (loop [i 0, ^u8 sum (as u8 0)]\n\
               (if (< i 3)\n\
                 (recur (inc i) (reduce +% sum (nth m i)))\n\
                 (publish [mixed sum])))))",
        &["[[1 2 3 4] [5 6 7 8] [9 10 11 12]]"],
    ),
    (
        "(defcircuit c [^:secret ^[[u8 2] 2] m ^:secret ^[[u8 2] 2] n]\n\
           (let [mixed (loop [k 0, ^u8 a (as u8 0)]\n\
                         (if (< k 2)\n\
                           (recur (inc k)\n\
                                  (bit-xor (bit-xor a (nth (nth m 0) k))\n\
                                           (bit-xor (nth (nth m 1) k)\n\
                                                    (bit-xor (nth (nth n 0) k) (nth (nth n 1) k)))))\n\
                           a))]\n\
             (loop [i 0, ^u8 sum (as u8 0)]\n\
               (if (< i 2)\n\
                 (recur (inc i) (reduce +% (reduce +% sum (nth m i)) (nth n i)))\n\
                 (publish [mixed sum])))))",
        &["[[1 2] [3 4]]", "[[5 6] [7 8]]"],
    ),
    (
        "(defcircuit c [^:secret ^[u8 4] v]\n\
           (let [mixed (loop [i 0, ^u8 a (as u8 0)]\n\
                         (if (< i 4) (recur (inc i) (bit-xor a (nth v i))) a))]\n\
             (loop [i 0, ^u8 sum (as u8 0)]\n\
               (if (< i 4) (recur (inc i) (+% sum (nth v i))) (publish [mixed sum])))))",
        &["[1 2 3 4]"],
    ),
    (
        "(defcircuit c [^:secret ^[u8 4] v]\n\
           (let [turned (loop [i 0, ^u8 a (as u8 0)]\n\
                          (if (< i 4) (recur (inc i) (bit-xor (+% a a) (nth v (- 3 i)))) a))]\n\
             (loop [i 0, ^u8 sum (as u8 0)]\n\
               (if (< i 4) (recur (inc i) (+% sum (nth v i))) (publish [turned sum])))))",
        &["[1 2 3 4]"],
    ),
    (
        "(defcircuit c [^:secret ^[[u8 2] 3] m]\n\
           (let [mixed (loop [i 0, ^u8 a (as u8 0)]\n\
                         (if (< i 3) (recur (inc i) (reduce bit-xor a (nth m i))) a))]\n\
             (loop [i 0, ^u8 sum (as u8 0)]\n\
               (if (< i 3) (recur (inc i) (reduce +% sum (nth m i))) (publish [mixed sum])))))",
        &["[[1 2] [3 4] [5 6]]"],
    ),
    (
        "(defcircuit c [^:secret ^[u8 8] v]\n\
           (let [picked (loop [i 0, ^u8 a (as u8 0)]\n\
                          (if (< i 4) (recur (inc i) (bit-xor a (nth v (* 2 i)))) a))]\n\
             (loop [i 0, ^u8 sum (as u8 0)]\n\
               (if (< i 8) (recur (inc i) (+% sum (nth v i))) (publish [picked sum])))))",
        &["[1 2 3 4 5 6 7 8]"],
    ),
    (
        "(defcircuit c [^:secret ^[u8 4] v]\n\
           (loop [i 0, ^u8 a (as u8 0), ^u8 sum (as u8 0)]\n\
             (if (< i 4)\n\
               (recur (inc i) (bit-xor a (nth v i)) (+% sum (nth v i)))\n\
               (publish [a sum]))))",
        &["[1 2 3 4]"],
    ),
    (
        "(defcircuit c [^:secret ^[u8 4] v]\n\
           (loop [i 0, ^u8 sum (nth v 2)]\n\
             (if (< i 4) (recur (inc i) (+% sum (nth v i))) (publish sum))))",
        &["[1 2 3 4]"],
    ),
    (
        "(defcircuit c [^:secret ^[u8 8] v]\n\
           (loop [i 0, ^u8 sum (+% (nth v 1) (nth v 5))]\n\
             (if (< i 8) (recur (inc i) (+% sum (nth v i))) (publish sum))))",
        &["[1 2 3 4 5 6 7 8]"],
    ),
    (
        "(defcircuit c [^:secret ^[u8 4] v]\n\
           (loop [i 0, ^u8 sum (as u8 0)]\n\
             (if (< i 4)\n\
               (recur (inc i) (+% sum (+% (nth v i) (nth v 3))))\n\
               (publish sum))))",
        &["[1 2 3 4]"],
    ),
    (
        "(defcircuit c [^:secret ^[u8 8] v]\n\
           (let [whole (loop [i 0, ^u8 sum (nth v 6)]\n\
                         (if (< i 8) (recur (inc i) (+% sum (nth v i))) sum))]\n\
             (loop [i 0, ^u8 mix whole]\n\
               (if (< i 4)\n\
                 (recur (inc i) (bit-xor (+% mix mix) (nth v i)))\n\
                 (publish mix)))))",
        &["[1 2 3 4 5 6 7 8]"],
    ),
    (
        "(defcircuit c [^:secret ^[u8 8] v]\n\
           (let [mix (loop [i 0, ^u8 mix (as u8 0)]\n\
                       (if (< i 4) (recur (inc i) (bit-xor (+% mix mix) (nth v i))) mix))]\n\
             (loop [i 0, ^u8 sum mix]\n\
               (if (< i 8) (recur (inc i) (+% sum (nth v i))) (publish sum)))))",
        &["[1 2 3 4 5 6 7 8]"],
    ),
    (
        "(defcircuit c [^:secret ^[u8 4] v]\n\
           (let [odd (loop [i 0, ^u8 a (as u8 0)]\n\
                       (if (< i 4)\n\
                         (recur (inc i) (if (= i 1) a (bit-xor (+% a a) (nth v i))))\n\
                         a))]\n\
             (loop [i 0, ^u8 sum odd]\n\
               (if (< i 4) (recur (inc i) (+% sum (nth v i))) (publish sum)))))",
        &["[1 2 3 4]"],
    ),
    (
        "(defcircuit c [^:secret ^[u8 8] v]\n\
           (loop [i 0, ^u8 sum (nth v 4)]\n\
             (if (< i 4) (recur (inc i) (+% sum (nth v i))) (publish sum))))",
        &["[1 2 3 4 5 6 7 8]"],
    ),
    (
        "(defcircuit c [^:secret ^[u8 8] v]\n\
           (let [mix (loop [i 0, ^u8 mix (as u8 0)]\n\
                       (if (< i 4) (recur (inc i) (bit-xor (+% mix mix) (nth v i))) mix))]\n\
             (loop [i 0, ^u8 sum mix]\n\
               (if (< i 4) (recur (inc i) (+% sum (nth v i))) (publish sum)))))",
        &["[1 2 3 4 5 6 7 8]"],
    ),
];

/// Each way a table function is the only reader of a secret input's stream.
const PASSED: [(&str, &[&str]); 13] = [
    (
        "(defn ^:table summed [^[u8 4] column] (reduce +% (as u8 0) column))\n\
         (defcircuit c [^:secret ^[[u8 4] 3] m]\n\
           (loop [i 0, ^u8 done (as u8 0)]\n\
             (if (< i 3) (recur (inc i) (+% done (summed (nth m i)))) (publish done))))",
        &["[[1 2 3 4] [5 6 7 8] [9 10 11 12]]"],
    ),
    (
        "(defn ^:table summed [^[u8 4] column] (reduce +% (as u8 0) column))\n\
         (defcircuit c [^:secret ^[[u8 4] 3] m]\n\
           (let [mixed (loop [k 0, ^u8 a (as u8 0)]\n\
                         (if (< k 4)\n\
                           (recur (inc k) (bit-xor (bit-xor a (nth (nth m 0) k))\n\
                                                   (bit-xor (nth (nth m 1) k) (nth (nth m 2) k))))\n\
                           a))]\n\
             (loop [i 0, ^u8 done mixed]\n\
               (if (< i 3) (recur (inc i) (+% done (summed (nth m i)))) (publish done)))))",
        &["[[1 2 3 4] [5 6 7 8] [9 10 11 12]]"],
    ),
    (
        "(defn ^:table summed [^[u8 4] column] (reduce +% (as u8 0) column))\n\
         (defcircuit c [^:secret ^[[u8 4] 4] m]\n\
           (loop [i 0, ^u8 done (as u8 0)]\n\
             (if (< i 4)\n\
               (recur (inc i) (if (< i 2) (+% done (summed (nth m i))) done))\n\
               (publish done))))",
        &["[[1 2 3 4] [5 6 7 8] [9 10 11 12] [13 14 15 16]]"],
    ),
    (
        "(defn ^:table summed [^[u8 4] column] (reduce +% (as u8 0) column))\n\
         (defcircuit c [^:secret ^[[u8 4] 4] m]\n\
           (let [lead (loop [k 0, ^u8 a (as u8 0)]\n\
                        (if (< k 4) (recur (inc k) (bit-xor (+% a a) (nth (nth m k) 0))) a))]\n\
             (loop [i 0, ^u8 done lead]\n\
               (if (< i 4)\n\
                 (recur (inc i) (if (= i 2) done (+% done (summed (nth m i)))))\n\
                 (publish done)))))",
        &["[[1 2 3 4] [5 6 7 8] [9 10 11 12] [13 14 15 16]]"],
    ),
    (
        "(defn ^:table summed [^[u8 4] column] (reduce +% (as u8 0) column))\n\
         (defcircuit c [^:secret ^[[u8 4] 3] m ^:secret ^[[u8 4] 2] w]\n\
           (let [a (loop [i 0, ^u8 done (as u8 0)]\n\
                     (if (< i 3) (recur (inc i) (+% done (summed (nth m i)))) done))]\n\
             (loop [i 0, ^u8 done a]\n\
               (if (< i 2) (recur (inc i) (+% done (summed (nth w i)))) (publish done)))))",
        &[
            "[[1 2 3 4] [5 6 7 8] [9 10 11 12]]",
            "[[13 14 15 16] [17 18 19 20]]",
        ],
    ),
    (
        "(defn ^:table summed [^[u8 4] column] (reduce +% (as u8 0) column))\n\
         (defcircuit c [^:secret ^[[u8 4] 3] m]\n\
           (let [a (loop [i 0, ^u8 done (as u8 0)]\n\
                     (if (< i 3) (recur (inc i) (+% done (summed (nth m i)))) done))]\n\
             (loop [i 0, ^u8 done a]\n\
               (if (< i 3)\n\
                 (recur (inc i) (bit-xor done (summed (nth m i))))\n\
                 (publish done)))))",
        &["[[1 2 3 4] [5 6 7 8] [9 10 11 12]]"],
    ),
    (
        "(defn ^:table scaled [^[u8 4] column ^u8 k] (reduce +% k column))\n\
         (defcircuit c [^:secret ^[[u8 4] 3] m]\n\
           (loop [i 0, ^u8 done (as u8 1)]\n\
             (if (< i 3) (recur (inc i) (scaled (nth m i) done)) (publish done))))",
        &["[[1 2 3 4] [5 6 7 8] [9 10 11 12]]"],
    ),
    (
        "(defn ^:table folded [^[u32 4] column] (reduce bit-xor (as u32 0) column))\n\
         (defcircuit c [^:secret ^[[u32 4] 3] m]\n\
           (let [lead (loop [k 0, ^u32 a (as u32 0)]\n\
                        (if (< k 3) (recur (inc k) (bit-xor (+% a a) (nth (nth m k) 3))) a))]\n\
             (loop [i 0, ^u32 done lead]\n\
               (if (< i 3)\n\
                 (recur (inc i) (bit-xor (+% done done) (folded (nth m i))))\n\
                 (publish done)))))",
        &["[[1 2 4 8] [16 32 64 128] [256 512 1024 2048]]"],
    ),
    (
        "(defn ^:mount inlaid [^[u8 4] column] (reduce +% (as u8 0) column))\n\
         (defcircuit c [^:secret ^[[u8 4] 3] m]\n\
           (loop [i 0, ^u8 done (as u8 0)]\n\
             (if (< i 3) (recur (inc i) (+% done (inlaid (nth m i)))) (publish done))))",
        &["[[1 2 3 4] [5 6 7 8] [9 10 11 12]]"],
    ),
    (
        "(defn ^:mount inlaid [^[u8 4] column] (reduce +% (as u8 0) column))\n\
         (defcircuit c [^:secret ^[[u8 4] 3] m]\n\
           (let [lead (loop [k 0, ^u8 a (as u8 0)]\n\
                        (if (< k 3) (recur (inc k) (bit-xor (+% a a) (nth (nth m k) 1))) a))]\n\
             (loop [i 0, ^u8 done lead]\n\
               (if (< i 3) (recur (inc i) (+% done (inlaid (nth m i)))) (publish done)))))",
        &["[[1 2 3 4] [5 6 7 8] [9 10 11 12]]"],
    ),
    (
        "(defn ^:table summed [^[u8 4] column] (reduce +% (as u8 0) column))\n\
         (defcircuit c [^:secret ^[[u8 4] 3] m]\n\
           (loop [i 0, ^u8 done (+% (nth (nth m 1) 2) (nth (nth m 2) 0))]\n\
             (if (< i 3) (recur (inc i) (+% done (summed (nth m i)))) (publish done))))",
        &["[[1 2 3 4] [5 6 7 8] [9 10 11 12]]"],
    ),
    (
        "(defn ^:table blended [^[gf256 2] column]\n\
           (reduce + (as gf256 [(as gf128 0) (as gf128 0)]) column))\n\
         (defcircuit c [^:secret ^[[gf256 2] 3] m]\n\
           (let [lead (loop [k 0, ^gf256 a (as gf256 [(as gf128 0) (as gf128 0)])]\n\
                        (if (< k 3) (recur (inc k) (+ a (nth (nth m k) 1))) a))]\n\
             (loop [i 0, ^gf256 done lead]\n\
               (if (< i 3) (recur (inc i) (+ done (blended (nth m i)))) (publish done)))))",
        &[
            "[[(as gf256 [(as gf128 1) (as gf128 2)]) (as gf256 [(as gf128 3) (as gf128 4)])] \
             [(as gf256 [(as gf128 5) (as gf128 6)]) (as gf256 [(as gf128 7) (as gf128 8)])] \
             [(as gf256 [(as gf128 9) (as gf128 10)]) (as gf256 [(as gf128 11) (as gf128 12)])]]",
        ],
    ),
    (
        HALVED,
        &["[[1 2 3 4] [5 6 7 8] [9 10 11 12] [13 14 15 16] [17 18 19 20] [21 22 23 24]]"],
    ),
];

const HALVED: &str = "(defn ^:table summed [^[u8 4] column] (reduce +% (as u8 0) column))\n\
                      (defcircuit c [^:secret ^[[u8 4] 6] m]\n\
                        (let [lead (loop [k 0, ^u8 a (as u8 0)]\n\
                                     (if (< k 3)\n\
                                       (recur (inc k) (bit-xor (+% a a) (nth (nth m (* 2 k)) 0)))\n\
                                       a))]\n\
                          (loop [i 0, ^u8 done lead]\n\
                            (if (< i 6)\n\
                              (recur (inc i) (if (= i 3) done (+% done (summed (nth m i)))))\n\
                              (publish done)))))";

/// Each way an argument that reads a secret input's stream stays keyed.
const KEYED: [(&str, &[&str], &[KeyCounts]); 4] = [
    (
        "(defn ^:table summed [^[u8 4] column] (reduce +% (as u8 0) column))\n\
         (defcircuit c [^:secret ^[[u8 4] 3] m]\n\
           (let [a (loop [i 0, ^u8 done (as u8 0)]\n\
                     (if (< i 3) (recur (inc i) (+% done (summed (nth m i)))) done))]\n\
             (publish (summed [a a a a]))))",
        &["[[1 2 3 4] [5 6 7 8] [9 10 11 12]]"],
        &[("user/summed::args", &[4, 4])],
    ),
    (
        "(defn ^:table summed [^[u8 4] column] (reduce +% (as u8 0) column))\n\
         (defcircuit c [^:secret ^[[u8 4] 3] m]\n\
           (loop [i 0, ^u8 done (as u8 0)]\n\
             (if (< i 3)\n\
               (recur (inc i) (let [row (nth m i)] (+% done (+% (summed row) (nth row 0)))))\n\
               (publish done))))",
        &["[[1 2 3 4] [5 6 7 8] [9 10 11 12]]"],
        &[("user/summed::args", &[1])],
    ),
    (
        "(defn ^:table summed [^[u8 4] column] (reduce +% (as u8 0) column))\n\
         (defn ^:table wrapped [^[u8 4] column] (+% (summed column) (as u8 1)))\n\
         (defcircuit c [^:secret ^[[u8 4] 3] m]\n\
           (loop [i 0, ^u8 done (as u8 0)]\n\
             (if (< i 3) (recur (inc i) (+% done (wrapped (nth m i)))) (publish done))))",
        &["[[1 2 3 4] [5 6 7 8] [9 10 11 12]]"],
        &[("user/wrapped::args", &[]), ("user/summed::args", &[4])],
    ),
    (
        "(defn ^:table summed [^[u8 4] column] (reduce +% (as u8 0) column))\n\
         (defcircuit c [^:secret ^[[u8 4] 2] m]\n\
           (loop [i 0, ^u8 done (as u8 0)]\n\
             (if (< i 2)\n\
               (recur (inc i)\n\
                 (loop [j 0, ^u8 a done]\n\
                   (if (< j 2) (recur (inc j) (+% a (summed (nth m j)))) a)))\n\
               (publish done))))",
        &["[[1 2 3 4] [5 6 7 8]]"],
        &[("user/summed::args", &[4])],
    ),
];

const WORD_STEP: &str = "(bit-xor (bit-xor a f) (bit-and x f))";
const FIELD_STEP: &str = "(+ (+ a x) (* x f))";

/// Each value type, read whole and through bits, witness and fixed.
const TYPES: [(&str, &str, &str, &str); 12] = [
    ("bit", WORD_STEP, "1", "b16"),
    ("(u 7)", WORD_STEP, "100", "b16"),
    ("u8", WORD_STEP, "200", "b16"),
    ("u32", WORD_STEP, "4000000000", "b64"),
    ("(u 33)", WORD_STEP, "8000000000", ""),
    ("u64", WORD_STEP, "16000000000000000000", ""),
    ("gf8", FIELD_STEP, "201", "b16"),
    ("gf16", FIELD_STEP, "40001", "b32"),
    ("gf32", FIELD_STEP, "4000000001", "b64"),
    ("gf64", FIELD_STEP, "16000000000000000001", ""),
    ("gf128", FIELD_STEP, "36893488147419103233", ""),
    (
        "gf256",
        FIELD_STEP,
        "[(as gf128 36893488147419103233) (as gf128 3)]",
        "",
    ),
];

/// Each gf256 form, fixed, staged from pieces, loop start, `inv`,
/// `/`, unasserted `=`, slices and calls, on nonzero high halves.
const WIDES: [(&str, &[&str]); 8] = [
    (
        "(def LO [(as gf128 3) (as gf128 7)])\n\
         (def HI [(as gf128 5) (as gf128 9)])\n\
         (defcircuit c [^:secret ^gf256 x]\n\
           (publish x)\n\
           (loop [i 0, ^gf256 a x]\n\
             (if (< i 2) (recur (inc i) (+ a (as gf256 [(nth LO i) (nth HI i)]))) (publish a))))",
        &["(as gf256 [(as gf128 11) (as gf128 13)])"],
    ),
    (
        "(defcircuit c [^:secret ^gf256 x]\n\
           (publish x)\n\
           (loop [i 0, ^gf256 a x]\n\
             (if (< i 2)\n\
               (recur (inc i)\n\
                 (* a (nth [(as gf256 [(as gf128 3) (as gf128 5)]) (as gf256 [(as gf128 7) (as gf128 9)])] i)))\n\
               (publish a))))",
        &["(as gf256 [(as gf128 11) (as gf128 13)])"],
    ),
    (
        "(defcircuit c [^:secret ^gf256 x]\n\
           (publish x)\n\
           (loop [i 0, ^gf256 a (as gf256 [(as gf128 7) (as gf128 11)])]\n\
             (if (< i 2) (recur (inc i) (+ (* a x) x)) (publish a))))",
        &["(as gf256 [(as gf128 3) (as gf128 5)])"],
    ),
    (
        "(defcircuit c [^:secret ^gf256 x] (publish x) (publish (inv x)))",
        &["(as gf256 [(as gf128 3) (as gf128 5)])"],
    ),
    (
        "(defcircuit c [^:secret ^gf256 x ^:secret ^gf256 y]\n\
           (publish x) (publish y)\n\
           (loop [i 0, ^gf256 a x] (if (< i 2) (recur (inc i) (/ a y)) (publish a))))",
        &[
            "(as gf256 [(as gf128 3) (as gf128 5)])",
            "(as gf256 [(as gf128 7) (as gf128 9)])",
        ],
    ),
    (
        "(defcircuit c [^:secret ^gf256 x ^:secret ^gf256 y ^:secret ^gf256 z]\n\
           (publish x) (publish y) (publish z) (publish (= x y)) (publish (= x z)))",
        &[
            "(as gf256 [(as gf128 3) (as gf128 5)])",
            "(as gf256 [(as gf128 3) (as gf128 9)])",
            "(as gf256 [(as gf128 3) (as gf128 5)])",
        ],
    ),
    (
        "(defcircuit c [^:secret ^gf256 x]\n\
           (publish x) (publish (bit x 200)) (publish (slice x 100 164)))",
        &[
            "(as gf256 [(as gf128 36893488147419103233) (as gf128 340282366920938463463374607431768211455)])",
        ],
    ),
    (
        "(defn ^:table f [^gf256 x] (+ x (as gf256 [(as gf128 29) (as gf128 43)])))\n\
         (defcircuit c [^:secret ^gf256 x]\n\
           (publish x) (publish (f x)) (publish (f (as gf256 [(as gf128 7) (as gf128 11)])))\n\
           (loop [i 0, ^gf256 a x]\n\
             (if (< i 2)\n\
               (recur (inc i)\n\
                 (+ a (f (nth [(as gf256 [(as gf128 3) (as gf128 5)]) (as gf256 [(as gf128 7) (as gf128 9)])] i))))\n\
               (publish a))))",
        &["(as gf256 [(as gf128 3) (as gf128 5)])"],
    ),
];

/// Each kind of root against its degree.
const ROOTS: [(&str, &[&str]); 19] = [
    (
        "(defcircuit c [^:secret ^u32 x]\n\
           (publish x)\n\
           (loop [i 0, ^u32 a x] (if (< i 2) (recur (inc i) (+ a 1)) (publish a))))",
        &["(as u32 9)"],
    ),
    (
        "(defcircuit c [^:secret ^gf8 x ^:secret ^gf8 y ^:secret ^gf8 z ^:secret ^gf8 w]\n\
           (publish x) (publish y) (publish z) (publish w)\n\
           (publish (commit (* (* (* x y) z) w))))",
        &["(as gf8 3)", "(as gf8 5)", "(as gf8 7)", "(as gf8 11)"],
    ),
    (
        "(defcircuit c [^:secret ^gf8 x] (publish x) (publish (inv x)))",
        &["(as gf8 9)"],
    ),
    (
        "(defcircuit c [^:secret ^gf8 x ^:secret ^gf8 y]\n\
           (publish x) (publish y)\n\
           (loop [i 0, ^gf8 a x] (if (< i 2) (recur (inc i) (/ a y)) (publish a))))",
        &["(as gf8 9)", "(as gf8 13)"],
    ),
    (
        "(defcircuit c [^:secret ^u32 x ^:secret ^u32 y]\n\
           (publish x) (publish y) (publish (if (< x y) x y)))",
        &["(as u32 9)", "(as u32 4)"],
    ),
    (
        "(defcircuit c [^:secret ^u32 x ^:secret ^u32 y]\n\
           (publish x) (publish y) (assert= (+% x y) (+% y x)))",
        &["(as u32 9)", "(as u32 4)"],
    ),
    (
        "(defcircuit c [^:secret ^(u 7) x ^:secret ^(u 7) y] (publish x) (publish y) (publish (+% x y)))",
        &["(as (u 7) 100)", "(as (u 7) 90)"],
    ),
    (
        "(defcircuit c [^:secret ^u32 x ^:secret ^u32 y]\n\
           (publish x) (publish y)\n\
           (loop [i 0, ^u32 a x] (if (< i 2) (recur (inc i) (bit-xor a (bit-and a y))) (publish a))))",
        &["(as u32 9)", "(as u32 12)"],
    ),
    (
        "(defcircuit c [^:secret ^u8 x]\n\
           (publish x) (publish (quot x 3)) (publish (rem x 3)))",
        &["(as u8 100)"],
    ),
    (
        "(defcircuit c [^:secret ^u32 x ^:secret ^u32 y]\n\
           (publish x) (publish y) (publish (quot x y)))",
        &["(as u32 100)", "(as u32 7)"],
    ),
    (
        "(defcircuit c [^:secret ^gf8 x] (publish x) (publish (sqrt x)))",
        &["(as gf8 9)"],
    ),
    (
        "(defcircuit c [^:secret ^bit b] (publish b) (assert b))",
        &["(as bit 1)"],
    ),
    (
        "(defcircuit c [^:secret ^gf8 x ^:secret ^gf8 y]\n\
           (publish x) (publish y)\n\
           (let [z ^:unsafe (hint (* x y))] (assert= (* x y) z) (publish z)))",
        &["(as gf8 3)", "(as gf8 5)"],
    ),
    (
        "(defcircuit c [^:secret ^gf8 x ^:secret ^gf8 y]\n\
           (publish x) (publish y)\n\
           (loop [i 0, ^gf8 a x]\n\
             (if (< i 2) (do (assert= (* a y) ^:unsafe (hint (* a y))) (recur (inc i) (+ a 1))) (publish a))))",
        &["(as gf8 3)", "(as gf8 5)"],
    ),
    (
        "(defcircuit c [^:secret ^gf8 x ^:secret ^gf8 y ^:secret ^gf8 z ^:secret ^gf8 w]\n\
           (publish x) (publish y) (publish z) (publish w)\n\
           (loop [i 0, ^gf8 a x] (if (< i 2) (recur (inc i) (* (* (* a y) z) w)) (publish a))))",
        &["(as gf8 3)", "(as gf8 5)", "(as gf8 7)", "(as gf8 11)"],
    ),
    (
        "(defcircuit c [^:secret ^gf8 x ^:secret ^gf8 y ^:secret ^gf8 z ^:secret ^gf8 w]\n\
           (publish x) (publish y) (publish z) (publish w)\n\
           (let [p ^:unsafe (hint (* (* (* x y) z) w))] (assert= (* (* (* x y) z) w) p) (publish p)))",
        &["(as gf8 3)", "(as gf8 5)", "(as gf8 7)", "(as gf8 11)"],
    ),
    (
        "(defcircuit c [^:secret ^gf8 x ^:secret ^gf8 y]\n\
           (publish x) (publish y)\n\
           (loop [i 0, ^gf8 a (* x y)] (if (< i 2) (recur (inc i) (+ a x)) (publish a))))",
        &["(as gf8 3)", "(as gf8 5)"],
    ),
    (
        "(defcircuit c [^:secret ^gf8 x ^:secret ^gf8 y ^:secret ^gf8 z ^:secret ^gf8 w]\n\
           (publish x) (publish y) (publish z) (publish w)\n\
           (loop [i 0, ^gf8 a (* (* (* x y) z) w)] (if (< i 2) (recur (inc i) (+ a x)) (publish a))))",
        &["(as gf8 3)", "(as gf8 5)", "(as gf8 7)", "(as gf8 11)"],
    ),
    (
        "(defcircuit c [^:secret ^bit x ^:secret ^bit y ^:secret ^bit z]\n\
           (publish x) (publish y) (publish z)\n\
           (loop [i 0, ^bit a x]\n\
             (if (< i 2) (do (assert (bit-and (bit-and a y) z)) (recur (inc i) (bit-and a y))) (publish a))))",
        &["(as bit 1)", "(as bit 1)", "(as bit 1)"],
    ),
];

/// Each place of an assertion against the scope computing its `=`.
const PLACEMENTS: [&str; 6] = [
    "(defcircuit c [^:secret ^u32 a ^:secret ^u32 b ^:secret ^u32 x]\n\
       (publish a) (publish b)\n\
       (let [same (= a b)]\n\
         (loop [i 0, ^u32 acc x]\n\
           (if (< i 2)\n\
             (do (if (= i 1) (assert same) nil) (recur (inc i) (+% acc 1)))\n\
             (publish acc)))))",
    "(defcircuit c [^:secret ^u32 a ^:secret ^u32 b ^:secret ^u32 x]\n\
       (publish a) (publish b)\n\
       (let [same (= a b)]\n\
         (publish (loop [i 0, ^u32 acc x] (if (< i 2) (recur (inc i) (+% acc 1)) acc)))\n\
         (assert same)))",
    "(defcircuit c [^:secret ^u32 a ^:secret ^u32 b ^:secret ^u32 x]\n\
       (publish a) (publish b)\n\
       (let [same (= a b)]\n\
         (publish (loop [i 0, ^u32 acc x] (if (< i 2) (recur (inc i) (+% acc 1)) acc)))\n\
         (loop [j 0, ^u32 acc x]\n\
           (if (< j 2) (do (assert same) (recur (inc j) (+% acc 3))) (publish acc)))))",
    "(defcircuit c [^:secret ^u32 a ^:secret ^u32 b ^:secret ^u32 x]\n\
       (publish a) (publish b)\n\
       (let [same (= a b)]\n\
         (loop [i 0, ^u32 acc x]\n\
           (if (< i 2) (recur (inc i) (+% acc 1)) (do (assert same) (publish acc))))))",
    "(defcircuit c [^:secret ^u32 a ^:secret ^u32 b ^:secret ^u32 x]\n\
       (publish a) (publish b)\n\
       (publish (loop [i 0, ^u32 acc x]\n\
         (if (< i 2)\n\
           (let [same (= a b)\n\
                 t (loop [j 0, ^u32 d acc] (if (< j 2) (recur (inc j) (+% d 1)) d))]\n\
             (assert same)\n\
             (recur (inc i) t))\n\
           acc))))",
    "(defcircuit c [^:secret ^u32 a ^:secret ^u32 b ^:secret ^u32 x]\n\
       (publish a) (publish b)\n\
       (publish (loop [i 0, ^u32 acc x]\n\
         (if (< i 2)\n\
           (let [same (loop [j 0, ^u32 d acc] (if (< j 2) (recur (inc j) (+% d 1)) (= a b)))]\n\
             (assert same)\n\
             (recur (inc i) (+% acc 1)))\n\
           acc))))",
];

const CALLEES: &str = "(defn ^:table f [^u32 x] (+% x 1))\n\
                       (defn ^:table h [^u32 x] (f (f x)))\n\
                       (defn ^:table ^{:protocol :pair} g [^u32 v]\n\
                         (loop [i 0, v v] (if (< i 1) (recur (inc i) (+% v 1)) v)))\n";

/// Each order the bus ranks calls in and each kind of
/// key it reads, across call sites, tables and loops,
/// and a call under an arm no iteration takes.
const CALLS: [&str; 9] = [
    "(defcircuit c [^:secret ^u32 x ^:secret ^u32 y]\n\
       (publish x) (publish y) (publish (f x)) (publish (f y)))",
    "(defcircuit c [^:secret ^u32 x ^:secret ^u32 y]\n\
       (publish x) (publish y) (publish (f (f x))))",
    "(defcircuit c [^:secret ^u32 x ^:secret ^u32 y]\n\
       (publish x) (publish y) (publish (h y)))",
    "(defcircuit c [^:secret ^u32 x ^:secret ^u32 y]\n\
       (publish x) (publish y)\n\
       (loop [i 0, ^u32 a x] (if (< i 3) (recur (inc i) (f a)) (publish a))))",
    "(defcircuit c [^:secret ^u32 x ^:secret ^u32 y]\n\
       (publish x) (publish y)\n\
       (loop [i 0, ^u32 a y] (if (< i 2) (recur (inc i) (g a)) (publish a))))",
    "(defcircuit c [^:secret ^u32 x ^:secret ^u32 y]\n\
       (publish x) (publish y) (publish (f x)) (publish (h y)))",
    "(defcircuit c [^:secret ^u32 x ^:secret ^u32 y]\n\
       (publish x) (publish y)\n\
       (loop [i 0, ^u32 a x]\n\
         (if (< i 2) (recur (inc i) (+% a (f (nth [(as u32 1) (as u32 2)] i)))) (publish a))))",
    "(defn ^:table b [^u32 x ^bit w] [(bit x 0) w])\n\
     (defcircuit c [^:secret ^u32 x ^:secret ^u32 y]\n\
       (publish x) (publish y) (publish (b y (bit x 2))))",
    "(defcircuit c [^:secret ^u32 x ^:secret ^u32 y]\n\
       (publish x) (publish y)\n\
       (loop [i 0, ^u32 a x]\n\
         (if (< i 2)\n\
           (recur (inc i) (+% a 1))\n\
           (if (= i 9) (recur (inc i) (f a)) (publish a)))))",
];

const MOUNTED: &str = "(defn ^:mount ^{:protocol :pair} twice [^u32 x]\n\
                         (loop [i 0, x x] (if (< i 2) (recur (inc i) (+% x x)) x)))\n\
                       (defn ^:mount thrice [^u32 x]\n\
                         (loop [i 0, ^u32 a x] (if (< i 3) (recur (inc i) (+% a x)) a)))\n\
                       (defcircuit c [^:secret ^u32 x] (publish (twice x)) (publish (thrice x)))";

/// Bus with the count of keys each of its requests holds in the report.
type KeyCounts = (&'static str, &'static [usize]);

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

    fn witnessed(&mut self, name: &str, statics: &[&str], inputs: &[&str]) -> Vec<Block256> {
        let statics: Vec<Value> = statics
            .iter()
            .map(|text| self.value("static.hk", text))
            .collect();
        let inputs: Vec<Value> = inputs
            .iter()
            .map(|text| self.value("input.hk", text))
            .collect();

        let assembly = self
            .interp
            .assemble(&self.sources, name, &statics)
            .unwrap_or_else(|diagnostic| panic!("{}", diagnostic.display(&self.sources)));

        let program = assembly.build::<Block256>(&self.interp).unwrap();

        let (instance, witness) = assembly
            .witness::<Block256>(&mut self.interp, &inputs)
            .unwrap_or_else(|diagnostic| panic!("{}", diagnostic.display(&self.sources)));

        let report = preflight::preflight(&program, &instance, &witness).unwrap();

        assert!(report.is_clean(), "{}", failures(&report));

        instance.public_inputs().to_vec()
    }

    fn assembly(&mut self, name: &str, statics: &[&str]) -> Assembly {
        let statics: Vec<Value> = statics
            .iter()
            .map(|text| self.value("static.hk", text))
            .collect();

        self.interp
            .assemble(&self.sources, name, &statics)
            .unwrap_or_else(|diagnostic| panic!("{}", diagnostic.display(&self.sources)))
    }

    fn statement(
        &mut self,
        assembly: &Assembly,
        inputs: &[&str],
    ) -> (ProgramInstance<Block256>, ProgramWitness<Block256>) {
        let inputs: Vec<Value> = inputs
            .iter()
            .map(|text| self.value("input.hk", text))
            .collect();

        assembly
            .witness::<Block256>(&mut self.interp, &inputs)
            .unwrap_or_else(|diagnostic| panic!("{}", diagnostic.display(&self.sources)))
    }

    fn forged(
        &mut self,
        name: &str,
        inputs: &[&str],
        tamper: impl FnOnce(&mut ProgramWitness<Block256>),
    ) -> Vec<(usize, &'static str)> {
        let assembly = self.assembly(name, &[]);
        let program = assembly.build::<Block256>(&self.interp).unwrap();
        let inputs: Vec<Value> = inputs
            .iter()
            .map(|text| self.value("input.hk", text))
            .collect();

        let (instance, mut witness) = assembly
            .witness::<Block256>(&mut self.interp, &inputs)
            .unwrap_or_else(|diagnostic| panic!("{}", diagnostic.display(&self.sources)));

        tamper(&mut witness);

        let report = preflight::preflight(&program, &instance, &witness).unwrap();

        report
            .constraint_violations
            .iter()
            .map(|violation| (violation.row_idx, violation.label.unwrap_or_default()))
            .collect()
    }

    fn scribbled(&mut self, name: &str, statics: &[&str], inputs: &[&str]) {
        let statics: Vec<Value> = statics
            .iter()
            .map(|text| self.value("static.hk", text))
            .collect();
        let inputs: Vec<Value> = inputs
            .iter()
            .map(|text| self.value("input.hk", text))
            .collect();

        let assembly = self
            .interp
            .assemble(&self.sources, name, &statics)
            .unwrap_or_else(|diagnostic| panic!("{}", diagnostic.display(&self.sources)));

        let program = assembly.build::<Block256>(&self.interp).unwrap();

        let (instance, witness) = assembly
            .witness::<Block256>(&mut self.interp, &inputs)
            .unwrap_or_else(|diagnostic| panic!("{}", diagnostic.display(&self.sources)));

        let config = ScribbleConfig::default().cases(128);

        assert_all_caught_all_targets(&program, &instance, &witness, config);
    }

    fn swept(&mut self, name: &str, inputs: &[&str]) -> Vec<Mutation> {
        let assembly = self.assembly(name, &[]);
        let program = assembly.build::<Block256>(&self.interp).unwrap();
        let inputs: Vec<Value> = inputs
            .iter()
            .map(|text| self.value("input.hk", text))
            .collect();

        let (instance, witness) = assembly
            .witness::<Block256>(&mut self.interp, &inputs)
            .unwrap_or_else(|diagnostic| panic!("{}", diagnostic.display(&self.sources)));

        let chiplets = witness.chiplet_traces.iter().enumerate();
        let targets = iter::once((Target::Main, &witness.trace))
            .chain(chiplets.map(|(at, trace)| (Target::Chiplet(at), trace)));

        let mut escaped = Vec::new();
        for (target, trace) in targets {
            for (col, column) in trace.columns.iter().enumerate() {
                let width = match column.column_type() {
                    ColumnType::Bit => 1,
                    ty => 8 * ty.byte_size(),
                };

                for row in 0..column.len() {
                    for bit in 0..width {
                        let mutation = Mutation::BitFlip {
                            target,
                            col,
                            row,
                            mask: 1 << bit,
                        };

                        let verdict =
                            check_single_mutation(&program, &instance, &witness, &mutation);

                        if matches!(verdict, Verdict::Escaped) {
                            escaped.push(mutation);
                        }
                    }
                }
            }
        }

        escaped
    }

    fn published(&mut self, name: &str, statics: &[&str], inputs: &[&str]) -> Vec<Block256> {
        let statics: Vec<Value> = statics
            .iter()
            .map(|text| self.value("static.hk", text))
            .collect();
        let inputs: Vec<Value> = inputs
            .iter()
            .map(|text| self.value("input.hk", text))
            .collect();

        let run = self
            .interp
            .run(name, &statics, &inputs)
            .unwrap_or_else(|_| panic!("run of {name}"));

        let mut words = Vec::new();
        for value in &run.published {
            leaves(value, &mut words);
        }

        words
    }
}

fn agreed(source: &str, inputs: &[&str]) -> Session {
    let mut session = Session::new(&[("test.hk", source)]);
    let publics = session.witnessed("c", &[], inputs);

    assert_eq!(publics, session.published("c", &[], inputs), "{source}");
    assert_eq!(session.swept("c", inputs), [], "{source}");

    session
}

fn corpus(source: &str, inputs: &[&str]) {
    agreed(source, inputs).scribbled("c", &[], inputs);
}

fn proved(source: &str, inputs: &[&str]) {
    let mut session = Session::new(&[("test.hk", source)]);

    let assembly = session.assembly("c", &[]);
    let program = assembly.build::<Block256>(&session.interp).unwrap();
    let (instance, witness) = session.statement(&assembly, inputs);

    assert_verifies(&program, (&instance, &witness), &config());
}

fn key_counts(report: &str, bus: &str) -> Vec<usize> {
    let request = format!("[:bus {bus} :request ");

    report
        .lines()
        .filter_map(|line| line.strip_prefix(request.as_str()))
        .map(|rest| {
            let keys = rest
                .split(['[', ']'])
                .nth(1)
                .unwrap_or_else(|| panic!("request of {bus} lists no key: {rest}"));

            keys.split_whitespace().count()
        })
        .collect()
}

fn words(trace: &ColumnTrace) -> impl Iterator<Item = usize> + '_ {
    (0..trace.columns.len()).filter(|&column| matches!(trace.columns[column], TraceColumn::B32(_)))
}

fn physical(expansions: &[Expansion], target: impl Fn(Expansion) -> bool) -> usize {
    let mut column = 0;
    for &expansion in expansions {
        if target(expansion) {
            return column;
        }

        column += match expansion {
            Expansion::PassThrough { count, .. }
            | Expansion::ExpandBits { count, .. }
            | Expansion::ControlBits { count } => count as usize,
            Expansion::ReusePassThrough { .. } => 0,
        };
    }

    panic!("no such expansion in {expansions:?}");
}

fn place(trace: &mut ColumnTrace, first: usize, kernel: Kernel, groups: &[[u128; 2]]) {
    let bits = Storage::B32.bits() as usize;

    let mut at = 0;
    for (group, value) in kernel.cells().zip(groups) {
        let width = match group {
            Cell::Bits(width) => usize::from(width),
            Cell::Field(_) => continue,
        };

        for bit in 0..width {
            let (column, shift) = (first + (at + bit) / bits, (at + bit) % bits);
            let kept = cell::b32_at(trace, column, 0) & !(1 << shift);
            let set = (value[0] >> bit) as u32 & 1;

            cell::set_b32(trace, column, 0, kept | set << shift);
        }

        at += width;
    }
}

fn leaves(value: &Value, out: &mut Vec<Block256>) {
    match (value.word(), value.field(), value.items()) {
        (Some((_, bits)), _, _) => out.push(Block256::from(u128::from(bits))),
        (_, Some((tower, coordinates)), _) => {
            let halves = &coordinates[..tower.bits().div_ceil(128) as usize];
            out.extend(halves.iter().map(|&half| Block256::from(half)));
        }
        (_, _, Some(items)) => {
            for item in items {
                leaves(item, out);
            }
        }
        _ => panic!("published value of words and field elements"),
    }
}

fn failures(report: &PreflightReport<Block256>) -> String {
    let mut text = String::new();
    for violation in report.constraint_violations.iter().take(8) {
        text.push_str(&format!(
            "root {} {:?} row {} {:?}\n",
            violation.constraint_idx, violation.label, violation.row_idx, violation.table
        ));
    }

    for violation in report.boundary_violations.iter().take(8) {
        text.push_str(&format!(
            "boundary {} row {} column {} {:?}\n",
            violation.bc_idx, violation.row_idx, violation.col_idx, violation.table
        ));
    }

    for violation in report.fixed_column_violations.iter().take(8) {
        text.push_str(&format!(
            "fixed {} row {} column {} {:?}\n",
            violation.pin_idx, violation.row_idx, violation.col_idx, violation.table
        ));
    }

    for bus in report.bus_diagnostics.iter().take(8) {
        let rows = &bus.mismatching_rows[..bus.mismatching_rows.len().min(8)];

        text.push_str(&format!(
            "bus {} imbalance {} rows {:?} clocks {:?} conflict {} inert {}\n",
            bus.bus_id, bus.bus_imbalance, rows, bus.clock_collisions, bus.kind_conflict, bus.inert
        ));
    }

    text
}

fn config() -> Config {
    Config {
        num_queries: 2,
        fold_arity_log: 1,
        early_stop_vars: 1,
        ..Config::dev()
    }
}

fn twice(column: &TraceColumn) -> TraceColumn {
    match column {
        TraceColumn::Bit(cells) => TraceColumn::Bit(cells.repeat(2)),
        TraceColumn::B8(cells) => TraceColumn::B8(cells.repeat(2)),
        TraceColumn::B16(cells) => TraceColumn::B16(cells.repeat(2)),
        TraceColumn::B32(cells) => TraceColumn::B32(cells.repeat(2)),
        TraceColumn::B64(cells) => TraceColumn::B64(cells.repeat(2)),
        TraceColumn::B128(cells) => TraceColumn::B128(cells.repeat(2)),
    }
}

#[test]
fn gf8_spare_bits_forgery() {
    let source = "(defcircuit c [^:public ^gf8 k ^:secret ^{:store b16 :views #{:bits :word}} ^gf8 y]\n\
                    (assert= (+ (* y y) y) k))";

    let mut session = Session::new(&[("test.hk", source)]);

    let assembly = session.assembly("c", &[]);
    let program = assembly.build::<Block256>(&session.interp).unwrap();

    let image = |y: u8| {
        let y = Block8::from(y);

        (y * y + y).0
    };

    // `y² + y = k` has no gf8 root where the trace of `k` is 1,
    // and two in gf16, where that trace is always 0.
    let k = (1..=u8::MAX)
        .find(|&k| (0..=u8::MAX).all(|y| image(y) != k))
        .unwrap();

    let root = (256..=u16::MAX)
        .find(|&y| {
            let y = Block16::from(y);

            y * y + y == Block16::from(u16::from(k))
        })
        .unwrap();

    let honest = session.statement(
        &assembly,
        &[&format!("(as gf8 {})", image(3)), "(as gf8 3)"],
    );
    let mut forged = session.statement(&assembly, &[&format!("(as gf8 {k})"), "(as gf8 0)"]);

    let layout = session.interp.layout("c", &[]).unwrap();
    let column = physical(layout.expansions(0).unwrap(), |expansion| {
        expansion
            == Expansion::ExpandBits {
                count: 1,
                storage: Storage::B16,
            }
    });

    cell::set_b16(&mut forged.1.trace, column, 0, root);

    let fault = Fault {
        constraint_rows: &[(TableId::Main, 0, Some("tail user/c"))],
        ..Fault::NONE
    };

    assert_rejected(
        &program,
        (&honest.0, &honest.1),
        (&forged.0, &forged.1),
        fault,
        &config(),
    );
}

#[test]
fn arena_tail_bit_forgery() {
    let mut session = Session::new(&[("fib.hk", FIB)]);

    let assembly = session.assembly("app.fib/fib", &["10"]);
    let program = assembly.build::<Block256>(&session.interp).unwrap();

    let (instance, mut witness) = assembly
        .witness::<Block256>(&mut session.interp, &[])
        .unwrap();

    // fib commits its states' words first, then
    // the carry arena whose bit 31 no carry takes.
    cell::xor_b32(&mut witness.trace, 2, 5, 1 << 31);

    let report = preflight::preflight(&program, &instance, &witness).unwrap();

    let failed: Vec<(usize, Option<&str>)> = report
        .constraint_violations
        .iter()
        .map(|violation| (violation.row_idx, violation.label))
        .collect();

    assert_eq!(failed, [(5, Some("tail app.fib/fib"))]);
}

#[test]
fn copy_forgery() {
    let source = "(defcircuit c [^:secret ^u32 x]\n\
                    (publish (+% x (loop [i 0, ^u32 a 1] (if (< i 3) (recur (inc i) (+% a a)) a)))))";

    let mut session = Session::new(&[("test.hk", source)]);

    let failed = session.forged("c", &["(as u32 2882343476)"], |witness| {
        let column = words(&witness.trace)
            .find(|&column| {
                (0..4).all(|row| cell::b32_at(&witness.trace, column, row) == 2_882_343_476)
            })
            .unwrap();

        cell::xor_b32(&mut witness.trace, column, 1, 1);
    });

    assert_eq!(
        failed,
        [
            (0, "copy test.hk:1:30"),
            (1, "copy test.hk:1:30"),
            (1, "define test.hk:2:10"),
        ]
    );
}

#[test]
fn stream_forgery() {
    let source = "(defcircuit c [^:secret ^[u32 3] xs]\n\
                    (publish xs)\n\
                    (loop [i 0, ^u32 a 0] (if (< i 3) (recur (inc i) (bit-xor a (nth xs i))) (publish a))))";

    let mut session = Session::new(&[("test.hk", source)]);

    let failed = session.forged("c", &["[286331153 572662306 858993459]"], |witness| {
        let trace = &witness.trace;
        let column = words(trace)
            .find(|&column| {
                cell::b32_at(trace, column, 0) == 286_331_153
                    && cell::b32_at(trace, column, 1) == 572_662_306
            })
            .unwrap();

        cell::xor_b32(&mut witness.trace, column, 1, 1);
    });

    assert!(
        failed
            .iter()
            .any(|&(row, label)| row == 1 && label.starts_with("tie ")),
        "{failed:?}"
    );
}

#[test]
fn reader_corpus() {
    for (source, inputs) in READERS {
        corpus(source, inputs);
    }
}

#[test]
fn shared_corpus() {
    for (source, inputs) in SHARED {
        corpus(source, inputs);
        proved(source, inputs);
    }
}

#[test]
fn passed_corpus() {
    for (source, inputs) in PASSED {
        corpus(source, inputs);
        proved(source, inputs);
    }
}

#[test]
fn keyed_corpus() {
    for (source, inputs, buses) in KEYED {
        corpus(source, inputs);
        proved(source, inputs);

        let mut session = Session::new(&[("test.hk", source)]);
        let report = session.assembly("c", &[]).render().to_string();

        for &(bus, keys) in buses {
            assert_eq!(key_counts(&report, bus), keys, "{bus}\n{report}");
        }
    }
}

#[test]
fn bind_splits_where_callee_rows_break() {
    let mut session = Session::new(&[("test.hk", HALVED)]);
    let report = session.assembly("c", &[]).render().to_string();

    let ends = |side: &str| {
        let endpoint = format!("[:bus user/c::tape {side} ");

        report
            .lines()
            .filter(|line| line.starts_with(endpoint.as_str()))
            .count()
    };

    // The first loop reads rows 0, 2 and 4 of `m`. `summed` skips row 3 and holds
    // them in blocks 0, 2 and 3, a step no one bind takes, which splits it in two.
    assert_eq!((ends(":request"), ends(":response")), (2, 2), "{report}");
}

#[test]
fn tape_only_callee_witness() {
    let source = "(defn ^:table matched [^[u8 2] pair]\n\
                    (assert= (nth pair 0) (nth pair 1))\n\
                    (as u32 1))\n\
                  (defcircuit c [^:secret ^[[u8 2] 8] m]\n\
                    (loop [i 0, ^u32 done (as u32 0)]\n\
                      (if (< i 8) (recur (inc i) (+% done (matched (nth m i)))) (publish done))))";
    let inputs = ["[[1 1] [2 2] [3 3] [4 4] [5 5] [6 6] [7 7] [8 8]]"];

    agreed(source, &inputs);
    proved(source, &inputs);
}

#[test]
fn empty_last_row_witness() {
    let source = "(defcircuit c [^:secret ^[[u8 2] 8] m]\n\
                    (loop [i 0, ^u32 done (as u32 0)]\n\
                      (if (< i 8)\n\
                        (do (assert= ((m i) 0) ((m i) 1))\n\
                          (publish ((m i) 0))\n\
                          (recur (inc i) (+% done 1)))\n\
                        done)))";
    let inputs = ["[[1 1] [2 2] [3 3] [4 4] [5 5] [6 6] [7 7] [8 8]]"];

    corpus(source, &inputs);
    proved(source, &inputs);
}

#[test]
fn shared_slot_forgery() {
    let crossed = "(defcircuit c [^:secret ^[[u32 4] 3] m]\n\
                     (let [mixed (loop [k 0, ^u32 a 0]\n\
                                   (if (< k 4)\n\
                                     (recur (inc k) (bit-xor (bit-xor a (nth (nth m 0) k))\n\
                                                             (bit-xor (nth (nth m 1) k) (nth (nth m 2) k))))\n\
                                     a))]\n\
                       (loop [i 0, ^u32 b 252645135]\n\
                         (if (< i 3)\n\
                           (recur (inc i) (reduce bit-xor b (nth m i)))\n\
                           (publish [mixed b])))))";

    let turned = "(defcircuit c [^:secret ^[u32 4] v]\n\
                    (let [mixed (loop [i 0, ^u32 a 0]\n\
                                  (if (< i 4) (recur (inc i) (bit-xor a (nth v i))) a))]\n\
                      (loop [i 0, ^u32 b 252645135]\n\
                        (if (< i 4)\n\
                          (recur (inc i) (bit-xor b (nth v (- 3 i))))\n\
                          (publish [mixed b])))))";

    let passed = "(defn ^:table folded [^[u32 4] column] (reduce bit-xor (as u32 0) column))\n\
                  (defcircuit c [^:secret ^[[u32 4] 3] m]\n\
                    (let [sums (loop [i 0, ^u32 a 0]\n\
                                 (if (< i 3) (recur (inc i) (bit-xor a (folded (nth m i)))) a))]\n\
                      (loop [k 0, ^u32 b 252645135]\n\
                        (if (< k 3)\n\
                          (recur (inc k) (bit-xor b (nth (nth m k) 0)))\n\
                          (publish [sums b])))))";

    let cases = [
        (
            crossed,
            "[[17 18 19 20] [33 34 35 36] [49 50 51 52]]",
            (17, 33),
            3,
        ),
        (
            turned,
            "[286331153 572662306 858993459 1145324612]",
            (1_145_324_612, 858_993_459),
            4,
        ),
        (
            passed,
            "[[17 18 19 20] [33 34 35 36] [49 50 51 52]]",
            (17, 33),
            3,
        ),
    ];

    for (source, input, reads, passes) in cases {
        let mut session = Session::new(&[("test.hk", source)]);

        let assembly = session.assembly("c", &[]);
        let program = assembly.build::<Block256>(&session.interp).unwrap();
        let honest = session.statement(&assembly, &[input]);
        let (instance, mut witness) = session.statement(&assembly, &[input]);

        let trace = &witness.trace;
        let rows = instance.num_rows();

        let (stream, first) = words(trace)
            .flat_map(|column| (0..rows - 1).map(move |row| (column, row)))
            .find(|&(column, row)| {
                let read = |row| cell::b32_at(trace, column, row);

                (read(row), read(row + 1)) == reads
            })
            .unwrap();

        let state = words(trace)
            .find(|&column| cell::b32_at(trace, column, first) == 252_645_135)
            .unwrap();

        let last = first + passes - 1;
        let folded = cell::b32_at(trace, state, last + 1);
        let held = (last + 1..rows)
            .take_while(|&row| cell::b32_at(trace, state, row) == folded)
            .count();

        cell::xor_b32(&mut witness.trace, stream, last, 1);

        for row in last + 1..=last + held {
            cell::xor_b32(&mut witness.trace, state, row, 1);
        }

        let mut publics = instance.public_inputs().to_vec();
        publics[1] = Block256::from(u128::from(folded ^ 1));

        let forged = ProgramInstance::new(instance.num_rows(), publics);
        let fault = Fault {
            buses: &["user/c::tape"],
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
}

#[test]
fn shared_input_forgery() {
    let source = "(defcircuit c [^:secret ^[u32 4] v]\n\
                    (loop [i 0, ^u32 b 252645135]\n\
                      (if (< i 4)\n\
                        (recur (inc i) (bit-xor (+% b b) (nth v i)))\n\
                        (publish [(nth v 3) b]))))";
    let input = "[286331153 572662306 858993459 1145324612]";

    let mut session = Session::new(&[("test.hk", source)]);

    let assembly = session.assembly("c", &[]);
    let program = assembly.build::<Block256>(&session.interp).unwrap();
    let honest = session.statement(&assembly, &[input]);
    let (instance, mut witness) = session.statement(&assembly, &[input]);

    let trace = &witness.trace;
    let rows = instance.num_rows();

    let (stream, first) = words(trace)
        .flat_map(|column| (0..rows - 1).map(move |row| (column, row)))
        .find(|&(column, row)| {
            let read = |row| cell::b32_at(trace, column, row);

            (read(row), read(row + 1)) == (286_331_153, 572_662_306)
        })
        .unwrap();

    assert_eq!(cell::b32_at(trace, stream, first + 3), 1_145_324_612);

    let direct: Vec<(usize, usize)> = words(trace)
        .filter(|&column| column != stream)
        .flat_map(|column| (0..rows).map(move |row| (column, row)))
        .filter(|&(column, row)| cell::b32_at(trace, column, row) == 1_145_324_612)
        .collect();

    for (column, row) in direct {
        cell::xor_b32(&mut witness.trace, column, row, 1);
    }

    let mut publics = instance.public_inputs().to_vec();
    publics[0] = Block256::from(1_145_324_613u128);

    let forged = ProgramInstance::new(instance.num_rows(), publics);
    let fault = Fault {
        buses: &["user/c::tape"],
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
fn shared_swap_forgery() {
    // Publishing `v` in order leaves the forged fold true for no secret.
    let source = "(defcircuit c [^:secret ^[u32 4] v]\n\
                    (let [mixed (loop [i 0, ^u32 a 0]\n\
                                  (if (< i 4)\n\
                                    (let [x (nth v i)]\n\
                                      (publish x)\n\
                                      (recur (inc i) (bit-xor a x)))\n\
                                    a))]\n\
                      (loop [i 0, ^u32 b 252645135]\n\
                        (if (< i 4)\n\
                          (recur (inc i) (bit-xor (+% b b) (nth v i)))\n\
                          (publish [mixed b])))))";
    let input = "[286331153 572662306 858993459 1145324612]";
    let swapped = "[572662306 286331153 858993459 1145324612]";

    let mut session = Session::new(&[("test.hk", source)]);

    let assembly = session.assembly("c", &[]);
    let program = assembly.build::<Block256>(&session.interp).unwrap();
    let honest = session.statement(&assembly, &[input]);
    let (instance, mut witness) = session.statement(&assembly, &[swapped]);

    let rows = instance.num_rows();
    let second_loop = words(&witness.trace)
        .flat_map(|column| (0..rows).map(move |row| (column, row)))
        .filter(|&(column, row)| cell::b32_at(&witness.trace, column, row) == 252_645_135)
        .map(|(_, row)| row)
        .min()
        .unwrap();

    let columns: Vec<usize> = words(&witness.trace).collect();
    for column in columns {
        for row in 0..second_loop {
            let kept = cell::b32_at(&honest.1.trace, column, row);

            cell::set_b32(&mut witness.trace, column, row, kept);
        }
    }

    let mut publics = honest.0.public_inputs().to_vec();
    let folded = publics.len() - 1;

    assert_ne!(publics[folded], instance.public_inputs()[folded]);

    publics[folded] = instance.public_inputs()[folded];

    let forged = ProgramInstance::new(instance.num_rows(), publics);
    let fault = Fault {
        buses: &["user/c::tape"],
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
fn type_corpus() {
    for (ty, step, value, store) in TYPES {
        let widened = format!("^{{:store {store} :views #{{:bits :word}}}} ");
        let stores = match store {
            "" => &[String::new()][..],
            _ => &[String::new(), widened][..],
        };

        for meta in stores {
            let source = format!(
                "(defcircuit c [^:secret {meta}^{ty} x]\n\
                   (publish x)\n\
                   (publish (bit x 0))\n\
                   (loop [i 0, ^{ty} a x]\n\
                     (if (< i 2)\n\
                       (let [f (nth [(as {ty} 1) (as {ty} 0)] i)] (recur (inc i) {step}))\n\
                       (publish a))))"
            );

            corpus(&source, &[&format!("(as {ty} {value})")]);
        }
    }
}

#[test]
fn root_corpus() {
    for (source, inputs) in ROOTS {
        corpus(source, inputs);
    }
}

#[test]
fn fib_witness() {
    let mut session = Session::new(&[("fib.hk", FIB)]);
    let publics = session.witnessed("app.fib/fib", &["10"], &[]);

    assert_eq!(publics, session.published("app.fib/fib", &["10"], &[]));
    assert_eq!(publics, [Block256::from(89u128)]);
}

#[test]
fn countdown_witness() {
    let source = "(defcircuit c [^:secret ^u32 x]\n\
                    (loop [i 0, ^u32 n x] (if (< i 5) (recur (inc i) (- n 1)) (publish n))))";

    let mut session = Session::new(&[("test.hk", source)]);
    let publics = session.witnessed("c", &[], &["(as u32 5)"]);

    assert_eq!(publics, [Block256::from(0u128)]);
}

#[test]
fn keccak_twin_witness() {
    let mut session = Session::new(&[("keccak.hk", KECCAK), ("test.hk", PERMUTE)]);

    let lanes: Vec<String> = (0..25).map(|lane| format!("(as u64 {lane})")).collect();
    let state = format!("[{}]", lanes.join(" "));

    let publics = session.witnessed("app.keccak/f", &[], &[&state]);

    assert_eq!(publics, session.published("app.keccak/f", &[], &[&state]));
}

#[test]
fn blake3_compress_witness() {
    let mut session = Session::new(&[("blake3.hk", BLAKE3), ("test.hk", COMPRESS)]);

    let inputs = [
        "[1 2 3 4 5 6 7 8]",
        "[9 10 11 12 13 14 15 16 17 18 19 20 21 22 23 24]",
        "7",
        "64",
        "11",
    ];

    let publics = session.witnessed("app.b3/compress", &[], &inputs);

    assert_eq!(publics, session.published("app.b3/compress", &[], &inputs));
}

#[test]
fn merkle_root_witness() {
    let mut session = Session::new(&[
        ("blake3.hk", BLAKE3),
        ("merkle.hk", MERKLE),
        ("test.hk", ROOT),
    ]);

    let inputs = ["[3 3 3 3 3 3 3 3]", PATH];

    let publics = session.witnessed("app.root/root", &["2"], &inputs);

    assert_eq!(publics, session.published("app.root/root", &["2"], &inputs));
}

#[test]
fn sponge_witness() {
    let mut session = Session::new(&[
        ("keccak.hk", KECCAK),
        ("sponge.hk", SPONGE),
        ("test.hk", HASH),
    ]);

    let block: Vec<String> = (0..17).map(|lane| lane.to_string()).collect();
    let blocks = format!("[[{0}] [{0}]]", block.join(" "));

    let publics = session.witnessed("app.sponge/hash", &[], &[&blocks]);

    assert_eq!(
        publics,
        session.published("app.sponge/hash", &[], &[&blocks])
    );
}

#[test]
fn itype_round_trip_witness() {
    let mut session = Session::new(&[("itype.hk", ITYPE), ("test.hk", ROUND_TRIP)]);

    assert_eq!(
        session.witnessed("app.itype/c", &[], &["(as u32 3735928559)"]),
        []
    );
}

#[test]
fn fib_scribble() {
    let mut session = Session::new(&[("fib.hk", FIB)]);
    session.scribbled("app.fib/fib", &["10"], &[]);
}

#[test]
fn countdown_scribble() {
    let source = "(defcircuit c [^:secret ^u32 x]\n\
                    (loop [i 0, ^u32 n x] (if (< i 5) (recur (inc i) (- n 1)) (publish n))))";

    let mut session = Session::new(&[("test.hk", source)]);
    session.scribbled("c", &[], &["(as u32 9)"]);
}

#[test]
fn keccak_twin_scribble() {
    let source = "(ns app.keccak (:require [lib.keccak :as k]))\n\
                  (defcircuit f [^:secret ^[u64 25] A] (publish A) (publish (k/keccak-f A)))";

    let mut session = Session::new(&[("keccak.hk", KECCAK), ("test.hk", source)]);

    let lanes: Vec<String> = (0..25).map(|lane| format!("(as u64 {lane})")).collect();

    session.scribbled("app.keccak/f", &[], &[&format!("[{}]", lanes.join(" "))]);
}

#[test]
fn blake3_compress_scribble() {
    let source = "(ns app.b3 (:require [lib.blake3 :as b3]))\n\
                  (defcircuit compress [^:secret ^[u32 8] h ^:secret ^[u32 16] m ^:secret ^u64 t\n\
                                        ^:secret ^u32 len ^:secret ^u32 flags]\n\
                    (publish h) (publish m) (publish t) (publish len) (publish flags)\n\
                    (publish (b3/compress h m t len flags)))";

    let mut session = Session::new(&[("blake3.hk", BLAKE3), ("test.hk", source)]);

    let inputs = [
        "[1 2 3 4 5 6 7 8]",
        "[9 10 11 12 13 14 15 16 17 18 19 20 21 22 23 24]",
        "7",
        "64",
        "11",
    ];

    session.scribbled("app.b3/compress", &[], &inputs);
}

#[test]
fn itype_round_trip_scribble() {
    let source = "(ns app.itype (:require [lib.itype :as it]))\n\
                  (defcircuit c [^:secret ^u32 w] (publish w) (assert= (it/encode (it/decode w)) w))";

    let mut session = Session::new(&[("itype.hk", ITYPE), ("test.hk", source)]);
    session.scribbled("app.itype/c", &[], &["(as u32 3735928559)"]);
}

#[test]
fn public_leaf_witness() {
    let source = "(defcircuit c [^:public ^u32 p ^:secret ^u32 x] (publish x))";

    let mut session = Session::new(&[("test.hk", source)]);
    let inputs = ["(as u32 7)", "(as u32 9)"];

    assert_eq!(
        session.witnessed("c", &[], &inputs),
        [Block256::from(7u128), Block256::from(9u128)]
    );
    assert_eq!(session.swept("c", &inputs), []);
}

#[test]
fn assertion_corpus() {
    let equal = ["(as u32 5)", "(as u32 5)", "(as u32 0)"];
    let differ = ["(as u32 1)", "(as u32 2)", "(as u32 0)"];

    for source in PLACEMENTS {
        corpus(source, &equal);

        let mut session = Session::new(&[("test.hk", source)]);
        assert_ne!(session.forged("c", &differ, |_| {}), [], "{source}");
    }
}

#[test]
fn zero_divisor_corpus() {
    let divided = "(defcircuit c [^:secret ^u8 x ^:secret ^u8 y]\n\
                     (publish x) (publish y)\n\
                     (publish (quot x y)) (publish (rem x y)) (publish (mod x y))\n\
                     (publish (quot x 0)))";
    let inputs = ["(as u8 100)", "(as u8 0)"];

    corpus(divided, &inputs);

    let mut session = Session::new(&[("test.hk", divided)]);
    let ones = u128::from(u8::MAX);

    assert_eq!(
        session.witnessed("c", &[], &inputs),
        [100, 0, ones, 100, 100, ones].map(Block256::from)
    );

    assert_eq!(session.forged("c", &inputs, |_| {}), []);
}

#[test]
fn unread_check_refuses() {
    let source = "(defcircuit c [^:secret ^gf8 x]\n\
                    (let [y (inv x)]\n\
                      (publish x)))";

    corpus(source, &["(as gf8 3)"]);

    let mut session = Session::new(&[("test.hk", source)]);
    assert_ne!(session.forged("c", &["(as gf8 0)"], |_| {}), [], "{source}");
}

#[test]
fn call_forgery() {
    let source = "(defn ^:table f [^u32 x] (+% x 1))\n\
                  (defcircuit c [^:secret ^u32 x] (publish x) (publish (f x)))";

    let mut session = Session::new(&[("test.hk", source)]);

    let assembly = session.assembly("c", &[]);
    let program = assembly.build::<Block256>(&session.interp).unwrap();
    let honest = session.statement(&assembly, &["(as u32 4)"]);

    // `x` = 4 and `(f x)` = 5 publish in slots 0 and 1 from row 0.
    for (slot, value, bus) in [(0, 4, "user/f::args"), (1, 5, "user/f::ret")] {
        let (instance, mut witness) = session.statement(&assembly, &["(as u32 4)"]);

        let column = words(&witness.trace)
            .find(|&column| cell::b32_at(&witness.trace, column, 0) == value)
            .unwrap();

        cell::set_b32(&mut witness.trace, column, 0, 20);

        let mut publics = instance.public_inputs().to_vec();
        publics[slot] = Block256::from(20u128);

        let forged = ProgramInstance::new(instance.num_rows(), publics);
        let fault = Fault {
            buses: &[bus],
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
}

#[test]
fn pair_forgery() {
    let source = "(defn ^:table ^{:protocol :pair} g [^u32 v]\n\
                    (loop [i 0, v v] (if (< i 1) (recur (inc i) (+% v 1)) v)))\n\
                  (defcircuit c [^:secret ^u32 x] (publish x) (publish (g x)))";

    let mut session = Session::new(&[("test.hk", source)]);

    let assembly = session.assembly("c", &[]);
    let program = assembly.build::<Block256>(&session.interp).unwrap();
    let honest = session.statement(&assembly, &["(as u32 4)"]);

    // `x` = 4 publishes from row 0 and `(g x)` = 5 from row 1,
    // whose column holds the argument 4 on the call's row 0.
    for slot in 0..2 {
        let (instance, mut witness) = session.statement(&assembly, &["(as u32 4)"]);

        let rows = |column| {
            (
                cell::b32_at(&witness.trace, column, 0),
                cell::b32_at(&witness.trace, column, 1),
            )
        };

        let port = words(&witness.trace).find(|&column| rows(column) == (4, 5));
        let x = words(&witness.trace).find(|&column| rows(column) == (4, 0));

        let edits = match slot {
            0 => vec![(x.unwrap(), 0), (port.unwrap(), 0)],
            _ => vec![(port.unwrap(), 1)],
        };

        for (column, row) in edits {
            cell::set_b32(&mut witness.trace, column, row, 20);
        }

        let mut publics = instance.public_inputs().to_vec();
        publics[slot] = Block256::from(20u128);

        let forged = ProgramInstance::new(instance.num_rows(), publics);
        let fault = Fault {
            buses: &["user/g::pair"],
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
}

#[test]
fn call_corpus() {
    for program in CALLS {
        corpus(
            &format!("{CALLEES}{program}"),
            &["(as u32 4)", "(as u32 9)"],
        );
    }
}

#[test]
fn merkle_root_scribble() {
    let mut session = Session::new(&[
        ("blake3.hk", BLAKE3),
        ("merkle.hk", MERKLE),
        ("test.hk", ROOT),
    ]);

    session.scribbled("app.root/root", &["2"], &["[3 3 3 3 3 3 3 3]", PATH]);
}

#[test]
fn sponge_scribble() {
    let mut session = Session::new(&[
        ("keccak.hk", KECCAK),
        ("sponge.hk", SPONGE),
        ("test.hk", HASH),
    ]);

    let block: Vec<String> = (0..17).map(|lane| lane.to_string()).collect();
    let blocks = format!("[[{0}] [{0}]]", block.join(" "));

    session.scribbled("app.sponge/hash", &[], &[&blocks]);
}

#[test]
fn port_forgery() {
    let source = "(defn ^:table ^{:protocol :pair} g [^u32 v]\n\
                    (loop [i 0, v v] (if (< i 1) (recur (inc i) v) v)))\n\
                  (defcircuit c [^:secret ^u32 x] (publish x) (publish (g x)))";

    let mut session = Session::new(&[("test.hk", source)]);

    let assembly = session.assembly("c", &[]);
    let program = assembly.build::<Block256>(&session.interp).unwrap();
    let honest = session.statement(&assembly, &["(as u32 4)"]);
    let (instance, mut witness) = session.statement(&assembly, &["(as u32 4)"]);

    // `x` = 4 holds row 0 of `c`, the port of `(g x)` rows 0 and 1,
    // as does `g`'s state; all but `x` move to 20.
    let rows = |trace: &ColumnTrace, column| {
        (
            cell::b32_at(trace, column, 0),
            cell::b32_at(trace, column, 1),
        )
    };

    let callee = &witness.chiplet_traces[0];
    let port = words(&witness.trace).find(|&column| rows(&witness.trace, column) == (4, 4));
    let state = words(callee).find(|&column| rows(callee, column) == (4, 4));

    let (port, state) = (port.unwrap(), state.unwrap());

    for row in 0..2 {
        cell::set_b32(&mut witness.trace, port, row, 20);
        cell::set_b32(&mut witness.chiplet_traces[0], state, row, 20);
    }

    let mut publics = instance.public_inputs().to_vec();
    publics[1] = Block256::from(20u128);

    let forged = ProgramInstance::new(instance.num_rows(), publics);
    let fault = Fault {
        constraint_rows: &[(TableId::Main, 0, Some("port test.hk:3:54"))],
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
fn rank_forgery() {
    let source = format!("{CALLEES}{}", CALLS[0]);

    let mut session = Session::new(&[("test.hk", source.as_str())]);

    let assembly = session.assembly("c", &[]);
    let program = assembly.build::<Block256>(&session.interp).unwrap();
    let inputs = ["(as u32 4)", "(as u32 9)"];
    let honest = session.statement(&assembly, &inputs);
    let (instance, mut witness) = session.statement(&assembly, &inputs);

    // `(f x)` = 5 and `(f y)` = 10 hold row 0 of `c`, answered by
    // blocks 0 and 1 of `f`, one row each; the two calls trade both.
    let at = |value| {
        words(&witness.trace)
            .find(|&column| cell::b32_at(&witness.trace, column, 0) == value)
            .unwrap()
    };

    let (first, second) = (at(5), at(10));

    cell::swap_b32_cells(&mut witness.trace, first, second, 0);

    let callee = &mut witness.chiplet_traces[0];
    for column in 0..callee.columns.len() {
        cell::swap_rows(callee, column, 0, 1);
    }

    let mut publics = instance.public_inputs().to_vec();
    publics.swap(2, 3);

    let forged = ProgramInstance::new(instance.num_rows(), publics);
    let fault = Fault {
        buses: &["user/f::args"],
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
fn taller_callee_forgery() {
    let source = "(defn ^:table f [^u32 x] (+% x 1))\n\
                  (defcircuit c [^:secret ^u32 x] (publish x) (publish (f x)))";

    let mut session = Session::new(&[("test.hk", source)]);

    let assembly = session.assembly("c", &[]);
    let program = assembly.build::<Block256>(&session.interp).unwrap();
    let honest = session.statement(&assembly, &["(as u32 4)"]);
    let (instance, mut witness) = session.statement(&assembly, &["(as u32 4)"]);

    // `f` answers its one call from its one block of one row, and
    // the copy of that row past `f`'s height answers both again.
    let callee = &witness.chiplet_traces[0];
    let mut taller = ColumnTrace::new(callee.num_vars + 1).unwrap();
    for column in &callee.columns {
        taller.add_column(twice(column)).unwrap();
    }

    witness.chiplet_traces[0] = taller;

    let fault = Fault {
        pin_tables: &[TableId::Chiplet(0)],
        buses: &["user/f::args", "user/f::ret"],
        first_check: Some(Check::FixedColumn),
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

#[test]
fn secret_misfit_withheld() {
    let mut session = Session::new(&[(
        "test.hk",
        "(defcircuit c [^:secret ^u8 x ^:secret ^[u8 2] v ^:public ^u8 y] \
         (publish (+% x (+% (nth v 0) y))))",
    )]);

    let assembly = session.assembly("c", &[]);

    let mut refused = |inputs: [&str; 3]| {
        let inputs = inputs.map(|text| session.value("input.hk", text));

        let Err(diagnostic) = assembly.witness::<Block256>(&mut session.interp, &inputs) else {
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
fn composed_division_corpus() {
    corpus(
        "(defcircuit c [^:secret ^u8 x]\n\
           (publish (rem (quot x 10) 10))\n\
           (publish (+% (quot x 3) 1))\n\
           (publish (= (rem x 2) 0)))",
        &["234"],
    );

    corpus(
        "(defcircuit c [^:secret ^u8 x]\n\
           (let [y (loop [j 0, ^u8 b x] (if (< j 2) (recur (inc j) (+% b 1)) b))]\n\
             (publish (rem (quot x 10) y))))",
        &["234"],
    );
}

#[test]
fn inputs_coerced_as_run() {
    let mut session = Session::new(&[(
        "test.hk",
        "(defstruct P {:x u8 :y u8})\n\
         (defcircuit c [^:secret ^u8 a ^:secret ^[u8 2] v ^:secret ^P p]\n\
           (publish (+% a (+% (nth v 1) (:y p)))))",
    )]);

    let assembly = session.assembly("c", &[]);
    let published = session.published("c", &[], &["1", "[2 3]", "{:x 4 :y 5}"]);

    let mut filled = |inputs: &[&str]| {
        let inputs: Vec<Value> = inputs
            .iter()
            .map(|text| session.value("input.hk", text))
            .collect();

        match assembly.witness::<Block256>(&mut session.interp, &inputs) {
            Ok((instance, _)) => Ok(instance.public_inputs().to_vec()),
            Err(diagnostic) => Err(diagnostic.display(&session.sources).to_string()),
        }
    };

    assert_eq!(filled(&["1", "[2 3]", "{:x 4 :y 5}"]), Ok(published));
    assert_eq!(
        filled(&["1", "2", "3", "4"]),
        Err(String::from("error: expected 3 arguments, got 4\n"))
    );
    assert_eq!(
        filled(&["[1 2]", "[2 3]", "{:x 4 :y 5}"]),
        Err(String::from(
            "test.hk:2:29: error: expected u8, got vector\n"
        ))
    );
}

#[test]
fn check_gate_forgery() {
    let source = "(defcircuit c [^:secret ^u32 x ^:secret ^u32 y]\n\
                    (loop [i 0, ^u32 a x] (if (< i 1) (recur (inc i) a) (publish (+ a y)))))";

    let mut session = Session::new(&[("test.hk", source)]);

    let assembly = session.assembly("c", &[]);
    let program = assembly.build::<Block256>(&session.interp).unwrap();
    let honest = session.statement(&assembly, &["(as u32 4)", "(as u32 9)"]);

    // The filler computes the checked `+` without holding its check,
    // and `x + y` = 2^32 overflows it on the exit row its arm covers.
    let overflow = ["(as u32 4294967295)", "(as u32 1)"];
    let forged = session.statement(&assembly, &overflow);

    assert_eq!(
        session.forged("c", &overflow, |_| {}),
        [(1, "+ test.hk:2:62")]
    );

    let fault = Fault {
        constraint_labels: &[(TableId::Main, "+ test.hk:2:62")],
        ..Fault::NONE
    };

    assert_rejected(
        &program,
        (&honest.0, &honest.1),
        (&forged.0, &forged.1),
        fault,
        &config(),
    );
}

#[test]
fn cut_corpus() {
    let source = "(defn- shared [a b c d e f g h] (+ (+ (* a b) (* c d)) (+ (* e f) (* g h))))\n\
                  (defcircuit ^{:budget {:terms-per-cell 1}} c\n\
                    [^:secret ^gf64 a ^:secret ^gf64 b ^:secret ^gf64 c ^:secret ^gf64 d\n\
                     ^:secret ^gf64 e ^:secret ^gf64 f ^:secret ^gf64 g ^:secret ^gf64 h]\n\
                    (let [s (shared a b c d e f g h)] (publish (* s a)) (publish (* s b)) (publish (* s c))))";

    let mut session = Session::new(&[("test.hk", source)]);
    let layout = session.interp.layout("c", &[]).unwrap();

    // Eight inputs, the cut sum s and the three published products
    let cut = Expansion::PassThrough {
        count: 12,
        storage: Storage::B64,
    };

    assert!(layout.expansions(0).unwrap().contains(&cut));

    // The first eight primes, every product of them nonzero
    let inputs = [2, 3, 5, 7, 11, 13, 17, 19].map(|value| format!("(as gf64 {value})"));
    let inputs: Vec<&str> = inputs.iter().map(String::as_str).collect();

    corpus(source, &inputs);
}

#[test]
fn tape_forgery() {
    let source = "(defcircuit c [^:secret ^[u32 4] xs]\n\
                    (loop [i 0, ^u32 a 0]\n\
                      (if (< i 2) (recur (inc i) (bit-xor a (nth xs (+ (* 2 i) 1)))) (publish a))))";

    let mut session = Session::new(&[("test.hk", source)]);

    let inputs = ["[286331153 572662306 858993459 1145324612]"];
    assert_eq!(session.forged("c", &inputs, |_| {}), []);

    let failed = session.forged("c", &inputs, |witness| {
        let trace = &witness.trace;
        let column = words(trace)
            .find(|&column| {
                cell::b32_at(trace, column, 0) == 572_662_306
                    && cell::b32_at(trace, column, 1) == 1_145_324_612
            })
            .unwrap();

        cell::xor_b32(&mut witness.trace, column, 2, 1);
    });

    assert_eq!(failed, [(2, "pin test.hk:3:39")]);
}

#[test]
fn skipped_public_leaf_witness() {
    let source = "(defcircuit c [^:public ^[u32 4] p ^:secret ^u32 x]\n\
                    (loop [i 0, ^u32 a x] (if (< i 2) (recur (inc i) (+% a (nth p i))) (publish a))))";

    let mut session = Session::new(&[("test.hk", source)]);

    let inputs = ["[1 2 3 4]", "(as u32 5)"];

    // The four leaves of p, then a = 5 + 1 + 2 from the two iterations the arm runs
    assert_eq!(
        session.witnessed("c", &[], &inputs),
        [1u128, 2, 3, 4, 8].map(Block256::from)
    );
    assert_eq!(session.swept("c", &inputs), []);
}

#[test]
fn skipped_element_witness() {
    let source = "(defcircuit c [^:secret ^u32 a ^:secret ^u32 b ^:secret ^u32 x]\n\
                    (loop [i 0, ^u32 m 0]\n\
                      (if (< i 5)\n\
                        (recur (inc i) (if (< i 2) (+% m (nth [x a a b b] i)) (+% m m)))\n\
                        (publish m))))";

    let mut session = Session::new(&[("test.hk", source)]);
    let inputs = ["(as u32 8)", "(as u32 3)", "(as u32 5)"];

    assert_eq!(
        session.witnessed("c", &[], &inputs),
        [Block256::from(104u128)]
    );
    assert_eq!(session.swept("c", &inputs), []);
}

#[test]
fn skipped_element_in_table_witness() {
    let source = "(defn ^:table folded [^[u32 4] xs]\n\
                    (loop [i 0, ^u32 m 0]\n\
                      (if (< i 4)\n\
                        (recur (inc i) (+% (+% m m) (nth [(xs 2) (xs 0) (xs 3) (xs 1) (xs 0)] i)))\n\
                        m)))\n\
                  (defcircuit c [^:secret ^[u32 4] xs] (publish (folded xs)))";
    let inputs = ["[1 2 3 4]"];

    agreed(source, &inputs);
    proved(source, &inputs);
}

#[test]
fn outer_test_witness() {
    let source = "(defcircuit c [^:secret ^u8 x ^:secret ^u8 y]\n\
                    (loop [i 0, ^u8 a x, ^u8 e y]\n\
                      (if (< i 2)\n\
                        (recur (inc i)\n\
                          (let [first (< i 1)]\n\
                            (loop [j 0, ^u8 b a]\n\
                              (if (< j 3) (recur (inc j) (if first (+ b e) b)) b)))\n\
                          (as u8 255))\n\
                        (publish a))))";
    let inputs = ["(as u8 7)", "(as u8 5)"];

    // `+` runs on the first pass alone and would overflow on the second
    agreed(source, &inputs);
    proved(source, &inputs);
}

#[test]
fn affine_public_read_witness() {
    let source = "(defcircuit c [^:public ^[u32 6] p ^:secret ^u32 x]\n\
                    (loop [i 0, ^u32 a x] (if (< i 3) (recur (inc i) (+% a (nth p (+ (* 2 i) 1)))) (publish a))))";

    let mut session = Session::new(&[("test.hk", source)]);

    let inputs = ["[1 2 3 4 5 6]", "(as u32 7)"];

    // The six leaves of p, then a = 7 + 2 + 4 + 6 from the odd items
    assert_eq!(
        session.witnessed("c", &[], &inputs),
        [1u128, 2, 3, 4, 5, 6, 19].map(Block256::from)
    );
    assert_eq!(session.swept("c", &inputs), []);
}

#[test]
fn picked_tie_forgery() {
    let source = "(defcircuit c [^:secret ^[u32 6] xs]\n\
                    (publish xs)\n\
                    (loop [i 0, ^u32 a 0] (if (< i 3) (recur (inc i) (bit-xor a (nth xs (* 2 i)))) (publish a))))";

    let mut session = Session::new(&[("test.hk", source)]);

    let inputs = ["[286331153 572662306 858993459 1145324612 1431655765 1717986918]"];
    assert_eq!(session.forged("c", &inputs, |_| {}), []);

    let failed = session.forged("c", &inputs, |witness| {
        let trace = &witness.trace;
        let column = words(trace)
            .find(|&column| {
                cell::b32_at(trace, column, 0) == 286_331_153
                    && cell::b32_at(trace, column, 1) == 858_993_459
            })
            .unwrap();

        cell::xor_b32(&mut witness.trace, column, 1, 1);
    });

    assert!(
        failed
            .iter()
            .any(|&(row, label)| row == 1 && label.starts_with("tie ")),
        "{failed:?}"
    );
}

#[test]
fn mounted_witness() {
    let mut session = Session::new(&[("test.hk", MOUNTED)]);
    let assembly = session.assembly("c", &[]);
    let (_, witness) = session.statement(&assembly, &["(as u32 4)"]);

    // The 5 columns of `c`, then the 5 of `twice` and the 7 of `thrice`
    assert_eq!(witness.trace.columns.len(), 17);
    assert!(witness.chiplet_traces.is_empty());

    // `twice` doubles 4 twice, `thrice` adds 4 to it three times
    assert_eq!(
        session.witnessed("c", &[], &["(as u32 4)"]),
        [16u128, 16].map(Block256::from)
    );

    session.scribbled("c", &[], &["(as u32 4)"]);
}

#[test]
fn mounted_forgery() {
    let mut session = Session::new(&[("test.hk", MOUNTED)]);
    let inputs = ["(as u32 4)"];

    assert_eq!(session.forged("c", &inputs, |_| {}), []);

    // The state of `twice` holds 4, 8 and 16 on rows 0 to 2 of its host
    let failed = session.forged("c", &inputs, |witness| {
        let trace = &witness.trace;
        let column = words(trace)
            .find(|&column| {
                (0..3)
                    .map(|row| cell::b32_at(trace, column, row))
                    .eq([4, 8, 16])
            })
            .unwrap();

        cell::xor_b32(&mut witness.trace, column, 1, 1);
    });

    assert!(
        failed
            .iter()
            .any(|&(row, label)| row <= 1 && label.starts_with("transition ")),
        "{failed:?}"
    );
}

#[test]
fn mounted_shared_callee() {
    corpus(
        "(defn ^:table g [^u32 x] (+% x 1))\n\
         (defn ^:table a [^u32 x] (g x))\n\
         (defn ^:mount m [^u32 x] (g (+% x 7)))\n\
         (defcircuit c [^:secret ^u32 x] (publish (a x)) (publish (m x)))",
        &["(as u32 5)"],
    );
}

#[test]
fn nested_mount_witness() {
    let source = "(defn ^:mount inner [^u32 x] (+% x 1))\n\
                  (defn ^:mount outer [^u32 x] (inner (+% x 2)))\n\
                  (defcircuit c [^:secret ^u32 x] (publish (outer x)))";

    let mut session = Session::new(&[("test.hk", source)]);

    let assembly = session.assembly("c", &[]);
    let (_, witness) = session.statement(&assembly, &["(as u32 4)"]);

    // The 3 columns of `c`, then the 5 of `outer` and the 4 of `inner`
    assert_eq!(witness.trace.columns.len(), 12);
    assert!(witness.chiplet_traces.is_empty());

    // `outer` adds 2 to 4, and `inner` 1 more
    assert_eq!(
        session.witnessed("c", &[], &["(as u32 4)"]),
        [7u128].map(Block256::from)
    );

    session.scribbled("c", &[], &["(as u32 4)"]);
}

#[test]
fn pair_override_witness() {
    let source = "(defn ^:table ^{:protocol :pair} twice [^{:store b32} ^u32 x]\n\
                    (loop [i 0, x x] (if (< i 2) (recur (inc i) (+% x x)) x)))\n\
                  (defcircuit c [^:secret ^u32 x] (publish (twice x)))";

    let mut session = Session::new(&[("test.hk", source)]);

    // `twice` doubles 4 twice
    assert_eq!(
        session.witnessed("c", &[], &["(as u32 4)"]),
        [16u128].map(Block256::from)
    );

    session.scribbled("c", &[], &["(as u32 4)"]);
}

#[test]
fn union_sum_forgery() {
    let source = "(defn ^:table thrice [^u32 x]\n\
                    (loop [i 0, ^u32 a x] (if (< i 2) (recur (inc i) (+% a x)) a)))\n\
                  (defcircuit c [^:secret ^u32 x] (publish (thrice x)))";

    let mut session = Session::new(&[("test.hk", source)]);

    let assembly = session.assembly("c", &[]);
    let program = assembly.build::<Block256>(&session.interp).unwrap();
    let honest = session.statement(&assembly, &["(as u32 4)"]);
    let (instance, mut witness) = session.statement(&assembly, &["(as u32 4)"]);

    // `a` holds 4, 8 and 12 on rows 0 to 2 of the 4 of `thrice`, where its
    // step and its `ret` keep it live; on row 3 only its pin reads it
    let callee = &witness.chiplet_traces[0];
    let state = words(callee)
        .find(|&column| {
            (0..3)
                .map(|row| cell::b32_at(callee, column, row))
                .eq([4, 8, 12])
        })
        .unwrap();

    cell::set_b32(&mut witness.chiplet_traces[0], state, 3, 1);

    let fault = Fault {
        constraint_rows: &[(TableId::Chiplet(0), 3, Some("pin test.hk:2:18"))],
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

#[test]
fn wide_corpus() {
    for (source, inputs) in WIDES {
        corpus(source, inputs);
    }
}

#[test]
fn wide_call_forgery() {
    let source = "(defn ^:table f [^gf256 x] (+ x (as gf256 [(as gf128 29) (as gf128 43)])))\n\
                  (defcircuit c [^:secret ^gf256 x ^:secret ^gf256 y] (publish (f x)) (publish (f y)))";

    let mut session = Session::new(&[("test.hk", source)]);

    let assembly = session.assembly("c", &[]);
    let program = assembly.build::<Block256>(&session.interp).unwrap();

    let inputs = [
        "(as gf256 [(as gf128 3) (as gf128 5)])",
        "(as gf256 [(as gf128 3) (as gf128 9)])",
    ];

    let honest = session.statement(&assembly, &inputs);
    let (instance, mut witness) = session.statement(&assembly, &inputs);

    // `(f x)` and `(f y)` share low half 3 + 29 and hold
    // high halves 5 + 43 and 9 + 43 on row 0 of `c`, in
    // publish slots 1 and 3; the two calls trade high halves.
    let high = |half: u128| {
        let cell = Block128::from(half).to_hardware();

        (0..witness.trace.columns.len())
            .find(|&column| match &witness.trace.columns[column] {
                TraceColumn::B128(cells) => cells[0] == cell,
                _ => false,
            })
            .unwrap()
    };

    for (column, half) in [(high(5 ^ 43), 9u128 ^ 43), (high(9 ^ 43), 5 ^ 43)] {
        match &mut witness.trace.columns[column] {
            TraceColumn::B128(cells) => cells[0] = Block128::from(half).to_hardware(),
            _ => unreachable!(),
        }
    }

    let mut publics = instance.public_inputs().to_vec();
    publics.swap(1, 3);

    let forged = ProgramInstance::new(instance.num_rows(), publics);
    let fault = Fault {
        buses: &["user/f::ret"],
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
fn quotient_forgery() {
    let source = "(defcircuit c [^:secret ^u8 x ^:secret ^u8 y] (publish (quot x y)))";

    let mut session = Session::new(&[("test.hk", source)]);

    let assembly = session.assembly("c", &[]);
    let program = assembly.build::<Block256>(&session.interp).unwrap();
    let layout = session.interp.layout("c", &[]).unwrap();
    let expansions = layout.expansions(0).unwrap();

    // The quotient's bit cells open the seven-column arena, and its
    // word follows the word of `x` and its field cell in the bytes.
    let arena = physical(expansions, |expansion| {
        expansion
            == Expansion::ExpandBits {
                count: 7,
                storage: Storage::B32,
            }
    });

    let word = 2 + physical(expansions, |expansion| {
        expansion
            == Expansion::PassThrough {
                count: 3,
                storage: Storage::B8,
            }
    });

    let kernel = Kernel {
        lowering: Lowering::Quotient { remainder: false },
        width: 8,
    };

    // 13·7 + 9 = 100 keeps the sum and breaks r < y, and at y = 0
    // the quotient 254 keeps r = x and breaks the rule of all ones.
    for (y, q, r) in [(7u128, 13u128, 9u128), (0, 254, 100)] {
        let divisor = y.to_string();
        let inputs = ["100", divisor.as_str()];

        let honest = session.statement(&assembly, &inputs);
        let (instance, mut witness) = session.statement(&assembly, &inputs);

        place(&mut witness.trace, arena, kernel, &division(8, y, q, r));
        cell::set_b8(&mut witness.trace, word, 0, q as u8);

        let mut publics = instance.public_inputs().to_vec();
        publics[0] = Block256::from(q);

        let forged = ProgramInstance::new(instance.num_rows(), publics);
        let fault = Fault {
            constraint_rows: &[(TableId::Main, 0, Some("quot test.hk:1:56"))],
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
}

#[test]
fn scaled_forgery() {
    let source = "(defcircuit c [^:secret ^u8 x] (publish (quot x 3)))";

    let mut session = Session::new(&[("test.hk", source)]);

    let assembly = session.assembly("c", &[]);
    let program = assembly.build::<Block256>(&session.interp).unwrap();
    let layout = session.interp.layout("c", &[]).unwrap();
    let expansions = layout.expansions(0).unwrap();

    // The quotient's bit cells open the two-column arena,
    // and its word follows the word of `x` in the bytes.
    let arena = physical(expansions, |expansion| {
        expansion
            == Expansion::ExpandBits {
                count: 2,
                storage: Storage::B32,
            }
    });

    let word = 1 + physical(expansions, |expansion| {
        expansion
            == Expansion::PassThrough {
                count: 2,
                storage: Storage::B8,
            }
    });

    let kernel = Kernel {
        lowering: Lowering::QuotientBy {
            remainder: false,
            divisor: 3,
        },
        width: 8,
    };

    let honest = session.statement(&assembly, &["100"]);
    let (instance, mut witness) = session.statement(&assembly, &["100"]);

    // 32·3 + 4 = 100 keeps the sum and breaks r < 3
    place(&mut witness.trace, arena, kernel, &scaled(8, 3, 32, 4));
    cell::set_b8(&mut witness.trace, word, 0, 32);

    let mut publics = instance.public_inputs().to_vec();
    publics[0] = Block256::from(32u128);

    let forged = ProgramInstance::new(instance.num_rows(), publics);
    let fault = Fault {
        constraint_rows: &[(TableId::Main, 0, Some("quot test.hk:1:41"))],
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
