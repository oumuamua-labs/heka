// SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
// SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
// SPDX-License-Identifier: MIT OR Apache-2.0

use hkc::eval::value::Value;
use hkc::eval::{Interpreter, Limits};
use hkc::source::SourceMap;

const BLAKE3: &str = include_str!("programs/lib/blake3.hk");
const FIB: &str = include_str!("programs/app/fib.hk");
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

const PERMUTE: &str = "(ns app.keccak (:require [lib.keccak :as k]))\n\
                       (defcircuit f [^:secret ^[u64 25] A] (publish (k/keccak-f A)))";

const HASH: &str = "(ns app.sponge (:require [hekate.sponge :as sponge] [lib.keccak :as k]))\n\
                    (defcircuit hash [^:secret ^[[u64 17] 2] blocks]\n\
                      (publish ((sponge/sponge k/keccak-f {:rate 17 :width 25 :out 4}) blocks)))";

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

    fn schedule(&mut self, name: &str, statics: &[&str]) -> String {
        let statics: Vec<Value> = statics
            .iter()
            .map(|text| {
                self.loaded("static.hk", text)
                    .unwrap_or_else(|rendered| panic!("{rendered}"))
            })
            .collect();

        match self.interp.schedule(name, &statics) {
            Ok(schedule) => schedule.render(&self.interp).to_string(),
            Err(diagnostic) => diagnostic.display(&self.sources).to_string(),
        }
    }

    fn stage(&mut self, name: &str) -> String {
        let staged = self
            .interp
            .stage(name, &[])
            .unwrap_or_else(|diagnostic| panic!("{}", diagnostic.display(&self.sources)));

        staged
            .render(&self.interp, &self.sources)
            .unwrap_or_else(|diagnostic| panic!("{}", diagnostic.display(&self.sources)))
    }
}

fn scheduled(source: &str) -> String {
    let mut session = Session::new(&[("test.hk", source)]);

    session.schedule("c", &[])
}

#[test]
fn fib_takes_one_block_of_eleven_rows_in_sixteen() {
    let mut session = Session::new(&[("fib.hk", FIB)]);

    assert_eq!(
        session.schedule("app.fib/fib", &["10"]),
        "[:table app.fib/fib 11 1 16]\n\
         [:loop 0 1 11]\n"
    );
}

#[test]
fn merkle_root_of_depth_two_calls_compress_once_per_level() {
    let mut session = Session::new(&[
        ("blake3.hk", BLAKE3),
        ("merkle.hk", MERKLE),
        ("test.hk", ROOT),
    ]);

    assert_eq!(
        session.schedule("app.root/root", &["2"]),
        "[:table app.root/root 3 1 16]\n\
         [:loop 0 1 3]\n\
         [:call lib.blake3/compress 0 0 0 2]\n\
         [:table lib.blake3/compress 8 2 16]\n\
         [:loop 0 1 8]\n"
    );
}

#[test]
fn merkle_root_of_depth_thirty_two_fills_sixty_four_rows() {
    let mut session = Session::new(&[
        ("blake3.hk", BLAKE3),
        ("merkle.hk", MERKLE),
        ("test.hk", ROOT),
    ]);

    assert_eq!(
        session.schedule("app.root/root", &["32"]),
        "[:table app.root/root 33 1 64]\n\
         [:loop 0 1 33]\n\
         [:call lib.blake3/compress 0 0 0 32]\n\
         [:table lib.blake3/compress 8 32 256]\n\
         [:loop 0 1 8]\n"
    );
}

#[test]
fn keccak_twin_pair_call_takes_two_caller_rows_and_two_ranks() {
    let mut session = Session::new(&[("keccak.hk", KECCAK), ("test.hk", PERMUTE)]);

    assert_eq!(
        session.schedule("app.keccak/f", &[]),
        "[:table app.keccak/f 2 1 16]\n\
         [:call lib.keccak/keccak-f nil 0 0 2]\n\
         [:table lib.keccak/keccak-f 25 1 32]\n\
         [:loop 0 1 25]\n"
    );
}

#[test]
fn sponge_pair_call_takes_two_rows_per_absorbed_block() {
    let mut session = Session::new(&[
        ("keccak.hk", KECCAK),
        ("sponge.hk", SPONGE),
        ("test.hk", HASH),
    ]);

    assert_eq!(
        session.schedule("app.sponge/hash", &[]),
        "[:table app.sponge/hash 6 1 16]\n\
         [:loop 0 2 6]\n\
         [:call lib.keccak/keccak-f 0 0 0 4]\n\
         [:table lib.keccak/keccak-f 25 2 64]\n\
         [:loop 0 1 25]\n"
    );
}

#[test]
fn blake3_compress_takes_eight_rows_per_call() {
    let mut session = Session::new(&[("blake3.hk", BLAKE3), ("test.hk", COMPRESS)]);

    assert_eq!(
        session.schedule("app.b3/compress", &[]),
        "[:table app.b3/compress 1 1 16]\n\
         [:call lib.blake3/compress nil 0 0 1]\n\
         [:table lib.blake3/compress 8 1 8]\n\
         [:loop 0 1 8]\n"
    );
}

#[test]
fn nested_loop_runs_in_every_block_of_its_parent() {
    assert_eq!(
        scheduled(
            "(defcircuit c [^:secret ^u32 x]\n\
               (loop [i 0, ^u32 a x]\n\
                 (if (< i 3)\n\
                   (recur (inc i) (loop [j 0, ^u32 b a] (if (< j 2) (recur (inc j) (+% b 1)) b)))\n\
                   (publish a))))"
        ),
        "[:table user/c 12 1 16]\n\
         [:loop 0 3 12]\n\
         [:loop 0 1 3]\n"
    );
}

#[test]
fn gated_nested_loop_keeps_blocks_of_one_size() {
    assert_eq!(
        scheduled(
            "(defcircuit c [^:secret ^u32 x]\n\
               (loop [i 0, ^u32 a x]\n\
                 (if (< i 4)\n\
                   (recur (inc i) (if (= (rem i 2) 0)\n\
                                    (loop [j 0, ^u32 b a] (if (< j 2) (recur (inc j) (+% b 1)) b))\n\
                                    a))\n\
                   (publish a))))"
        ),
        "[:table user/c 15 1 16]\n\
         [:loop 0 3 15]\n\
         [:loop 0 1 3]\n"
    );
}

#[test]
fn two_call_sites_of_one_table_rank_in_call_order() {
    assert_eq!(
        scheduled(
            "(defn ^:table f [^u32 x] (+% x 1))\n\
             (defcircuit c [^:secret ^u32 x ^:secret ^u32 y] (publish (f x)) (publish (f y)))"
        ),
        "[:table user/c 1 1 16]\n\
         [:call user/f nil 0 0 1]\n\
         [:call user/f nil 0 1 1]\n\
         [:table user/f 1 2 2]\n"
    );
}

#[test]
fn table_called_from_table_counts_blocks_through_both() {
    assert_eq!(
        scheduled(
            "(defn ^:table g [^u32 x] (+% x 1))\n\
             (defn ^:table f [^u32 x] (loop [i 0, ^u32 a x] (if (< i 3) (recur (inc i) (g a)) a)))\n\
             (defcircuit c [^:secret ^u32 x ^:secret ^u32 y] (publish (f x)) (publish (f y)))"
        ),
        "[:table user/c 1 1 16]\n\
         [:call user/f nil 0 0 1]\n\
         [:call user/f nil 0 1 1]\n\
         [:table user/f 4 2 8]\n\
         [:loop 0 1 4]\n\
         [:call user/g 0 0 0 6]\n\
         [:table user/g 1 6 8]\n"
    );
}

#[test]
fn table_whose_only_call_never_runs_gets_no_block() {
    assert_eq!(
        scheduled(
            "(defn ^:table f [^u32 x] (+% x 1))\n\
             (defcircuit c [^:secret ^u32 x]\n\
               (loop [i 0, ^u32 a x]\n\
                 (if (< i 3)\n\
                   (recur (inc i) (if (> i 100) (f a) a))\n\
                   (publish a))))"
        ),
        "[:table user/c 4 1 16]\n\
         [:loop 0 1 4]\n\
         [:call user/f 0 0 0 0]\n\
         [:table user/f 1 0 0]\n"
    );
}

#[test]
fn unknown_protocol_is_refused_at_its_definition() {
    let mut session = Session::new(&[]);

    let refused = session
        .loaded("test.hk", "(defn ^:table ^{:protocol :bogus} f [^u32 x] x)")
        .err();

    assert_eq!(
        refused.as_deref(),
        Some("test.hk:1:27: error: `:protocol` expects `:args` or `:pair`\n")
    );
}

#[test]
fn stream_of_computed_vector_waits_for_its_elements() {
    assert_eq!(
        scheduled(
            "(defcircuit c [^:secret ^u32 x]\n\
               (let [v (loop [i 0, ^u32 a x] (if (< i 3) (recur (inc i) (+% a 1)) [a a]))]\n\
                 (loop [j 0, ^u32 acc 0] (if (< j 2) (recur (inc j) (+% acc (nth v j))) (publish acc)))))"
        ),
        "[:table user/c 6 1 16]\n\
         [:loop 0 1 4]\n\
         [:loop 3 1 3]\n"
    );
}

#[test]
fn stream_of_pair_results_waits_for_their_row() {
    assert_eq!(
        scheduled(
            "(defn ^:table ^{:protocol :pair} f [^[u32 2] v]\n\
               (loop [i 0, v v] (if (< i 1) (recur (inc i) v) v)))\n\
             (defcircuit c [^:secret ^[u32 2] xs]\n\
               (let [v (f xs)]\n\
                 (loop [j 0, ^u32 acc 0] (if (< j 2) (recur (inc j) (+% acc (nth v j))) (publish acc)))))"
        ),
        "[:table user/c 4 1 16]\n\
         [:loop 1 1 3]\n\
         [:call user/f nil 0 0 2]\n\
         [:table user/f 2 1 2]\n\
         [:loop 0 1 2]\n"
    );
}

#[test]
fn call_on_every_row_of_its_loop_emits_on_each() {
    assert_eq!(
        scheduled(
            "(defn ^:table f [^u32 x] (+% x 1))\n\
             (defcircuit c [^:secret ^u32 x]\n\
               (loop [i 0, ^u32 a x]\n\
                 (let [b (f a)]\n\
                   (if (< i 3) (recur (inc i) b) (publish b)))))"
        ),
        "[:table user/c 4 1 16]\n\
         [:loop 0 1 4]\n\
         [:call user/f 0 0 0 4]\n\
         [:table user/f 1 4 4]\n"
    );
}

#[test]
fn call_on_sparse_rows_emits_on_each_row_marked() {
    let mut session = Session::new(&[(
        "test.hk",
        "(defn ^:table f [^u32 x] (+% x 1))\n\
         (defcircuit c [^:secret ^u32 x]\n\
           (loop [i 0, ^u32 a x]\n\
             (if (< i 6)\n\
               (recur (inc i) (if (< (rem (* i 3) 5) 2) (f a) a))\n\
               (publish a))))",
    )]);

    let text = session.stage("c");

    assert!(text.contains(" (sparse [0 2 5] [1 1 1])]\n"), "{text}");
    assert_eq!(
        session.schedule("c", &[]),
        "[:table user/c 7 1 16]\n\
         [:loop 0 1 7]\n\
         [:call user/f 0 0 0 3]\n\
         [:table user/f 1 3 4]\n"
    );
}

#[test]
fn call_on_segment_rows_emits_on_each_row_marked() {
    let mut session = Session::new(&[(
        "test.hk",
        "(defn ^:table f [^u32 x] (+% x 1))\n\
         (defcircuit c [^:secret ^u32 x]\n\
           (loop [i 0, ^u32 a x]\n\
             (if (< i 10)\n\
               (recur (inc i) (if (< (rem (* i i) 11) 5) (f a) a))\n\
               (publish a))))",
    )]);

    let text = session.stage("c");

    assert!(
        text.contains(" (segments [[0 3] [5 2] [9 1]] [1 1 1])]\n"),
        "{text}"
    );
    assert_eq!(
        session.schedule("c", &[]),
        "[:table user/c 11 1 16]\n\
         [:loop 0 1 11]\n\
         [:call user/f 0 0 0 6]\n\
         [:table user/f 1 6 8]\n"
    );
}

#[test]
fn call_in_nested_loop_emits_on_each_run() {
    assert_eq!(
        scheduled(
            "(defn ^:table f [^u32 x] (+% x 1))\n\
             (defcircuit c [^:secret ^u32 x]\n\
               (loop [i 0, ^u32 a x]\n\
                 (if (< i 2)\n\
                   (recur (inc i) (loop [j 0, ^u32 b a] (if (< j 3) (recur (inc j) (f b)) b)))\n\
                   (publish a))))"
        ),
        "[:table user/c 12 1 16]\n\
         [:loop 0 4 12]\n\
         [:loop 0 1 4]\n\
         [:call user/f 1 0 0 6]\n\
         [:table user/f 1 6 8]\n"
    );
}

#[test]
fn table_past_two_to_the_thirty_one_rows_is_refused_at_its_call() {
    assert_eq!(
        scheduled(
            "(defn ^:table g [^u32 x] (loop [i 0, ^u32 a x] (if (< i 3) (recur (inc i) (+% a 1)) a)))\n\
             (defn ^:table f [^u32 x] (loop [i 0, ^u32 a x] (if (< i 65536) (recur (inc i) (g a)) a)))\n\
             (defcircuit c [^:secret ^u32 x]\n\
               (loop [i 0, ^u32 a x] (if (< i 8193) (recur (inc i) (f a)) (publish a))))"
        ),
        "test.hk:2:79: error: table outgrows 2^31 rows\n"
    );
}

#[test]
fn protocol_without_table_or_given_twice_is_refused_at_its_key() {
    let cases = [
        (
            "(defn ^{:protocol :pair} f [^u32 x] x)",
            "test.hk:1:9: error: `:protocol` expects `^:table` or `^:mount` on its definition\n",
        ),
        (
            "(defn ^:table ^{:protocol :args} ^{:protocol :pair} f [^u32 x] x)",
            "test.hk:1:36: error: `:protocol` expects one value per definition\n",
        ),
    ];

    for (source, expected) in cases {
        let mut session = Session::new(&[]);
        assert_eq!(
            session.loaded("test.hk", source).err().as_deref(),
            Some(expected),
            "{source}"
        );
    }
}

#[test]
fn unrolled_loop_rows() {
    assert_eq!(
        scheduled(
            "(defcircuit c [^:secret ^u32 x]\n\
               (loop ^{:unroll 2} [i 0, ^u32 a x] (if (< i 4) (recur (inc i) (+% a 1)) (publish a))))"
        ),
        "[:table user/c 3 1 16]\n\
         [:loop 0 1 3]\n"
    );

    assert_eq!(
        scheduled(
            "(defcircuit c [^:secret ^u32 x]\n\
               (loop [j 0, ^u32 b x]\n\
                 (if (< j 2)\n\
                   (recur (inc j) (loop ^{:unroll 2} [i 0, ^u32 a b] (if (< i 4) (recur (inc i) (+% a 1)) a)))\n\
                   (publish b))))"
        ),
        "[:table user/c 9 1 16]\n\
         [:loop 0 3 9]\n\
         [:loop 0 1 3]\n"
    );
}

#[test]
fn pair_without_port_refused() {
    let tables = [
        "(defn ^:table ^{:protocol :pair} f [^u32 x] x)",
        "(defn ^:table ^{:protocol :pair} f [^u32 x] \
         (loop [i 0, v x] (if (< i 1) (recur (inc i) (+% v 1)) (+% v 1))))",
        "(defn ^:table ^{:protocol :pair} f [^u32 x] \
         (loop [i 0, ^u32 v 0] (if (< i 1) (recur (inc i) (+% v x)) v)))",
        "(defn ^:table ^{:protocol :pair} f [^u32 x] \
         (loop [i 0, v x] (if (< i 0) (recur (inc i) v) v)))",
    ];

    for table in tables {
        let source = format!("{table}\n(defcircuit c [^:secret ^u32 x] (publish (f x)))");

        assert_eq!(
            scheduled(&source),
            "test.hk:1:42: error: `:pair` expects table whose top loop runs once or more, \
             starts its states at the arguments and returns them\n",
            "{table}"
        );
    }
}

#[test]
fn mounted_tables_share_height() {
    let text = scheduled(
        "(defn ^:mount ^{:protocol :pair} twice [^u32 x]\n\
           (loop [i 0, x x] (if (< i 2) (recur (inc i) (+% x x)) x)))\n\
         (defn ^:mount thrice [^u32 x]\n\
           (loop [i 0, ^u32 a x] (if (< i 3) (recur (inc i) (+% a x)) a)))\n\
         (defcircuit c [^:secret ^u32 x] (publish (twice x)) (publish (thrice x)))",
    );

    // The host's 16 rows pad the 3 and 4 rows of the tables it mounts
    for table in [
        "[:table user/c 2 1 16]\n",
        "[:table user/twice 3 1 16]\n",
        "[:table user/thrice 4 1 16]\n",
    ] {
        assert!(text.contains(table), "{text}");
    }
}

#[test]
fn mount_beside_table_refused() {
    let mut session = Session::new(&[]);

    assert_eq!(
        session
            .loaded("test.hk", "(defn ^:table ^:mount f [^u32 x] x)")
            .err()
            .as_deref(),
        Some("test.hk:1:16: error: `:mount` expects definition without `^:table`\n")
    );
}

#[test]
fn mount_from_two_tables_refused() {
    assert_eq!(
        scheduled(
            "(defn ^:mount g [^u32 x] (+% x 1))\n\
             (defn ^:table f [^u32 x] (g x))\n\
             (defcircuit c [^:secret ^u32 x] (publish (g x)) (publish (f x)))"
        ),
        "test.hk:2:26: error: `:mount` expects calls from one table\n"
    );
}
