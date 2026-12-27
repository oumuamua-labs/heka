# Heka

[![Quick Start](https://img.shields.io/badge/tutorial-quick%20start-brightgreen)](https://oumuamua.dev/heka/docs)
[![Heka overview](https://img.shields.io/badge/overview-heka-ff4d4d)](https://oumuamua.dev/heka)
[![License: MIT OR Apache-2.0](https://img.shields.io/badge/license-MIT%20OR%20Apache--2.0-blue)](#license)

Heka is a Lisp for zero-knowledge proofs, and it has no virtual machine.
hkc compiles each program into its own [Hekate](https://github.com/oumuamua-labs/hekate) zero-knowledge circuit and
writes it out as
Rust: the tables and their constraints, the
wiring between tables, the code that fills the
trace and the program's id, all from the one source you wrote. A proof therefore costs what your program does.

The proof is Hekate's, and it is post-quantum: it rests on hash functions, with no elliptic curves and no trusted
setup. It proves with or without zero knowledge, client-side on the user's own device or at the edge, where the private
data already lives.

[The documentation](https://oumuamua.dev/heka/docs) takes you from installing Heka to proving a program you wrote.

> [!IMPORTANT]
> Heka is MIT OR Apache-2.0. Every circuit hkc compiles runs on Hekate, which is AGPL-3.0 or
> commercial, and Hekate's license travels with the product that ships the circuit. Learning,
> experiments and your own projects are free under AGPL-3.0. A closed product, or one under MIT or Apache-2.0, takes a
> commercial license.

## Crates

- [hkc](hkc) compiles a package of Heka sources into Hekate circuits, runs and proves them, and pins
  each program's id once heka-check, a checker written in Lean, accepts its circuit.
- [heka-rt](heka-rt) is the runtime through which the Rust that hkc writes builds each circuit's
  Hekate program and fills its witness.
- [heka-std](heka-std) lets a Heka program call Hekate's Keccak-f[1600] chiplet, and holds the
  interface further chiplets bind through.

## ⚠️ Security Warning

This workspace has not been independently audited and may contain bugs and security flaws.

USE AT YOUR OWN RISK!

## Example: proving a BLAKE3 hash preimage

The program below proves that its prover knows a secret whose BLAKE3 hash is a public digest,
which is how someone shows they know a password or a committed secret without revealing it. Made
with zero knowledge, the proof shows the verifier the digest alone.

```clojure
(ns app.preimage)

;; BLAKE3's constants are static data. The compiler computes with them at no cost in the circuit.
(def IV [0x6a09e667 0xbb67ae85 0x3c6ef372 0xa54ff53a
         0x510e527f 0x9b05688c 0x1f83d9ab 0x5be0cd19])

(def PERM  [2 6 3 10 7 0 4 13 1 11 12 5 9 14 15 8])
(def LANES [[0 4 8 12] [1 5 9 13] [2 6 10 14] [3 7 11 15]
            [0 5 10 15] [1 6 11 12] [2 7 8 13] [3 4 9 14]])

;; `+%` adds modulo 2^32 and commits its carries. `xor` and `rotr` commit nothing.
(defn- g [v [a b c d] ^u32 x ^u32 y]
  (let [va (+% (v a) (v b) x)
        vd (rotr (xor (v d) va) 16)
        vc (+% (v c) vd)
        vb (rotr (xor (v b) vc) 12)
        va (+% va vb y)
        vd (rotr (xor vd va) 8)
        vc (+% vc vd)
        vb (rotr (xor vb vc) 7)]
    (assoc v a va, b vb, c vc, d vd)))

;; `reduce` over a static range runs in the compiler, which leaves eight copies of `g`.
(defn- round [v m]
  (reduce (fn [v i] (g v (LANES i) (m (* 2 i)) (m (inc (* 2 i))))) v (range 8)))

;; One call fills eight rows of the table. Seven hold a round each and the eighth holds the result.
(defn ^:table compress [^[u32 8] h, ^[u32 16] m, ^u64 t, ^u32 len, ^u32 flags]
  ;; `r` counts the rows and is the same in every proof. Each row commits `v` and `m`.
  (loop [r 0
         ^[u32 16] v (vec (concat h (take 4 IV) [(slice t 0 32) (slice t 32 64) len flags]))
         m m]
    (if (< r 7)
      (recur (inc r) (round v m) (mapv m PERM))
      (vec (concat (map xor (take 8 v) (drop 8 v))
                   (map xor (drop 8 v) h))))))

;; A plain function inlines into its caller and costs what its body costs there.
(defn blake3 [^[u8 32] message]
  (vec (take 8 (compress IV (vec (concat (words message) (repeat 8 0))) 0 32 11))))

;; The circuit takes one row of the main table and calls `compress` over the wiring between tables.
(defcircuit preimage [^:secret ^[u8 32] secret ^:public ^[u8 32] digest]
  (assert= (blake3 secret) (words digest)))

(def secret (utf8 "my seed phrase stays on my phone"))
(def digest (hex "72fea57f606bf66154ec600081e59247c8937e2d1baca36a9d9b779cb589e713"))

;; run (preimage secret digest)
```

The definitions up to `compress` are BLAKE3's compression function, written in Heka. `g` mixes two
message words into four words of the 16-word state, `round` applies it to the columns and diagonals
of the state as a 4×4 matrix, and `compress` runs seven rounds, permuting the message between them,
before it xors the state's halves, and its upper half with `h`, into its output. `^:table` gives
`compress` a table of its own beside the circuit's main table. `blake3` hashes a 32-byte message as
BLAKE3 hashes any message of up to 64 bytes, in one compression of a zero-padded block whose flags,
11, mark it as the whole message. `preimage` takes the secret as a witness only the prover holds
and the digest as a public input, and `assert=` constrains the secret's hash to equal the digest.

The last line is a run, and Heka's tests carry it out, prove it and verify the proof. A different
secret fails the `assert=`, and the digest is BLAKE3's own, as
`printf 'my seed phrase stays on my phone' | b3sum` shows.

### Run it yourself

The example runs on an ARM64 machine, macOS on Apple Silicon or Linux, with Rust 1.89 or newer and
network access for the first build. Install hkc from a checkout of this repository, and make a
package for the program beside it:

```sh
git clone https://github.com/oumuamua-labs/heka
cargo install --locked --path heka/hkc
cargo new --lib preimage
```

Save the program above as `preimage/hk/app/preimage.hk`, and replace `preimage/src/lib.rs`
with the one line `pub mod heka;`, the module hkc writes the circuit into. The package's
manifest lists the crates the circuit builds against, takes Hekate's from the commit hkc
is built against, and gives an instance, the circuit with the inputs it is checked on:

```toml
[package]
name = "preimage"
version = "0.1.0"
edition = "2024"

[dependencies]
heka-rt = { version = "=0.2.0", path = "../heka/heka-rt" }
heka-std = { version = "=0.2.0", path = "../heka/heka-std" }
hekate-core = { version = "=0.40.0", default-features = false, features = ["std", "blake3"] }
hekate-math = { version = "=0.13.1", default-features = false }
hekate-program = { version = "=0.40.0", default-features = false, features = ["blake3"] }
zeroize = { version = "1.8", default-features = false, features = ["alloc", "derive"] }

[dev-dependencies]
hekate-crypto = { version = "=0.40.0", default-features = false, features = ["blake3"] }
hekate-prover-sys = { version = "=0.40.0", default-features = false, features = ["blake3", "public"] }
hekate-scribble = { version = "=0.40.0", default-features = false }
hekate-sdk = { version = "=0.40.0", default-features = false, features = ["std", "blake3"] }
hekate-testkit = { version = "=0.40.0", default-features = false, features = ["blake3", "public"] }
hekate-verifier = { version = "=0.40.0", default-features = false, features = ["std"] }

# hkc is built against Hekate at this commit, past 0.40.0 on crates.io.
[patch.crates-io]
hekate-crypto = { git = "https://github.com/oumuamua-labs/hekate", rev = "9f5ae40eba9ed1ac70672c2206b81e57b8513df5" }
hekate-core = { git = "https://github.com/oumuamua-labs/hekate", rev = "9f5ae40eba9ed1ac70672c2206b81e57b8513df5" }
hekate-program = { git = "https://github.com/oumuamua-labs/hekate", rev = "9f5ae40eba9ed1ac70672c2206b81e57b8513df5" }
hekate-keccak = { git = "https://github.com/oumuamua-labs/hekate", rev = "9f5ae40eba9ed1ac70672c2206b81e57b8513df5" }
hekate-sdk = { git = "https://github.com/oumuamua-labs/hekate", rev = "9f5ae40eba9ed1ac70672c2206b81e57b8513df5" }
hekate-scribble = { git = "https://github.com/oumuamua-labs/hekate", rev = "9f5ae40eba9ed1ac70672c2206b81e57b8513df5" }
hekate-verifier = { git = "https://github.com/oumuamua-labs/hekate", rev = "9f5ae40eba9ed1ac70672c2206b81e57b8513df5" }
hekate-prover-sys = { git = "https://github.com/oumuamua-labs/hekate", rev = "9f5ae40eba9ed1ac70672c2206b81e57b8513df5" }
hekate-testkit = { git = "https://github.com/oumuamua-labs/hekate", rev = "9f5ae40eba9ed1ac70672c2206b81e57b8513df5" }

[[package.metadata.heka.instance]]
name = "preimage"
circuit = "app.preimage/preimage"
accepted = [[
    '(utf8 "my seed phrase stays on my phone")',
    '(hex "72fea57f606bf66154ec600081e59247c8937e2d1baca36a9d9b779cb589e713")',
]]
refused = [[
    '(utf8 "my seed phrase stays on my desk.")',
    '(hex "72fea57f606bf66154ec600081e59247c8937e2d1baca36a9d9b779cb589e713")',
]]
```

Inside `preimage/`, `hkc build` writes the circuit's Rust and pins its program id once heka-check
accepts it, and `hkc test` proves the accepted input with and without zero knowledge and checks that
the evaluator refuses the other. [Install Heka](docs/install.md) covers the rest of the setup, such
as the Xcode command line tools on macOS.

## License

Licensed under either of Apache License, Version 2.0 [LICENSE-APACHE](LICENSE-APACHE) or MIT license
[LICENSE-MIT](LICENSE-MIT) at your option. Contributions are taken under the same terms;
see [CONTRIBUTING](CONTRIBUTING.md).
