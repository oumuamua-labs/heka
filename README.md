# Heka

[![Quick Start](https://img.shields.io/badge/tutorial-quick%20start-brightgreen)](https://oumuamua.dev/heka/docs)
[![Heka overview](https://img.shields.io/badge/overview-heka-ff4d4d)](https://oumuamua.dev/heka)
[![License: MIT OR Apache-2.0](https://img.shields.io/badge/license-MIT%20OR%20Apache--2.0-blue)](#license)

Heka is a Lisp for zero-knowledge proofs, and it has no virtual machine.
hkc compiles each program into its own [Hekate](https://github.com/oumuamua-labs/hekate) zero-knowledge circuit and
writes it into your Rust package: the tables and their constraints, the
wiring between tables, the plan that fills the trace and the program's id,
all from the one source you wrote. A proof therefore costs what your program does.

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

- [hkc](hkc) is the compiler. It also tests and proves circuits, and
  pins each one once heka-check, a checker written in Lean, accepts it.
- [heka-rt](heka-rt) is the runtime that builds compiled circuits and fills their witnesses.
- [heka-std](heka-std) gives Heka programs Hekate's Keccak-f[1600] chiplet, and the interface for binding more.

## ⚠️ Security Warning

This workspace has not been independently audited and may contain bugs and security flaws.

USE AT YOUR OWN RISK!

## Example: proving a BLAKE3 hash preimage

The program below proves in zero knowledge that you know the secret behind a BLAKE3 hash, such as a password.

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

The definitions up to `compress` are BLAKE3 itself, written in Heka. `^:table` gives `compress` a table
of its own, and `blake3` hashes a 32-byte message in one call to it. `preimage` keeps the secret with
the prover, takes the digest as a public input and asserts that the secret hashes to the digest.

The last line runs the circuit. Heka's tests run it too, prove it and verify the proof,
and `printf 'my seed phrase stays on my phone' | b3sum` prints the same digest.

### Run it yourself

You need an ARM64 machine with macOS or Linux, Rust 1.89 or newer and network access for the first
build. Install hkc from a checkout of this repository and create a package beside it.

```sh
git clone https://github.com/oumuamua-labs/heka
cargo install --locked --path heka/hkc
cargo new --lib preimage
```

Save the program as `preimage/hk/app/preimage.hk`, put the one line `pub mod heka;` into `preimage/src/lib.rs`,
and give the package this manifest. Its last table lists the circuit with the inputs to test it on.

```toml
[package]
name = "preimage"
version = "0.1.0"
edition = "2024"

[dependencies]
heka-rt = { version = "=0.3.0", path = "../heka/heka-rt" }
heka-std = { version = "=0.3.0", path = "../heka/heka-std" }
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
hekate-crypto = { git = "https://github.com/oumuamua-labs/hekate", rev = "1e1f918743141a19f6d2d3c0a99b2df954b95492" }
hekate-core = { git = "https://github.com/oumuamua-labs/hekate", rev = "1e1f918743141a19f6d2d3c0a99b2df954b95492" }
hekate-program = { git = "https://github.com/oumuamua-labs/hekate", rev = "1e1f918743141a19f6d2d3c0a99b2df954b95492" }
hekate-keccak = { git = "https://github.com/oumuamua-labs/hekate", rev = "1e1f918743141a19f6d2d3c0a99b2df954b95492" }
hekate-sdk = { git = "https://github.com/oumuamua-labs/hekate", rev = "1e1f918743141a19f6d2d3c0a99b2df954b95492" }
hekate-scribble = { git = "https://github.com/oumuamua-labs/hekate", rev = "1e1f918743141a19f6d2d3c0a99b2df954b95492" }
hekate-verifier = { git = "https://github.com/oumuamua-labs/hekate", rev = "1e1f918743141a19f6d2d3c0a99b2df954b95492" }
hekate-prover-sys = { git = "https://github.com/oumuamua-labs/hekate", rev = "1e1f918743141a19f6d2d3c0a99b2df954b95492" }
hekate-testkit = { git = "https://github.com/oumuamua-labs/hekate", rev = "1e1f918743141a19f6d2d3c0a99b2df954b95492" }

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

Inside `preimage/`, `hkc build` compiles the circuit, and `hkc test` proves it on the accepted input
and checks that the other one is refused. [Install Heka](docs/install.md) covers the rest of the setup.

### Use a circuit from Rust

`hkc build` turns each circuit into a Rust module. Your application uses it to make a proof on
the device that holds the secret, and anyone who builds the same circuit can verify that proof.

```rust
// examples/prove.rs
use std::error::Error;
use std::fs::File;
use std::io::Read;

use hekate_core::config::Config;
use hekate_crypto::blake3::Blake3Hasher;
use hekate_crypto::transcript::Transcript;
use hekate_crypto::{DefaultHasher, Hasher};
use hekate_math::Block256;
use hekate_prover_sys::prove;
use hekate_sdk::{deserialize_proof, serialize_proof_bytes};
use hekate_verifier::HekateVerifier;
use preimage::heka::preimage;

fn main() -> Result<(), Box<dyn Error>> {
    let secret = b"my seed phrase stays on my phone";
    let digest = Blake3Hasher::digest(secret);

    // A fresh seed for every proof
    let mut seed = [0; 32];
    File::open("/dev/urandom")?.read_exact(&mut seed)?;

    // Prove on the device that holds the secret
    let (instance, witness) = preimage::witness(secret, &digest)?;
    let proof = prove(
        b"preimage",
        &preimage::program()?,
        &instance,
        &witness,
        &Config::prod(),
        seed,
        None,
    )?;

    let bytes = serialize_proof_bytes(&proof);

    // Verify anywhere, from the digest and the proof's bytes
    HekateVerifier::<Block256, DefaultHasher>::verify(
        &preimage::PROGRAM_ID,
        &preimage::program()?,
        &preimage::instance(&digest)?,
        &deserialize_proof(&bytes)?,
        &mut Transcript::new(b"preimage"),
        &Config::prod(),
    )?;

    println!("Verified a proof of {} bytes", bytes.len());

    Ok(())
}
```

```sh
cargo run --release --example prove
```

[Use a circuit from Rust](docs/rust.md) explains each step on a smaller circuit and says what
changes for real secrets.

## License

Licensed under either of Apache License, Version 2.0 [LICENSE-APACHE](LICENSE-APACHE) or MIT license
[LICENSE-MIT](LICENSE-MIT) at your option. Contributions are taken under the same terms;
see [CONTRIBUTING](CONTRIBUTING.md).
