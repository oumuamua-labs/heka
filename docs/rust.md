# Use a circuit from Rust

Heka compiles a circuit into a Rust module that your program uses to make proofs and to
check them. This page does both with a small example. Alice knows two numbers that multiply
to 391, and she proves it to Bob without telling him which ones.

## The circuit

Put this into `hk/app/factor.hk` of [the package you set up](install.md#a-package).

```clojure
(ns app.factor)

(defcircuit factor [^:secret ^u64 p, ^:secret ^u64 q, ^:public ^u64 n]
  (assert (< 1 p))
  (assert (< 1 q))
  (assert= (* p q) n))

;; run (factor 17 23 391)
```

`p` and `q` are secret and stay with Alice. `n` is public, and Bob knows it too. The first
two checks rule out 1 times 391, an answer anyone could give. To compile the circuit, add
it to `Cargo.toml` and run `hkc build`.

```toml
[[package.metadata.heka.instance]]
name = "factor"
circuit = "app.factor/factor"
accepted = [["17", "23", "391"]] # inputs for `hkc test`
```

## Who calls what

The build writes the module `heka::factor`. Alice calls its `witness` and Bob its `instance`.
`prove` and `verify` are Hekate's, and both also take `factor::program()`, the compiled circuit.

```text
Alice knows 17, 23 and 391            Bob knows 391

factor::witness(17, 23, 391)          factor::instance(391)
             │                                  │
           prove ─────────── proof ─────────> verify
```

`witness` takes the secret and public arguments in order. `instance` takes the public ones and
then the values the circuit publishes. The table shows how Heka's types arrive in Rust.

| In the circuit         | In Rust                                            |
|:-----------------------|:---------------------------------------------------|
| `^u64 n`               | `n: u64`                                           |
| `^bit flag`            | `flag: bool`                                       |
| `^[u8 32] key`         | `key: &[u8; 32]`                                   |
| `^Note note`, a struct | `note: &types::Note`                               |
| `(publish total)`      | `published_0`, an argument of `instance`           |
| `^:static size`        | not an argument, `statics` in `Cargo.toml` sets it |

## Alice makes a proof

The three Rust blocks on this page form one file, `examples/factor.rs`.

```rust
use std::error::Error;
use std::fs::File;
use std::io::Read;

use hekate_core::config::Config;
use hekate_crypto::DefaultHasher;
use hekate_crypto::transcript::Transcript;
use hekate_math::Block256;
use hekate_prover_sys::prove;
use hekate_sdk::{deserialize_proof, serialize_proof_bytes};
use hekate_verifier::HekateVerifier;
use my_payment::heka::factor;

fn prove_factors(p: u64, q: u64, n: u64) -> Result<Vec<u8>, Box<dyn Error>> {
    let (instance, witness) = factor::witness(p, q, n)?;

    // A fresh seed for every proof
    let mut seed = [0; 32];
    File::open("/dev/urandom")?.read_exact(&mut seed)?;

    let proof = prove(
        b"factor", // any label, the same on both sides
        &factor::program()?,
        &instance,
        &witness,
        &Config::prod(),
        seed,
        None,
    )?;

    Ok(serialize_proof_bytes(&proof))
}
```

## Bob checks it

Bob builds the same package and gets only the proof from Alice. `PROGRAM_ID` names
the circuit, and a proof made with any other is refused.

```rust
fn verify_factors(n: u64, proof: &[u8]) -> Result<(), Box<dyn Error>> {
    HekateVerifier::<Block256, DefaultHasher>::verify(
        &factor::PROGRAM_ID,
        &factor::program()?,
        &factor::instance(n)?,
        &deserialize_proof(proof)?,
        &mut Transcript::new(b"factor"),
        &Config::prod(),
    )?;

    Ok(())
}
```

## Can Alice cheat?

She tries twice, with her good proof for another number and with a proof of a false claim.

```rust
fn main() -> Result<(), Box<dyn Error>> {
    let good = prove_factors(17, 23, 391)?;
    println!("391, good proof: {}", verify_factors(391, &good).is_ok());
    println!("392, good proof: {}", verify_factors(392, &good).is_ok());

    // 17 times 23 is not 392
    let bad = prove_factors(17, 23, 392)?;
    println!("392, bad proof: {}", verify_factors(392, &bad).is_ok());

    Ok(())
}
```

```sh
cargo run --release --example factor
```

```text
391, good proof: true
392, good proof: false
392, bad proof: false
```

Bob refuses both. `witness` and `prove` do not check the numbers, and they made a proof of the
false claim too. To catch a mistake before anything is sent, verify your own proof first.

## In your application

An application needs `hekate-crypto`, `hekate-prover-sys`, `hekate-sdk` and `hekate-verifier` under
`[dependencies]`, since only examples and tests see the dev-dependencies. For real secrets, replace
the `public` feature with `ct`, the constant-time prover. The verifier keeps [its own copy of the
program id](hkc.md#the-program-id), because whoever can change the package can change `PROGRAM_ID`.
