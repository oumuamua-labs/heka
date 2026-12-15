# Install Heka

This page sets up what you need to prove a Heka program: the toolchain, the `hkc` compiler and a
Cargo package that holds your program. At the end, the package is ready for its first circuit.

## Requirements

- Rust 1.88 or newer, stable, with edition 2024.
- An ARM64 machine to prove on. Hekate's prover ships as a signed binary for macOS on Apple Silicon,
  Linux on ARM64 with glibc, iOS and Android.
- Xcode Command Line Tools on macOS, whose `install_name_tool` the prover's build runs.
- Network access on a package's first build, which downloads the prover binary and checks its
  signatures. Later builds reuse the cached copy, and [Hekate's installation page][installation]
  describes the binary in full.
- `curl`, which `hkc build` runs to download heka-check, the checker it runs before it pins an id.

## Install hkc

`hkc` compiles, tests and reports Heka programs. Install it from a checkout of Heka's repository.

```sh
git clone https://github.com/oumuamua-labs/heka
cd heka
cargo install --locked --path hkc
```

`--locked` builds `hkc` with the dependency versions in the repository's `Cargo.lock`, which CI
tests and `cargo install` otherwise ignores.

## heka-check

`hkc build` pins a program id only once heka-check accepts it. heka-check is a checker written in
Lean: it reads the staged graph, the program and the certificate `hkc build` writes, and refuses
unless the program enforces what the graph says the circuit computes. The first build that needs it
downloads the build `hkc/checker.txt` pins for the platform into `~/.cache/hkc` and runs it only
once its SHA-256 matches the pin. The download comes from
`https://releases.oumuamua.dev/heka/heka-check/<version>/<platform>/heka-check-<sha256>`, where
`<version>` is hkc's and `<platform>` is `aarch64-macos` or `aarch64-linux`.

`HEKA_CHECK` names a checker built from the same checkout instead, for a machine without network,
and it too must hash to the pin: hkc hashes the file and keeps its bytes in `~/.cache/hkc`, where
it runs them. Two clean builds of one checkout are equal byte for byte. Building it takes [elan]
and Hekate's repository at its tag `v0.40.0`, cloned beside Heka's.

```sh
cd heka/formal
lake exe cache get
lake build heka-check
export HEKA_CHECK="$PWD/heka/.lake/build/bin/heka-check"
```

## A package

`hkc` works on a Cargo package, which holds your Heka sources and receives the Rust they compile to.
Create one beside the checkout with `cargo new --lib my-payment`, and the payment's package takes
this shape.

```text
heka/
my-payment/
  Cargo.toml
  src/lib.rs
  hk/app/payment.hk
  hk/app/alice.hk
```

Each namespace is one file under `hk/`, its dots turned into directories, and `app.payment` lives in
`hk/app/payment.hk`. `src/lib.rs` holds one line, `pub mod heka;`, the module `hkc build` writes the
circuits into.

The manifest lists the crates the compiled circuits and their tests build against.

```toml
[package]
name = "my-payment"
version = "0.1.0"
edition = "2024"

[dependencies]
heka-rt = { version = "=0.1.0", path = "../heka/heka-rt" }
heka-std = { version = "=0.1.0", path = "../heka/heka-std" }
hekate-core = { version = "=0.40.0", default-features = false, features = ["std", "blake3"] }
hekate-math = { version = "=0.13.0", default-features = false }
hekate-program = { version = "=0.40.0", default-features = false, features = ["blake3"] }
zeroize = { version = "1.8", default-features = false, features = ["alloc", "derive"] }

[dev-dependencies]
hekate-crypto = { version = "=0.40.0", default-features = false, features = ["blake3"] }
hekate-prover-sys = { version = "=0.40.0", default-features = false, features = ["blake3", "public"] }
hekate-scribble = { version = "=0.40.0", default-features = false }
hekate-sdk = { version = "=0.40.0", default-features = false, features = ["std", "blake3"] }
hekate-testkit = { version = "=0.40.0", default-features = false, features = ["blake3", "public"] }
hekate-verifier = { version = "=0.40.0", default-features = false, features = ["std"] }
```

The dev-dependencies serve the tests `hkc test` writes, and `public` gives them Hekate's
variable-time prover, which suits test values; a program that proves real secrets uses `ct`. The
payment's instance goes in the same manifest, as [Your first Heka program](payment.md#prove-it)
shows.

## Commands

| Command                                                                  | What it does                                                                                                               |
|:-------------------------------------------------------------------------|:---------------------------------------------------------------------------------------------------------------------------|
| `hkc fmt [--check] [paths]`                                              | Rewrites `.hk` files in the canonical layout, or lists the ones that differ                                                |
| `hkc test [--instance name] [--vectors n] [--seed s] [--stage-run path]` | Runs each instance in the evaluator, fills its witness, runs preflight, proves it in both modes and tampers with the trace |
| `hkc build [--check] [--repin name]`                                     | Writes each instance's Rust, staged graph, preimage and certificate, and pins its program id in `heka.lock`                |
| `hkc report`                                                             | Prints each instance's tables, what they cost and the values the prover chooses freely                                     |
| `hkc ir --pass <pass> <circuit> [statics]`                               | Prints a circuit after one compiler pass                                                                                   |

`test`, `build`, `report` and `ir` take `--manifest-path` for a package outside the current
directory.

Into the package `hkc build` writes what it compiles, each instance's Rust, and `heka.lock`.
What heka-check reads goes to `heka/<package>/` in cargo's target directory:
`<instance>.stage`, the canonical text of its staged graph, `<instance>.preimage`, the bytes
its program id hashes, and `<instance>.certificate`, which says where each table, column and
root of the program comes from in the staged graph. A published crate needs none of the
three, and `hkc build` makes them again from the sources. With the default hasher the id in
`heka.lock` is the BLAKE3 hash of the preimage, which `b3sum` recomputes without hkc.

Before it writes or moves an id, `hkc build` runs heka-check on the three files, and records each
acceptance under `~/.cache/hkc/accepted`, outside the package. A later build on the same machine
skips an entry its checker has accepted, and a fresh checkout holds no record. Beside the id,
`heka.lock` records the SHA-256 of the staged graph and of the certificate, of the statement
fingerprints the checker was built from, and of `hkc/checker.txt`, which names the checker, and
`shasum -a 256` recomputes each. `hkc build --check` reruns heka-check on every entry.

`hkc test --stage-run path` also runs every vector through `stage-run`, the Lean run of the staged
graph that heka's `formal/` builds with `lake build stage-run`, and fails where it accepts, refuses
or publishes otherwise than the evaluator.

[installation]: https://oumuamua.dev/hekate/docs/getting-started/installation
[elan]: https://github.com/leanprover/elan