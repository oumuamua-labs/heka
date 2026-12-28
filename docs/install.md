# Install Heka

This page sets up what you need to prove a Heka program: the toolchain, the `hkc` compiler and a
Cargo package that holds your program. At the end, the package is ready for its first circuit.

## Requirements

- Rust 1.89 or newer, stable, with edition 2024.
- An ARM64 machine to prove on. Hekate's prover ships as a signed binary for macOS on Apple Silicon,
  Linux on ARM64 with glibc, iOS and Android.
- Xcode Command Line Tools on macOS, whose `install_name_tool` the prover's build runs.
- Network access on a package's first build, which downloads the prover binary and checks its
  signatures. Later builds reuse the cached copy, and [Hekate's installation page][installation]
  describes the binary in full.
- `curl`, which `hkc build` runs to download heka-check, the checker it runs before it pins an id.

## Hardware multiply on Linux and Android

On Linux and Android, turn on the `aes` target feature before the first
build. Without it, Rust compiles Hekate's field multiplication in software,
which runs many times slower. macOS and iOS have it on by default.

```toml
[target.aarch64-unknown-linux-gnu]
rustflags = ["-C", "target-feature=+aes"]
```

Put these lines in `~/.cargo/config.toml` or in the package's `.cargo/config.toml`. Android's table
is `[target.aarch64-linux-android]`. If `RUSTFLAGS` is set, Cargo ignores these lines, and the flag
goes in the variable. [hekate-math's README][hardware] lists the feature for each architecture.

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
and Hekate's repository at commit `1e1f918743141a19f6d2d3c0a99b2df954b95492`, cloned beside Heka's.

```sh
cd heka/formal
lake exe cache get
lake build heka-check
export HEKA_CHECK="$PWD/heka/.lake/build/bin/heka-check"
```

A change to heka-check reaches the pin only with a release. Until then, an `hkc` built with its
`unpinned-checker` feature runs the checker `HEKA_CHECK_UNPINNED` names, built from the working
tree. It hashes the file, runs its own copy of it and warns on every build. `heka.lock` records
each entry it checks with `checker = "unpinned <sha256>"`, and an `hkc` without the feature
rechecks that entry with the pinned build. An `hkc` without the feature refuses the variable, and
any `hkc` refuses it set beside `HEKA_CHECK`.

```sh
cargo install --locked --path heka/hkc --features unpinned-checker
cd heka/formal
lake build heka-check
export HEKA_CHECK_UNPINNED="$PWD/heka/.lake/build/bin/heka-check"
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
```

The dev-dependencies serve the tests `hkc test` writes, and `public` gives them
Hekate's variable-time prover, which suits test values; a program that proves real
secrets uses `ct`. The `[patch.crates-io]` table takes Hekate's crates from the commit
hkc is built against, which is past 0.40.0 on crates.io. The payment's instance
goes in the same manifest, as [Your first Heka program](payment.md#prove-it) shows.

[hkc](hkc.md) lists the keys of an instance, the commands that work on a package and what a
build writes.

[installation]: https://oumuamua.dev/hekate/docs/getting-started/installation
[hardware]: https://github.com/oumuamua-labs/hekate-math#hardware-support
[elan]: https://github.com/leanprover/elan