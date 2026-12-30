# Install Heka

This page sets up Rust, the `hkc` compiler and a Cargo package for your first circuit.

## Requirements

- Rust 1.89 or newer.
- An ARM64 machine. Hekate's prover runs on Apple Silicon
  Macs, on Linux with glibc, on iOS and on Android.
- On macOS, the Xcode Command Line Tools.
- `curl` and network access for the first build, which downloads Hekate's prover and heka-check,
  verifies them and keeps them. [Hekate's installation page][installation] describes the prover.

## Hardware multiply on Linux and Android

On Linux and Android, turn on the `aes` target feature before the first
build. Without it, field multiplication runs in software, many times slower.

```toml
[target.aarch64-unknown-linux-gnu]
rustflags = ["-C", "target-feature=+aes"]
```

The lines go into `~/.cargo/config.toml` or the package's `.cargo/config.toml`. Android's
table is `[target.aarch64-linux-android]`. If you set `RUSTFLAGS`, add the flag there, because
Cargo then ignores these lines. [hekate-math's README][hardware] lists other architectures.

## Install hkc

Install `hkc` from a checkout of Heka's repository.

```sh
git clone https://github.com/oumuamua-labs/heka
cargo install --locked --path heka/hkc
```

`--locked` builds it with the dependency versions that CI tests.

## heka-check

`hkc build` pins a program id only after heka-check accepts the circuit. heka-check is written
in Lean, and it accepts a program only if it enforces the graph that hkc compiled your source
into. The first build downloads it from `releases.oumuamua.dev` and checks its SHA-256.

You can also build the checker yourself and name it in `HEKA_CHECK`. Your
build must match the same SHA-256. It takes [elan], and Hekate's repository
at commit `1e1f918743141a19f6d2d3c0a99b2df954b95492` cloned beside Heka's.

```sh
cd heka/formal
lake exe cache get
lake build heka-check
export HEKA_CHECK="$PWD/heka/.lake/build/bin/heka-check"
```

To change heka-check itself, see [Heka's formal README][formal].

## A package

Create a Cargo package beside the checkout with
`cargo new --lib my-payment`. The payment guide fills it with these files.

```text
heka/
my-payment/
  Cargo.toml
  src/lib.rs
  hk/app/payment.hk
  hk/app/alice.hk
```

Each namespace is one file, and `app.payment` lives in `hk/app/payment.hk`.
`src/lib.rs` holds one line, `pub mod heka;`, for the module that `hkc build` writes.

This is the package's `Cargo.toml`.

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

The dev-dependencies are for `hkc test` and for examples in Rust. Their `public` feature selects
Hekate's variable-time prover, which suits test values. To prove real secrets, use `ct`.

Next, write [your first Heka program](payment.md). The [hkc page](hkc.md) describes every command.

[installation]: https://oumuamua.dev/hekate/docs/getting-started/installation
[hardware]: https://github.com/oumuamua-labs/hekate-math#hardware-support
[elan]: https://github.com/leanprover/elan
[formal]: https://github.com/oumuamua-labs/heka/blob/master/formal/README.md