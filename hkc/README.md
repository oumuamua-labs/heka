# hkc

[![Quick Start](https://img.shields.io/badge/tutorial-quick%20start-brightgreen)](https://oumuamua.dev/heka/docs)
[![Heka overview](https://img.shields.io/badge/overview-heka-ff4d4d)](https://oumuamua.dev/heka)
[![License: MIT OR Apache-2.0](https://img.shields.io/badge/license-MIT%20OR%20Apache--2.0-blue)](https://github.com/oumuamua-labs/heka#license)

hkc is the compiler of [Heka](https://github.com/oumuamua-labs/heka), a Lisp for zero-knowledge
proofs. It works on a Cargo package whose `hk/` directory holds Heka sources and whose manifest
lists instances, each a circuit with its static parameters and test inputs, and turns every
instance into its own [Hekate](https://github.com/oumuamua-labs/hekate) circuit, written as Rust.

Its commands take a program from source to a pinned circuit. `hkc eval` runs each instance's listed
inputs in the evaluator alone and reports each outcome against its listing. `hkc test` fills each
instance's witness, proves it with and without zero knowledge and checks that a tampered trace
fails. `hkc build` writes the Rust and pins each program's id in `heka.lock` once heka-check, a
checker written in Lean, accepts the circuit. Lean proves that no circuit heka-check accepts admits
more than the graph hkc compiled its program into. `hkc report` prints each instance's tables and
what they cost, and `hkc fmt` formats the sources.

hkc is installed from a checkout of Heka's repository:

```sh
git clone https://github.com/oumuamua-labs/heka
cd heka
cargo install --locked --path hkc
```

[Install Heka](https://github.com/oumuamua-labs/heka/blob/master/docs/install.md) sets up the
toolchain and a package to work in, and the
[hkc reference](https://github.com/oumuamua-labs/heka/blob/master/docs/hkc.md) lists every instance
key and command and what a build writes.
