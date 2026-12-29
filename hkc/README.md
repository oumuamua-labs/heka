# hkc

[![Quick Start](https://img.shields.io/badge/tutorial-quick%20start-brightgreen)](https://oumuamua.dev/heka/docs)
[![Heka overview](https://img.shields.io/badge/overview-heka-ff4d4d)](https://oumuamua.dev/heka)
[![License: MIT OR Apache-2.0](https://img.shields.io/badge/license-MIT%20OR%20Apache--2.0-blue)](https://github.com/oumuamua-labs/heka#license)

hkc is the compiler of [Heka](https://github.com/oumuamua-labs/heka), a Lisp
for zero-knowledge proofs. It turns the Heka sources of a Cargo package into
[Hekate](https://github.com/oumuamua-labs/hekate) circuits inside the package.

- `hkc eval` runs a circuit on test inputs without proving anything.
- `hkc build` compiles it and pins its program id once
  heka-check, a checker written in Lean, accepts it.
- `hkc test` proves it with and without zero knowledge, and checks that tampering is caught.
- `hkc report` shows what it costs, and `hkc fmt` formats the sources.

Lean proves that a circuit heka-check accepts allows
nothing beyond the graph hkc compiled the program into.

Install it from a checkout of Heka's repository.

```sh
git clone https://github.com/oumuamua-labs/heka
cargo install --locked --path heka/hkc
```

[Install Heka](https://github.com/oumuamua-labs/heka/blob/master/docs/install.md) sets up a package.
The [hkc page](https://github.com/oumuamua-labs/heka/blob/master/docs/hkc.md) covers every command.
