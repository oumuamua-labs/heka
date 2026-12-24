# heka-rt

[![Quick Start](https://img.shields.io/badge/tutorial-quick%20start-brightgreen)](https://oumuamua.dev/heka/docs)
[![Heka overview](https://img.shields.io/badge/overview-heka-ff4d4d)](https://oumuamua.dev/heka)
[![License: MIT OR Apache-2.0](https://img.shields.io/badge/license-MIT%20OR%20Apache--2.0-blue)](https://github.com/oumuamua-labs/heka#license)

heka-rt is the runtime of programs in [Heka](https://github.com/oumuamua-labs/heka), a Lisp for
zero-knowledge proofs. Heka's compiler, hkc, writes each circuit into a Rust package as data, the
constraints of each table and a plan of how every value is computed, and the package builds the
circuit's program for the Hekate prover and fills its witness through heka-rt. The code that reads
that data is the same for every circuit and lives here. Heka programs never name heka-rt, and only
the Rust that hkc writes calls it.

A package's `program()` replays each table's constraints through heka-rt, and `heka_rt::fill::fill`
fills every table row by row from the main table's inputs, native tables through their bindings,
and gives the public instance with the witness. A package depends on heka-rt at exactly the version
of the hkc that writes it, `heka_rt::VERSION`, since the program it builds depends on heka-rt's
code, and `hkc build` refuses any other version.
