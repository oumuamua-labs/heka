# heka-rt

[![Quick Start](https://img.shields.io/badge/tutorial-quick%20start-brightgreen)](https://oumuamua.dev/heka/docs)
[![Heka overview](https://img.shields.io/badge/overview-heka-ff4d4d)](https://oumuamua.dev/heka)
[![License: MIT OR Apache-2.0](https://img.shields.io/badge/license-MIT%20OR%20Apache--2.0-blue)](https://github.com/oumuamua-labs/heka#license)

heka-rt is the runtime of [Heka](https://github.com/oumuamua-labs/heka) programs. Heka's
compiler, hkc, writes each circuit into a Rust package as data. heka-rt reads that data, builds
the circuit's program for the Hekate prover and fills its witness. You never call it yourself.

A package needs the heka-rt of the hkc that compiled it, since heka-rt
reads the files of that version alone. `hkc build` refuses any other.
