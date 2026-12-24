# heka-std

[![Quick Start](https://img.shields.io/badge/tutorial-quick%20start-brightgreen)](https://oumuamua.dev/heka/docs)
[![Heka overview](https://img.shields.io/badge/overview-heka-ff4d4d)](https://oumuamua.dev/heka)
[![License: MIT OR Apache-2.0](https://img.shields.io/badge/license-MIT%20OR%20Apache--2.0-blue)](https://github.com/oumuamua-labs/heka#license)

heka-std lets a program in [Heka](https://github.com/oumuamua-labs/heka), a Lisp for
zero-knowledge proofs, call a chiplet of the Hekate prover, a table that proves one primitive, such
as the Keccak permutation, for every table that calls it. A program calls a chiplet as it calls a
function, through a declaration `defnative` makes, and heka-std holds both halves of that call, the
Heka declarations under `hk/` and the Rust bindings that build and fill the chiplet's tables.

Keccak-f[1600] is the chiplet it binds today, declared in `hk/hekate/keccak.hk`:

```clojure
(defnative f1600 [^[u64 25] state] -> [u64 25]
  {:rust heka_std::keccak::F1600})
```

A program that requires `[hekate.keccak :as keccak]` permutes a state of 25 64-bit words with
`(keccak/f1600 state)`, and the call runs in Hekate's Keccak chiplet. Another chiplet binds the same
way, through a type implementing `NativeChiplet` and a `defnative` that names it.

A package whose program calls a native depends on heka-std at exactly the version of Heka's
compiler, hkc, that writes it, `heka_std::VERSION`, since the bindings attach the tables they build to the program, and
`hkc build` refuses any other version.
