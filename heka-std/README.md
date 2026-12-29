# heka-std

[![Quick Start](https://img.shields.io/badge/tutorial-quick%20start-brightgreen)](https://oumuamua.dev/heka/docs)
[![Heka overview](https://img.shields.io/badge/overview-heka-ff4d4d)](https://oumuamua.dev/heka)
[![License: MIT OR Apache-2.0](https://img.shields.io/badge/license-MIT%20OR%20Apache--2.0-blue)](https://github.com/oumuamua-labs/heka#license)

heka-std lets a [Heka](https://github.com/oumuamua-labs/heka) program call
Hekate's chiplets, tables that each prove one primitive for every caller.
It holds one today, Keccak-f[1600], declared in `hk/hekate/keccak.hk`.

```clojure
(defnative f1600 [^[u64 25] state] -> [u64 25]
  {:rust heka_std::keccak::F1600})
```

Require `[hekate.keccak :as keccak]` and call `(keccak/f1600 state)`
on a state of 25 64-bit words. To bind another chiplet, implement
`NativeChiplet` for a Rust type and name that type in a `defnative`.

A package that calls a chiplet needs the heka-std of the hkc
that compiled it. `hkc build` refuses any other.
