# Heka documentation

These pages take you from installing Heka to proving
a program you wrote. Read the first four in order.

1. [Install Heka](install.md)
2. [Reading Heka](syntax.md), if Lisp is new to you
3. [Your first Heka program](payment.md), a private payment
4. [Use a circuit from Rust](rust.md), proving and verifying in your application

The rest is reference. Heka's tests run every Heka example on these pages.

| Page                         | What it covers                                                |
|:-----------------------------|:--------------------------------------------------------------|
| [Forms](forms.md)            | names, branches, loops, functions and macros                  |
| [Types](types.md)            | words, field elements, arrays, structs and `as`               |
| [Phases](phases.md)          | static, fixed and witness values, parameters and the law      |
| [Bits](bits.md)              | reading bits, joining and splitting values, shifts, rotations |
| [Words](words.md)            | arithmetic, division and comparison                           |
| [Fields](fields.md)          | arithmetic in the binary tower, `inv` and `sqrt`              |
| [Effects](effects.md)        | assertions, outputs, commits and hints                        |
| [Sequences](sequences.md)    | Clojure's library of sequences, maps and sets                 |
| [Tables](tables.md)          | tables, mounts, protocols and natives                         |
| [Layout](layout.md)          | what commits, how it is stored, reports and constraints       |
| [hkc](hkc.md)                | instances, commands and what a build writes                   |