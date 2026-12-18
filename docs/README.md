# Heka documentation

These pages take you from installing Heka to proving a program you wrote, and then describe the
language part by part. Read the first three in order: the first sets up `hkc` and a package, the
second teaches Heka's syntax to a reader new to Lisp, and the third writes a private payment, runs
it, proves it and tries to cheat with it.

1. [Install Heka](install.md)
2. [Reading Heka](syntax.md)
3. [Your first Heka program](payment.md)

The reference gives every name of the language and every command of
`hkc` an entry, and Heka's tests run every Heka example on these pages.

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
| [Layout](layout.md)          | what commits, how it is stored and how the report reads       |
| [hkc](hkc.md)                | instances, commands and what a build writes                   |