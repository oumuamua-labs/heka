# Heka

Heka is a Lisp for zero-knowledge proofs, and it has no virtual machine.
hkc compiles each program into its own [Hekate](https://github.com/oumuamua-labs/hekate) circuit and writes it out as
Rust: the tables and their constraints, the
wiring between tables, the code that fills the
trace and the program's id, all from the one source you wrote. A proof therefore costs what your program does.

The proof is Hekate's, hash-based and post-quantum. It needs no trusted
setup, its default configuration gives 128 bits
of security, and it proves with or without zero knowledge, on the user's own device or at the edge, where the private
data already lives.

[Documentation](https://oumuamua.dev/heka/docs)

> [!IMPORTANT]
> Heka is MIT OR Apache-2.0. Every circuit hkc compiles runs on Hekate, which is AGPL-3.0 or
> commercial, and Hekate's license travels with the product that ships the circuit. Learning,
> experiments and your own projects are free under AGPL-3.0. A closed product, or one under MIT or Apache-2.0 takes a
> commercial license.

## ⚠️ Security Warning

This workspace has not been independently audited and may contain bugs and security flaws.

USE AT YOUR OWN RISK!

## License

Licensed under either of Apache License, Version 2.0 [LICENSE-APACHE](LICENSE-APACHE) or MIT license
[LICENSE-MIT](LICENSE-MIT) at your option. Contributions are taken under the same terms;
see [CONTRIBUTING](CONTRIBUTING.md).
