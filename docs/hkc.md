# hkc

`hkc` compiles the Heka circuits of a Cargo package to Rust, evaluates and tests them, and reports
what they cost. This page covers the instances a package lists, the commands that work on them and
what a build writes.

## Instances

Each `[[package.metadata.heka.instance]]` names a circuit for `hkc build`
to compile, and the known answers `hkc eval` and `hkc test` hold it to.

| Key        | What it holds                                                |
|:-----------|:-------------------------------------------------------------|
| `name`     | The name of its Rust file and module, a lowercase identifier |
| `circuit`  | The circuit, as `namespace/name`                             |
| `statics`  | One Heka source per static parameter, in order               |
| `accepted` | Vectors the evaluator must accept                            |
| `refused`  | Vectors the evaluator must refuse                            |

A vector holds one Heka source per non-static parameter, in order, and loads the namespaces
its `ns` form requires. That form names a namespace of the vector's own, and one that names
the prelude or a module under a Heka root is refused, since the vector's definitions would change
the code the evaluator runs. An entry of `statics`, and all the vectors of `accepted` or of
`refused`, can come from a `.hkd` file of the package instead, written `{ file = "<path>.hkd" }`.
A static's file holds its source, and a file of vectors evaluates to a vector of them. `hkc eval`
and `hkc test` fail on a vector the evaluator refuses under `accepted` or accepts under `refused`,
and under either key on one it cannot run, such as an input that does not fit its parameter.

## Commands

| Command                                                                  | What it does                                                                                                               |
|:-------------------------------------------------------------------------|:---------------------------------------------------------------------------------------------------------------------------|
| `hkc fmt [--check] [paths]`                                              | Rewrites `.hk` files in the canonical layout, or lists the ones that differ                                                |
| `hkc eval [--instance name]`                                             | Runs each instance's listed vectors in the evaluator alone and prints each outcome beside its listing                      |
| `hkc eval <namespace> <expression>`                                      | Evaluates an expression in a namespace of the package and prints its value                                                 |
| `hkc test [--instance name] [--vectors n] [--seed s] [--stage-run path]` | Runs each instance in the evaluator, fills its witness, runs preflight, proves it in both modes and tampers with the trace |
| `hkc build [--check] [--repin name]`                                     | Writes each instance's Rust, staged graph, preimage and certificate, and pins its program id in `heka.lock`                |
| `hkc report`                                                             | Prints each instance's tables, what they cost and the values the prover chooses freely                                     |
| `hkc ir --pass <pass> <circuit> [statics]`                               | Prints a circuit after one compiler pass                                                                                   |

`eval`, `test`, `build`, `report` and `ir` take `--manifest-path` for a package outside the
current directory.

`hkc test --stage-run path` also runs every vector through `stage-run`, the Lean run of the staged
graph that heka's `formal/` builds with `lake build stage-run`, and fails where it accepts, refuses
or publishes otherwise than the evaluator.

## What a build writes

Into the package `hkc build` writes what it compiles, each instance's Rust, and `heka.lock`.
What heka-check reads goes to `heka/<package>/` in cargo's target directory:
`<instance>.stage`, the canonical text of its staged graph, `<instance>.preimage`, the bytes
its program id hashes, and `<instance>.certificate`, which says where each table, column and
root of the program comes from in the staged graph. A published crate needs none of the
three, and `hkc build` makes them again from the sources. With the default hasher the id in
`heka.lock` is the BLAKE3 hash of the preimage, which `b3sum` recomputes without hkc.

Before it writes or moves an id, `hkc build` runs heka-check on the three files, and records each
acceptance under `~/.cache/hkc/accepted`, outside the package. A later build on the same machine
skips an entry its checker has accepted, and a fresh checkout holds no record. Beside the id,
`heka.lock` records the SHA-256 of the staged graph and of the certificate, of the statement
fingerprints hkc embeds, and of `hkc/checker.txt`, which names the checker and the fingerprints
it was built from, and `shasum -a 256` recomputes each. hkc runs the pinned checker only where
those fingerprints are its own. An entry a checker off the pin accepted, as
[Install Heka](install.md#heka-check) describes, records `unpinned` and that checker's own
SHA-256 in place of the pin file's, and nothing ties hkc's fingerprints to that checker.
`hkc build --check` reruns heka-check on every entry.
