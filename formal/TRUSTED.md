# Trusted base

The proofs under `formal/` rest on the seven items below, and Lean's kernel checks everything else.
Each item says what the proofs take on trust, why they must, and what checks it short of a proof.

## What the proofs trust

1. Lean 4.36.0's kernel, the small checker every proof passes. Every declaration is checked again
   from nothing, by Lean's kernel replaying an export and by nanoda, an independent kernel.
2. Lean's compiler and runtime, and the `implemented_by` and `extern` code of Lean's and Mathlib's
   libraries. They build and run `heka-check`, while the theorems speak of the definitions they
   compile. Two clean builds are equal byte for byte and match the pin hkc holds, the gate runs the
   binary on every suite instance, and the axiom gate refuses such code in heka's own packages and
   hekate's models.
3. The definitions of Lean core and Mathlib v4.36.0 that the statements use: `BitVec`'s arithmetic,
   shifts, rotations and comparisons, `List`, `Array`, `QuadraticAlgebra`, `Field`, `Fintype` and
   `Finset.sum`. They are reviewed libraries, pinned by the toolchain and `lake-manifest.json`.
4. `statement/`: what each operation means, G's records, text and run, and the end statements. A
   theorem says no more than its statement. Fingerprints freeze it, pins hold the hkc, heka-rt and
   heka-std items it cites, and CI runs G's run beside hkc's evaluator on every vector of the test
   suite and on fuzzed programs, where the two must agree.
5. hkc's reader, expander, evaluator and stager, which turn a program's source into G. No proof ties
   G to the source. `hkc test --stage-run` holds the evaluator to G's run on every vector a test
   runs, and hkc refuses programs whose source and G would part, such as integer arithmetic on a
   static integer the circuit computes at a type, or a hint under a witness test.
6. hekate's model: the tower, `Sat`, what an accepted proof gives, and the transcript. Its trusted
   base is hekate's `formal/TRUSTED.md`. hekate's gate checks it, the version tie holds it to the
   release heka links, and this gate's kernels check it again.
7. hekate-keccak's model: the Keccak chiplet's table as the verifier reads it, and Keccak-f[1600]
   from FIPS 202 §3. Its own gate pins the chiplet's items and freezes both definitions, the checker
   compares the model's table with hekate's on every native instance, `Heka.Check.permute_eq` makes
   the permutation `Statement.Keccak`'s, and the version tie and this gate's kernels cover it too.

## How the gates guard them

The axiom gate admits `propext`, `Classical.choice` and `Quot.sound`, each only as the toolchain's
`Init` declares it, and finds the axioms by its own walk over every constant the declarations
reach. It refuses every constant of heka's packages and hekate's models that compiles to other code
than the kernel checks, but Lean's generated constructor index and a function a `@[csimp]` theorem
of heka's replaces in the binary with one it proves equal.

The fingerprint gate keeps `statement/` as it was reviewed. It hashes each definition as it
elaborates, and the statements of the end theorems and of `Heka.Sound.verdict_sound` with
`Heka.bytesOf`, and refuses any hash `fingerprints.txt` does not hold. Proofs stay free to change,
and the 64-bit hash catches drift, never a collision made on purpose: a reviewer reads the diff.

The kernel gate checks the build twice more. The toolchain's exporter writes every declaration with
all it rests on; Lean's kernel replays it into an empty environment, and nanoda checks it admitting
only the three axioms. A fault in the exporter could weaken these checks, never the build's own.

The version tie makes the theorems speak of the circuits heka builds. It refuses
a `Cargo.lock` that links a hekate or hekate-keccak other than the release the models
transcribe, or links one from anywhere but crates.io, a clean checkout of the model's
own tree and the commit that checkout stands at. `hkc/checker.txt` pins a digest of
the model's files, and the reproducible-build check refuses a model that differs from it.
