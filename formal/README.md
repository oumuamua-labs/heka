# formal

These Lean proofs guarantee that hkc pins no circuit whose constraints accept more than the staged
graph G of its program allows. That is the worst bug a ZK compiler can make, a prover convinces
the verifier of a false result. hkc's back end turns G into the Hekate program Π that proofs are
made for. A checker, `heka-check`, holds Π to G for every instance, Lean proves that an accepted Π
accepts nothing G's run does not, and `hkc build` pins no program id the checker has not accepted.
Lean's kernel checks every proof.

Two links stay outside the proofs, and tests cover them. That G means what the program's source
means rests on hkc's front end. That `statement/`'s definitions of G's steps agree with hkc's
evaluator, which defines the language, is tested on every vector of the test suite by running G in
Lean beside the evaluator. [TRUSTED.md](TRUSTED.md) lists everything the proofs assume.

## Threat model

The prover is the adversary. It picks the trace, the public values and every chiplet height the
verifier admits. The program is given.

The theorems say what a circuit enforces. They never say that a program does what its author meant.

## The claim

hkc stages a program into G, builds Π from it, and writes a certificate C that says where each part
of G sits in Π. `heka-check` reads G, Π and C, and accepts or refuses.

> If `heka-check` accepts G, Π and C, then every trace that satisfies Π holds a run of G that
> accepts and publishes the same public values.

A trace satisfies Π when it meets `Sat`, the relation of hekate's model, which proves that a proof
Hekate's verifier accepts gives such a trace outside the model's cancellation event.

The claim has two forms (`statement/Statement/Theorems.lean`): for a G with no hint the run makes no
choice, and for any G it takes the values its hints choose. Both are proved, as
`Heka.Sound.deterministic` and `Heka.Sound.relational` (`heka/Heka/Sound/Theorems.lean`).
`Heka.Sound.verdict_sound` (`heka/Heka/Sound.lean`) carries the relational form to the three files:
where `Heka.verdict` accepts them, they decode to a G, Π and C it holds of. `heka-check` exits 0 on
that verdict alone.

The checker reads the passes of each loop a class at a time, a class holding the passes on which
everything a check reads takes one value. It cuts each loop's passes, each seat's blocks and each
box of G's emits into at most as many pieces as a bound it takes, and refuses an instance whose cut
may need more. Both forms hold for every bound. A bound too low for a correct program refuses it,
and no bound lets a wrong one through. `heka-check` sets the bound to the bytes of its three files.

## The pieces

- G, the staged graph. `statement/Statement/Graph/Run.lean` defines its run: the values, loops,
  calls and effects it evaluates, and the public vector it publishes or its refusal.
- Π, the program a program id hashes.
- C, the certificate. It is untrusted: the checker holds every claim in it to G and Π, and a wrong
  C costs a refusal, never soundness.
- `heka-check`, the checker. It is written in Lean (`heka/Heka/Check.lean`, `heka/Heka/Check/`)
  and compiled to the binary `hkc build` runs.

## What the checker requires

1. G is well formed for its run: every value is of a type the trace holds, loops nest as their
   parents say, the run ends within its fuel, and every count fits a table hekate admits.
2. C accounts for every column, root, fixed column, boundary and bus endpoint of Π exactly once,
   and each column has the type its use needs.
3. Every group of roots is the constraint G demands, compared as polynomials in normal form over
   the cells and the nodes Π shares, within bounds past which the checker refuses the program.
4. Every value G's run depends on is constrained on the rows where G computes it and is in place
   on each row where it is read, carried there by copies or, where it is a fixed column of G, held
   there by the columns Π fixes for it, every one of those rows inside its block.
5. Buses tie each call to one block of its callee, on its results
   and on each argument but those passed by tape (item 6).
6. G's run lays the circuit's inputs out on a tape of slots, and each slot that a cell
   reads has one value on the trace. One cell reads the slot, or two cells do and
   a bus holds the two equal. An argument that a call passes by tape takes no cell in
   its caller and is read in the input cell of its callee, in the block that answers
   the call. A slot that no cell reads, as that of such an argument on a pass its
   call does not run on, takes a value of its reader's type that only the run reads.
7. A native's chiplet is the table its crate's `formal/` proves.
8. The boundaries bind the public values to the cells that hold G's public vector.
9. All of this holds at every height the verifier admits.

## What is proved

- `statement/Statement/Ops.lean` defines each operation from the language's documentation.
- Each lowering's constraints hold the operation's meaning at every width and tower level
  (`heka/Heka/Prim/`, `heka/Heka/Sound/Lower/`), and `heka/Heka/Sound/Dispatch.lean` meets each
  with the value G's run gives the builtin.
- The decoders of G and C are inverse to their encoders (`heka/Heka/Text.lean`,
  `heka/Heka/Certificate.lean`). Π decodes through hekate's `Hekate.Preimage`.
- The run's builtins compute the meaning the lowerings are proved against (`heka/Heka/Run.lean`).
  `stage-run` runs G on test inputs, and `hkc test --stage-run` holds hkc's evaluator to it.
- The proof of the end theorem (`heka/Heka/Sound/`) builds G's run from the trace.
  On each seat the checker accepts, every step of the run agrees with the trace
  (`Held/`), the run's inputs are a tape whose slots hold what their readers' cells
  hold (`MainTape.lean`), each call meets the block of its callee that answers it,
  and the tables run by induction on the fuel the checker requires (`Runs.lean`).

## In the build

`hkc build` runs `heka-check` on every instance before it writes the instance's id, and skips one
whose `heka.lock` entry this machine's checker accepted before, recorded under
`~/.cache/hkc/accepted`. `hkc build --check` reruns the checker on every entry. By default hkc runs
only the build `hkc/checker.txt` pins by SHA-256, downloaded from the release bucket or taken from
the file `HEKA_CHECK` names, and keeps it in `~/.cache/hkc`, where it runs it. `heka.lock` records
per id the hashes of G, of C, of the statement fingerprints and of the pin file, and the number of
unsafe hints in the circuit. `checker.txt` pins the hekate model its builds were made from.

An hkc built with its `unpinned-checker` feature runs the build `HEKA_CHECK_UNPINNED` names instead,
which brings a change to the checker to hkc before the pin moves. Its lock entries record that
build's SHA-256, marked unpinned, in place of the pin file's, and an hkc without the feature
rechecks each of them with the pinned build. These commands set both up, run beside the checkout.

```sh
cargo install --locked --path heka/hkc --features unpinned-checker
cd heka/formal
lake build heka-check
export HEKA_CHECK_UNPINNED="$PWD/heka/.lake/build/bin/heka-check"
```

## Layout

`formal/` is one Lake workspace with one `.lake`, Mathlib included.

- `hekate`: the model of Hekate, from hekate's repository.
- `hekate-keccak`: the Keccak chiplet's table and the theorem that it computes Keccak-f[1600],
  from hekate's repository.
- `statement/`: the meaning of each operation and of G, and the end statements. It requires
  `hekate` alone.
- `heka/`: the proofs, the checker, `stage-run` and `heka-check`.
- `tools/`: the gate, and `publish.sh`, which uploads each pinned build of `heka-check`.

## The gate

`./check.sh` runs, in order:

1. `tools/escape_scan.py`: no construct the kernel does not check, no code run at build time and
   no option that weakens the build, in a source file or a lakefile.
2. `tools/pins.py`: every Rust item a theorem or a meaning cites is pinned in `pins.txt`; a changed
   item fails until reviewed.
3. The build, every warning an error.
4. `tools/axioms.sh`: every declaration rests on `propext`, `Classical.choice` and `Quot.sound`, and
   none of heka's, its executables' or the models' compiles to other code than the kernel checks.
5. `tools/fingerprints.sh`: `statement/`'s definitions and the end theorems' statements match
   `fingerprints.txt`.
6. `tools/export.sh` and `tools/kernels.sh`: Lean's kernel replays every declaration from nothing,
   and nanoda, an independent kernel, checks it again.
7. `tools/controls.sh`: each check refuses a violation planted for it.
8. `heka-check` accepts every instance `heka.lock` lists. On them `heka-mutants` refuses each
   one-place change to Π, C or G that breaks what the checker requires, and its cap, budgets and
   bound on its cuts tightened below what the instance needs, with the refusal the change
   expects, accepts each change that breaks nothing within the bounds, and fails on a change no
   instance has. It runs first on tables built by hand, which give a site to the refusals no
   change of an instance reaches, such as those of a fixed column of G placed as a word or read
   past the row of its node.
9. `tools/reproducible.sh`: two clean builds of `heka-check` are equal byte for byte and match the
   pin, built against the hekate model the pin names.
10. `tools/versions.py`: heka's hekate dependencies are the releases the models transcribe, from
    crates.io, a clean checkout of the model's own tree or the commit that checkout stands at.

Step 8 reads the instances `hkc build` writes. From a clone of heka with hekate at
commit `1e1f918743141a19f6d2d3c0a99b2df954b95492` beside it, run from `heka/formal`:

```sh
lake exe cache get
lake build heka-check
HEKA_CHECK="$PWD/heka/.lake/build/bin/heka-check" cargo run --manifest-path ../Cargo.toml \
  -p hkc -- build --manifest-path ../hkc/tests/programs/Cargo.toml
./check.sh
```
