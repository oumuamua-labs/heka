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

`hkc build` writes a program id only after `heka-check` accepts the circuit. It skips an entry
of `heka.lock` that this machine has already checked, and `hkc build --check` skips none.

The checker must be the build that `hkc/checker.txt` pins by SHA-256. hkc downloads
it, or takes the file you name in `HEKA_CHECK`, and keeps it in `~/.cache/hkc`.

Each entry of `heka.lock` holds the hashes of G, C, `fingerprints.txt`
and `checker.txt`, and the number of unsafe hints in the circuit.

To try your own change to the checker, run this from the folder that holds your checkout.
The entries that hkc then writes are marked unpinned, and a normal hkc checks them again.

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

`./check.sh` runs every job below and prints the time each one took. To run a few,
name them, as in `./check.sh scan axioms`. All of them pass before a change is merged.

| job            | passes when                                                            | after a change to              |
|:---------------|:-----------------------------------------------------------------------|:-------------------------------|
| `build`        | everything compiles without a warning                                  | any Lean file                  |
| `scan`         | no file holds `sorry`, an axiom or another way around the kernel       | any Lean file                  |
| `axioms`       | every proof uses only Lean's three standard axioms                     | any Lean file                  |
| `kernels`      | Lean's kernel and nanoda, an independent one, accept every proof again | any Lean file                  |
| `instances`    | the checker accepts every circuit of the test suite                    | the checker                    |
| `mutants`      | the checker refuses those circuits once something in them is broken    | the checker                    |
| `reproducible` | two clean builds of the checker equal the pinned one                   | the checker or hekate          |
| `fingerprints` | the theorems still claim what was reviewed                             | `statement/` or an end theorem |
| `pins`         | the Rust code that the proofs cite is as reviewed                      | that Rust code                 |
| `versions`     | heka links the hekate release that the proofs are about                | hekate                         |
| `controls`     | the checks refuse mistakes planted for them                            | `tools/`                       |

Some jobs read the circuits of the test suite, which hkc builds. Clone hekate beside
heka at commit `1e1f918743141a19f6d2d3c0a99b2df954b95492` and run from `heka/formal`:

```sh
lake exe cache get
lake build heka-check
HEKA_CHECK="$PWD/heka/.lake/build/bin/heka-check" cargo run --manifest-path ../Cargo.toml \
  -p hkc -- build --manifest-path ../hkc/tests/programs/Cargo.toml
./check.sh
```
