# Your first Heka program

This guide takes you from an empty file to a proof of a private payment. Alice holds a note worth
100 on a private ledger and pays Bob 30 of it, and her proof convinces the ledger that the payment
follows its rules while the amounts, both parties and the note she spent stay on her device.
Hekate's guide [Your First ZK Program][guide] builds the same proof in Rust and writes its table,
its constraints and the filling of its trace by hand. In Heka you write the rules once, and the
circuit comes from them.

You will define the hashes the ledger uses, state the payment's rules as one circuit, run it on
Alice's values, prove it, watch an overspend fail before any proof, and read what the proof costs.
At the end the whole payment fits in two short files, and `hkc test` proves it.

## The rules of a payment

The ledger accepts Alice's payment when five rules hold, the same five the Rust guide proves:

1. Alice's secret hashes to the owner of a note.
2. That note's commitment is a leaf of the tree with the published root.
3. The published nullifier is the hash of the same secret and the note's nonce.
4. Bob's note and Alice's change hash to the two published commitments.
5. 30 plus 70 is 100, and the payment does not exceed the note.

## The notes and their hashes

Four of the five rules are statements about hashes, and the program begins by defining the hash the
ledger uses, SHA3-256 through one call to Hekate's Keccak chiplet, together with the records it
hashes.

```clojure
(ns app.payment
  (:require [hekate.keccak :as keccak]))

(def KEY 1)
(def NOTE 2)
(def NODE 3)
(def NULLIFIER 4)

(defstruct Note
  {:owner [u64 4]
   :nonce [u64 4]
   :value u64})

(defstruct Path
  {:right [bit 4]
   :sibs  [[u64 4] 4]})

(defn sha3 [lanes]
  (let [pad   (repeat (- 15 (count lanes)) 0)
        block (concat lanes [0x06] pad [0x8000000000000000])]
    (vec (take 4 (keccak/f1600 (vec (concat block (repeat 8 0))))))))
```

A 32-byte value travels as four `u64` lanes, the unit Keccak works in. Each hash opens with a tag
that names its job, and the tags keep a nullifier and a tree node, which both hash 72 bytes, from
passing for each other. A `Note` holds its owner's address, a nonce that makes it different from
every other note, and its value. A `Path` holds, for each of the tree's four levels, the sibling's
hash and whether Alice's node is the right child, which places her note among 16.

`sha3` absorbs the message in one block of 17 lanes. SHA3's padding follows the message, `0x06`
right after it and the byte `0x80` at the end of the block, the 8 lanes of capacity start at zero,
and the digest is the first 4 lanes of the permutation's output. A block holds up to 15 lanes of
message, and the payment's longest hash, a note, takes 10. `keccak/f1600` binds Hekate's audited
Keccak chiplet: the evaluator computes the permutation, and the proof calls the chiplet once for
every hash. The empty message shows that `sha3` is the standard hash.

```clojure
(sha3 [])
;=> [(as u64 7410425521722818471) (as u64 7121987202003222865) (as u64 18035012034529034485) (as u64 5351394012144785538)]
```

The four words are SHA3-256's digest of the empty message, `a7ffc6f8…80f8434a`, read as
little-endian lanes. Every `;=>` line on these pages states what the form above it gives, and the
documentation's tests check each of them.

The wallet's hashes come next, each of them the guide's.

```clojure
(defn address [secret]
  (sha3 (concat [KEY] secret)))

(defn commitment [note]
  (sha3 (concat [NOTE] (:owner note) (:nonce note) [(:value note)])))

(defn nullifier [secret nonce]
  (sha3 (concat [NULLIFIER] secret nonce)))

(defn root [leaf path]
  (let [{:keys [right sibs]} path]
    (loop [i 0, h leaf]
      (if (< i 4)
        (let [s     (sibs i)
              [l r] (if (right i) [s h] [h s])]
          (recur (inc i) (sha3 (concat [NODE] l r))))
        h))))
```

An address is the hash of a secret, a commitment the hash of a note, and a nullifier the hash of a
secret and a nonce. `root` climbs from a leaf to the root of the tree, and at each level it puts the
sibling on the side the path names and hashes the pair. These functions serve twice. The evaluator
runs them on Alice's values to give her an address and her notes their commitments, and the circuit
below proves the same functions. The Rust guide lays out every hash twice, once for the wallet and
again in the circuit's constraints, and here one definition serves both.

## The circuit

With the hashes defined, the five rules become one `defcircuit`. Its parameters are what Alice keeps
to herself, and its body states the rules.

```clojure
(defcircuit pay
  [^:secret ^[u64 4] secret
   ^:secret ^Note    note
   ^:secret ^Path    path
   ^:secret ^Note    payment
   ^:secret ^Note    change]
  (assert= (:owner note) (address secret))
  (assert= (:value note) (+ (:value payment) (:value change)))
  (publish (root (commitment note) path))
  (publish (nullifier secret (:nonce note)))
  (publish (commitment payment))
  (publish (commitment change)))
```

`^:secret` keeps every argument with Alice, and the network sees only what the circuit publishes.
The first `assert=` is rule 1. The second is rule 5, since `+` on words fails on overflow, and
without a wrap around 2^64 the payment and the change sum to the note's value only when neither
exceeds it. The four `publish` forms hand the network the root, the nullifier and the two
commitments, which it checks against its tree and records, and they state rules 2, 3 and 4.

## Run it

Before anything is proved, run the circuit on Alice's values to see what it publishes. Her wallet
holds these values, and as in the guide the tree is a stand-in, with four fixed siblings in place of
the ledger's other notes.

```clojure
(ns app.alice
  (:require [app.payment :as p]))

(def secret [11 12 13 14])
(def alice (p/address secret))
(def bob (p/address [21 22 23 24]))

(def note {:owner alice :nonce [1 2 3 4] :value 100})
(def path {:right [1 0 1 1] :sibs [[5 5 5 5] [6 6 6 6] [7 7 7 7] [8 8 8 8]]})
(def payment {:owner bob :nonce [31 32 33 34] :value 30})
(def change {:owner alice :nonce [41 42 43 44] :value 70})

;; run (app.payment/pay secret note path payment change)
;=> [(as u64 1011374702707911045) (as u64 3423698362803442606) (as u64 12640046544345379167) (as u64 3441345446949213202)]
;=> [(as u64 10510156417152082650) (as u64 8968932536967786459) (as u64 1516449320603964695) (as u64 11823333870210580752)]
;=> [(as u64 12961602628738946775) (as u64 1298860644411040346) (as u64 12008367781682746763) (as u64 10166618968263531497)]
;=> [(as u64 9285209160976368264) (as u64 18328998321028666499) (as u64 11331105803377509752) (as u64 1535396138125707746)]
```

The `;; run` line runs `pay` in the evaluator, and the four lines under it are what the run
publishes, the root, the nullifier, Bob's commitment and Alice's change. These four values are all
the network learns about the payment.

## Prove it

To prove the payment, make it an instance of the package [Install Heka](install.md#a-package) sets
up. Put the two namespaces in `hk/app/payment.hk` and `hk/app/alice.hk`, and list the payment with
Alice's values in the package's `Cargo.toml`.

```toml
[[package.metadata.heka.instance]]
name = "pay"
circuit = "app.payment/pay"
accepted = [[
  "(ns v (:require [app.alice :as a])) a/secret",
  "(ns v (:require [app.alice :as a])) a/note",
  "(ns v (:require [app.alice :as a])) a/path",
  "(ns v (:require [app.alice :as a])) a/payment",
  "(ns v (:require [app.alice :as a])) a/change",
]]
```

Each string in a vector is Heka source for one argument of the circuit,
here read from Alice's namespace, and `accepted` holds the evaluator to
accepting the vector. A `.hkd` file of the package can list the vectors instead,
`accepted = { file = "vectors/pay.hkd" }`, its one `ns` form requiring `app.alice` for
all of them and its value the vectors, `[[a/secret a/note a/path a/payment a/change]]`.

`hkc build` compiles the payment into the package's Rust, which exports its program id as
`PROGRAM_ID`, and pins the id in `heka.lock`. `hkc test` holds the Rust to the pin, and a deployment
passes `PROGRAM_ID` to hekate's verifier, which refuses a program that hashes otherwise.

```sh
hkc eval --instance pay
hkc build
hkc test --instance pay
```

`hkc eval` runs the vector in the evaluator alone and prints what the payment publishes,
compiling nothing. `hkc test` runs the payment in the evaluator, fills the witness, checks it
with preflight and proves it with and without zero knowledge. Then it checks that preflight
catches 128 random mutations of each table and that the verifier rejects one tampered trace.

## Try to cheat

A proof is worth the rules it holds, and the Rust guide's own attack tests rule 5. There, Alice pays
Bob 130 out of her 100 by wrapping her change around 2^64, and the commitments still balance. Only
the comparison the guide adds for the purpose catches her, in preflight. In Heka the `+` of rule 5
is checked, and the evaluator refuses the run before any witness exists.

```clojure
(def greedy {:owner bob :nonce [31 32 33 34] :value 130})
(def wrapped {:owner alice :nonce [41 42 43 44] :value 0xFFFFFFFFFFFFFFE2})

;; run (app.payment/pay secret note path greedy wrapped)
;! error: `+` leaves the range of u64: write `+%` to wrap
```

`0xFFFFFFFFFFFFFFE2` is 2^64 minus 30, the change that makes 130 plus the change equal 100 modulo
2^64. Wrapping arithmetic has its own operator, `+%`, and a payment never needs it.

## What it costs

Before you prove, `hkc report` tells you what the proof costs. It lists every table the proof
commits, and three of its lines carry the cost.

```text report
app.payment/pay: 11 rows of 16, 1628 bytes per row
  444 roots, degree 3
hekate.keccak/f1600: 225 rows of 256, 0 bytes per row
```

The first two lines give the payment's own table, the rows it fills of its height, the bytes each
row commits, its constraints and their degree. The nine hashes run in the Keccak chiplet, 25 rows
each, and its columns belong to Hekate's chiplet, outside the bytes the program lays out.

On an Apple M3 Max, with a release build of Hekate's constant-time prover 0.18.0, the payment
proves in 34 ms with zero knowledge and verifies in 5.6 ms. The proof is about 490 KiB, and the run
peaks at 55 MiB of memory.

## What it leaves out

The program proves the rules of one payment, and a payment network needs more around it. The
guide's section [What the example leaves out][leaves-out] applies here as it stands.

[guide]: https://oumuamua.dev/hekate/docs/getting-started/your-first-zk-program
[leaves-out]: https://oumuamua.dev/hekate/docs/getting-started/your-first-zk-program#what-the-example-leaves-out