# Your first Heka program

Alice holds a note worth 100 on a private ledger and pays Bob 30 of it.
With [Heka installed](install.md), you will write the program that proves
her payment follows the ledger's rules, while the amounts, both parties and
the note stay on her device. Hekate's guide [Your First ZK Program][guide]
builds the same proof in Rust and writes every constraint by hand.

## The rules of a payment

The ledger accepts the payment when five rules hold.

1. Alice's secret hashes to the owner of a note.
2. That note's commitment is a leaf of the tree with the published root.
3. The published nullifier is the hash of the same secret and the note's nonce.
4. Bob's note and Alice's change hash to the two published commitments.
5. 30 plus 70 is 100, and the payment does not exceed the note.

## The notes and their hashes

Four of the five rules are about hashes. The program begins
with the ledger's hash, SHA3-256, and the records it hashes.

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

A 32-byte value is four `u64` lanes. Tags such as `NOTE` keep hashes made
for different purposes apart. A `Path` holds, for each of the tree's four
levels, the sibling's hash and whether Alice's node is the right child.

`sha3` pads the message to one block and calls Hekate's Keccak chiplet on it. For the empty
message it gives SHA3-256's digest, `a7ffc6f8…80f8434a`, as four little-endian lanes.

```clojure
(sha3 [])
;=> [(as u64 7410425521722818471) (as u64 7121987202003222865) (as u64 18035012034529034485) (as u64 5351394012144785538)]
```

A `;=>` line gives the value of the form above it. Heka's tests check every one.

The wallet's hashes come next.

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

`root` climbs from a leaf to the root of the tree. At each level it puts
the sibling on the side the path names and hashes the pair. Alice's
wallet runs these functions, and the circuit below proves the same ones.

## The circuit

The five rules become one `defcircuit`.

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

`^:secret` keeps an argument with Alice, and the network sees only what the circuit publishes.
The first `assert=` is rule 1. The second is rule 5, because `+` refuses to overflow and
neither part can then exceed the note. The four `publish` forms are rules 2, 3 and 4.

## Run it

Run the circuit on Alice's values before you prove it.
The tree here is a stand-in, with four fixed siblings.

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

The `;; run` line runs `pay` in the evaluator. The network learns only the four
values below it, the root, the nullifier and the two published commitments.

## Prove it

Put the two namespaces into `hk/app/payment.hk` and `hk/app/alice.hk` of
[the package you set up](install.md#a-package), and add the payment to its `Cargo.toml`.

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

Each string is Heka source for one argument, read here from Alice's namespace.

```sh
hkc eval --instance pay
hkc build
hkc test --instance pay
```

- `hkc eval` runs the payment and prints what it publishes.
- `hkc build` compiles it and pins its program id in `heka.lock`.
- `hkc test` proves it with and without zero knowledge. Then it corrupts the trace,
  128 times per table, and checks that each corruption is caught.

## Call it from Rust

Both files go into an application that [depends on Hekate's crates](rust.md#in-your-application).

### Proving

```rust
// src/wallet.rs
use std::error::Error;
use std::fs::File;
use std::io::Read;

use hekate_core::config::Config;
use hekate_prover_sys::prove;
use hekate_sdk::serialize_proof_bytes;

use crate::heka::pay;
use crate::heka::pay::types::{Note, Path};

/// Runs in Alice's wallet, which sends the proof with the four published hashes
pub fn prove_payment(
    secret: &[u64; 4],
    note: &Note,
    path: &Path,
    payment: &Note,
    change: &Note,
) -> Result<Vec<u8>, Box<dyn Error>> {
    let (instance, witness) = pay::witness(secret, note, path, payment, change)?;

    // A fresh seed for every proof
    let mut seed = [0; 32];
    File::open("/dev/urandom")?.read_exact(&mut seed)?;

    let proof = prove(
        b"my-payment",
        &pay::program()?,
        &instance,
        &witness,
        &Config::prod(),
        seed,
        None,
    )?;

    Ok(serialize_proof_bytes(&proof))
}
```

### Verifying

```rust
// src/network.rs
use std::error::Error;

use hekate_core::config::Config;
use hekate_crypto::DefaultHasher;
use hekate_crypto::transcript::Transcript;
use hekate_math::Block256;
use hekate_sdk::deserialize_proof;
use hekate_verifier::HekateVerifier;

use crate::heka::pay;

/// The network also checks that it knows the root and never saw the nullifier
pub fn verify_payment(
    root: &[u64; 4],
    nullifier: &[u64; 4],
    paid: &[u64; 4],
    kept: &[u64; 4],
    proof: &[u8],
) -> Result<(), Box<dyn Error>> {
    HekateVerifier::<Block256, DefaultHasher>::verify(
        &pay::PROGRAM_ID,
        &pay::program()?,
        &pay::instance(root, nullifier, paid, kept)?,
        &deserialize_proof(proof)?,
        &mut Transcript::new(b"my-payment"),
        &Config::prod(),
    )?;

    Ok(())
}
```

## Try to cheat

Alice now tries to pay Bob 130 out of her 100. With a change of 2^64 minus 30, the two add up
to 100 once the sum wraps around. Hekate's guide needs an extra comparison to catch her. In Heka
`+` is checked. The evaluator refuses the run, and the network refuses a proof of it.

```clojure
(def greedy {:owner bob :nonce [31 32 33 34] :value 130})
(def wrapped {:owner alice :nonce [41 42 43 44] :value 0xFFFFFFFFFFFFFFE2})

;; run (app.payment/pay secret note path greedy wrapped)
;! error: `+` leaves the range of u64: write `+%` to wrap
```

Arithmetic that should wrap has its own operator, `+%`.

## What it costs

`hkc report` shows what a proof costs before you make it.

```text report
app.payment/pay: 11 rows of 16, 1628 bytes per row
  444 roots, degree 3
hekate.keccak/f1600: 225 rows of 256, 0 bytes per row
```

The payment's table fills 11 rows of 16 and commits 1,628 bytes in each. The nine hashes
run in Hekate's Keccak chiplet, 25 rows each, whose columns the report does not count.

On an Apple M3 Max, with a release build of Hekate's constant-time prover
0.18.0, the payment proves in 34 ms with zero knowledge and verifies in 5.6
ms. The proof takes about 490 KiB, and proving peaks at 55 MiB of memory.

## What it leaves out

The program proves one payment. A payment network also needs [what the guide lists][leaves-out].

[guide]: https://oumuamua.dev/hekate/docs/getting-started/your-first-zk-program
[leaves-out]: https://oumuamua.dev/hekate/docs/getting-started/your-first-zk-program#what-the-example-leaves-out