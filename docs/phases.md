# Phases

A proof reveals some values of a circuit and hides others, and Heka tracks which is which through
the phase of every value. This page gives the three phases, the parameters that start them, and the
law that keeps the structure of a circuit public. A circuit that follows the law has proofs of one
shape, whatever its secrets are.

```clojure
(ns guide.phases)
```

## The three phases

Every value has one of three phases, and the phases are ordered.
- A **static** value is known while the program compiles: integers, Lisp data, sizes, trip counts.
  The compiler computes static work away, and a static value costs nothing in a circuit.
- A **fixed** value is a public function of the row, the same in every proof, such as a loop counter
  or a round constant. It lives in a column the verifier computes for itself.
- A **witness** value is committed by the prover, and only the prover knows it.

A result takes the highest phase among its operands, static below fixed below witness. A published
value is a witness value the proof also hands to the verifier, and public is no phase of its own.

The circuit below doubles a secret three times. The bound `3` is static, the counter `i` is fixed
because it counts the rows, and `acc` is witness from its start, the secret `x`.

```clojure
(defcircuit scaled [^:secret ^u32 x]
  (loop [i 0, ^u32 acc x]
    (if (< i 3)
      (recur (inc i) (+% acc acc))
      (publish acc))))

;; run (scaled 5)
;=> (as u32 40)
```

## Parameters

### `defcircuit`

`(defcircuit name [param ...] body ...)`

`defcircuit` defines a circuit, the entry point a proof proves. Each parameter carries one of the
marks `:static`, `:secret` or `:public`, and a secret or public parameter also carries its type.
What the body publishes is the public output of the proof, and [Your first Heka program](payment.md)
builds a whole circuit step by step.

```clojure
(defcircuit square [^:secret ^u64 x]
  (publish (* x x)))

;; run (square 12)
;=> (as u64 144)
```

### `:static`

`^:static name`

A static parameter takes its value from the instance, which fixes it for every proof the instance
makes, and the circuit compiles with the value known. Sizes, trip counts and types may depend on it,
and `heka.lock` pins the program id each instance's values give.

```clojure
(defcircuit total [^:static n ^:secret ^[u32 n] xs]
  (publish (reduce +% (as u32 0) xs)))
```

An instance in the package's `Cargo.toml` names the static values once, and each vector it lists
under `accepted` is the input of one proof.

```toml
[[package.metadata.heka.instance]]
name = "total"
circuit = "guide.phases/total"
statics = ["3"]
accepted = [["[1 2 3]"], ["[10 20 30]"]]
```

### `:secret`

`^:secret ^type name`

A secret parameter is a witness value the prover supplies. The proof commits it, and the verifier
learns about it only what the circuit publishes.

```clojure
(defcircuit cube [^:secret ^u64 x]
  (publish (* x x x)))

;; run (cube 3)
;=> (as u64 27)
```

### `:public`

`^:public ^type name`

A public parameter is a witness value the verifier knows. The proof binds the circuit to it, and a
statement that fails for the value is refused before any proof exists.

```clojure
(defcircuit root [^:secret ^u64 x ^:public ^u64 y]
  (assert= (* x x) y))

;; run (root 12 144)

;; run (root 12 145)
;! error: `assert=` failed: the values differ
;! note: left:  (as u64 144)
;! note: right: (as u64 145)
```

## The law

The structure of a circuit is static or fixed: how many times each loop runs, which rows call a
table, publish or assert, and every count, index, shift amount, slice bound, bit position and width
inside a row. A witness value in any of these places is refused while the circuit compiles, with a
note that names the secret it reads. Each rule below follows from this one.
- An `if` takes the phase of its test. A static test keeps one branch, a fixed test evaluates both
  and picks per row, and a witness test evaluates both and selects between values of one type. A
  branch that gives a keyword, a string, a function or `nil` under a witness test is refused.
- Under a witness test, a call of a table or a native, a `recur`, a `publish`, an `assert` and an
  `assert=` are refused, even when both branches make the same call. A `defn` runs in place under
  the test, as its body would.
- Whether a loop runs again or exits is decided by static or fixed values.
- A vector of witness values read at the loop counter streams, one item per row, and a static one
  becomes a fixed column. A witness index is refused.
- `publish` takes a witness value, and a static or fixed one is refused as known while the circuit
  compiles.

Checked arithmetic is refused under a witness test too, since its check would have to hold in the
branch the test skips.

The source computes static integers exactly, and the circuit computes every value at a word or
field type. The two meet where a static integer becomes a circuit value: an `if` on a fixed or
witness test that selects between static integers, a loop binding that starts at one, and a static
vector read at a fixed index. Such a value takes the type of the word or field element it meets,
or of its `as`, as a static integer does, and three rules keep the circuit's arithmetic equal to
the source's.

- A value that is a static integer on one path and a word or field element on another is refused:
  an `if` with one arm of each, a loop binding whose start or `recur` value is a static integer
  while it holds words or field elements, and a vector read at a fixed index that holds both.
- Integer arithmetic on such a value is refused, before the value takes its type or after. The
  source would compute the result exactly and the circuit at the type, and the two disagree at the
  first overflow or shift. A loop counter steps by arithmetic, and a counter used with a `u8`
  starts as one, `(as u8 0)`.
- A `hint` of a static integer is refused, since the prover fills words and field elements alone.

Give the integer its type where it starts, `(as u8 0)`. A typed binding, `^u8 acc`, needs nothing
more, but the circuit commits it as a witness, and a counter that decides when its loop exits
cannot be one.

The circuits below break these rules seven ways, and each one is refused before any proof exists.

```clojure
(defcircuit leak [^:secret ^bit c ^:secret ^u8 x]
  (if c
    (publish x)
    (publish (+% x 1))))

;; run (leak true 5)
;! error: `publish` under a witness condition: a secret would decide the circuit's structure
;! note: witness: it reads `c`, secret parameter

(defcircuit shift [^:secret ^u8 x ^:secret ^u8 n]
  (publish (shl x n)))

;; run (shift 1 3)
;! error: `shl` needs a static amount, got witness u8
;! note: witness: it reads `n`, secret parameter

(defcircuit bump [^:secret ^bit c ^:secret ^u8 x]
  (publish (if c (+ x 1) x)))

;; run (bump true 5)
;! error: `+` under a witness condition: the circuit computes both arms, and its check would hold in the arm the condition skips; use `+%` or compute it before the `if`
;! note: witness: it reads `c`, secret parameter

(defcircuit known []
  (publish (as u8 7)))

;; run (known)
;! error: `publish` takes a witness value, got a static one: the verifier knows it already

(defcircuit pick [^:secret ^bit c ^:secret ^u8 x]
  (publish (if c x 146)))

;; run (pick false 5)
;! error: selecting `if` joins a static integer arm to a u8 one: give the integer its type, `(as u8 ...)`

(defcircuit total [^:secret ^[u8 4] xs]
  (publish (loop [i 0, acc 0]
             (if (< i 4)
               (recur (inc i) (+% acc (xs i)))
               acc))))

;; run (total [1 2 3 4])
;! error: loop binding `acc` joins a static integer to u8: give the integer its type, `(as u8 ...)`

(defcircuit flag [^:secret ^bit c ^:secret ^u8 x]
  (let [r (if c 1 0)]
    (assert (<= (+% r 255) 255))
    (publish (+% x r))))

;; run (flag false 5)
;! error: source computes this integer exactly, and the circuit would compute it as u8: give the integer its type where it starts, `(as u8 ...)`
;! note: the integer starts here
```

Under these rules the rows of a proof, the tables it calls and the constraints that fire depend on
static and fixed values alone, the same whatever the secrets are.