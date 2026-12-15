# Effects

The body of a circuit computes values, and the forms on this page turn that computation into a
statement. `assert` and `assert=` constrain values, `publish` hands a value to the verifier,
`commit` gives a value columns of its own, and `hint` lets the prover choose a value that the
circuit then checks. A run in the evaluator checks every assertion on its values, and the compiled
circuit enforces the same ones as constraints.

```clojure
(ns guide.effects)
```

## Assertions

### `assert`

`(assert test)`, `(assert test message)`

`assert` requires its test, a bit, to hold, and gives `nil`. In a run a false test refuses the run
with the optional message, and in a circuit the test becomes a constraint labelled with its place in
the source.

```clojure
(assert (< 1 2))
;=> nil

(assert (< 2 1) "two is not below one")
;! error: assertion failed
;! note: two is not below one
```

### `assert=`

`(assert= a b)`

`assert=` requires two values to be equal, collections item by item, and a failure names both sides.

```clojure
(defcircuit sums [^:secret ^u8 a ^:secret ^u8 b ^:public ^u8 c]
  (assert= (+ a b) c))

;; run (sums 2 3 5)

;; run (sums 2 3 6)
;! error: `assert=` failed: the values differ
;! note: left:  (as u8 5)
;! note: right: (as u8 6)
```

## Outputs

### `publish`

`(publish x)`

`publish` hands a witness value to the verifier as the next public output and gives the value back.
The outputs keep the order of the calls, and a static or fixed value is refused, since the verifier
knows it already.

```clojure
(defcircuit both [^:secret ^u8 x]
  (publish x)
  (publish (+% x 1)))

;; run (both 7)
;=> (as u8 7)
;=> (as u8 8)
```

### `commit`

`(commit x)`

`commit` gives `x` back and puts its witness value in columns of its own. A value otherwise gets a
column only where the compiler needs one, and `commit` cuts an expression that grows too high in
degree: the constraints that read the committed value see a cell of degree one.

```clojure
(defcircuit cube [^:secret ^gf64 x]
  (publish (* (commit (* x x)) x)))

;; run (cube 3)
;=> (as gf64 0xf)
```

Its report shows the committed square in a column of its own, beside `x` and the published cube, and
every constraint stays at degree 2.

```text report
guide.effects/cube: 1 rows of 16, 25 bytes per row
  3 roots, degree 2
```

## Hints

### `hint`

`^:unsafe (hint e)`

`hint` gives a witness value that the prover computes from `e` while it fills the witness, and no
constraint ties the value to `e`. Only the constraints that read it check it, and the circuit must
check it enough to pin it down. A hint that nothing reads is refused, and `hkc report` lists every
hint of a circuit as a free choice of the prover. A hint under a witness test is refused: hint the
value the test selects, `(hint (if c a b))`, before the `if`. A hint of a static integer is refused
too: the prover fills words and field elements, and `as` gives the integer its type.

```clojure
(defcircuit thirds [^:secret ^u8 x]
  (let [q ^:unsafe (hint (quot x 3))
        r ^:unsafe (hint (rem x 3))]
    (assert= (+ (* q 3) r) x)
    (assert (< r 3))
    (publish q)))

;; run (thirds 20)
;=> (as u8 6)
```

The two assertions leave one pair `q`, `r` for each `x`, and `+` and `*` refuse to wrap, which keeps
a large `q` from passing.

### `:unsafe`

`^:unsafe (hint e)`

`:unsafe` marks a `hint`, and only a hint. The analyzer refuses a `hint` without the mark and the
mark on any other form, which gives every free choice one visible mark in the source.

```clojure
(defn half [x]
  (hint (quot x 2)))
;! error: `hint` leaves its value to the prover: mark the form `^:unsafe (hint ...)`, or compute the value through a primitive that fixes it

(def ^:unsafe limit 10)
;! error: `^:unsafe` marks a `hint` form and nothing else
```