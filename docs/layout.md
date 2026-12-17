# Layout

A proof costs what the circuit's tables commit: their rows times the bytes of committed cells in
each row. Heka decides which values commit and how each one is stored, and this page covers how it
decides, the metadata that overrides it and how `hkc report` shows the result.

```clojure
(ns guide.layout)
```

## What commits

A witness value commits when the prover supplies it, as an input, a loop state, a hint, a call's
result or a `commit`, and when `publish`, a bus or another row reads it. A value whose expression
would push a constraint past degree 3 commits too, as does a nonlinear value that two or more
expressions read, once its cell saves them more than `:terms-per-cell` terms. A linear value takes no
cell for its length. Operations such as sums and divisions commit cells of their own.

A committed value has two faces, its word and its bits, and its column offers the faces its readers
take. A word read only whole takes one column of its width, a word read only through its bits takes
a column expanded into bits, and a word read both ways takes both views of one column. Carries,
products, comparisons and narrow words share 32-bit columns, bit after bit.

## Reading a report

`hkc report` prints each table of a circuit with its rows and its bytes per row, one line for each
group of columns, its constraints and its public outputs. The circuit below adds `x` to a rotation
of `y`.

```clojure
(defcircuit mix [^:secret ^u32 x ^:secret ^u32 y]
  (publish (+% x (rotl y 7))))

;; run (mix 1 1)
;=> (as u32 129)
```

```text report
guide.layout/mix: 1 rows of 16, 17 bytes per row
  expand-bits 2 B32: x, y
  expand-bits 1 B32: +%
  pass-through 1 B32: +%
  reuse-pass-through 0 1: x
  control-bits 1: gate
  35 roots, degree 2
```

- The first line names the table, the rows it fills of its height and the bytes each row commits.
- `expand-bits 2 B32` holds `x` and `y` in 32-bit columns read as bits, by the carries of `+%` and
  by the rotation.
- `expand-bits 1 B32: +%` holds the 31 carries of the sum, with its spare bit held at zero.
- `pass-through 1 B32: +%` holds the sum, which `publish` reads whole.
- `reuse-pass-through 0 1: x` reads `x` whole from its expanded column, at no cost.
- `control-bits 1: gate` is the byte that turns the row's constraints on.
- The last line counts the constraints and gives their highest degree.

A native's line counts none of its chiplet's columns, and `hekate.keccak/f1600` shows 0 bytes.

## Metadata

### `:store`

`^{:store type}` on a parameter or a loop binding

`:store` keeps a value in a column of the type it names, `b8`, `b16`, `b32`, `b64` or `b128`, and
refuses one narrower than the value. A store wider than the value needs `:bits` among its `:views`,
which hold the bits past the value's width at zero.

```clojure
(defcircuit loose [^:secret ^{:store b64} ^u32 x]
  (publish x))

;; run (loose 5)
;! error: `:store` expects `:bits` in `:views` where wider than its value

(defcircuit stored [^:secret ^{:store b64 :views #{:bits :word}} ^u32 x]
  (publish x))

;; run (stored 5)
;=> (as u32 5)
```

The report shows `x` in one 64-bit column read as bits, whose 32 spare bits form the tail held at
zero.

```text report
guide.layout/stored: 1 rows of 16, 9 bytes per row
  expand-bits 1 B64: x, tail 32
```

### `:views`

`^{:views #{:bits :word}}` on a parameter or a loop binding

`:views` names the faces a value's column offers, and a reader that takes a face the set leaves out
is refused.

```clojure
(defcircuit viewed [^:secret ^{:views #{:bits :word}} ^u32 x]
  (publish x))

;; run (viewed 5)
;=> (as u32 5)
```

`publish` alone reads `x` whole, and the set adds its bits: the report shows the column expanded
into bits, with the word as a view of it.

```text report
guide.layout/viewed: 1 rows of 16, 5 bytes per row
  expand-bits 1 B32: x
  reuse-pass-through 0 1: x
```

### `:unroll`

`(loop ^{:unroll k} [bindings] body)`

`:unroll` lays `k` passes of a loop in each row, which divides its rows by `k` and widens each row.
The count runs from 1 to 2^31.

```clojure
(defcircuit fib []
  (loop ^{:unroll 2} [i 0, ^u32 a 0, ^u32 b 1]
    (if (< i 10)
      (recur (inc i) b (+% a b))
      (publish b))))

;; run (fib)
;=> (as u32 89)
```

The ten passes take 6 rows, where the same loop on [Forms](forms.md#loop) takes 11, and each row
holds two carry chains of `+%` and the sum between its two passes.

```text report
guide.layout/fib: 6 rows of 16, 21 bytes per row
  expand-bits 2 B32: +%
```

### `:budget`

`^{:budget {:bytes-per-row n :terms-per-cell n}}` on a `defcircuit`, `^:table` or `^:mount`

`:budget` bounds a definition's table. `:bytes-per-row` refuses a table wider than `n` bytes, and
`:terms-per-cell` sets how many terms a nonlinear value's cell must save its readers before the
value commits, 28 when left out. A linear value never commits for its terms.

```clojure
(defcircuit ^{:budget {:bytes-per-row 64}} bounded [^:secret ^u32 x]
  (publish (+% x 1)))

;; run (bounded 5)
;=> (as u32 6)

(defcircuit ^{:budget {:bytes-per-row 8}} cramped [^:secret ^u32 x ^:secret ^u32 y]
  (publish (+% x y)))

;; run (cramped 1 2)
;! error: table takes 17 bytes per row, past its `:budget` of 8
```