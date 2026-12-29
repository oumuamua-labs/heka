# Layout

A proof costs what its tables commit, their rows times the bytes in each row.
This page shows what Heka commits, how to read that cost and how to change it.

```clojure
(ns guide.layout)
```

## What commits

Heka commits a value in three cases.

- The prover supplies it, as an input, a loop state, a hint or the result of a call.
- `publish`, `commit`, a bus or another row reads it.
- Without it a constraint would pass degree 3, or repeat
  more nonlinear terms than `:terms-per-cell` allows.

A chain of `xor` and rotations commits nothing, however long. A sum
or a division commits cells of its own, such as its carries.

A word takes one column, however it is read. Carries,
products, comparisons and narrow words share 32-bit columns.

## Reading a report

`hkc report` prints the tables of a circuit with their columns
and constraints. This circuit adds `x` to a rotation of `y`.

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

| Line                             | What it shows                                                 |
|:---------------------------------|:--------------------------------------------------------------|
| `1 rows of 16, 17 bytes per row` | The rows in use, the table's height and the bytes in each row |
| `expand-bits 2 B32: x, y`        | `x` and `y`, read by their bits                               |
| `expand-bits 1 B32: +%`          | The carries of the sum                                        |
| `pass-through 1 B32: +%`         | The sum, read whole by `publish`                              |
| `reuse-pass-through 0 1: x`      | `x` read whole from the same column, at no cost               |
| `control-bits 1: gate`           | The bit that marks the rows in use                            |
| `35 roots, degree 2`             | The number of constraints and their highest degree            |

The columns of a native chiplet are not counted, and `hekate.keccak/f1600` shows 0 bytes.

## Reading the constraints

`hkc ir --pass constraints <circuit>` prints every constraint as a formula
that is zero on each row of a valid trace. These are three of the 35 in `mix`.

```text constraints
(* (+ 1 gate) x)
(+ +%:c0 (* x:0 y:25))
(+ +%:c1 (* (+ x:1 +%:c0) (+ y:26 +%:c0)) +%:c0)
```

The first holds `x` at zero where the gate is off. The other two are
the first carries of the sum, where `y:25` is bit 0 of `rotl y 7`.

| In a formula        | What it means                                                            |
|:--------------------|:-------------------------------------------------------------------------|
| `+`, `*`            | Addition and multiplication in `gf256`, where `+` is exclusive or        |
| `2`, `0x10`         | The field element with those bits. `(* 2 b)` puts the bit `b` at place 1 |
| `x:1`               | Bit 1 of `x`                                                             |
| `x'`                | `x` on the next row, or on row 0 after the last                          |
| `x:lo`, `x:hi`      | The halves of a `gf256` value, as in the number `[0x0 0x1]`              |
| `+%:c0`, `inv:cell` | A carry or a field element that an operation commits beside its result   |
| `fixed:h0`          | 1 on the rows where a fixed column holds one of its values               |
| `x.0`, `x.1`        | Two values of the same name                                              |
| `$3`                | A longer expression that repeats, printed once as `[:let $3 ...]`        |

Parameters, loop states and hints keep their names. Other
values go by their operation, such as `+%`, or `div` for `/`.

## Metadata

### `:store`

`^{:store type}` on a parameter or a loop binding

`:store` picks the column of a value, from `b8` to `b128`. A column wider than
the value needs `:bits` among its `:views`, which hold the spare bits at zero.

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

The report shows `x` in one 64-bit column, with its 32 spare bits as the tail.

```text report
guide.layout/stored: 1 rows of 16, 9 bytes per row
  expand-bits 1 B64: x, tail 32
```

### `:views`

`^{:views #{:bits :word}}` on a parameter or a loop binding

`:views` lists how a column can be read, whole as `:word`
or by its bits as `:bits`. Any other read is refused.

```clojure
(defcircuit viewed [^:secret ^{:views #{:bits :word}} ^u32 x]
  (publish x))

;; run (viewed 5)
;=> (as u32 5)
```

`publish` reads `x` whole, and the set adds its bits.

```text report
guide.layout/viewed: 1 rows of 16, 5 bytes per row
  expand-bits 1 B32: x
  reuse-pass-through 0 1: x
```

### `:unroll`

`(loop ^{:unroll k} [bindings] body)`

`:unroll` puts `k` passes of a loop into each row, for fewer and wider rows.

```clojure
(defcircuit fib []
  (loop ^{:unroll 2} [i 0, ^u32 a 0, ^u32 b 1]
    (if (< i 10)
      (recur (inc i) b (+% a b))
      (publish b))))

;; run (fib)
;=> (as u32 89)
```

The ten passes take 6 rows here, and 11 without `:unroll` on [Forms](forms.md#loop).

```text report
guide.layout/fib: 6 rows of 16, 21 bytes per row
  expand-bits 2 B32: +%
```

### `:budget`

`^{:budget {:bytes-per-row n :terms-per-cell n}}` on a `defcircuit`, `^:table` or `^:mount`

`:budget` limits the table of a definition. `:bytes-per-row` refuses
a wider table. `:terms-per-cell` sets how many terms a cell must
save its readers before a nonlinear value commits, 28 by default.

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