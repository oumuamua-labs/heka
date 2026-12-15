# Fields

A field element lives in one of the binary tower fields GF(2^k), with `k` from 8 to 256, and its
arithmetic is the field's. Nothing overflows and nothing is ordered: a sum is the XOR of the bits, a
product follows the tower, and every element other than zero has an inverse. This page shows what
`+`, `*` and `/` do on field elements and covers the two operations only fields have, `inv` and
`sqrt`.

```clojure
(ns guide.fields)
```

## Arithmetic

`+` and `-` both give the XOR of their arguments' bits, and every element is its own negative. `*`
multiplies in the tower, whose base GF(2^8) is the field of AES's bytes and whose every wider field
is the one below it extended by a root of a quadratic, and `/` multiplies by the inverse. Each field
holds the ones below it, and `as` moves an element into a wider field. Nothing wraps in a field:
`+%`, `-%` and `*%` are `+`, `-` and `*`, `xor` and `bit-xor` are `+`, and `inc` and `dec` both add
the element 1.

```clojure
[(+ (as gf8 3) (as gf8 5)) (- (as gf8 3) (as gf8 5))]
;=> [(as gf8 0x6) (as gf8 0x6)]

[(xor (as gf8 3) (as gf8 5)) (*% (as gf8 2) (as gf8 2)) (inc (as gf8 3)) (dec (as gf8 3))]
;=> [(as gf8 0x6) (as gf8 0x4) (as gf8 0x2) (as gf8 0x2)]

(* (as gf8 2) (as gf8 2))
;=> (as gf8 0x4)

(/ (as gf8 6) (as gf8 3))
;=> (as gf8 0x2)

(as gf64 (as gf8 0xb))
;=> (as gf64 0xb)
```

## Inverse and square root

### `inv`

`(inv x)`

`inv` gives the element whose product with `x` is 1, and refuses zero.

```clojure
(* (inv (as gf8 3)) (as gf8 3))
;=> (as gf8 0x1)

(inv (as gf8 0))
;! error: division by zero
```

### `sqrt`

`(sqrt x)`

`sqrt` gives the element whose square is `x`. Squaring is one to one in a binary field, which gives
every element exactly one square root.

```clojure
(let [r (sqrt (as gf8 7))]
  (* r r))
;=> (as gf8 0x7)
```

## Fields in a circuit

A circuit divides two secret elements of GF(2^64) and publishes the quotient.

```clojure
(defcircuit divide [^:secret ^gf64 x ^:secret ^gf64 y]
  (publish (/ x y)))

;; run (divide 6 3)
;=> (as gf64 0x2)
```

Its report shows what the division commits. The two secret elements take a 64-bit column each, the
division commits one element of its own, and the quotient takes a fourth column, since a published
value lives in a cell. With the one-byte gate of the row, that makes 33 bytes per row.

```text report
guide.fields/divide: 1 rows of 16, 33 bytes per row
  pass-through 4 B64: x, y, /
  5 roots, degree 3
```