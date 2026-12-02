# Words

Heka computes over three kinds of numbers: static integers, exact while the program compiles; words,
unsigned and of a fixed width; and field elements, whose arithmetic is their field's, as
[Fields](fields.md) describes. This page covers arithmetic, division and comparison. On words, `+`,
`-` and `*` refuse a result outside the word's range, and `+%`, `-%` and `*%` wrap around it, which
makes every overflow a choice the code writes down. A static integer that meets a word takes the
word's type.

```clojure
(ns guide.words)
```

## Arithmetic

### `+`

`(+ x ...)`

`+` adds its arguments, and `(+)` is 0. On words it refuses a sum past the top of the range and
names `+%`, on static integers it is exact, and on field elements it is the XOR of their bits. On
witness words it commits the carries of the sum and holds the top carry at zero.

```clojure
(+ (as u8 200) 55)
;=> (as u8 255)

(+ (as u8 200) 56)
;! error: `+` leaves the range of u8: write `+%` to wrap
```

### `-`

`(- x y ...)`, `(- x)`

`-` subtracts the rest of its arguments from the first, and with one argument it negates it. On
words it refuses a result below zero, and on static integers it is exact, negative results included.

```clojure
[(- (as u8 10) 3) (- 3 10)]
;=> [(as u8 7) -7]

(- (as u8 3) 10)
;! error: `-` leaves the range of u8: write `-%` to wrap
```

### `*`

`(* x ...)`

`*` multiplies its arguments, and `(*)` is 1. On words it refuses a product past the top of the
range, and on field elements it is the product of the field.

```clojure
(* (as u8 15) 17)
;=> (as u8 255)

(* (as u8 16) 16)
;! error: `*` leaves the range of u8: write `*%` to wrap
```

### `+%`

`(+% x ...)`

`+%` adds words and keeps the low bits of the sum, wrapping it around 2 to the power of the width.

```clojure
(+% (as u8 200) 56)
;=> (as u8 0)
```

### `-%`

`(-% x y ...)`, `(-% x)`

`-%` subtracts words around 2 to the power of the width, and with one argument it gives the word
that adds to `x` to make zero.

```clojure
[(-% (as u8 3) 10) (-% (as u8 1))]
;=> [(as u8 249) (as u8 255)]
```

### `*%`

`(*% x ...)`

`*%` multiplies words and keeps the low bits of the product.

```clojure
(*% (as u8 16) 17)
;=> (as u8 16)
```

### `inc`

`(inc x)`

`inc` adds 1, with the range check of `+`.

```clojure
(inc (as u8 254))
;=> (as u8 255)
```

### `dec`

`(dec x)`

`dec` subtracts 1, with the range check of `-`.

```clojure
(dec (as u8 1))
;=> (as u8 0)
```

### `max`

`(max x ...)`

`max` gives the largest of its arguments.

```clojure
[(max 3 9 4) (max (as u8 3) (as u8 9))]
;=> [9 (as u8 9)]
```

### `min`

`(min x ...)`

`min` gives the smallest of its arguments.

```clojure
[(min 3 9 4) (min (as u8 3) (as u8 9))]
;=> [3 (as u8 3)]
```

## Division

`quot`, `rem` and `mod` work on static integers and words. On witness words they share one kernel,
which commits the quotient and the remainder and holds `x = q·y + r`, with `r < y` where `y` is not
zero. Division by zero is refused on static integers, and on words it is total: `quot` by zero gives
a word of all ones, and `rem` and `mod` by zero give `x`.

```clojure
[(quot (as u8 7) (as u8 0)) (rem (as u8 7) (as u8 0))]
;=> [(as u8 255) (as u8 7)]
```

### `quot`

`(quot x y)`

`quot` divides and rounds toward zero.

```clojure
[(quot 17 5) (quot -17 5)]
;=> [3 -3]

(quot 1 0)
;! error: division by zero
```

### `rem`

`(rem x y)`

`rem` gives the remainder of `quot`, which takes the sign of `x`.

```clojure
[(rem 17 5) (rem -17 5)]
;=> [2 -2]
```

### `mod`

`(mod x y)`

`mod` gives the remainder that takes the sign of `y`, as Clojure's `mod` does.

```clojure
[(mod 17 5) (mod -17 5)]
;=> [2 3]
```

### `/`

`(/ x y ...)`, `(/ x)`

`/` divides field elements, multiplying by the inverse, and `(/ x)` is the inverse itself, as
[Fields](fields.md) describes.

```clojure
(* (/ (as gf8 6) (as gf8 3)) (as gf8 3))
;=> (as gf8 0x6)
```

## Comparison

`=` and `not=` compare any two values, and the ordering comparisons compare static integers and
words. Each gives a bit, and with more than two arguments all but `not=` hold when every
neighbouring pair does.

### `=`

`(= x y ...)`

`=` tells whether its arguments are equal. Collections compare item by item and records field by
field, a static integer takes the type of a word it meets, and words of two widths are refused.

```clojure
[(= (as u8 7) 7) (= [1 2] [1 2]) (= {:a 1} {:a 2})]
;=> [true true false]
```

### `not=`

`(not= x y ...)`

`not=` tells whether its arguments are not all equal.

```clojure
(not= 1 2)
;=> true
```

### `<`

`(< x y ...)`

`<` tells whether each argument is below the next.

```clojure
[(< 1 2 3) (< 1 3 2)]
;=> [true false]
```

### `>`

`(> x y ...)`

`>` tells whether each argument is above the next.

```clojure
(> (as u8 9) (as u8 3))
;=> true
```

### `<=`

`(<= x y ...)`

`<=` tells whether each argument is at most the next.

```clojure
(<= 2 2 3)
;=> true
```

### `>=`

`(>= x y ...)`

`>=` tells whether each argument is at least the next.

```clojure
(>= 3 3 4)
;=> false
```

## Words in a circuit

A circuit adds two secret words with `+%`, which wraps past the top of `u32`.

```clojure
(defcircuit add [^:secret ^u32 a ^:secret ^u32 b]
  (publish (+% a b)))

;; run (add 0xFFFFFFFF 2)
;=> (as u32 1)
```

Its report shows what the addition commits. The two secret words take a 32-bit column each, read as
bits, the carries of `+%` take a third, and the sum a fourth, since a published value lives in a
cell. With the one-byte gate of the row, that makes 17 bytes per row.

```text report
guide.words/add: 1 rows of 16, 17 bytes per row
  expand-bits 2 B32: a, b
  expand-bits 1 B32: +%
  pass-through 1 B32: +%
  control-bits 1: gate
  35 roots, degree 2
```