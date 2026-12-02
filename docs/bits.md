# Bits

A word or a field element has bits beside its value, in order from bit 0, the lowest. The operations
on this page read those bits, join and split values along them, combine them and move them. Each one
that joins or splits values states its order, and the circuit at the end of the page proves the
orders of `bit`, `bits`, `slice`, `concat`, `words`, `rotl` and of `as` joining words against the
compiled circuit. In a circuit, `bit`, `bits`, `slice`, `concat`, `words`, `xor`, `not`, the shifts
and the rotations move or combine existing bits and commit no cells of their own.

```clojure
(ns guide.bits)
```

## Reading bits

### `bit`

`bit`, `(bit x i)`

`bit` is the type of one-bit words, and `(bit x i)` gives bit `i` of a word or a static integer, bit
0 the lowest, and coordinate `i` of a field element. The position must be static and inside the
value.

```clojure
(as bit 1)
;=> true

[(bit (as u8 6) 0) (bit (as u8 6) 1) (bit (as u8 6) 2)]
;=> [false true true]

(bit (as u8 6) 8)
;! error: index 8 is past the end of 8 items
```

### `bits`

`(bits x)`

`bits` gives the bits of a value as a vector, the lowest first.

```clojure
(bits (as u8 6))
;=> [false true true false false false false false]
```

### `slice`

`(slice x start end)`

`slice` gives the bits of `x` from `start` up to `end`, with `end` excluded, as a word of
`end - start` bits whose lowest bit is bit `start` of `x`. The bounds must be static, and the slice
must hold at least one bit and at most 64.

```clojure
(slice (as u16 0x1234) 4 12)
;=> (as u8 35)
```

The bits 4 to 11 of `0x1234` are `0x23`, which is 35.

## Joining and splitting

### `concat`

`(concat x y ...)`

`concat` on words, static or witness, lays them end to end, the first one lowest, into one word as
wide as all of them, at most 64 bits. On sequences it gives their items one after another, as
Clojure's `concat` does.

```clojure
(concat (as u8 0x34) (as u8 0x12))
;=> (as u16 4660)

(concat [1 2] [3])
;=> (1 2 3)
```

The word `4660` is `0x1234`, its low byte the first argument.

### `words`

`(words x)`

`words` splits the bits of a value into 32-bit words, the lowest first, and refuses a value whose
bits do not divide into 32-bit words.

```clojure
(words (as u64 0x1122334455667788))
;=> [(as u32 1432778632) (as u32 287454020)]
```

The first word is `0x55667788`, the low half, and the second `0x11223344`.

## Logic

`xor`, `and` and `or` work bit by bit on words of one width, on bits and on static integers, and
`not` flips the bits of a word. They are functions that evaluate every argument, where Clojure's
`and` and `or` are macros that stop early.

### `xor`

`(xor x y ...)`

`xor` gives the bits where an odd number of its arguments hold a one.

```clojure
[(xor (as u8 0x0F) (as u8 0xFF)) (xor true true) (xor 6 3)]
;=> [(as u8 240) false 5]
```

### `and`

`(and x y ...)`

`and` gives the bits where every argument holds a one. In a circuit it multiplies bits, and each
operand raises the degree of the expression by one.

```clojure
[(and (as u8 0x0F) (as u8 0x3C)) (and true false)]
;=> [(as u8 12) false]
```

### `or`

`(or x y ...)`

`or` gives the bits where any argument holds a one.

```clojure
[(or (as u8 0x0F) (as u8 0x3C)) (or false true)]
;=> [(as u8 63) true]
```

### `not`

`(not x)`

`not` flips every bit of a word, and on a value other than a number it negates the value's truth, as
Clojure's `not` does.

```clojure
[(not (as u8 0x0F)) (not false) (not nil)]
;=> [(as u8 240) true true]
```

### `bit-xor`

`(bit-xor x y ...)`

`bit-xor` is `xor` under Clojure's name, and it takes at least two arguments.

```clojure
(bit-xor (as u8 0x0F) (as u8 0xFF))
;=> (as u8 240)
```

### `bit-and`

`(bit-and x y ...)`

`bit-and` is `and` under Clojure's name, and it takes at least two arguments.

```clojure
(bit-and (as u8 0x0F) (as u8 0x3C))
;=> (as u8 12)
```

### `bit-or`

`(bit-or x y ...)`

`bit-or` is `or` under Clojure's name, and it takes at least two arguments.

```clojure
(bit-or (as u8 0x0F) (as u8 0x3C))
;=> (as u8 63)
```

## Shifts and rotations

A shift or a rotation keeps the width of its word, and its amount must be static.

### `shl`

`(shl x n)`

`shl` moves the bits of `x` up by `n` places, drops the bits that pass the top and fills the bottom
with zeros.

```clojure
(shl (as u8 0x81) 1)
;=> (as u8 2)
```

### `shr`

`(shr x n)`

`shr` moves the bits down by `n` places, drops the bits that pass the bottom and fills the top with
zeros.

```clojure
(shr (as u8 0x81) 1)
;=> (as u8 64)
```

### `bit-shift-left`

`(bit-shift-left x n)`

`bit-shift-left` is `shl` under Clojure's name.

```clojure
(bit-shift-left (as u8 0x81) 1)
;=> (as u8 2)
```

### `bit-shift-right`

`(bit-shift-right x n)`

`bit-shift-right` is `shr` under Clojure's name.

```clojure
(bit-shift-right (as u8 0x81) 1)
;=> (as u8 64)
```

### `rotl`

`(rotl x n)`

`rotl` moves the bits up by `n` places, and the bits that pass the top come back at the bottom.

```clojure
(rotl (as u8 0x81) 1)
;=> (as u8 3)
```

### `rotr`

`(rotr x n)`

`rotr` moves the bits down by `n` places, and the bits that pass the bottom come back at the top.

```clojure
(rotr (as u8 0x81) 1)
;=> (as u8 192)
```

## The orders in a circuit

The orders above come from the evaluator, and the circuit below asserts them on secret inputs for
`bit`, `bits`, `slice`, `concat`, `words`, `rotl` and `as`. Its proof verifies only when the
compiled circuit reads every bit in the same order, which makes the page's orders the circuit's
orders too.

```clojure
(defcircuit orders [^:secret ^u16 x ^:secret ^u64 y]
  (assert= (bit x 2) true)
  (assert= (bits (slice x 0 4)) [false false true false])
  (assert= (slice x 4 12) (as u8 0x23))
  (assert= (concat (slice x 0 8) (slice x 8 16)) x)
  (assert= (as u16 [(slice x 0 8) (slice x 8 16)]) x)
  (assert= (words y) [(as u32 0x55667788) (as u32 0x11223344)])
  (assert= (rotl (slice x 0 8) 4) (as u8 0x43)))

;; run (orders 0x1234 0x1122334455667788)
```