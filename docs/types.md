# Types

While a program compiles, Heka computes over exact integers and Lisp data, and a circuit computes
over typed values: words, field elements, and the arrays and structs built from them. This page
lists the types, the conversions `as` makes between them and the predicates that tell a value's
kind. A type is itself a value, which a program passes around and prints like any other.

```clojure
(ns guide.types)
```

## Words

A word is an unsigned integer of a fixed width, from 1 bit to 64. Its arithmetic refuses a result
outside its range unless the operator wraps, as [Words](words.md) describes, and its bits are open
to the operations of [Bits](bits.md). The one-bit word is [`bit`](bits.md#bit), printed `true` or
`false`.

### `u8`

`u8` is the type of 8-bit words, from 0 to 255.

```clojure
(as u8 255)
;=> (as u8 255)

(as u8 256)
;! error: 256 does not fit u8
```

### `u16`

`u16` is the type of 16-bit words, from 0 to 65535.

```clojure
(as u16 0xFFFF)
;=> (as u16 65535)
```

### `u32`

`u32` is the type of 32-bit words, the width of BLAKE3's and SHA-256's arithmetic.

```clojure
(as u32 0xDEADBEEF)
;=> (as u32 3735928559)
```

### `u64`

`u64` is the type of 64-bit words, the lanes of Keccak.

```clojure
(as u64 0xFFFFFFFFFFFFFFFF)
;=> (as u64 18446744073709551615)
```

### `u`

`(u n)`

`u` gives the word type of `n` bits for any `n` from 1 to 64, and the printer writes a width without
a name of its own as this call.

```clojure
(as (u 12) 4095)
;=> (as (u 12) 4095)

(u 65)
;! error: word has 1 to 64 bits
```

## Field elements

A field element lives in one of the binary tower fields GF(2^k) that Hekate proves over, from 8 bits
to 256. Addition in these fields is the XOR of the bits, every element is its own negative, and
multiplication follows the tower, as [Fields](fields.md) describes. The printer writes an element as
its bits in hex.

### `gf8`

`gf8` is the type of elements of GF(2^8), the field of AES's bytes.

```clojure
(+ (as gf8 3) (as gf8 5))
;=> (as gf8 0x6)
```

### `gf16`

`gf16` is the type of elements of GF(2^16).

```clojure
(as gf16 0xBEEF)
;=> (as gf16 0xbeef)
```

### `gf32`

`gf32` is the type of elements of GF(2^32).

```clojure
(as gf32 0xDEADBEEF)
;=> (as gf32 0xdeadbeef)
```

### `gf64`

`gf64` is the type of elements of GF(2^64).

```clojure
(as gf64 1)
;=> (as gf64 0x1)
```

### `gf128`

`gf128` is the type of elements of GF(2^128), the field Hekate commits its columns over.

```clojure
(as gf128 0x80000000000000000000000000000000)
;=> (as gf128 0x80000000000000000000000000000000)
```

### `gf256`

`gf256` is the type of elements of GF(2^256), the field Hekate draws its challenges from. An element
is two elements of GF(2^128), the low half first, and the printer writes both halves when the high
one is not zero.

```clojure
(as gf256 5)
;=> (as gf256 0x5)

(as gf256 [(as gf128 5) (as gf128 1)])
;=> (as gf256 [(as gf128 0x5) (as gf128 0x1)])
```

## Arrays and structs

An array type `[T n]` is a vector of `n` values of type `T`, and a vector converts to it item by
item. A struct gives names to fields of fixed types, and both cost nothing of their own: an array or
a struct in a circuit is its items side by side.

```clojure
(as [u8 4] [1 2 3 4])
;=> [(as u8 1) (as u8 2) (as u8 3) (as u8 4)]
```

### `defstruct`

`(defstruct Name {:field type ...})`, `(defstruct Name [param ...] {:field type ...})`

`defstruct` defines a struct type, and a map converts to it with `as`. A struct with parameters is a
family of types, and a call of the family with static arguments gives one of them, the way
`(Path 2)` below gives a path of two levels.

```clojure
(defstruct Note {:owner [u64 4] :value u64})

(as Note {:owner [1 2 3 4] :value 100})
;=> (as guide.types/Note {:owner [(as u64 1) (as u64 2) (as u64 3) (as u64 4)] :value (as u64 100)})

(defstruct Path [n] {:right [bit n] :sibs [[u64 4] n]})

(:right (as (Path 2) {:right [1 0] :sibs [[1 1 1 1] [2 2 2 2]]}))
;=> [true false]
```

## Conversions

### `as`

`(as type value)`

`as` converts a value to a type, and the conversion it makes depends on the two.
- An integer becomes a word or field element when it fits, and is refused when it does not.
- A word or field element widens to a wider type of its kind, and narrowing is refused.
- A map becomes a struct, field by field, and a vector of the right length becomes an array.
- Any other pair keeps the bits of the value, the first bit lowest, and reads them as the type,
  which must have the same width.

```clojure
(as u32 (as u16 0x1234))
;=> (as u32 4660)

(as u8 (as u16 0x1234))
;! error: u16 does not fit u8: take its bits with `slice`

(as [u8 2] (as u16 0x1234))
;=> [(as u8 52) (as u8 18)]

(as u16 [(as u8 0x34) (as u8 0x12)])
;=> (as u16 4660)
```

The low byte of `0x1234` is `0x34`, which is 52, and it comes first in the array.

## Predicates

### `type?`

`(type? x)` tells whether `x` is a type.

```clojure
[(type? u64) (type? (u 12)) (type? 64)]
;=> [true true false]
```

### `int?`

`(int? x)` tells whether `x` is an integer known while the program compiles.

```clojure
[(int? 7) (int? (as u8 7))]
;=> [true false]
```

### `word?`

`(word? x)` tells whether `x` is a word, and a bit counts as a word of one bit.

```clojure
[(word? (as u8 7)) (word? true) (word? 7)]
;=> [true true false]
```

### `field?`

`(field? x)` tells whether `x` is a field element.

```clojure
[(field? (as gf64 7)) (field? (as u64 7))]
;=> [true false]
```

### `record?`

`(record? x)` tells whether `x` is a struct value.

```clojure
[(record? (as Note {:owner [1 2 3 4] :value 100})) (record? {:value 100})]
;=> [true false]
```