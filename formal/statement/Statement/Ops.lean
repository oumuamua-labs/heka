-- SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
-- SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
-- SPDX-License-Identifier: MIT OR Apache-2.0

module

public import Hekate.Tower.Levels

/-!
# The meaning of each prim op

A theorem about a lowering says that its constraints compute the value of an operation, and that
value needs a definition that does not come from the lowering. The definitions here are written
from the language's documented meaning, which keeps them independent of the code they judge. A
bit is the field's 0 or 1. `=` gives the bit of equality, `inv` and `/` refuse zero, and `if` on a
bit picks an arm. A word of width `n` is the element of GF(2²⁵⁶) whose tower coordinates are its
bits, and `basis k` is the element whose coordinate `k` alone is set.

On words, `+`, `-`, `*` and unary `-` fail where the result leaves the width, the wrapping forms
`+%`, `-%`, `*%` and unary `-%` are those of `BitVec`, and `max` and `min` compare as unsigned
numbers. `slice` reads bits from a start in its pieces laid end to end, the first lowest. Every
theorem of `Heka.Prim` is stated against these definitions, and a reader checks them against the
language's documentation alone.

The documentation states the meanings a reader may not guess. `docs/bits.md` lays the words
`concat` joins end to end, the first lowest, and reads `slice` from bit `start` up. `docs/words.md`
gives `quot` by zero a word of all ones, and `rem` and `mod` by zero the dividend. `docs/fields.md`
gives `sqrt` the one square root a binary field has, x^(2^(w−1)) in a level of 2^w elements.
-/

@[expose] public section

namespace Statement

open Hekate

section Field

variable {F : Type*} [Field F]

/-- A bit as a field element. -/
def bit (b : Bool) : F := if b then 1 else 0

variable [DecidableEq F]

/-- `=` on field elements and words: the bit of equality. -/
def eq (x y : F) : F := bit (decide (x = y))

/-- `inv`, refused at zero. -/
def inv (x : F) : Option F := if x = 0 then none else some x⁻¹

/-- `/`, refused at a zero divisor. -/
def div (x y : F) : Option F := if y = 0 then none else some (x * y⁻¹)

end Field

/-- `if` on a bit: `x` where the bit is set, `y` elsewhere. -/
def select {α : Type*} (c : Bool) (x y : α) : α := if c then x else y

/-- The element of GF(2²⁵⁶) whose tower coordinate `k` alone is set. -/
def basis (k : ℕ) : GF256 := Coords.ofNat (2 ^ k)

/-- A word of width `n`, at most 256, as the element of GF(2²⁵⁶) whose tower coordinates are
its bits. -/
def word {n : ℕ} (v : BitVec n) : GF256 := Coords.ofNat v.toNat

/-- The sum `Σ_{k<n} basis k · bits k` of bit cells read as one word, as every lowering packs a
bit face. -/
noncomputable def pack : ℕ → (ℕ → GF256) → GF256
  | 0, _ => 0
  | n + 1, bits => pack n bits + basis n * bits n

section Words

variable {n : ℕ}

/-- `+` on words: the sum, refused past the width. `+%` is `BitVec`'s wrapping `+`. -/
def addChecked (a b : BitVec n) : Option (BitVec n) :=
  if a.toNat + b.toNat < 2 ^ n then some (a + b) else none

/-- `-` on words: the difference, refused below zero. `-%` is `BitVec`'s wrapping `-`. -/
def subChecked (a b : BitVec n) : Option (BitVec n) :=
  if b.toNat ≤ a.toNat then some (a - b) else none

/-- `*` on words: the product, refused past the width. `*%` is `BitVec`'s wrapping `*`. -/
def mulChecked (a b : BitVec n) : Option (BitVec n) :=
  if a.toNat * b.toNat < 2 ^ n then some (a * b) else none

/-- Unary `-` on words: zero, refused for every other word. Unary `-%` is `0 - a`. -/
def negChecked (a : BitVec n) : Option (BitVec n) :=
  if a = 0 then some 0 else none

/-- `max` on words, unsigned. -/
def wordMax (a b : BitVec n) : BitVec n := if a.ult b then b else a

/-- `min` on words, unsigned. -/
def wordMin (a b : BitVec n) : BitVec n := if a.ult b then a else b

/-- `quot` on words: the quotient, all ones for a zero divisor. -/
def quot (a b : BitVec n) : BitVec n := if b = 0 then BitVec.allOnes n else a / b

/-- `rem` and `mod` on words: the remainder, the dividend for a zero divisor. -/
def rem (a b : BitVec n) : BitVec n := if b = 0 then a else a % b

end Words

/-- `sqrt` on an element of a tower level of 2^w elements: x^(2^(w−1)). -/
def sqrt {K : Type*} [Monoid K] [Add K] [Coords K] (x : K) : K := x ^ 2 ^ (Coords.width K - 1)

/-- Words laid end to end, the first lowest, as one word of their total width. -/
def concat : List (Σ w, BitVec w) → Σ w, BitVec w
  | [] => ⟨0, 0#0⟩
  | ⟨w, v⟩ :: rest => ⟨(concat rest).1 + w, (concat rest).2 ++ v⟩

/-- `slice`: `width` bits from bit `start` of its pieces laid end to end, the first lowest. -/
def slice (pieces : List (Σ w, BitVec w)) (start width : ℕ) : BitVec width :=
  (concat pieces).2.extractLsb' start width

end Statement
