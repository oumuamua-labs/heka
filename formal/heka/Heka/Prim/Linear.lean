-- SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
-- SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
-- SPDX-License-Identifier: MIT OR Apache-2.0

module

public import Heka.Face

/-!
# The lowerings without cells

Gates, `not`, `if`, widening, shifts, rotations, division by a power of two and the field sum and
product commit no cell and hold no root: hkc's `eval::prim::linear` builds the faces of their
results as expressions in the faces of their operands. Such a lowering is correct when its
expression equals the face of the operation's value, and the theorems here prove that equation
for each. Bit picks and slices are proved where the checker dispatches them
(`Heka.Sound.dispatch_bit`, `Heka.Sound.dispatch_slice`).

The gates act bit by bit: `and` multiplies the bit faces, `or` takes a + b + a·b, and `xor` adds
them, as it adds the word faces (`and_bit`, `or_bit`, `xor_bit`, `word_xor`). `not` adds one to
every bit and the all-ones word to the word face (`not_word`). `if` on a bit `c` gives
y + c·(x + y), the chosen arm (`select_face`). Widening keeps the element and pads the bits with
zeros (`widen_word`, `widen_bits`). Shifts and rotations re-index the bits (`shl_bits`, `shr_bits`,
`rotl_bits`, `rotr_bits`). hkc caps a shift at the width and reduces a rotation modulo it, which is
why `rotl_bits` and `rotr_bits` assume an amount below the width. Division by a constant 2^k is a
shift too: `quot` shifts down by `k` (`quot_two_pow`), and `rem` and `mod` keep the bits below `k`
(`low_bits`). In `gf256` a field sum or product is the field's own. A value of `gf8` to `gf128`
stands as its lift, and the sum and product of lifts are the lifts of the sum and product
(`GF8.toGF256_add`, `GF8.toGF256_mul` and their like in `Hekate.Tower.Embed`).
-/

@[expose] public section

namespace Heka

open Hekate Statement

/-- `and` (`gate`, `And`): a bit's face is the product of the operands' bit faces. -/
theorem and_bit {F : Type*} [Field F] [CharP F 2] {n : ℕ} (x y : BitVec n) (k : ℕ) :
    (bit (x.getLsbD k) * bit (y.getLsbD k) : F) = bit ((x &&& y).getLsbD k) := by
  rw [bit_mul, BitVec.getLsbD_and]

/-- `or` (`gate`, `Or`): a bit's face is a + b + a·b of the operands' bit faces. -/
theorem or_bit {F : Type*} [Field F] [CharP F 2] {n : ℕ} (x y : BitVec n) (k : ℕ) :
    (bit (x.getLsbD k) + bit (y.getLsbD k) + bit (x.getLsbD k) * bit (y.getLsbD k) : F) =
      bit ((x ||| y).getLsbD k) := by
  rw [bit_or, BitVec.getLsbD_or]

/-- `xor` (`gate`, `Xor`): a bit's face is the sum of the operands' bit faces. -/
theorem xor_bit {F : Type*} [Field F] [CharP F 2] {n : ℕ} (x y : BitVec n) (k : ℕ) :
    (bit (x.getLsbD k) + bit (y.getLsbD k) : F) = bit ((x ^^^ y).getLsbD k) := by
  rw [bit_add, BitVec.getLsbD_xor]

/-- `not` on a word (`not`): the word face plus the all-ones word. -/
theorem not_word {n : ℕ} (hn : n ≤ 256) (v : BitVec n) :
    word v + word (BitVec.allOnes n) = word (~~~v) := by
  rw [← word_xor hn]
  congr 1
  ext i hi
  simp

/-- `if` on bit `c` (`select`, through `choose`): the face y + c·(x + y) is the chosen arm. -/
theorem select_face {F : Type*} [Field F] [CharP F 2] (c : Bool) (x y : F) :
    y + bit c * (x + y) = select c x y := by
  cases c
  · simp [bit, select]
  · simp only [bit, select, ↓reduceIte, one_mul]
    rw [← add_assoc, add_comm y x, add_assoc, CharTwo.add_self_eq_zero, add_zero]

/-- Widening (`widen`): the same element. -/
theorem widen_word {n m : ℕ} (hn : n ≤ m) (hm : m ≤ 256) (v : BitVec n) :
    word (v.setWidth m) = word v := by
  apply toNat_injective
  rw [toNat_word hm, toNat_word (le_trans hn hm), BitVec.toNat_setWidth,
    Nat.mod_eq_of_lt (lt_of_lt_of_le v.isLt (Nat.pow_le_pow_right (by norm_num) hn))]

/-- Widening (`widen`): the operand's bits, then zeros up to the new width. -/
theorem widen_bits {n m : ℕ} (v : BitVec n) (k : ℕ) (hk : k < m) :
    (v.setWidth m).getLsbD k = if k < n then v.getLsbD k else false := by
  rw [BitVec.getLsbD_setWidth]
  split
  · simp [hk]
  · rename_i h
    simp [BitVec.getLsbD_of_ge v k (by omega)]

/-- `shl` by `s` (`index`, `Shl`): bit `k` is the operand's bit `k − s`, zero below `s`. -/
theorem shl_bits {n : ℕ} (v : BitVec n) (s k : ℕ) (hk : k < n) :
    (v <<< s).getLsbD k = if s ≤ k then v.getLsbD (k - s) else false := by
  rw [BitVec.getLsbD_shiftLeft]
  split <;> simp [hk] <;> omega

/-- `shr` by `s` (`index`, `Shr`): bit `k` is the operand's bit `k + s`, zero past the width. -/
theorem shr_bits {n : ℕ} (v : BitVec n) (s k : ℕ) :
    (v >>> s).getLsbD k = v.getLsbD (k + s) := by
  rw [BitVec.getLsbD_ushiftRight, Nat.add_comm]

/-- `rotl` by `s < n` (`index`, `Rotl`): bit `k` is the operand's bit `(k + n − s) mod n`. -/
theorem rotl_bits {n : ℕ} (v : BitVec n) {s k : ℕ} (hs : s < n) (hk : k < n) :
    (v.rotateLeft s).getLsbD k = v.getLsbD ((k + n - s) % n) := by
  rw [BitVec.getLsbD_rotateLeft, Nat.mod_eq_of_lt hs]
  split
  · rw [Nat.mod_eq_of_lt (by omega : k + n - s < n)]
    congr 1
    omega
  · rw [show (k + n - s) % n = k - s by
      rw [show k + n - s = (k - s) + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]]
    simp [hk]

/-- `rotr` by `s < n` (`index`, `Rotr`): bit `k` is the operand's bit `(k + s) mod n`. -/
theorem rotr_bits {n : ℕ} (v : BitVec n) {s k : ℕ} (hs : s < n) (hk : k < n) :
    (v.rotateRight s).getLsbD k = v.getLsbD ((k + s) % n) := by
  rw [BitVec.getLsbD_rotateRight, Nat.mod_eq_of_lt hs]
  split
  · rw [Nat.mod_eq_of_lt (by omega : k + s < n)]
    congr 1
    omega
  · rw [show (k + s) % n = k - (n - s) by
      rw [show k + s = (k - (n - s)) + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]]
    simp [hk]

theorem ofNat_two_pow_ne_zero {n k : ℕ} (hk : k < n) : BitVec.ofNat n (2 ^ k) ≠ 0 := by
  intro h
  have htoNat := congrArg BitVec.toNat h
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by norm_num) hk)] at htoNat
  simp at htoNat

/-- `quot` by 2^k, `k` below the width (`index`, `Shr`): the dividend shifted down by `k`. -/
theorem quot_two_pow {n k : ℕ} (hk : k < n) (v : BitVec n) :
    quot v (BitVec.ofNat n (2 ^ k)) = v >>> k := by
  simp only [quot, ofNat_two_pow_ne_zero hk, ↓reduceIte]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_udiv, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by norm_num) hk), BitVec.toNat_ushiftRight,
    Nat.shiftRight_eq_div_pow]

/-- `rem` and `mod` by 2^k, `k` below the width (`index`, `Low`): the dividend's bits below `k`,
zeros from `k`. -/
theorem low_bits {n k : ℕ} (hk : k < n) (v : BitVec n) (i : ℕ) :
    (rem v (BitVec.ofNat n (2 ^ k))).getLsbD i = (decide (i < k) && v.getLsbD i) := by
  simp only [rem, ofNat_two_pow_ne_zero hk, ↓reduceIte]
  rw [← BitVec.testBit_toNat, BitVec.toNat_umod, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by norm_num) hk), Nat.testBit_mod_two_pow,
    BitVec.testBit_toNat]

end Heka
