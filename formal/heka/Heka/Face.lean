-- SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
-- SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
-- SPDX-License-Identifier: MIT OR Apache-2.0

module

public import Hekate.Air.Columns
public import Hekate.Air.Expander
public import Mathlib.Algebra.CharP.Two
public import Statement.Ops

/-!
# Faces

A lowering does not compute on a value itself: it reads the value's faces, the field elements that
stand for it in constraints. The face of a bit is the field's 0 or 1. A word has a bit face, the
faces of its bits, and a word face, the element whose tower coordinates are its bits. Every
theorem of `Heka.Prim` assumes that its operands' faces are these and proves that its result's
faces are.

Two groups of facts carry those proofs. In characteristic two, field arithmetic on bit faces
computes the Boolean gates (`bit_add`, `bit_mul`, `bit_or`, `one_add_bit`), and a check gated by
a bit binds only on rows where the bit is set (`bit_mul_eq_zero`). For words, packing the bit face
gives the word face (`pack_bits`), and the exclusive or of words is the sum of their word faces
(`word_xor`).

The faces hold on a committed trace where the checker's `fits` and `facesHold` accept the
placement, and the relation puts them there:

- A bit is a cell of a `Bit` column (`bit_of_contains`) or a bit the expander reads
  (`read_bit_face`).
- A `Tail` root holds bits at zero: bit faces that pack to zero are each zero (`pack_bit_eq_zero`).
- A field element read whole is the lift of an element of its own level
  (`ColumnType.contains_b8` to `contains_b128`), and a `gf256` value's two halves are unique
  (`mk_inj`).

The end theorem draws a seat's faces from these facts (`Heka.Sound.tails_zero`,
`Heka.Sound.packed_vanish`, `Heka.Sound.tail_zero`, `Heka.Sound.placed_hold`).
-/

@[expose] public section

namespace Heka

open Hekate Statement

section Bits

variable {F : Type*} [Field F]

theorem bit_mul (x y : Bool) : (bit x * bit y : F) = bit (x && y) := by
  cases x <;> cases y <;> simp [bit]


theorem bit_eq_zero (x : Bool) : (bit x : F) = 0 ↔ x = false := by
  cases x <;> simp [bit]

/-- A check gated by bit `g` vanishes exactly where `g` is clear or the check does. -/
theorem bit_mul_eq_zero (g : Bool) (x : F) : bit g * x = 0 ↔ (g = true → x = 0) := by
  cases g <;> simp [bit]

variable [CharP F 2]

theorem bit_add (x y : Bool) : (bit x + bit y : F) = bit (x ^^ y) := by
  cases x <;> cases y <;> simp [bit, CharTwo.add_self_eq_zero]

theorem bit_or (x y : Bool) : (bit x + bit y + bit x * bit y : F) = bit (x || y) := by
  cases x <;> cases y <;> simp [bit, CharTwo.add_self_eq_zero]

theorem one_add_bit (x : Bool) : (1 + bit x : F) = bit (!x) := by
  cases x <;> simp [bit, CharTwo.add_self_eq_zero]

end Bits

section Words

open Coords

theorem toNat_zero : toNat (0 : GF256) = 0 := by
  have h := toNat_add (0 : GF256) 0
  rw [add_zero, Nat.xor_self] at h
  exact h

/-- The constant one of every lowering, `[1, 0]` in hkc, is the field's one. -/
theorem toNat_one : toNat (1 : GF256) = 1 := by
  decide +kernel

theorem toNat_basis {k : ℕ} (hk : k < 256) : toNat (basis k) = 2 ^ k :=
  toNat_ofNat _ (Nat.pow_lt_pow_right (by norm_num) hk)

theorem toNat_word {n : ℕ} (hn : n ≤ 256) (v : BitVec n) : toNat (word v) = v.toNat :=
  toNat_ofNat _ (lt_of_lt_of_le v.isLt (Nat.pow_le_pow_right (by norm_num) hn))

theorem toNat_injective : Function.Injective (toNat : GF256 → ℕ) := by
  intro x y h
  rw [← ofNat_toNat x, ← ofNat_toNat y, h]

theorem word_zero {n : ℕ} (hn : n ≤ 256) : word (0 : BitVec n) = 0 := by
  apply toNat_injective
  rw [toNat_word hn, toNat_zero]
  simp

theorem word_eq_zero {n : ℕ} (hn : n ≤ 256) (a : BitVec n) : word a = 0 ↔ a = 0 := by
  constructor
  · intro h
    have h' := congrArg toNat h
    rw [toNat_word hn, toNat_zero] at h'
    exact BitVec.eq_of_toNat_eq (by simpa using h')
  · rintro rfl
    exact word_zero hn

theorem word_inj {n : ℕ} (hn : n ≤ 256) {a b : BitVec n} : word a = word b ↔ a = b := by
  constructor
  · intro h
    have h' := congrArg toNat h
    rw [toNat_word hn, toNat_word hn] at h'
    exact BitVec.eq_of_toNat_eq h'
  · rintro rfl
    rfl

theorem pack_congr {n : ℕ} {f g : ℕ → GF256} (h : ∀ k, k < n → f k = g k) :
    pack n f = pack n g := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pack, pack, ih (fun k hk => h k (by omega)), h n (by omega)]

theorem basis_mul_bit (k : ℕ) (b : Bool) : basis k * bit b = if b then basis k else 0 := by
  cases b <;> simp [bit]

theorem mod_two_pow_succ_xor (v n : ℕ) :
    v % 2 ^ (n + 1) = v % 2 ^ n ^^^ (if v.testBit n then 2 ^ n else 0) := by
  apply Nat.eq_of_testBit_eq
  intro j
  have hite : (if v.testBit n then 2 ^ n else 0).testBit j = (v.testBit n && decide (n = j)) := by
    cases v.testBit n
    · simp
    · simp [Nat.testBit_two_pow]
  rw [Nat.testBit_xor, Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow, hite]
  rcases Nat.lt_trichotomy j n with hj | hj | hj
  · rw [decide_eq_true (by omega : j < n + 1), decide_eq_true hj,
      decide_eq_false (by omega : ¬n = j)]
    simp
  · rw [decide_eq_true (by omega : j < n + 1), decide_eq_false (by omega : ¬j < n),
      decide_eq_true hj.symm, hj]
    simp
  · rw [decide_eq_false (by omega : ¬j < n + 1), decide_eq_false (by omega : ¬j < n),
      decide_eq_false (by omega : ¬n = j)]
    simp

/-- The bit face of a word, packed, is its word face. -/
theorem pack_bits {n : ℕ} (hn : n ≤ 256) (v : BitVec n) :
    pack n (fun k => bit (v.getLsbD k)) = word v := by
  apply toNat_injective
  rw [toNat_word hn]
  have hsum : ∀ m ≤ n, toNat (pack m (fun k => bit (v.getLsbD k))) = v.toNat % 2 ^ m := by
    intro m hm
    induction m with
    | zero => rw [pack, toNat_zero, pow_zero, Nat.mod_one]
    | succ m ih =>
      rw [pack, toNat_add, ih (by omega), basis_mul_bit, mod_two_pow_succ_xor,
        BitVec.testBit_toNat]
      split
      · rw [toNat_basis (by omega)]
      · rw [toNat_zero]
  rw [hsum n le_rfl, Nat.mod_eq_of_lt v.isLt]

/-- The exclusive or of two words has the sum of their word faces. -/
theorem word_xor {n : ℕ} (hn : n ≤ 256) (a b : BitVec n) :
    word (a ^^^ b) = word a + word b := by
  apply toNat_injective
  rw [toNat_add, toNat_word hn, toNat_word hn, toNat_word hn, BitVec.toNat_xor]

end Words

section Layout

open Coords

/-- A cell of a `Bit` column is a bit face. -/
theorem bit_of_contains {v : GF256} (h : ColumnType.bit.Contains v) : ∃ b, v = bit b := by
  rcases ColumnType.contains_bit.mp h with rfl | rfl
  · exact ⟨false, by simp [bit]⟩
  · exact ⟨true, by simp [bit]⟩

/-- A bit the expander reads is the bit face of its cell's coordinate. -/
theorem read_bit_face (P : ℕ → ℕ → GF256) (r c k : ℕ) :
    (Source.bit c k).read P r = bit ((toNat (P c r)).testBit k) := by
  simp [Source.read, bit]

theorem toNat_pack_bit_lt {n : ℕ} (hn : n ≤ 256) (b : ℕ → Bool) :
    toNat (pack n fun k => bit (b k)) < 2 ^ n := by
  induction n with
  | zero => simp [pack, toNat_zero]
  | succ n ih =>
    rw [pack, toNat_add, basis_mul_bit]
    have h := ih (by omega)
    have hp : 2 ^ n < 2 ^ (n + 1) := Nat.pow_lt_pow_right (by norm_num) (by omega)
    split
    · rw [toNat_basis (by omega)]
      exact Nat.xor_lt_two_pow (by omega) hp
    · rw [toNat_zero, Nat.xor_zero]
      omega

/-- Bit faces that pack to zero are each zero: a `Tail` root holds the bits past a value at
zero. -/
theorem pack_bit_eq_zero {n : ℕ} (hn : n ≤ 256) {b : ℕ → Bool}
    (h : pack n (fun k => bit (b k)) = 0) : ∀ k, k < n → b k = false := by
  induction n with
  | zero => intro k hk; omega
  | succ n ih =>
    have hlast : b n = false := by
      cases hb : b n with
      | false => rfl
      | true =>
        exfalso
        have h' := congrArg toNat h
        rw [pack, toNat_add, basis_mul_bit, hb, toNat_zero] at h'
        simp only [↓reduceIte] at h'
        rw [toNat_basis (by omega)] at h'
        have hlt := toNat_pack_bit_lt (n := n) (by omega) b
        have h1 := congrArg (fun x => Nat.testBit x n) h'
        simp [Nat.testBit_xor, Nat.testBit_two_pow_self, Nat.testBit_lt_two_pow hlt] at h1
    rw [pack, basis_mul_bit, hlast] at h
    simp only [Bool.false_eq_true, ↓reduceIte, add_zero] at h
    intro k hk
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk | rfl
    · exact ih (by omega) h k hk
    · exact hlast

/-- Cells pinned to bits pack to zero exactly where each is zero. -/
theorem pack_eq_zero_iff {n : ℕ} (hn : n ≤ 256) {f : ℕ → GF256} {b : ℕ → Bool}
    (hf : ∀ k, k < n → f k = bit (b k)) : pack n f = 0 ↔ ∀ k, k < n → f k = 0 := by
  have hzero : ∀ k, k < n → (f k = 0 ↔ b k = false) := fun k hk => by
    rw [hf k hk, bit_eq_zero]
  rw [pack_congr hf]
  constructor
  · intro h k hk
    exact (hzero k hk).mpr (pack_bit_eq_zero hn h k hk)
  · intro h
    have hbits : ∀ k, k < n → (bit (b k) : GF256) = bit ((0 : BitVec n).getLsbD k) :=
      fun k hk => by
        rw [(hzero k hk).mp (h k hk)]
        simp
    rw [pack_congr hbits, pack_bits hn, word_zero hn]

end Layout

end Heka
