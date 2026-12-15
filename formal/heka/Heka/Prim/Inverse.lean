-- SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
-- SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
-- SPDX-License-Identifier: MIT OR Apache-2.0

module

public import Heka.Face

/-!
# `=` through a committed inverse

`=` on words wider than one bit needs the inverse of `x + y`, which no constraint of low degree
computes, and hkc's `eval::prim::inverse` commits it as a cell `t` the prover fills, beside the bit
`e`. The roots (x + y)·t + 1 + e, (x + y)·e and t·e hold exactly where `e` is the bit of `x = y`
and `t` the inverse of `x + y` (`equal_roots`). The forward direction is soundness and the
backward one completeness, every root holding at the honest values, and `t` pinned where x = y
leaves the prover no free cell. On bits the face is 1 + x + y, with no cell (`equal_bit`). Both
compare the roots with the meanings of `Statement.Ops`, and `Heka.Sound.Lower.Field` proves the
lowerings of `inv` and `/` against them.
-/

@[expose] public section

namespace Heka

open Statement

variable {F : Type*} [Field F] [DecidableEq F] [CharP F 2]

/-- `=` wider than one bit (`equal`): the roots hold exactly where `e` is the bit of `x = y` and
`t` the inverse of `x + y`. -/
theorem equal_roots (x y t e : F) :
    ((x + y) * t + 1 + e = 0 ∧ (x + y) * e = 0 ∧ t * e = 0) ↔
      (e = eq x y ∧ t = (x + y)⁻¹) := by
  by_cases hxy : x = y
  · subst hxy
    have heq : eq x x = (1 : F) := by simp [eq, bit]
    rw [heq, CharTwo.add_self_eq_zero, zero_mul, zero_mul, zero_add, inv_zero]
    constructor
    · rintro ⟨h1, -, h3⟩
      have he : e = 1 := (CharTwo.add_eq_zero.mp h1).symm
      subst he
      exact ⟨rfl, by simpa using h3⟩
    · rintro ⟨rfl, rfl⟩
      exact ⟨CharTwo.add_self_eq_zero 1, rfl, zero_mul 1⟩
  · have hd : x + y ≠ 0 := fun h => hxy (CharTwo.add_eq_zero.mp h)
    have heq : eq x y = (0 : F) := by simp [eq, bit, hxy]
    rw [heq]
    constructor
    · rintro ⟨h1, h2, -⟩
      have he : e = 0 := (mul_eq_zero.mp h2).resolve_left hd
      subst he
      rw [add_zero, CharTwo.add_eq_zero] at h1
      exact ⟨rfl, eq_inv_of_mul_eq_one_right h1⟩
    · rintro ⟨rfl, rfl⟩
      rw [mul_inv_cancel₀ hd, add_zero, CharTwo.add_self_eq_zero, mul_zero, mul_zero]
      exact ⟨rfl, rfl, rfl⟩

/-- `=` on bits (`equal` at width 1): its face 1 + x + y is the bit of equality. -/
theorem equal_bit (a b : Bool) : (1 + (bit a + bit b) : F) = eq (bit a) (bit b) := by
  cases a <;> cases b <;> simp [eq, bit, CharTwo.add_self_eq_zero]

end Heka
