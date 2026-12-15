-- SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
-- SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
-- SPDX-License-Identifier: MIT OR Apache-2.0

module

public import Heka.Face
public import Mathlib.FieldTheory.Finite.Basic

/-!
# `sqrt`

No constraint of low degree computes a square root, and hkc's `eval::prim::linear` commits it as a
cell `s` held by s·s + x. Squaring is one to one in a field of characteristic two, which leaves the
prover one value: in a level of 2^w elements the root holds exactly at x^(2^(w−1)), the square root
`sqrt` means (`sq_eq_iff_sqrt`). The root lives in GF(2²⁵⁶), where a value of `gf8` to `gf128`
stands as its lift, and the lift of the narrow square root is the one root there (`root_map`,
`root_gf8` to `root_gf128`, and `root_gf256` in GF(2²⁵⁶) itself).
-/

@[expose] public section

namespace Heka

open Hekate Statement

/-- Squaring is one to one in characteristic two. -/
theorem eq_of_mul_self_eq {L : Type*} [Field L] [CharP L 2] {s t : L} (h : s * s = t * t) :
    s = t := by
  have hsum : (s + t) * (s + t) = 0 := by
    linear_combination h + (s * t + t * t) * (CharTwo.two_eq_zero : (2 : L) = 0)
  exact CharTwo.add_eq_zero.mp (mul_self_eq_zero.mp hsum)

/-- In a level of 2^w elements, `s` squares to `x` exactly when it is `x`'s square root. -/
theorem sq_eq_iff_sqrt {K : Type*} [Field K] [Fintype K] [Coords K]
    (hcard : Fintype.card K = 2 ^ Coords.width K) (x s : K) : s * s = x ↔ s = sqrt x := by
  have hw : Coords.width K ≠ 0 := by
    intro h
    have hone := Fintype.one_lt_card (α := K)
    rw [hcard, h] at hone
    exact absurd hone (by norm_num)
  have hfrob (y : K) : y ^ 2 ^ Coords.width K = y := hcard ▸ FiniteField.pow_card y
  have hsplit : 2 ^ Coords.width K = 2 * 2 ^ (Coords.width K - 1) := by
    rw [← pow_succ']
    congr 1
    omega
  unfold sqrt
  constructor
  · rintro rfl
    rw [← pow_two, ← pow_mul, ← hsplit, hfrob]
  · rintro rfl
    rw [← pow_add, ← two_mul, ← hsplit, hfrob]

/-- A map from a level into a field of characteristic two that keeps products takes the level's
square root to the one root there of the image. -/
theorem root_map {K L : Type*} [Field K] [Fintype K] [Coords K] [Field L] [CharP L 2]
    {f : K → L} (hmul : ∀ x y, f (x * y) = f x * f y)
    (hcard : Fintype.card K = 2 ^ Coords.width K) (x : K) (s : L) :
    s * s + f x = 0 ↔ s = f (sqrt x) := by
  have hroot : sqrt x * sqrt x = x := (sq_eq_iff_sqrt hcard x (sqrt x)).mpr rfl
  rw [CharTwo.add_eq_zero]
  constructor
  · intro h
    exact eq_of_mul_self_eq (h.trans (by rw [← hmul, hroot]))
  · rintro rfl
    rw [← hmul, hroot]

/-- `sqrt` in `gf8`: the root holds exactly where the cell is the lift of the square root. -/
theorem root_gf8 (x : GF8) (s : GF256) : s * s + x.toGF256 = 0 ↔ s = (sqrt x).toGF256 :=
  root_map GF8.toGF256_mul GF8.card x s

/-- `sqrt` in `gf16`. -/
theorem root_gf16 (x : GF16) (s : GF256) : s * s + x.toGF256 = 0 ↔ s = (sqrt x).toGF256 :=
  root_map GF16.toGF256_mul GF16.card x s

/-- `sqrt` in `gf32`. -/
theorem root_gf32 (x : GF32) (s : GF256) : s * s + x.toGF256 = 0 ↔ s = (sqrt x).toGF256 :=
  root_map GF32.toGF256_mul GF32.card x s

/-- `sqrt` in `gf64`. -/
theorem root_gf64 (x : GF64) (s : GF256) : s * s + x.toGF256 = 0 ↔ s = (sqrt x).toGF256 :=
  root_map GF64.toGF256_mul GF64.card x s

/-- `sqrt` in `gf128`. -/
theorem root_gf128 (x : GF128) (s : GF256) : s * s + x.toGF256 = 0 ↔ s = (sqrt x).toGF256 :=
  root_map GF128.toGF256_mul GF128.card x s

/-- `sqrt` in `gf256`: the root holds exactly where the cell is the square root. -/
theorem root_gf256 (x s : GF256) : s * s + x = 0 ↔ s = sqrt x := by
  rw [CharTwo.add_eq_zero]
  exact sq_eq_iff_sqrt GF256.card x s

end Heka
