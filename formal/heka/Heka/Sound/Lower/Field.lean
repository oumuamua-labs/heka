-- SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
-- SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
-- SPDX-License-Identifier: MIT OR Apache-2.0

module

public import Heka.Prim.Inverse
public import Heka.Prim.Root
public import Heka.Sound.Lower.Chain

/-!
# Equality and inverses, on a row

The node step of `=`, `inv` and `/` needs the trace to hold the value G's run computes. These
lowerings commit one field cell, and a wider `=` commits a bit beside it. `Heka.Prim.Inverse`
proves what the roots of `=` pin over the field: `equal_roots` pins the bit of equality and the
inverse of the difference, and `equal_bit` gives `=` on bits its face 1 + x + y. The roots of `inv`
and `/` pin the cell to the operand's inverse on a row whose gate is set, and force the operand
nonzero there, the check `inv` and `/` refuse on.

Read on a row with the operands' word faces, these roots give the result's faces the value G's run
computes (`lower_equal`, `lower_inverse`, `lower_divide`). On tower elements the run computes on
coordinates, and each level's inverse lifts to GF(2²⁵⁶)'s (`coef_inv_level`), as its product does
(`coef_mul_level`).
-/

@[expose] public section

namespace Heka.Sound

open Statement Hekate Heka.Check

variable (v : ℕ → GF256)

section Coordinates

/-- An inverse on the coordinates of a level whose field lifts into GF(2²⁵⁶) keeping coordinates
is GF(2²⁵⁶)'s inverse of the element of those coordinates, and stays among the level's
coordinates. -/
theorem coef_lift_inv {K : Type*} [Field K] [Coords K] (f : K → GF256)
    (hf : ∀ x, Coords.toNat (f x) = Coords.toNat x) (hinv : ∀ x, f x⁻¹ = (f x)⁻¹)
    (inv : ℕ → ℕ) (hi : ∀ x : K, Coords.toNat x⁻¹ = inv (Coords.toNat x))
    {c : ℕ} (hc : c < 2 ^ Coords.width K) :
    coef (inv c) = (coef c)⁻¹ ∧ inv c < 2 ^ Coords.width K := by
  have lift : ∀ x : K, coef (Coords.toNat x) = f x := fun x => by rw [← hf x, coef_toNat]
  have ec : Coords.toNat (Coords.ofNat c : K) = c := Coords.toNat_ofNat c hc
  refine ⟨?_, ?_⟩
  · rw [← ec, ← hi, lift, lift, hinv]
  · rw [← ec, ← hi]
    exact Coords.toNat_lt _

/-- Each level's inverse on coordinates, `Tower.inv`, is GF(2²⁵⁶)'s inverse of the lift, and
stays among the level's coordinates. -/
theorem coef_inv_level (t : Graph.Tower) {c : ℕ} (hc : c < 2 ^ t.bits) :
    coef (t.inv c) = (coef c)⁻¹ ∧ t.inv c < 2 ^ t.bits := by
  cases t with
  | gf8 =>
    have h := coef_lift_inv GF8.toGF256 GF8.toNat_toGF256 GF8.toGF256_inv inv8 toNat_inv8
      (by rw [level_gf8.width]; exact hc)
    exact ⟨h.1, by rw [← level_gf8.width]; exact h.2⟩
  | gf16 =>
    have h := coef_lift_inv GF16.toGF256 GF16.toNat_toGF256 GF16.toGF256_inv inv16 toNat_inv16
      (by rw [level_gf16.width]; exact hc)
    exact ⟨h.1, by rw [← level_gf16.width]; exact h.2⟩
  | gf32 =>
    have h := coef_lift_inv GF32.toGF256 GF32.toNat_toGF256 GF32.toGF256_inv inv32 toNat_inv32
      (by rw [level_gf32.width]; exact hc)
    exact ⟨h.1, by rw [← level_gf32.width]; exact h.2⟩
  | gf64 =>
    have h := coef_lift_inv GF64.toGF256 GF64.toNat_toGF256 GF64.toGF256_inv inv64 toNat_inv64
      (by rw [level_gf64.width]; exact hc)
    exact ⟨h.1, by rw [← level_gf64.width]; exact h.2⟩
  | gf128 =>
    have h := coef_lift_inv GF128.toGF256 GF128.toNat_toGF256 GF128.toGF256_inv inv128
      toNat_inv128 (by rw [level_gf128.width]; exact hc)
    exact ⟨h.1, by rw [← level_gf128.width]; exact h.2⟩
  | gf256 =>
    have hc' : c < 2 ^ Coords.width GF256 := by rw [level_gf256.width]; exact hc
    refine ⟨coef_inv256 hc', ?_⟩
    have h := toNat_inv256 (coef c)
    rw [toNat_coef hc'] at h
    show inv256 c < 2 ^ Graph.Tower.gf256.bits
    rw [← h, ← level_gf256.width]
    exact Coords.toNat_lt _

/-- The run's square root on a level's coordinates, `t.bits − 1` squarings, is the one root in
GF(2²⁵⁶) of the element of those coordinates, where the level lifts into GF(2²⁵⁶) keeping
coordinates and its roots lift. -/
theorem coef_lift_sqrt {K : Type*} [Field K] [Coords K] {t : Graph.Tower} (L : Level t K)
    (f : K → GF256) (hf : ∀ x, Coords.toNat (f x) = Coords.toNat x)
    (hroot : ∀ (x : K) (s : GF256), s * s + f x = 0 ↔ s = f (Statement.sqrt x))
    {c : ℕ} (hc : c < 2 ^ t.bits) (r : GF256) :
    r * r + coef c = 0 ↔ r = coef ((fun y => t.mul y y)^[t.bits - 1] c) := by
  have lift : ∀ x : K, coef (Coords.toNat x) = f x := fun x => by rw [← hf x, coef_toNat]
  have ec : Coords.toNat (Coords.ofNat c : K) = c :=
    Coords.toNat_ofNat c (by rw [L.width]; exact hc)
  have hs : (Coords.ofNat c : K) ^ 2 ^ (t.bits - 1) = Statement.sqrt (Coords.ofNat c : K) := by
    rw [Statement.sqrt, L.width]
  rw [← ec, iterate_square L, lift, lift, hs]
  exact hroot _ r

/-- Each level's square root on coordinates is the one root of its element in GF(2²⁵⁶). -/
theorem coef_sqrt_level (t : Graph.Tower) {c : ℕ} (hc : c < 2 ^ t.bits) (r : GF256) :
    r * r + coef c = 0 ↔ r = coef ((fun y => t.mul y y)^[t.bits - 1] c) := by
  cases t with
  | gf8 => exact coef_lift_sqrt level_gf8 GF8.toGF256 GF8.toNat_toGF256 root_gf8 hc r
  | gf16 => exact coef_lift_sqrt level_gf16 GF16.toGF256 GF16.toNat_toGF256 root_gf16 hc r
  | gf32 => exact coef_lift_sqrt level_gf32 GF32.toGF256 GF32.toNat_toGF256 root_gf32 hc r
  | gf64 => exact coef_lift_sqrt level_gf64 GF64.toGF256 GF64.toNat_toGF256 root_gf64 hc r
  | gf128 => exact coef_lift_sqrt level_gf128 GF128.toGF256 GF128.toNat_toGF256 root_gf128 hc r
  | gf256 => exact coef_lift_sqrt level_gf256 id (fun _ => rfl) root_gf256 hc r

/-- Coordinates below 2²⁵⁶ name distinct elements. -/
theorem coef_inj {c d : ℕ} (hc : c < 2 ^ Coords.width GF256) (hd : d < 2 ^ Coords.width GF256) :
    coef c = coef d ↔ c = d :=
  ⟨fun h => by rw [← toNat_coef hc, ← toNat_coef hd, h], fun h => h ▸ rfl⟩

end Coordinates

section Lowerings

/-- `=` (`equal`): the bit of the operands' equality. Wider than one bit, the holds over the cells
`t` and `e` pin `e` to it; at one bit, its face is 1 + x + y. -/
theorem lower_equal {e : Entry} {s : Site} (he : e.lowering = .equal) {va vb : Graph.Value}
    (fa : Fits va) (fb : Fits vb) (wa : va.width = e.width) (wb : vb.width = e.width)
    (hx : Hold v (s.op 0) va) (hy : Hold v (s.op 1) vb)
    (rx : (s.op 0).word.isSome ∨ (s.op 0).bits ≠ [])
    (ry : (s.op 1).word.isSome ∨ (s.op 1).bits ≠ [])
    (pcs : ∀ p ∈ s.cells, Proper p.terms) (holds : ∀ p ∈ (lower e s).holds, eval v p = 0) :
    Hold v (lower e s).out (.ofBool (decide (va.number = vb.number))) := by
  obtain ⟨ex, px⟩ := eval_wordOf v hx fa rx
  obtain ⟨ey, py⟩ := eval_wordOf v hy fb ry
  obtain ⟨ed, pd⟩ := add_eval v px py
  have hva : va.number < 2 ^ Coords.width GF256 := lt_width_of_lt fa.1 fa.2
  have hvb : vb.number < 2 ^ Coords.width GF256 := lt_width_of_lt fb.1 fb.2
  have heq : (eq (face va) (face vb) : GF256) = bit (decide (va.number = vb.number)) := by
    simp only [eq, face]
    exact congrArg bit (decide_eq_decide.mpr (coef_inj hva hvb))
  simp only [lower, he, zeroTest] at holds ⊢
  by_cases h1 : e.width = 1
  · simp only [h1, beq_self_eq_true, ↓reduceIte] at holds ⊢
    obtain ⟨e₁, p₁⟩ := add_eval v (eval_one v).2 pd
    refine hold_giveBit v ?_ p₁
    have one_bit : ∀ val : Graph.Value, Fits val → val.width = 1 →
        face val = bit (val.number == 1) := fun val fv hw => by
      have : val.number < 2 := by rw [← pow_one 2, ← hw]; exact fv.1
      show coef val.number = _
      rcases (by omega : val.number = 0 ∨ val.number = 1) with h | h
      · rw [h, coef_zero]
        simp [bit]
      · rw [h, coef_one]
        simp [bit]
    have bita := one_bit va fa (wa.trans h1)
    have bitb := one_bit vb fb (wb.trans h1)
    rw [e₁, (eval_one v).1, ed, ex, ey, ← heq, bita, bitb, equal_bit]
  · have hne : (e.width == 1) = false := by simpa using h1
    simp only [hne, Bool.false_eq_true, ↓reduceIte] at holds ⊢
    set t := s.cells.getD 0 0
    set c := s.cells.getD 1 0
    have pt : Proper t.terms := proper_getD pcs 0
    have pc : Proper c.terms := proper_getD pcs 1
    obtain ⟨e₁, p₁⟩ := mul_eval v pd pt
    obtain ⟨e₂, p₂⟩ := add_eval v p₁ (eval_one v).2
    obtain ⟨e₃, _⟩ := add_eval v p₂ pc
    obtain ⟨e₄, _⟩ := mul_eval v pd pc
    obtain ⟨e₅, _⟩ := mul_eval v pt pc
    have h₁ := holds (((s.op 0).wordOf + (s.op 1).wordOf) * t + 1 + c) (by simp)
    have h₂ := holds (((s.op 0).wordOf + (s.op 1).wordOf) * c) (by simp)
    have h₃ := holds (t * c) (by simp)
    rw [e₃, e₂, e₁, (eval_one v).1, ed, ex, ey] at h₁
    rw [e₄, ed, ex, ey] at h₂
    rw [e₅] at h₃
    have := ((equal_roots (face va) (face vb) (eval v t) (eval v c)).mp ⟨h₁, h₂, h₃⟩).1
    exact hold_giveBit v (this.trans heq) pc

/-- `inv` on tower elements (`inverse`): on a row whose gate is on, where the check vanishes, the
operand is nonzero, `inv` does not refuse, and the cell is the inverse G's run computes. -/
theorem lower_inverse {e : Entry} {s : Site} (he : e.lowering = .inverse) {t : Graph.Tower}
    {c : ℕ} (hc : c < 2 ^ t.bits) (hx : Hold v (s.op 0) (.field t c))
    (rx : (s.op 0).word.isSome ∨ (s.op 0).bits ≠ []) (pcs : ∀ p ∈ s.cells, Proper p.terms)
    (hg : GateOn v s) (hchk : ∀ p ∈ (lower e s).checks, eval v p = 0) :
    c ≠ 0 ∧ Hold v (lower e s).out (.field t (t.inv c)) := by
  obtain ⟨ex, px⟩ := eval_wordOf v hx (fits_field hc) rx
  have pw : Proper (s.cell 0).terms := proper_getD pcs 0
  obtain ⟨e₁, p₁⟩ := mul_eval v px pw
  obtain ⟨e₂, p₂⟩ := add_eval v p₁ (eval_one v).2
  simp only [lower, he] at hchk ⊢
  have h₀ := check_vanishes v hg p₂ hchk
  rw [e₂, e₁, (eval_one v).1, ex, face_field, CharTwo.add_eq_zero] at h₀
  have hc0 : coef c ≠ 0 := left_ne_zero_of_mul_eq_one h₀
  obtain ⟨ei, _⟩ := coef_inv_level t hc
  refine ⟨fun h => hc0 (by rw [h, coef_zero]), ?_⟩
  apply hold_word_only v rfl
  intro q hq
  cases hnw : s.needWord with
  | false => simp [hnw] at hq
  | true =>
    simp only [hnw, ↓reduceIte, Option.mem_def, Option.some.injEq] at hq
    subst hq
    exact ⟨by rw [face_field, ei, eq_inv_of_mul_eq_one_right h₀], pw⟩

/-- `/` on tower elements (`divide`): on a row whose gate is on, where the check vanishes, the
divisor is nonzero, `/` does not refuse, and the faces hold the quotient G's run computes. -/
theorem lower_divide {e : Entry} {s : Site} (he : e.lowering = .divide) {t : Graph.Tower}
    {c d : ℕ} (hc : c < 2 ^ t.bits) (hd : d < 2 ^ t.bits) (hx : Hold v (s.op 0) (.field t c))
    (hy : Hold v (s.op 1) (.field t d)) (rx : (s.op 0).word.isSome ∨ (s.op 0).bits ≠ [])
    (ry : (s.op 1).word.isSome ∨ (s.op 1).bits ≠ []) (pcs : ∀ p ∈ s.cells, Proper p.terms)
    (hg : GateOn v s) (hchk : ∀ p ∈ (lower e s).checks, eval v p = 0) :
    d ≠ 0 ∧ Hold v (lower e s).out (.field t (t.mul c (t.inv d))) := by
  obtain ⟨ex, px⟩ := eval_wordOf v hx (fits_field hc) rx
  obtain ⟨ey, py⟩ := eval_wordOf v hy (fits_field hd) ry
  have pw : Proper (s.cell 0).terms := proper_getD pcs 0
  obtain ⟨e₁, p₁⟩ := mul_eval v py pw
  obtain ⟨e₂, p₂⟩ := add_eval v p₁ (eval_one v).2
  simp only [lower, he] at hchk ⊢
  have h₀ := check_vanishes v hg p₂ hchk
  rw [e₂, e₁, (eval_one v).1, ey, face_field, CharTwo.add_eq_zero] at h₀
  have hd0 : coef d ≠ 0 := left_ne_zero_of_mul_eq_one h₀
  obtain ⟨ei, hlt⟩ := coef_inv_level t hd
  refine ⟨fun h => hd0 (by rw [h, coef_zero]), ?_⟩
  apply hold_word_only v rfl
  intro q hq
  cases hnw : s.needWord with
  | false => simp [hnw] at hq
  | true =>
    simp only [hnw, ↓reduceIte, Option.mem_def, Option.some.injEq] at hq
    subst hq
    obtain ⟨em, pm⟩ := mul_eval v px pw
    refine ⟨?_, pm⟩
    rw [em, ex, face_field, face_field, coef_mul_level t hc hlt, ei,
      eq_inv_of_mul_eq_one_right h₀]

/-- `sqrt` on tower elements (`root`): the hold r·r + x pins the cell to the one root of the
operand, the square root G's run computes by squaring. -/
theorem lower_root {e : Entry} {s : Site} (he : e.lowering = .root) {t : Graph.Tower} {c : ℕ}
    (hc : c < 2 ^ t.bits) (hx : Hold v (s.op 0) (.field t c))
    (rx : (s.op 0).word.isSome ∨ (s.op 0).bits ≠ []) (pcs : ∀ p ∈ s.cells, Proper p.terms)
    (holds : ∀ p ∈ (lower e s).holds, eval v p = 0) :
    Hold v (lower e s).out (.field t ((fun y => t.mul y y)^[t.bits - 1] c)) := by
  obtain ⟨ex, px⟩ := eval_wordOf v hx (fits_field hc) rx
  have pr : Proper (s.cell 0).terms := proper_getD pcs 0
  obtain ⟨e₁, p₁⟩ := mul_eval v pr pr
  obtain ⟨e₂, _⟩ := add_eval v p₁ px
  simp only [lower, he] at holds ⊢
  have h₀ := holds _ (List.mem_singleton_self _)
  rw [e₂, e₁, ex, face_field] at h₀
  apply hold_word_only v rfl
  intro q hq
  cases hnw : s.needWord with
  | false => simp [hnw] at hq
  | true =>
    simp only [hnw, ↓reduceIte, Option.mem_def, Option.some.injEq] at hq
    subst hq
    exact ⟨by rw [face_field]; exact (coef_sqrt_level t hc _).mp h₀, pr⟩

end Lowerings

end Heka.Sound
