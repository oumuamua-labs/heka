-- SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
-- SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
-- SPDX-License-Identifier: MIT OR Apache-2.0

module

public import Heka.Check
public import Heka.Sound.Lower.Linear

/-!
# Values that fit

The node step needs every value G's run computes to fit its type, since only a fitting value has
faces the trace can hold. Every value a word builtin gives is a word of its operands' width or a
bit. Every value a field builtin gives is an element of its operands' level, as G's run computes it
on coordinates: the exclusive or, and hekate's tables for the product and the inverse, which stay
inside the level (`tower_mul_lt`, `tower_inv_lt`). On operands that fit their types, a builtin of
an arithmetic type therefore gives a value that fits its own (`prim_fits`).
-/

@[expose] public section

namespace Heka.Sound

open Statement Hekate Heka.Check

section Tower

open Statement.Graph in
theorem tower_mul_lt (t : Tower) {a b : ℕ} (ha : a < 2 ^ t.bits) (hb : b < 2 ^ t.bits) :
    t.mul a b < 2 ^ t.bits := by
  have key : ∀ {K : Type} [Field K] [Coords K], Level t K → t.mul a b < 2 ^ t.bits := by
    intro K _ _ L
    have h1 : a < 2 ^ Coords.width K := L.width ▸ ha
    have h2 : b < 2 ^ Coords.width K := L.width ▸ hb
    have := L.mul (Coords.ofNat a) (Coords.ofNat b)
    rw [Coords.toNat_ofNat _ h1, Coords.toNat_ofNat _ h2] at this
    rw [← this, ← L.width]
    exact Coords.toNat_lt _
  cases t
  · exact key level_gf8
  · exact key level_gf16
  · exact key level_gf32
  · exact key level_gf64
  · exact key level_gf128
  · exact key level_gf256

open Statement.Graph in
theorem tower_inv_lt (t : Tower) {a : ℕ} (ha : a < 2 ^ t.bits) : t.inv a < 2 ^ t.bits := by
  have key : ∀ {K : Type} [Field K] [Coords K], Level t K → t.inv a < 2 ^ t.bits := by
    intro K _ _ L
    have h1 : a < 2 ^ Coords.width K := L.width ▸ ha
    have := L.inv (Coords.ofNat a)
    rw [Coords.toNat_ofNat _ h1] at this
    rw [← this, ← L.width]
    exact Coords.toNat_lt _
  cases t
  · exact key level_gf8
  · exact key level_gf16
  · exact key level_gf32
  · exact key level_gf64
  · exact key level_gf128
  · exact key level_gf256

theorem iterate_mul_lt (t : Graph.Tower) {x : ℕ} (hx : x < 2 ^ t.bits) (k : ℕ) :
    (fun y => t.mul y y)^[k] x < 2 ^ t.bits := by
  induction k generalizing x with
  | zero => exact hx
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    exact ih (tower_mul_lt t hx hx)

end Tower

theorem fits_bool (b : Bool) : Fits (Graph.Value.ofBool b) := by
  cases b <;> exact ⟨by decide, by decide⟩

section Builtins

theorem wordWidth_mem : ∀ {os : List Graph.Operand} {w : ℕ}, Graph.wordWidth os = some w →
    ∃ x, Graph.Operand.value (.word w x) ∈ os
  | [], w, h => by cases h
  | .value (.word w' x) :: os, w, h => by
    simp only [Graph.wordWidth, Option.some.injEq] at h
    subst h
    exact ⟨x, List.mem_cons_self⟩
  | .value (.field _ _) :: os, w, h => by
    simp only [Graph.wordWidth] at h
    obtain ⟨x, hx⟩ := wordWidth_mem h
    exact ⟨x, List.mem_cons_of_mem _ hx⟩
  | .int _ :: os, w, h => by
    simp only [Graph.wordWidth] at h
    obtain ⟨x, hx⟩ := wordWidth_mem h
    exact ⟨x, List.mem_cons_of_mem _ hx⟩

theorem element_lt {t : Graph.Tower} {o : Graph.Operand} {c : ℕ}
    (hfit : ∀ v, o = .value v → Fits v) (h : o.element t = some c) : c < 2 ^ t.bits := by
  unfold Graph.Operand.element at h
  split at h
  · split at h
    · rename_i t' c' ht
      cases h
      subst ht
      exact (hfit _ rfl).1
    · cases h
  · cases h
  · split at h
    · rename_i hn
      cases h
      exact hn
    · cases h

theorem words2_fits {os : List Graph.Operand}
    {f : (w : ℕ) → BitVec w → BitVec w → Option Graph.Value} {out : Graph.Value}
    (hos : ∀ v, Graph.Operand.value v ∈ os → Fits v)
    (hf : ∀ w x y, w ≤ 256 → f w x y = some out → Fits out)
    (h : Graph.words2 os f = some out) : Fits out := by
  unfold Graph.words2 at h
  split at h
  · simp only [bind, Option.bind_eq_some_iff] at h
    obtain ⟨w, hw, x, -, y, -, hf'⟩ := h
    obtain ⟨z, hz⟩ := wordWidth_mem hw
    exact hf w x y (hos _ hz).2 hf'
  · cases h

theorem words1_fits {os : List Graph.Operand} {f : (w : ℕ) → BitVec w → Option Graph.Value}
    {out : Graph.Value} (hos : ∀ v, Graph.Operand.value v ∈ os → Fits v)
    (hf : ∀ w x, w ≤ 256 → f w x = some out → Fits out) (h : Graph.words1 os f = some out) :
    Fits out := by
  unfold Graph.words1 at h
  split at h
  · simp only [bind, Option.bind_eq_some_iff] at h
    obtain ⟨w, hw, x, -, hf'⟩ := h
    obtain ⟨z, hz⟩ := wordWidth_mem hw
    exact hf w x (hos _ hz).2 hf'
  · cases h

theorem wordAmount_fits {os : List Graph.Operand}
    {f : (w : ℕ) → BitVec w → ℕ → Option Graph.Value} {out : Graph.Value}
    (hos : ∀ v, Graph.Operand.value v ∈ os → Fits v)
    (hf : ∀ w x n, w ≤ 256 → f w x n = some out → Fits out)
    (h : Graph.wordAmount os f = some out) : Fits out := by
  unfold Graph.wordAmount at h
  split at h
  · rename_i a n
    simp only [bind, Option.bind_eq_some_iff] at h
    obtain ⟨w, hw, x, -, hf'⟩ := h
    obtain ⟨z, hz⟩ := wordWidth_mem hw
    have ha : Graph.Operand.value (.word w z) ∈ [a, Graph.Operand.int n] := by
      simp only [List.mem_singleton] at hz
      simp [hz]
    exact hf w x n (hos _ ha).2 hf'
  · cases h

theorem elements2_fits {os : List Graph.Operand}
    {f : Graph.Tower → ℕ → ℕ → Option Graph.Value} {out : Graph.Value}
    (hos : ∀ v, Graph.Operand.value v ∈ os → Fits v)
    (hf : ∀ t x y, x < 2 ^ t.bits → y < 2 ^ t.bits → f t x y = some out → Fits out)
    (h : Graph.elements2 os f = some out) : Fits out := by
  unfold Graph.elements2 at h
  split at h
  · simp only [bind, Option.bind_eq_some_iff] at h
    obtain ⟨t, -, x, hx, y, hy, hf'⟩ := h
    exact hf t x y (element_lt (fun v hv => hos v (by simp [hv])) hx)
      (element_lt (fun v hv => hos v (by simp [hv])) hy) hf'
  · cases h

theorem elements1_fits {os : List Graph.Operand} {f : Graph.Tower → ℕ → Option Graph.Value}
    {out : Graph.Value} (hos : ∀ v, Graph.Operand.value v ∈ os → Fits v)
    (hf : ∀ t x, x < 2 ^ t.bits → f t x = some out → Fits out)
    (h : Graph.elements1 os f = some out) : Fits out := by
  unfold Graph.elements1 at h
  split at h
  · simp only [bind, Option.bind_eq_some_iff] at h
    obtain ⟨t, -, x, hx, hf'⟩ := h
    exact hf t x (element_lt (fun v hv => hos v (by simp [hv])) hx) hf'
  · cases h

theorem ite_some {c : Prop} [Decidable c] {α : Type} {a b : Option α} {x : α}
    (h : (if c then a else b) = some x) : a = some x ∨ b = some x := by
  by_cases hc : c
  · exact .inl (by simpa [hc] using h)
  · exact .inr (by simpa [hc] using h)

/-- Closes `∀ w …, w ≤ 256 → f w … = some out → Fits out` for a word builtin's `f`, whose every
value is a word of width `w`, checked or not, or a bit. -/
macro "word_result" : tactic => `(tactic| (
  intros
  rename_i hw hf
  first
    | (simp only [Option.map_eq_some_iff] at hf
       obtain ⟨_, -, hz⟩ := hf
       rw [← hz]
       exact fits_word hw _)
    | (simp only [Option.some.injEq] at hf
       rw [← hf]
       first | exact fits_word hw _ | exact fits_bool _)))

/-- Every value a builtin gives on operands that fit their types fits its own, at a type of at
most 256 bits. -/
theorem prim_fits {name : List Char} {ty : Graph.Scalar} {os : List Graph.Operand}
    {out : Graph.Value} (hty : arithmetic ty = true)
    (hos : ∀ v, Graph.Operand.value v ∈ os → Fits v) (h : Graph.prim name ty os = some out) :
    Fits out := by
  have hof : ∀ n v, Graph.Value.ofNumber ty n = some v → Fits v := by
    intro n v hv
    cases ty with
    | word w =>
      simp only [arithmetic, Bool.and_eq_true, decide_eq_true_eq] at hty
      simp only [Graph.Value.ofNumber] at hv
      split at hv
      · cases hv
        exact fits_word (by omega) _
      · cases hv
    | field t =>
      simp only [Graph.Value.ofNumber] at hv
      split at hv
      · rename_i hn
        cases hv
        exact fits_field hn
      · cases hv
    | int i => simp [Graph.Value.ofNumber] at hv
  unfold Graph.prim at h
  split_ifs at h
  · unfold Graph.bitPrim at h
    split at h
    · split at h
      · cases h
        exact fits_bool _
      · cases h
    · cases h
  · unfold Graph.slicePrim at h
    split at h
    · simp only [bind, Option.bind_eq_some_iff] at h
      obtain ⟨pieces, -, h⟩ := h
      split at h
      · simp only [Option.bind_eq_some_iff] at h
        obtain ⟨v, hv, h⟩ := h
        split at h
        · cases h
          exact hof _ _ hv
        · cases h
      · cases h
    · cases h
  · unfold Graph.asPrim at h
    split at h
    · exact hof _ _ h
    · simp only [bind, Option.bind_eq_some_iff] at h
      obtain ⟨r, hr, h⟩ := h
      split at h
      · cases h
        exact hof _ _ hr
      · cases h
    · cases h
  · split at h
    · unfold Graph.fieldPrim at h
      split_ifs at h
      · exact elements2_fits hos (fun t x y hx hy hf => by
          simp only [Option.some.injEq] at hf
          subst hf
          exact fits_field (Nat.xor_lt_two_pow hx hy)) h
      · exact elements2_fits hos (fun t x y hx hy hf => by
          simp only [Option.some.injEq] at hf
          subst hf
          exact fits_field (tower_mul_lt t hx hy)) h
      · exact elements2_fits hos (fun t x y hx hy hf => by
          split at hf
          · cases hf
          · simp only [Option.some.injEq] at hf
            subst hf
            exact fits_field (tower_mul_lt t hx (tower_inv_lt t hy))) h
      · exact elements1_fits hos (fun t x hx hf => by
          split at hf
          · cases hf
          · simp only [Option.some.injEq] at hf
            subst hf
            exact fits_field (tower_inv_lt t hx)) h
      · exact elements1_fits hos (fun t x hx hf => by
          simp only [Option.some.injEq] at hf
          subst hf
          exact fits_field (iterate_mul_lt t hx _)) h
      · exact elements2_fits hos (fun t x y hx hy hf => by
          simp only [Option.some.injEq] at hf
          subst hf
          exact fits_bool _) h
    · unfold Graph.wordPrim at h
      repeat
        rcases ite_some h with h | h
        · first
            | exact words2_fits hos (by word_result) h
            | exact words1_fits hos (by word_result) h
            | exact wordAmount_fits hos (by word_result) h
            | (rcases ite_some h with h | h
               · exact words1_fits hos (by word_result) h
               · exact words2_fits hos (by word_result) h)
      cases h

end Builtins

end Heka.Sound
