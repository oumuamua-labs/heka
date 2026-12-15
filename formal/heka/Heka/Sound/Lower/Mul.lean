-- SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
-- SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
-- SPDX-License-Identifier: MIT OR Apache-2.0

module

public import Heka.Prim.Mul
public import Heka.Sound.Lower.Chain

/-!
# Products, on a row

The node step of `*` needs the trace to hold the product G's run computes. hkc adds the partial
products of `*` one stage at a time, each stage a carry chain whose digits are cells.
`Heka.Prim.Mul` proves what the holds of those stages pin, over cells indexed by stage and position
(`SchoolbookHolds`, `TruncatedHolds`). The checker's templates build the same roots by folding over
the stages, each stage reading the output of the one before (`schoolbook`, `lower`'s `truncated`).

Reading those roots on a row needs the fold laid out stage by stage. A fold that appends each
stage's roots and hands on its output is one list of every stage's roots, each over the output
before it (`foldl_stages`). The cells that `splits` cuts into parts are each part's cells in order
(`splits_spec`). These two facts let the theorem's holds be read off the checker's roots.
-/

@[expose] public section

namespace Heka.Sound

open Statement Hekate Heka.Check

section Folds

/-- A fold over stages `1` to `m` that appends each stage's roots, computed from the output of the
stage before, and hands on its own output: every stage's roots, each over the output before it,
`init` before the first. -/
theorem foldl_stages {α : Type*} (step : List α → ℕ → List α) (out : ℕ → List α)
    (init roots : List α) (m : ℕ) :
    ((List.range m).map (· + 1)).foldl (fun st j => (st.1 ++ step st.2 j, out j)) (roots, init) =
      (roots ++ ((List.range m).map (· + 1)).flatMap
          (fun j => step (if j = 1 then init else out (j - 1)) j),
        if m = 0 then init else out m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.map_append, List.foldl_append, ih]
    cases m with
    | zero => simp
    | succ m => simp

/-- `splits` over enough cells: one part per width, each the cells after the parts before it, of
exactly its width, and the cells after them all. -/
theorem splits_spec (ws : List ℕ) (l : List Poly) (h : ws.sum ≤ l.length) :
    (splits ws l).1.length = ws.length ∧
      (∀ i (hi : i < ws.length),
        (splits ws l).1[i]? = some ((l.drop (ws.take i).sum).take ws[i])) ∧
      (splits ws l).2 = l.drop ws.sum := by
  induction ws generalizing l with
  | nil => simp [splits]
  | cons w ws ih =>
    rw [List.sum_cons] at h
    obtain ⟨hlen, hget, hrest⟩ := ih (l.drop w) (by rw [List.length_drop]; omega)
    refine ⟨by simp [splits, hlen], fun i hi => ?_, by simp [splits, hrest, List.drop_drop]⟩
    cases i with
    | zero => simp [splits]
    | succ i =>
      simp only [splits, List.getElem?_cons_succ, List.take_succ_cons, List.sum_cons,
        List.getElem_cons_succ]
      rw [hget i (by simpa using hi), List.drop_drop]

end Folds

section Schoolbook

/-- The roots stage `j` of `schoolbook` writes: at each position of its width `a.length + j + 1`,
the output cell plus the input, the partial product y_j·x shifted by `j` and the carry in, and the
carry cell plus the carry out. -/
def schoolStage (a b out cs input : List Poly) (j : ℕ) : List Poly :=
  (List.range (a.length + j + 1)).flatMap fun k =>
    [out.getD k 0 + digit (input.getD k 0 +
        (if j ≤ k && k - j < a.length then b.getD j 0 * a.getD (k - j) 0 else 0))
        (chainIn (cs.getD · 0) k),
      cs.getD k 0 + carryOut (input.getD k 0)
        (if j ≤ k && k - j < a.length then b.getD j 0 * a.getD (k - j) 0 else 0)
        (chainIn (cs.getD · 0) k)]

/-- The cells stage `j` of `schoolbook` writes its result into: the product at the last stage,
the stage's own sums before it. -/
def schoolOut (b product : List Poly) (sums : List (List Poly)) (j : ℕ) : List Poly :=
  if j + 1 == b.length then product else sums.getD (j - 1) []

/-- `schoolbook` over two or more bits, stage by stage: the first partial product's holds, then
each stage's roots over the result of the stage before. -/
theorem schoolbook_eq (a b product pp0 : List Poly) (sums carries : List (List Poly))
    (hb : (b.length == 1) = false) :
    schoolbook a b product pp0 sums carries =
      (pp0.zipIdx.map fun (c, k) => c + b.getD 0 0 * a.getD k 0) ++
        ((List.range (b.length - 1)).map (· + 1)).flatMap fun j =>
          schoolStage a b (schoolOut b product sums j) (carries.getD (j - 1) [])
            (if j = 1 then pp0 else schoolOut b product sums (j - 1)) j := by
  unfold schoolbook
  simp only [hb, Bool.false_eq_true, ↓reduceIte]
  exact congrArg Prod.fst (foldl_stages (fun input j => schoolStage a b (schoolOut b product sums j)
    (carries.getD (j - 1) []) input j) (schoolOut b product sums) pp0 _ (b.length - 1))

variable (v : ℕ → GF256)

/-- The partial product y_j·x shifted by `j` at position `k`, read on a row where the operands'
bit faces are `x`'s and `y`'s: `Heka.Prim.Mul`'s addend. -/
theorem eval_addend {as bs : List Poly} {n : ℕ} {x y : BitVec n} (la : as.length = n)
    (ha : ∀ k, k < n → eval v (as.getD k 0) = bit (x.getLsbD k) ∧ Proper (as.getD k 0).terms)
    (hb : ∀ k, k < n → eval v (bs.getD k 0) = bit (y.getLsbD k) ∧ Proper (bs.getD k 0).terms)
    {j : ℕ} (hj : j < n) (k : ℕ) :
    eval v (if j ≤ k && k - j < as.length then bs.getD j 0 * as.getD (k - j) 0 else 0) =
        schoolbookAddend x y j k ∧
      Proper (if j ≤ k && k - j < as.length then bs.getD j 0 * as.getD (k - j) 0 else 0).terms := by
  rw [la]
  by_cases hc : j ≤ k ∧ k - j < n
  · have hc' : (j ≤ k && k - j < n) = true := by simp [hc.1, hc.2]
    simp only [hc', ↓reduceIte]
    obtain ⟨e, p⟩ := mul_eval v (hb j hj).2 (ha (k - j) hc.2).2
    exact ⟨by rw [e, (hb j hj).1, (ha (k - j) hc.2).1, schoolbookAddend, ite_eq_left hc], p⟩
  · have hc' : (j ≤ k && k - j < n) = false := by
      simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
      by_cases h : j ≤ k
      · exact .inr fun h' => hc ⟨h, h'⟩
      · exact .inl h
    simp only [hc', Bool.false_eq_true, ↓reduceIte]
    exact ⟨by rw [(eval_zero v).1, schoolbookAddend, ite_eq_right hc], (eval_zero v).2⟩

/-- A list's entry by `getD`, past a known length: zero. -/
theorem getD_of_length {l : List Poly} {m k : ℕ} (hl : l.length = m) (hk : m ≤ k) :
    l.getD k 0 = 0 := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (hl ▸ hk), Option.getD_none]

/-- Stage `j`'s two roots at position `k`, read on a row: `Heka.Prim.Mul`'s stage over the
values of its output, input and carry cells. -/
theorem schoolStage_roots {a b out cs input : List Poly} {j : ℕ} {n : ℕ} {x y : BitVec n}
    (la : a.length = n) (hj : j < n)
    (ha : ∀ k, k < n → eval v (a.getD k 0) = bit (x.getLsbD k) ∧ Proper (a.getD k 0).terms)
    (hb : ∀ k, k < n → eval v (b.getD k 0) = bit (y.getLsbD k) ∧ Proper (b.getD k 0).terms)
    (pout : ∀ k, Proper (out.getD k 0).terms) (pcs : ∀ k, Proper (cs.getD k 0).terms)
    (pin : ∀ k, Proper (input.getD k 0).terms)
    (h : ∀ q ∈ schoolStage a b out cs input j, eval v q = 0) {k : ℕ} (hk : k < n + j + 1) :
    eval v (out.getD k 0) + digit (eval v (input.getD k 0) + schoolbookAddend x y j k)
        (chainIn (fun i => eval v (cs.getD i 0)) k) = 0 ∧
      eval v (cs.getD k 0) + carryOut (eval v (input.getD k 0)) (schoolbookAddend x y j k)
        (chainIn (fun i => eval v (cs.getD i 0)) k) = 0 := by
  obtain ⟨ead, pad⟩ := eval_addend v la ha hb hj k
  have hpc : ∀ q ∈ chainIn (cs.getD · 0) k, Proper q.terms := proper_chainIn pcs k
  have hmem : ∀ q ∈ [out.getD k 0 + digit (input.getD k 0 +
        (if j ≤ k && k - j < a.length then b.getD j 0 * a.getD (k - j) 0 else 0))
        (chainIn (cs.getD · 0) k),
      cs.getD k 0 + carryOut (input.getD k 0)
        (if j ≤ k && k - j < a.length then b.getD j 0 * a.getD (k - j) 0 else 0)
        (chainIn (cs.getD · 0) k)], eval v q = 0 := fun q hq =>
    h q (List.mem_flatMap.mpr ⟨k, List.mem_range.mpr (by omega), hq⟩)
  obtain ⟨es, ps⟩ := add_eval v (pin k) pad
  obtain ⟨ed, pd⟩ := eval_digit v (chainIn (cs.getD · 0) k) ps hpc
  obtain ⟨e₁, _⟩ := add_eval v (pout k) pd
  obtain ⟨ec, pc⟩ := eval_carryOut v (chainIn (cs.getD · 0) k) (pin k) pad hpc
  obtain ⟨e₂, _⟩ := add_eval v (pcs k) pc
  have h₁ := hmem _ (List.mem_cons_self ..)
  have h₂ := hmem _ (List.mem_cons_of_mem _ (List.mem_singleton_self _))
  rw [e₁, ed, es, ead, map_chainIn] at h₁
  rw [e₂, ec, ead, map_chainIn] at h₂
  exact ⟨h₁, h₂⟩

/-- Where `schoolbook`'s roots vanish on a row and the operands' bit faces are `x`'s and `y`'s,
the cells read there hold `Heka.Prim.Mul`'s `SchoolbookHolds`: the first partial product's holds,
at one bit the product against it, and above one bit every stage over its output, input and
carries, each stage's sums `n + j + 1` cells wide. -/
theorem schoolbook_holds {X Y full pp0 : List Poly} {sums carries : List (List Poly)} {n : ℕ}
    {x y : BitVec n} (lX : X.length = n) (lY : Y.length = n) (lp : pp0.length = n)
    (lf : full.length = 2 * n) (ls : ∀ i, i < n - 2 → (sums.getD i []).length = n + i + 2)
    (hX : ∀ k, k < n → eval v (X.getD k 0) = bit (x.getLsbD k) ∧ Proper (X.getD k 0).terms)
    (hY : ∀ k, k < n → eval v (Y.getD k 0) = bit (y.getLsbD k) ∧ Proper (Y.getD k 0).terms)
    (pp : ∀ k, Proper (pp0.getD k 0).terms) (pf : ∀ k, Proper (full.getD k 0).terms)
    (ps : ∀ i k, Proper ((sums.getD i []).getD k 0).terms)
    (pc : ∀ i k, Proper ((carries.getD i []).getD k 0).terms)
    (h : ∀ q ∈ schoolbook X Y full pp0 sums carries, eval v q = 0) :
    SchoolbookHolds x y (fun k => eval v (pp0.getD k 0))
      (fun j k => eval v ((sums.getD (j - 1) []).getD k 0))
      (fun j k => eval v ((carries.getD (j - 1) []).getD k 0))
      (fun k => eval v (full.getD k 0)) := by
  have hfirst : ∀ q ∈ pp0.zipIdx.map (fun (c, k) => c + Y.getD 0 0 * X.getD k 0),
      eval v q = 0 := by
    intro q hq
    apply h q
    cases hb : (Y.length == 1) with
    | true =>
      unfold schoolbook
      simp only [hb, ↓reduceIte]
      exact List.mem_append_left _ hq
    | false =>
      rw [schoolbook_eq X Y full pp0 sums carries hb]
      exact List.mem_append_left _ hq
  refine ⟨fun k hk => ?_, fun h1 k hk => ?_, fun j hj1 hjn => ?_⟩
  · have hmem : pp0.getD k 0 + Y.getD 0 0 * X.getD k 0 ∈
        pp0.zipIdx.map (fun (c, k) => c + Y.getD 0 0 * X.getD k 0) := by
      simp only [List.mem_map]
      refine ⟨(pp0.getD k 0, k), ?_, rfl⟩
      rw [List.mem_zipIdx_iff_getElem?, List.getElem?_eq_getElem (lp ▸ hk),
        List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (lp ▸ hk), Option.getD_some]
    have h₀ := hfirst _ hmem
    obtain ⟨em, pm⟩ := mul_eval v (hY 0 (by omega)).2 (hX k hk).2
    rw [(add_eval v (pp k) pm).1, em, (hY 0 (by omega)).1, (hX k hk).1] at h₀
    exact h₀
  · subst h1
    have hb : (Y.length == 1) = true := by simp [lY]
    have hmem : (if k < pp0.length then full.getD k 0 + pp0.getD k 0 else full.getD k 0) ∈
        full.zipIdx.map fun (p, k) => if k < pp0.length then p + pp0.getD k 0 else p := by
      simp only [List.mem_map]
      have hkf : k < full.length := by omega
      refine ⟨(full.getD k 0, k), ?_, rfl⟩
      rw [List.mem_zipIdx_iff_getElem?, List.getElem?_eq_getElem hkf,
        List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hkf, Option.getD_some]
    have h₀ := h _ (by
      unfold schoolbook
      simp only [hb, ↓reduceIte]
      exact List.mem_append_right _ hmem)
    rw [lp] at h₀
    by_cases hk1 : k < 1
    · simp only [hk1, ↓reduceIte] at h₀ ⊢
      rwa [(add_eval v (pf k) (pp k)).1] at h₀
    · simp only [hk1, ↓reduceIte, add_zero] at h₀ ⊢
      exact h₀
  · have hb : (Y.length == 1) = false := by simp [lY]; omega
    have hstage : ∀ q ∈ schoolStage X Y (schoolOut Y full sums j) (carries.getD (j - 1) [])
        (if j = 1 then pp0 else schoolOut Y full sums (j - 1)) j, eval v q = 0 := by
      intro q hq
      apply h q
      rw [schoolbook_eq X Y full pp0 sums carries hb]
      refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨j, ?_, hq⟩)
      simp only [List.mem_map, List.mem_range]
      exact ⟨j - 1, by omega, by omega⟩
    have pout : ∀ k, Proper ((schoolOut Y full sums j).getD k 0).terms := fun k => by
      unfold schoolOut; split
      · exact pf k
      · exact ps _ k
    have pin : ∀ k,
        Proper ((if j = 1 then pp0 else schoolOut Y full sums (j - 1)).getD k 0).terms :=
      fun k => by
        split
        · exact pp k
        · unfold schoolOut; split
          · exact pf k
          · exact ps _ k
    have hj : j < n := hjn
    constructor
    · intro k hk
      have r := (schoolStage_roots v lX hj hX hY pout (pc (j - 1)) pin hstage hk).1
      have hout : eval v ((schoolOut Y full sums j).getD k 0) =
          schoolbookOut n (fun k => eval v (full.getD k 0))
            (fun j k => eval v ((sums.getD (j - 1) []).getD k 0)) j k := by
        unfold schoolOut schoolbookOut
        by_cases hl : j + 1 = n
        · simp [lY, hl]
        · simp [lY, hl]
      have hin : eval v ((if j = 1 then pp0 else schoolOut Y full sums (j - 1)).getD k 0) =
          schoolbookIn n (fun k => eval v (pp0.getD k 0))
            (fun j k => eval v ((sums.getD (j - 1) []).getD k 0)) j k := by
        unfold schoolbookIn
        by_cases h1 : j = 1
        · simp only [h1, ↓reduceIte]
          split
          · rfl
          · rename_i hkn
            rw [getD_of_length lp (by omega), (eval_zero v).1]
        · simp only [h1, ↓reduceIte, schoolOut]
          have hne : (j - 1 + 1 == Y.length) = false := by simp [lY]; omega
          simp only [hne, Bool.false_eq_true, ↓reduceIte]
          split
          · rfl
          · rename_i hkn
            rw [getD_of_length (ls (j - 1 - 1) (by omega)) (by omega), (eval_zero v).1]
      rw [hout, hin] at r
      exact r
    · intro k hk
      have r := (schoolStage_roots v lX hj hX hY pout (pc (j - 1)) pin hstage hk).2
      have hin : eval v ((if j = 1 then pp0 else schoolOut Y full sums (j - 1)).getD k 0) =
          schoolbookIn n (fun k => eval v (pp0.getD k 0))
            (fun j k => eval v ((sums.getD (j - 1) []).getD k 0)) j k := by
        unfold schoolbookIn
        by_cases h1 : j = 1
        · simp only [h1, ↓reduceIte]
          split
          · rfl
          · rename_i hkn
            rw [getD_of_length lp (by omega), (eval_zero v).1]
        · simp only [h1, ↓reduceIte, schoolOut]
          have hne : (j - 1 + 1 == Y.length) = false := by simp [lY]; omega
          simp only [hne, Bool.false_eq_true, ↓reduceIte]
          split
          · rfl
          · rename_i hkn
            rw [getD_of_length (ls (j - 1 - 1) (by omega)) (by omega), (eval_zero v).1]
      rw [hin] at r
      exact r

/-- The widths before part `i` and part `i`'s own add up to no more than all the widths. -/
theorem sum_take_add_le (ws : List ℕ) {i : ℕ} (hi : i < ws.length) :
    (ws.take i).sum + ws[i] ≤ ws.sum := by
  have h₁ : (ws.take (i + 1)).sum = (ws.take i).sum + ws[i] := by
    rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some, List.sum_append,
      List.sum_singleton]
  have h₂ := List.sum_take_add_sum_drop ws (i + 1)
  omega

/-- Part `i` of `splits` over enough cells: exactly its width, and every cell of it one of the
cells cut. -/
theorem splits_part {ws : List ℕ} {l : List Poly} (h : ws.sum ≤ l.length) (i : ℕ) :
    (i < ws.length → ((splits ws l).1.getD i []).length = ws[i]!) ∧
      ∀ q ∈ (splits ws l).1.getD i [], q ∈ l := by
  obtain ⟨hlen, hget, _⟩ := splits_spec ws l h
  by_cases hi : i < ws.length
  · rw [List.getD_eq_getElem?_getD, hget i hi, Option.getD_some]
    refine ⟨fun _ => ?_, fun q hq => List.mem_of_mem_drop (List.mem_of_mem_take hq)⟩
    rw [List.length_take, List.length_drop, getElem!_pos ws i hi]
    have := sum_take_add_le ws hi
    omega
  · refine ⟨fun h' => absurd h' hi, fun q hq => ?_⟩
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), Option.getD_none] at hq
    cases hq

/-- The cells `product` takes, read on a row where its roots vanish and the operands' bit faces
are `x`'s and `y`'s: its `2n` product cells, each one of the cells cut, with `Heka.Prim.Mul`'s
`SchoolbookHolds` over them, and the cells after them. -/
theorem product_spec {X Y cells : List Poly} {n : ℕ} {x y : BitVec n} (lX : X.length = n)
    (lY : Y.length = n)
    (lc : n + ((List.range (n - 2)).map (n + · + 2)).sum +
      ((List.range (n - 1)).map (n + · + 2)).sum + 2 * n ≤ cells.length)
    (pcs : ∀ p ∈ cells, Proper p.terms)
    (hX : ∀ k, k < n → eval v (X.getD k 0) = bit (x.getLsbD k) ∧ Proper (X.getD k 0).terms)
    (hY : ∀ k, k < n → eval v (Y.getD k 0) = bit (y.getLsbD k) ∧ Proper (Y.getD k 0).terms)
    (h : ∀ q ∈ (product X Y cells).1, eval v q = 0) :
    (product X Y cells).2.1.length = 2 * n ∧
      (∀ q ∈ (product X Y cells).2.1, q ∈ cells) ∧
      (∃ pp0 sums carries, SchoolbookHolds x y pp0 sums carries
        (fun k => eval v ((product X Y cells).2.1.getD k 0))) ∧
      (product X Y cells).2.2 = cells.drop (n + ((List.range (n - 2)).map (n + · + 2)).sum +
        ((List.range (n - 1)).map (n + · + 2)).sum + 2 * n) := by
  set W1 : List ℕ := (List.range (n - 2)).map (n + · + 2) with hW1
  set W2 : List ℕ := (List.range (n - 1)).map (n + · + 2) with hW2
  have h1 : W1.sum ≤ (cells.drop n).length := by rw [List.length_drop]; omega
  obtain ⟨_, _, hr1⟩ := splits_spec W1 (cells.drop n) h1
  have h2 : W2.sum ≤ (splits W1 (cells.drop n)).2.length := by
    rw [hr1, List.length_drop, List.length_drop]; omega
  obtain ⟨_, _, hr2⟩ := splits_spec W2 (splits W1 (cells.drop n)).2 h2
  set sums := (splits W1 (cells.drop n)).1
  set carries := (splits W2 (splits W1 (cells.drop n)).2).1
  set full := ((splits W2 (splits W1 (cells.drop n)).2).2).take (2 * n) with hfull
  set pp0 := cells.take n
  have lf : full.length = 2 * n := by
    rw [hfull, List.length_take, hr2, hr1, List.length_drop, List.length_drop, List.length_drop]
    omega
  have lp : pp0.length = n := by rw [List.length_take]; omega
  have ls : ∀ i, i < n - 2 → (sums.getD i []).length = n + i + 2 := fun i hi => by
    have := (splits_part h1 i).1 (by simp [hW1]; omega)
    simpa [hW1, getElem!_pos, hi] using this
  have mem_full : ∀ q ∈ full, q ∈ cells := fun q hq => by
    rw [hfull, hr2, hr1] at hq
    exact List.mem_of_mem_drop (List.mem_of_mem_drop (List.mem_of_mem_drop
      (List.mem_of_mem_take hq)))
  have pp : ∀ k, Proper (pp0.getD k 0).terms :=
    proper_getD fun q hq => pcs q (List.mem_of_mem_take hq)
  have pf : ∀ k, Proper (full.getD k 0).terms := proper_getD fun q hq => pcs q (mem_full q hq)
  have ps : ∀ i k, Proper ((sums.getD i []).getD k 0).terms := fun i =>
    proper_getD fun q hq => pcs q (List.mem_of_mem_drop ((splits_part h1 i).2 q hq))
  have pc : ∀ i k, Proper ((carries.getD i []).getD k 0).terms := fun i =>
    proper_getD fun q hq => by
      have hq' := (splits_part h2 i).2 q hq
      rw [hr1] at hq'
      exact pcs q (List.mem_of_mem_drop (List.mem_of_mem_drop hq'))
  simp only [product, lX] at h ⊢
  refine ⟨lf, mem_full, ⟨_, _, _, schoolbook_holds v lX lY lp lf ls hX hY pp pf ps pc h⟩, ?_⟩
  rw [hr2, hr1, List.drop_drop, List.drop_drop, List.drop_drop]
  congr 1
  omega

/-- `*` on words, checked (`mul`, `schoolbook`): where the holds vanish on a row and the operands'
faces hold `x` and `y`, the low half of the product cells holds `x * y`; where the high half's
checks vanish on a row whose gate is on, `*` does not refuse. -/
theorem lower_mul_checked {e : Entry} {s : Site} (he : e.lowering = .mul true) {n : ℕ}
    (hn : n ≤ 256) (hn0 : 0 < n) {x y : BitVec n} (hx : Hold v (s.op 0) (.word n x))
    (hy : Hold v (s.op 1) (.word n y)) (lx : (s.op 0).bits.length = n)
    (ly : (s.op 1).bits.length = n)
    (lc : n + ((List.range (n - 2)).map (n + · + 2)).sum +
      ((List.range (n - 1)).map (n + · + 2)).sum + 2 * n ≤ s.cells.length)
    (pcs : ∀ p ∈ s.cells, Proper p.terms) (holds : ∀ p ∈ (lower e s).holds, eval v p = 0) :
    Hold v (lower e s).out (.word n (x * y)) ∧
      (GateOn v s → (∀ p ∈ (lower e s).checks, eval v p = 0) →
        mulChecked x y = some (x * y)) := by
  have hX : ∀ k, k < n → eval v ((s.op 0).bits.getD k 0) = bit (x.getLsbD k) ∧
      Proper ((s.op 0).bits.getD k 0).terms := fun k hk => bitD_of_ready v hx lx hk
  have hY : ∀ k, k < n → eval v ((s.op 1).bits.getD k 0) = bit (y.getLsbD k) ∧
      Proper ((s.op 1).bits.getD k 0).terms := fun k hk => bitD_of_ready v hy ly hk
  simp only [lower, he, lx] at holds ⊢
  obtain ⟨lf, mem_full, ⟨_, _, _, hH⟩, _⟩ := product_spec v lx ly lc pcs hX hY holds
  set full := (product (s.op 0).bits (s.op 1).bits s.cells).2.1
  have pf : ∀ k, Proper (full.getD k 0).terms := proper_getD fun q hq => pcs q (mem_full q hq)
  have hon := (schoolbook_cells x y _ _ _ _).mp hH
  refine ⟨?_, fun hg hchk => ?_⟩
  · apply hold_give v hn (by rw [List.length_take, lf]; omega)
    intro k hk
    have hk' : k < n := by rw [List.length_take, lf] at hk; omega
    rw [List.getElem_take]
    have hface := schoolbook_face x y _ _ _ _ hon hk'
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some] at hface
    exact ⟨hface, by
      have := pf k
      rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega),
        Option.getD_some] at this⟩
  · refine (schoolbook_check x y _ _ _ _ hon).mp fun k hnk hk => ?_
    have hq : full.getD k 0 ∈ full.drop n := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
      exact List.mem_iff_getElem.mpr ⟨k - n, by rw [List.length_drop]; omega, by
        rw [List.getElem_drop]; congr 1; omega⟩
    exact check_vanishes v hg (pf k) fun p hp =>
      hchk p (List.mem_flatMap.mpr ⟨full.getD k 0, hq, hp⟩)

end Schoolbook

section Stage

/-- One position of `stage`'s fold: the sum cell's root and, below the top, the carry cell's,
over the running sum as it stands, the sum written into its position and the carry handed on. -/
def stageStep (bit : Poly) (place n : ℕ) (carries : List Poly)
    (st : List Poly × List Poly × Option Poly) (e : (Poly × Poly) × ℕ) :
    List Poly × List Poly × Option Poly :=
  match st with
  | (roots, acc, carry) =>
    match e with
    | ((sum, operand), p) =>
      let k := place + p
      let term := bit * operand
      let total := acc.getD k 0 + term
      let total := match carry with
        | some c => total + c
        | none => total
      if k + 1 < n then
        let cell := carries.getD p 0
        (roots ++ [sum + total, cell + carryOut (acc.getD k 0) term carry], acc.set k sum,
          some cell)
      else (roots ++ [sum + total], acc.set k sum, carry)

theorem stage_fold (x : List Poly) (bit : Poly) (place : ℕ) (acc sums carries : List Poly) :
    stage x bit place acc sums carries =
      (((sums.zip x).zipIdx.foldl (stageStep bit place acc.length carries) ([], acc, none)).1,
        ((sums.zip x).zipIdx.foldl (stageStep bit place acc.length carries)
          ([], acc, none)).2.1) := by
  unfold stage
  rfl

/-- `acc` with the sums written from position `place` on, `m` of them. -/
def setRun (acc sums : List Poly) (place m : ℕ) : List Poly :=
  (List.range m).foldl (fun acc p => acc.set (place + p) (sums.getD p 0)) acc

theorem setRun_succ (acc sums : List Poly) (place m : ℕ) :
    setRun acc sums place (m + 1) = (setRun acc sums place m).set (place + m) (sums.getD m 0) := by
  simp [setRun, List.range_succ, List.foldl_append]

theorem length_setRun (acc sums : List Poly) (place m : ℕ) :
    (setRun acc sums place m).length = acc.length := by
  induction m with
  | zero => rfl
  | succ m ih => rw [setRun_succ, List.length_set, ih]

theorem getD_setRun (acc sums : List Poly) (place m k : ℕ) :
    (setRun acc sums place m).getD k 0 =
      if place ≤ k ∧ k < place + m ∧ k < acc.length then sums.getD (k - place) 0
      else acc.getD k 0 := by
  induction m with
  | zero =>
    simp only [setRun, List.range_zero, List.foldl_nil]
    split
    · omega
    · rfl
  | succ m ih =>
    rw [setRun_succ, List.getD_eq_getElem?_getD, List.getElem?_set, length_setRun]
    by_cases hk : place + m = k
    · subst hk
      by_cases hl : place + m < acc.length
      · simp [hl]
      · simp [hl, List.getD_eq_getElem?_getD]
    · simp only [hk, ↓reduceIte]
      rw [← List.getD_eq_getElem?_getD, ih]
      split <;> split <;> first | rfl | omega

/-- The roots `stage` writes at position `p`, over the running sum `acc` as the stage found it:
the sum cell plus the face below it, the partial product and the carry in, and below the top the
carry cell plus the carry out. -/
def stageRoots (x : List Poly) (bit : Poly) (place n : ℕ) (acc sums carries : List Poly) (p : ℕ) :
    List Poly :=
  if place + p + 1 < n then
    [sums.getD p 0 + digit (acc.getD (place + p) 0 + bit * x.getD p 0)
        (chainIn (carries.getD · 0) p),
      carries.getD p 0 + carryOut (acc.getD (place + p) 0) (bit * x.getD p 0)
        (chainIn (carries.getD · 0) p)]
  else
    [sums.getD p 0 + digit (acc.getD (place + p) 0 + bit * x.getD p 0)
      (chainIn (carries.getD · 0) p)]

/-- `stage`'s fold after its first `p` positions: their roots, the running sum with their sums
written, and the carry into position `p`, or into the last once every position has run. -/
theorem stage_prefix (x : List Poly) (bit : Poly) (place : ℕ) (acc sums carries : List Poly)
    (hm : place + (sums.zip x).length = acc.length) {p : ℕ} (hp : p ≤ (sums.zip x).length) :
    ((sums.zip x).zipIdx.take p).foldl (stageStep bit place acc.length carries) ([], acc, none) =
      ((List.range p).flatMap (stageRoots x bit place acc.length acc sums carries),
        setRun acc sums place p,
        chainIn (carries.getD · 0) (min p ((sums.zip x).length - 1))) := by
  induction p with
  | zero => simp [setRun, chainIn]
  | succ p ih =>
    have hp' : p < (sums.zip x).length := by omega
    have hs : p < sums.length := by rw [List.length_zip] at hp'; omega
    have hx : p < x.length := by rw [List.length_zip] at hp'; omega
    have hz : (sums.zip x)[p]? = some (sums[p], x[p]) :=
      List.getElem?_zip_eq_some.mpr ⟨List.getElem?_eq_getElem hs, List.getElem?_eq_getElem hx⟩
    rw [List.take_add_one, List.foldl_append, ih (by omega), List.getElem?_zipIdx, hz]
    simp only [Option.map_some, Option.toList_some, List.foldl_cons, List.foldl_nil, stageStep,
      Nat.zero_add]
    have hread : (setRun acc sums place p).getD (place + p) 0 = acc.getD (place + p) 0 := by
      rw [getD_setRun]
      split
      · omega
      · rfl
    have hcarry : min p ((sums.zip x).length - 1) = p := by omega
    have hsum : sums[p] = sums.getD p 0 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hs, Option.getD_some]
    have hop : x[p] = x.getD p 0 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hx, Option.getD_some]
    rw [hread, hcarry, hsum, hop, List.range_succ, List.flatMap_append, List.flatMap_singleton,
      setRun_succ]
    have hdigit : (match chainIn (carries.getD · 0) p with
        | some c => acc.getD (place + p) 0 + bit * x.getD p 0 + c
        | none => acc.getD (place + p) 0 + bit * x.getD p 0) =
        digit (acc.getD (place + p) 0 + bit * x.getD p 0) (chainIn (carries.getD · 0) p) := by
      cases chainIn (carries.getD · 0) p <;> rfl
    by_cases htop : place + p + 1 < acc.length
    · simp only [htop, ↓reduceIte, stageRoots, hdigit]
      refine Prod.ext rfl (Prod.ext rfl ?_)
      show some (carries.getD p 0) = chainIn (carries.getD · 0) (min (p + 1) _)
      rw [show min (p + 1) ((sums.zip x).length - 1) = p + 1 by omega]
      rfl
    · simp only [htop, ↓reduceIte, stageRoots, hdigit]
      refine Prod.ext rfl (Prod.ext rfl ?_)
      show chainIn (carries.getD · 0) p = chainIn (carries.getD · 0) (min (p + 1) _)
      rw [show min (p + 1) ((sums.zip x).length - 1) = p by omega]

/-- `stage` position by position: every position's roots over the running sum as the stage found
it, and the running sum with the stage's sums written from `place` on. -/
theorem stage_eq (x : List Poly) (bit : Poly) (place : ℕ) (acc sums carries : List Poly)
    (hm : place + (sums.zip x).length = acc.length) :
    stage x bit place acc sums carries =
      ((List.range (sums.zip x).length).flatMap
          (stageRoots x bit place acc.length acc sums carries),
        setRun acc sums place (sums.zip x).length) := by
  have h := stage_prefix x bit place acc sums carries hm (p := (sums.zip x).length) le_rfl
  rw [List.take_of_length_le (by rw [List.length_zipIdx])] at h
  rw [stage_fold, h]

end Stage

section Truncated

/-- One place of `lower`'s `truncated` fold: below the top, a stage over the next cells; at the
top, y_(n-1)·x₀ added into the last position. -/
def truncStep (xs ys : List Poly) (n : ℕ) (st : List Poly × List Poly × List Poly) (i : ℕ) :
    List Poly × List Poly × List Poly :=
  match st with
  | (holds, acc, rest) =>
    let place := i + 1
    if place + 1 < n then
      let sums := rest.take (n - place)
      let carries := (rest.drop (n - place)).take (n - place - 1)
      let (roots, acc) := stage xs (ys.getD place 0) place acc sums carries
      (holds ++ roots, acc, (rest.drop (n - place)).drop (n - place - 1))
    else
      (holds, acc.set place (acc.getD place 0 + ys.getD place 0 * xs.getD 0 0), rest)

/-- Wrapping `*%` as `lower` writes it: the first partial product's holds, then the fold over
places, its roots the holds and its running sum the result's bits. -/
theorem lower_truncated (e : Entry) (s : Site) (he : e.lowering = .mul false) :
    lower e s =
      { holds := ((List.range ((s.op 0).bits.length - 1)).foldl
            (truncStep (s.op 0).bits (s.op 1).bits (s.op 0).bits.length)
            (((s.cells.take (s.op 0).bits.length).zip (s.op 0).bits).map
                (fun (c, a) => c + (s.op 1).bits.getD 0 0 * a),
              s.cells.take (s.op 0).bits.length, s.cells.drop (s.op 0).bits.length)).1
        checks := []
        out := s.give ((List.range ((s.op 0).bits.length - 1)).foldl
            (truncStep (s.op 0).bits (s.op 1).bits (s.op 0).bits.length)
            (((s.cells.take (s.op 0).bits.length).zip (s.op 0).bits).map
                (fun (c, a) => c + (s.op 1).bits.getD 0 0 * a),
              s.cells.take (s.op 0).bits.length, s.cells.drop (s.op 0).bits.length)).2.1 } := by
  simp only [lower, he]
  rfl

/-- The cells stage `t + 1` of `truncated` takes, its sums then its carries. -/
def stageCells (n t : ℕ) : ℕ := (n - (t + 1)) + (n - (t + 1) - 1)

/-- The cells left once the first partial product's and stages 1 to `i`'s are taken. -/
def restAt (cells : List Poly) (n : ℕ) : ℕ → List Poly
  | 0 => cells.drop n
  | i + 1 => ((restAt cells n i).drop (n - (i + 1))).drop (n - (i + 1) - 1)

/-- Stage `s`'s sum cells. -/
def sumsAt (cells : List Poly) (n s : ℕ) : List Poly := (restAt cells n (s - 1)).take (n - s)

/-- Stage `s`'s carry cells. -/
def carriesAt (cells : List Poly) (n s : ℕ) : List Poly :=
  ((restAt cells n (s - 1)).drop (n - s)).take (n - s - 1)

/-- The running sum after stage `i`. -/
def accAt (cells : List Poly) (n : ℕ) : ℕ → List Poly
  | 0 => cells.take n
  | i + 1 => setRun (accAt cells n i) (sumsAt cells n (i + 1)) (i + 1) (n - (i + 1))

/-- The holds after stage `i`: the first partial product's, then each stage's. -/
def holdsAt (xs ys cells : List Poly) (n : ℕ) : ℕ → List Poly
  | 0 => ((cells.take n).zip xs).map (fun (c, a) => c + ys.getD 0 0 * a)
  | i + 1 => holdsAt xs ys cells n i ++ (List.range (n - (i + 1))).flatMap
      (stageRoots xs (ys.getD (i + 1) 0) (i + 1) n (accAt cells n i) (sumsAt cells n (i + 1))
        (carriesAt cells n (i + 1)))

theorem restAt_eq (cells : List Poly) (n i : ℕ) :
    restAt cells n i = (cells.drop n).drop ((List.range i).map (stageCells n)).sum := by
  induction i with
  | zero => simp [restAt]
  | succ i ih =>
    rw [restAt, ih, List.drop_drop, List.drop_drop, List.range_succ, List.map_append,
      List.sum_append]
    simp [stageCells]

theorem sum_range_le (f : ℕ → ℕ) {i j : ℕ} (h : i ≤ j) :
    ((List.range i).map f).sum ≤ ((List.range j).map f).sum := by
  induction j with
  | zero => rw [Nat.le_zero.mp h]
  | succ j ih =>
    rcases Nat.lt_or_ge i (j + 1) with hlt | hge
    · rw [List.range_succ, List.map_append, List.sum_append]
      have := ih (by omega)
      omega
    · rw [show i = j + 1 by omega]

theorem length_accAt {cells : List Poly} {n : ℕ} (hn : n ≤ cells.length) (i : ℕ) :
    (accAt cells n i).length = n := by
  induction i with
  | zero => simp [accAt]; omega
  | succ i ih => rw [accAt, length_setRun, ih]

theorem holdsAt_mono {xs ys cells : List Poly} {n i j : ℕ} (hij : i ≤ j) {q : Poly}
    (hq : q ∈ holdsAt xs ys cells n i) : q ∈ holdsAt xs ys cells n j := by
  induction j with
  | zero =>
    rw [Nat.le_zero.mp hij] at hq
    exact hq
  | succ j ih =>
    rcases Nat.lt_or_ge i (j + 1) with h | h
    · exact List.mem_append_left _ (ih (by omega))
    · rw [show i = j + 1 by omega] at hq
      exact hq

/-- The fold over the places below the top, stage by stage: after `i` stages, their holds, the
running sum and the cells left. -/
theorem truncated_prefix {xs ys cells : List Poly} {n : ℕ} (lx : xs.length = n)
    (hn : n ≤ cells.length)
    (hcells : ((List.range (n - 2)).map (stageCells n)).sum ≤ (cells.drop n).length)
    {i : ℕ} (hi : i ≤ n - 2) :
    (List.range i).foldl (truncStep xs ys n)
        (holdsAt xs ys cells n 0, cells.take n, cells.drop n) =
      (holdsAt xs ys cells n i, accAt cells n i, restAt cells n i) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [List.range_succ, List.foldl_append, ih (by omega), List.foldl_cons, List.foldl_nil]
    have hlt : i + 1 + 1 < n := by omega
    have hrest : n - (i + 1) + (n - (i + 1) - 1) ≤ (restAt cells n i).length := by
      rw [restAt_eq, List.length_drop]
      have h₁ := sum_range_le (stageCells n) (show i + 1 ≤ n - 2 by omega)
      rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton,
        List.sum_singleton] at h₁
      have hc : stageCells n i = n - (i + 1) + (n - (i + 1) - 1) := rfl
      omega
    have hsl : ((restAt cells n i).take (n - (i + 1))).length = n - (i + 1) := by
      rw [List.length_take]; omega
    have hzip : (((restAt cells n i).take (n - (i + 1))).zip xs).length = n - (i + 1) := by
      rw [List.length_zip, hsl, lx]; omega
    have hm : (i + 1) + (((restAt cells n i).take (n - (i + 1))).zip xs).length =
        (accAt cells n i).length := by
      rw [hzip, length_accAt hn]; omega
    simp only [truncStep, hlt, ↓reduceIte]
    rw [stage_eq xs (ys.getD (i + 1) 0) (i + 1) (accAt cells n i) _ _ hm, hzip,
      length_accAt hn]
    rfl

variable (v : ℕ → GF256)

/-- Every entry of the running sum is a cell, and in normal form. -/
theorem proper_accAt {cells : List Poly} {n : ℕ} (pcs : ∀ p ∈ cells, Proper p.terms) (i k : ℕ) :
    Proper ((accAt cells n i).getD k 0).terms := by
  induction i generalizing k with
  | zero => exact proper_getD (fun q hq => pcs q (List.mem_of_mem_take hq)) k
  | succ i ih =>
    rw [accAt, getD_setRun]
    split
    · refine proper_getD (fun q hq => pcs q ?_) _
      rw [sumsAt, restAt_eq] at hq
      exact List.mem_of_mem_drop (List.mem_of_mem_drop (List.mem_of_mem_take hq))
    · exact ih k

/-- The running sum after stage `i`, read on a row, is `Heka.Prim.Mul`'s `truncatedAcc` over the
cells' values. -/
theorem eval_accAt {cells : List Poly} {n : ℕ} (hn : n ≤ cells.length) (i : ℕ) {k : ℕ}
    (hk : k < n) :
    eval v ((accAt cells n i).getD k 0) =
      truncatedAcc (fun k => eval v ((cells.take n).getD k 0))
        (fun s p => eval v ((sumsAt cells n s).getD p 0)) i k := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [accAt, getD_setRun, length_accAt hn, truncatedAcc]
    by_cases hik : i + 1 ≤ k
    · rw [ite_eq_left ⟨hik, by omega, hk⟩, ite_eq_left hik]
    · rw [ite_eq_right (fun h => hik h.1), ite_eq_right hik, ih]

/-- Wrapping `*%` on words (`mul`, `truncated`): where the holds vanish on a row and the operands'
faces hold `x` and `y`, the result's faces hold `x * y`. -/
theorem lower_mul_wrapping {e : Entry} {s : Site} (he : e.lowering = .mul false) {n : ℕ}
    (hn : n ≤ 256) (hn0 : 0 < n) {x y : BitVec n} (hx : Hold v (s.op 0) (.word n x))
    (hy : Hold v (s.op 1) (.word n y)) (lx : (s.op 0).bits.length = n)
    (ly : (s.op 1).bits.length = n) (hcn : n ≤ s.cells.length)
    (hcells : ((List.range (n - 2)).map (stageCells n)).sum ≤ (s.cells.drop n).length)
    (pcs : ∀ p ∈ s.cells, Proper p.terms) (holds : ∀ p ∈ (lower e s).holds, eval v p = 0) :
    Hold v (lower e s).out (.word n (x * y)) := by
  rw [lower_truncated e s he] at holds ⊢
  set X := (s.op 0).bits
  set Y := (s.op 1).bits
  set cells := s.cells
  simp only [lx] at holds ⊢
  have hX : ∀ k, k < n → eval v (X.getD k 0) = bit (x.getLsbD k) ∧ Proper (X.getD k 0).terms :=
    fun k hk => bitD_of_ready v hx lx hk
  have hY : ∀ k, k < n → eval v (Y.getD k 0) = bit (y.getLsbD k) ∧ Proper (Y.getD k 0).terms :=
    fun k hk => bitD_of_ready v hy ly hk
  set pp0F : ℕ → GF256 := fun k => eval v ((cells.take n).getD k 0)
  set sumsF : ℕ → ℕ → GF256 := fun t p => eval v ((sumsAt cells n t).getD p 0)
  set carriesF : ℕ → ℕ → GF256 := fun t p => eval v ((carriesAt cells n t).getD p 0)
  have pc : ∀ t k, Proper ((carriesAt cells n t).getD k 0).terms := fun t =>
    proper_getD fun q hq => pcs q (by
      rw [carriesAt, restAt_eq] at hq
      exact List.mem_of_mem_drop (List.mem_of_mem_drop (List.mem_of_mem_drop
        (List.mem_of_mem_take hq))))
  have hfinal := truncated_prefix (ys := Y) lx hcn hcells (i := n - 2) le_rfl
  set accF : List Poly := if 2 ≤ n then (accAt cells n (n - 2)).set (n - 1)
      ((accAt cells n (n - 2)).getD (n - 1) 0 + Y.getD (n - 1) 0 * X.getD 0 0)
    else cells.take n with haccF
  have hfold : (List.range (n - 1)).foldl (truncStep X Y n)
      (((cells.take n).zip X).map (fun (c, a) => c + Y.getD 0 0 * a), cells.take n,
        cells.drop n) =
      (holdsAt X Y cells n (n - 2), accF,
        if 2 ≤ n then restAt cells n (n - 2) else cells.drop n) := by
    have hinit : ((cells.take n).zip X).map (fun (c, a) => c + Y.getD 0 0 * a) =
        holdsAt X Y cells n 0 := rfl
    rw [hinit]
    by_cases h2 : 2 ≤ n
    · simp only [haccF, h2, ↓reduceIte]
      rw [show n - 1 = (n - 2) + 1 by omega, List.range_succ, List.foldl_append, hfinal]
      simp only [List.foldl_cons, List.foldl_nil, truncStep]
      rw [ite_eq_right (by omega : ¬(n - 2 + 1 + 1 < n)), show n - 2 + 1 = n - 1 by omega]
    · simp only [haccF, h2, ↓reduceIte]
      rw [show n - 1 = 0 by omega, show n - 2 = 0 by omega]
      rfl
  rw [hfold] at holds ⊢
  have hholds : ∀ q ∈ holdsAt X Y cells n (n - 2), eval v q = 0 := holds
  have hTH : TruncatedHolds x y pp0F sumsF carriesF := by
    refine ⟨fun k hk => ?_, fun t ht1 htn => ⟨fun p hp => ?_, fun p hp => ?_⟩⟩
    · have hmem : (cells.take n).getD k 0 + Y.getD 0 0 * X.getD k 0 ∈
          holdsAt X Y cells n 0 := by
        simp only [holdsAt, List.mem_map]
        refine ⟨((cells.take n).getD k 0, X.getD k 0), ?_, rfl⟩
        have hkt : k < (cells.take n).length := by rw [List.length_take]; omega
        rw [List.mem_iff_getElem]
        refine ⟨k, by rw [List.length_zip, List.length_take, lx]; omega, ?_⟩
        rw [List.getElem_zip]
        simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hkt,
          List.getElem?_eq_getElem (lx ▸ hk), Option.getD_some]
      have h₀ := hholds _ (holdsAt_mono (Nat.zero_le _) hmem)
      have pp : Proper ((cells.take n).getD k 0).terms :=
        proper_getD (fun q hq => pcs q (List.mem_of_mem_take hq)) k
      obtain ⟨em, pm⟩ := mul_eval v (hY 0 hn0).2 (hX k hk).2
      rw [(add_eval v pp pm).1, em, (hY 0 hn0).1, (hX k hk).1] at h₀
      exact h₀
    · have hmem : stageRoots X (Y.getD t 0) t n (accAt cells n (t - 1)) (sumsAt cells n t)
          (carriesAt cells n t) p ⊆ holdsAt X Y cells n (n - 2) := by
        intro q hq
        apply holdsAt_mono (i := t) (by omega)
        rw [show t = (t - 1) + 1 by omega, holdsAt]
        refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨p, ?_, ?_⟩)
        · rw [List.mem_range]; omega
        · rw [show t - 1 + 1 = t by omega]; exact hq
      have hsum : (sumsAt cells n t).getD p 0 + digit ((accAt cells n (t - 1)).getD (t + p) 0 +
          Y.getD t 0 * X.getD p 0) (chainIn ((carriesAt cells n t).getD · 0) p) ∈
          stageRoots X (Y.getD t 0) t n (accAt cells n (t - 1)) (sumsAt cells n t)
            (carriesAt cells n t) p := by
        unfold stageRoots
        split <;> simp
      have h₀ := hholds _ (hmem hsum)
      have ps : Proper ((sumsAt cells n t).getD p 0).terms :=
        proper_getD (fun q hq => pcs q (by
          rw [sumsAt, restAt_eq] at hq
          exact List.mem_of_mem_drop (List.mem_of_mem_drop (List.mem_of_mem_take hq)))) p
      obtain ⟨em, pm⟩ := mul_eval v (hY t (by omega)).2 (hX p (by omega)).2
      obtain ⟨ea, pa⟩ := add_eval v (proper_accAt pcs (t - 1) (t + p)) pm
      obtain ⟨ed, pd⟩ := eval_digit v (chainIn ((carriesAt cells n t).getD · 0) p) pa
        (proper_chainIn (pc t) p)
      rw [(add_eval v ps pd).1, ed, ea, em, (hY t (by omega)).1, (hX p (by omega)).1,
        eval_accAt v hcn (t - 1) (by omega), map_chainIn] at h₀
      exact h₀
    · have hmem : stageRoots X (Y.getD t 0) t n (accAt cells n (t - 1)) (sumsAt cells n t)
          (carriesAt cells n t) p ⊆ holdsAt X Y cells n (n - 2) := by
        intro q hq
        apply holdsAt_mono (i := t) (by omega)
        rw [show t = (t - 1) + 1 by omega, holdsAt]
        refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨p, ?_, ?_⟩)
        · rw [List.mem_range]; omega
        · rw [show t - 1 + 1 = t by omega]; exact hq
      have hcarry : (carriesAt cells n t).getD p 0 + carryOut ((accAt cells n (t - 1)).getD
          (t + p) 0) (Y.getD t 0 * X.getD p 0) (chainIn ((carriesAt cells n t).getD · 0) p) ∈
          stageRoots X (Y.getD t 0) t n (accAt cells n (t - 1)) (sumsAt cells n t)
            (carriesAt cells n t) p := by
        unfold stageRoots
        rw [ite_eq_left (by omega)]
        simp
      have h₀ := hholds _ (hmem hcarry)
      obtain ⟨em, pm⟩ := mul_eval v (hY t (by omega)).2 (hX p (by omega)).2
      obtain ⟨ec, pcarry⟩ := eval_carryOut v (chainIn ((carriesAt cells n t).getD · 0) p)
        (proper_accAt pcs (t - 1) (t + p)) pm (proper_chainIn (pc t) p)
      rw [(add_eval v (pc t p) pcarry).1, ec, em, (hY t (by omega)).1, (hX p (by omega)).1,
        eval_accAt v hcn (t - 1) (by omega), map_chainIn] at h₀
      exact h₀
  have hon := (truncated_cells x y pp0F sumsF carriesF).mp hTH
  by_cases h2 : 2 ≤ n
  · have hacc : accF = (accAt cells n (n - 2)).set (n - 1)
        ((accAt cells n (n - 2)).getD (n - 1) 0 + Y.getD (n - 1) 0 * X.getD 0 0) := by
      rw [haccF, ite_eq_left h2]
    rw [hacc]
    apply hold_give v hn (by simp [length_accAt hcn])
    intro k hk
    have hkn : k < n := by simpa [length_accAt hcn] using hk
    have hface := truncated_face x y pp0F sumsF carriesF hon hkn
    by_cases htop : k + 1 = n
    · have hkd : k = n - 1 := by omega
      subst hkd
      simp only [List.getElem_set_self]
      have pa := proper_accAt (n := n) pcs (n - 2) (n - 1)
      obtain ⟨em, pm⟩ := mul_eval v (hY (n - 1) (by omega)).2 (hX 0 hn0).2
      obtain ⟨ea, pa'⟩ := add_eval v pa pm
      refine ⟨?_, pa'⟩
      rw [ea, em, (hY (n - 1) (by omega)).1, (hX 0 hn0).1, eval_accAt v hcn (n - 2) hkn,
        ← hface, truncatedFace, ite_eq_left ⟨h2, htop⟩]
    · rw [List.getElem_set_ne (by omega)]
      have hpa := proper_accAt (n := n) pcs (n - 2) k
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [length_accAt hcn]; omega),
        Option.getD_some] at hpa
      refine ⟨?_, hpa⟩
      have e := eval_accAt v hcn (n - 2) hkn
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [length_accAt hcn]; omega),
        Option.getD_some] at e
      rw [e, ← hface, truncatedFace, ite_eq_right (fun h => htop h.2)]
  · have hacc : accF = cells.take n := by rw [haccF, ite_eq_right h2]
    rw [hacc]
    apply hold_give v hn (by simp; omega)
    intro k hk
    have hkn : k < n := by simp at hk; omega
    have hface := truncated_face x y pp0F sumsF carriesF hon hkn
    have hkt : k < (cells.take n).length := by simp; omega
    have pp := proper_getD (fun q hq => pcs q (List.mem_of_mem_take hq)) (l := cells.take n) k
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hkt, Option.getD_some] at pp
    refine ⟨?_, pp⟩
    have e : eval v (cells.take n)[k] = pp0F k := by
      simp only [pp0F, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hkt, Option.getD_some]
    rw [e, ← hface, truncatedFace, ite_eq_right (fun h => h2 h.1), show n - 2 = 0 by omega]
    rfl

end Truncated

end Heka.Sound
