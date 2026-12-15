-- SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
-- SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
-- SPDX-License-Identifier: MIT OR Apache-2.0

module

public import Heka.Prim.Chain
public import Heka.Sound.Lower.Linear

/-!
# The chain lowerings, on a row

The node step of `+`, `-`, unary `-`, `<` with its turns, `max` and `min` needs the trace to hold
the value G's run computes. These lowerings commit one cell below each position of their operands'
width but the top, and hold each cell to the carry or the borrow out of its position
(`defineChain`). `Heka.Prim.Chain` proves what those holds pin and what the faces built over them
are. Read on a row, each hold is the theorem's root over the cells' values there
(`defineChain_roots`). The packed word is the operands' faces plus the packed cells
(`eval_chainWord`), each digit is the theorem's digit (`eval_digit_at`), and the top atom is the
carry or borrow out of the top position (`eval_topChain`).

The bridges follow. Where the holds vanish on a row and the operands' faces hold their values, the
result's faces hold the value. Where a checked operation's check vanishes on a row whose gate is
set (`GateOn`), the operation does not refuse.
-/

@[expose] public section

namespace Heka.Sound

open Statement Hekate Heka.Check

variable (v : ℕ → GF256)

section Gates

/-- The row stands where a lowering's checks are on: on every row, or on a row where its gate's
control bit is set. -/
def GateOn (s : Site) : Prop :=
  match s.gating with
  | .always => True
  | .never => False
  | .bit g => eval v g = 1 ∧ Proper g.terms

/-- On a row where its gate is on, a check vanishes only where its expression does. -/
theorem check_vanishes {s : Site} {x : Poly} (hg : GateOn v s) (hx : Proper x.terms)
    (h : ∀ p ∈ s.check x, eval v p = 0) : eval v x = 0 := by
  cases hs : s.gating with
  | always =>
    simp only [Site.check, hs] at h
    exact h x (List.mem_singleton_self x)
  | never => simp [GateOn, hs] at hg
  | bit g =>
    simp only [GateOn, hs] at hg
    simp only [Site.check, hs] at h
    have h₀ := h _ (List.mem_singleton_self _)
    rw [(mul_eval v hg.2 hx).1, hg.1, one_mul] at h₀
    exact h₀

end Gates

section Chains

theorem proper_getD {l : List Poly} (h : ∀ p ∈ l, Proper p.terms) (k : ℕ) :
    Proper (l.getD k 0).terms := by
  rw [List.getD_eq_getElem?_getD]
  cases hk : l[k]? with
  | none => exact fun _ hm => by cases hm
  | some p => exact h p (List.mem_of_getElem? hk)

theorem eval_chainStep (borrow : Bool) {x y : Poly} (c : Option Poly) (hx : Proper x.terms)
    (hy : Proper y.terms) (hc : ∀ p ∈ c, Proper p.terms) :
    eval v (chainStep borrow x y c) =
        (if borrow then borrowOut (eval v x) (eval v y) (c.map (eval v))
        else carryOut (eval v x) (eval v y) (c.map (eval v))) ∧
      Proper (chainStep borrow x y c).terms := by
  cases borrow
  · exact eval_carryOut v c hx hy hc
  · exact eval_borrowOut v c hx hy hc

/-- Hold `k` of `defineChain`, read on a row: the cell's value plus the carry or the borrow out of
its position over the operands' bit faces and the cells' values. -/
theorem defineChain_roots {xs ys cells : List Poly} {borrow : Bool}
    (pxs : ∀ p ∈ xs, Proper p.terms) (pys : ∀ p ∈ ys, Proper p.terms)
    (pcs : ∀ p ∈ cells, Proper p.terms)
    (h : ∀ p ∈ defineChain xs ys cells borrow, eval v p = 0) {k : ℕ} (hk : k < cells.length) :
    eval v (cells.getD k 0) +
        (if borrow then
          borrowOut (eval v (xs.getD k 0)) (eval v (ys.getD k 0))
            (chainIn (fun j => eval v (cells.getD j 0)) k)
        else
          carryOut (eval v (xs.getD k 0)) (eval v (ys.getD k 0))
            (chainIn (fun j => eval v (cells.getD j 0)) k)) = 0 := by
  have hmem : cells.getD k 0 +
      chainStep borrow (xs.getD k 0) (ys.getD k 0) (chainIn (cells.getD · 0) k) ∈
        defineChain xs ys cells borrow := by
    simp only [defineChain, List.mem_map]
    refine ⟨(cells.getD k 0, k), ?_, rfl⟩
    rw [List.mem_zipIdx_iff_getElem?, List.getElem?_eq_getElem hk, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hk, Option.getD_some]
  have hc : ∀ p ∈ chainIn (cells.getD · 0) k, Proper p.terms :=
    proper_chainIn (proper_getD pcs) k
  obtain ⟨es, ps⟩ := eval_chainStep v borrow (chainIn (cells.getD · 0) k) (proper_getD pxs k)
    (proper_getD pys k) hc
  obtain ⟨e, _⟩ := add_eval v (proper_getD pcs k) ps
  have h₀ := h _ hmem
  rw [e, es, map_chainIn] at h₀
  exact h₀

theorem packedCells_congr {m : ℕ} {f g : ℕ → GF256} (h : ∀ j, j < m → f j = g j) :
    packedCells m f = packedCells m g := by
  induction m with
  | zero => rfl
  | succ m ih => rw [packedCells, packedCells, ih (fun j hj => h j (by omega)), h m (by omega)]

/-- `chainWord`'s packed word, read on a row: the words' faces plus each cell weighed by the place
above its own. -/
theorem eval_chainWord {words cells : List Poly} (pws : ∀ p ∈ words, Proper p.terms)
    (pcs : ∀ p ∈ cells, Proper p.terms) (hlen : cells.length < 256) :
    eval v (chainWord words cells) =
        (words.map (eval v)).sum + packedCells cells.length (fun j => eval v (cells.getD j 0)) ∧
      Proper (chainWord words cells).terms := by
  have hscaled : ∀ p ∈ cells.zipIdx.map (fun (c, k) => Poly.scale (2 ^ (k + 1)) c),
      Proper p.terms := by
    intro p hp
    simp only [List.mem_map] at hp
    obtain ⟨⟨c, k⟩, hck, rfl⟩ := hp
    have hk := (List.mem_zipIdx_iff_getElem?.mp hck)
    have hkl : k < cells.length := by
      by_contra hge
      rw [List.getElem?_eq_none (by omega)] at hk
      cases hk
    exact (scale_eval v (two_pow_lt_width (by omega)) (pcs c (List.mem_of_getElem? hk))).2
  obtain ⟨e, p⟩ := foldl_add_eval v (words ++ cells.zipIdx.map fun (c, k) =>
    Poly.scale (2 ^ (k + 1)) c) 0 (eval_zero v).2 (by
      intro q hq
      rcases List.mem_append.mp hq with hq | hq
      · exact pws q hq
      · exact hscaled q hq)
  refine ⟨?_, p⟩
  rw [chainWord, e, (eval_zero v).1, zero_add, List.map_append, List.sum_append]
  congr 1
  clear e p hscaled
  induction cells using List.reverseRecOn with
  | nil => simp [packedCells]
  | append_singleton l x ih =>
    rw [List.length_append, List.length_singleton] at hlen
    have hl : l.length < 256 := by omega
    have hx : Proper x.terms := pcs x (by simp)
    rw [List.zipIdx_append, List.map_append, List.map_append, List.sum_append,
      ih (fun p hp => pcs p (List.mem_append_left _ hp)) hl, List.length_append,
      List.length_singleton, packedCells]
    congr 1
    · apply packedCells_congr
      intro j hj
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left hj]
    · simp only [List.zipIdx_singleton, List.map_singleton, List.sum_singleton, zero_add]
      rw [(scale_eval v (two_pow_lt_width (by omega)) hx).1, coef_two_pow]
      simp [List.getD_eq_getElem?_getD]

/-- The last cell, read on a row, is what comes into
the top position of a chain one cell short of its width. -/
theorem getLast?_chainIn {cells : List Poly} {m : ℕ} (hlen : cells.length = m) :
    cells.getLast?.map (eval v) = chainIn (fun j => eval v (cells.getD j 0)) m := by
  cases m with
  | zero =>
    rw [List.length_eq_zero_iff] at hlen
    subst hlen
    rfl
  | succ j =>
    rw [List.getLast?_eq_getElem?, hlen, Nat.add_sub_cancel,
      List.getElem?_eq_getElem (by omega), Option.map_some]
    simp only [chainIn, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : j <
      cells.length), Option.getD_some]

/-- `topChain`, read on a row: the carry or the borrow
out of the top position of the operands' `n` bits. -/
theorem eval_topChain {xs ys cells : List Poly} {borrow : Bool} {n : ℕ}
    (ly : ys.length = n) (lc : cells.length = n - 1) (pxs : ∀ p ∈ xs, Proper p.terms)
    (pys : ∀ p ∈ ys, Proper p.terms) (pcs : ∀ p ∈ cells, Proper p.terms) :
    eval v (topChain xs ys cells borrow) =
        (if borrow then
          borrowOut (eval v (xs.getD (n - 1) 0)) (eval v (ys.getD (n - 1) 0))
            (chainIn (fun j => eval v (cells.getD j 0)) (n - 1))
        else
          carryOut (eval v (xs.getD (n - 1) 0)) (eval v (ys.getD (n - 1) 0))
            (chainIn (fun j => eval v (cells.getD j 0)) (n - 1))) ∧
      Proper (topChain xs ys cells borrow).terms := by
  have hlast : ∀ p ∈ cells.getLast?, Proper p.terms := fun p hp =>
    pcs p (List.mem_of_getLast? hp)
  obtain ⟨e, p⟩ := eval_chainStep v borrow cells.getLast? (proper_getD pxs (ys.length - 1))
    (proper_getD pys (ys.length - 1)) hlast
  refine ⟨?_, p⟩
  rw [topChain, e, ly, getLast?_chainIn v lc]

/-- `+` and `+%` on words (`add`): where the holds vanish on a row and the operands' faces hold
`a` and `b`, the result's faces hold `a + b`; checked, where its check vanishes on a row its gate
is on, `+` does not refuse. -/
theorem lower_add {e : Entry} {s : Site} {checked : Bool} (he : e.lowering = .add checked) {n : ℕ}
    (hn : n ≤ 256) (hn0 : 0 < n) {a b : BitVec n} (hx : Hold v (s.op 0) (.word n a))
    (hy : Hold v (s.op 1) (.word n b)) (lx : (s.op 0).bits.length = n)
    (ly : (s.op 1).bits.length = n) (lc : s.cells.length = n - 1)
    (pcs : ∀ p ∈ s.cells, Proper p.terms) (holds : ∀ p ∈ (lower e s).holds, eval v p = 0) :
    Hold v (lower e s).out (.word n (a + b)) ∧
      (checked = true → GateOn v s → (∀ p ∈ (lower e s).checks, eval v p = 0) →
        addChecked a b = some (a + b)) := by
  have pxs : ∀ p ∈ (s.op 0).bits, Proper p.terms := hx.2.1
  have pys : ∀ p ∈ (s.op 1).bits, Proper p.terms := hy.2.1
  simp only [lower, he] at holds ⊢
  set c : ℕ → GF256 := fun j => eval v (s.cells.getD j 0) with hcdef
  have hcells : ∀ k, k + 1 < n → c k = bit (BitVec.carry (k + 1) a b false) := by
    rw [← add_cells a b c]
    intro k hk
    have h₀ := defineChain_roots v pxs pys pcs holds (k := k) (by omega)
    simp only [Bool.false_eq_true, ↓reduceIte] at h₀
    rwa [(bitD_of_ready v hx lx (by omega)).1, (bitD_of_ready v hy ly (by omega)).1] at h₀
  refine ⟨?_, ?_⟩
  · apply hold_word
    · intro q hq
      cases hnw : s.needWord with
      | false => simp [hnw] at hq
      | true =>
        simp only [hnw, ↓reduceIte, Option.mem_def, Option.some.injEq] at hq
        subst hq
        obtain ⟨ex, px⟩ := word_of_ready v hx hn hn0 (.inr lx)
        obtain ⟨ey, py⟩ := word_of_ready v hy hn hn0 (.inr ly)
        obtain ⟨ew, pw⟩ := eval_chainWord v (words := [(s.op 0).wordOf, (s.op 1).wordOf])
          (by simp [px, py]) pcs (by omega)
        refine ⟨?_, pw⟩
        rw [ew, lc]
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, ex, ey]
        exact add_word hn a b c hcells
    · cases hnb : s.needBits with
      | false => exact .inl (by simp)
      | true =>
        simp only [↓reduceIte]
        refine .inr ⟨by simp [digits, ly], fun k hk => ?_⟩
        have hk' : k < n := by simpa [digits, ly] using hk
        simp only [digits, List.getElem_map, List.getElem_zipIdx, Option.map_some,
          Option.getD_some, zero_add]
        obtain ⟨ea, pa⟩ := bitD_of_ready v hx lx hk'
        have eb := bit_of_ready v hy (ly ▸ hk')
        obtain ⟨es, ps⟩ := add_eval v pa eb.2
        obtain ⟨ed, pd⟩ := eval_digit v (chainIn (s.cells.getD · 0) k) ps
          (proper_chainIn (proper_getD pcs) k)
        refine ⟨?_, pd⟩
        rw [ed, es, ea, eb.1, map_chainIn]
        exact add_digit a b c hcells hk'
  · intro hchecked hg hchk
    subst hchecked
    simp only [↓reduceIte] at hchk
    obtain ⟨et, pt⟩ := eval_topChain v (borrow := false) ly lc pxs pys pcs
    have h₀ := check_vanishes v hg pt hchk
    rw [et] at h₀
    simp only [Bool.false_eq_true, ↓reduceIte] at h₀
    rw [(bitD_of_ready v hx lx (by omega)).1, (bitD_of_ready v hy ly (by omega)).1,
      add_overflow a b c hcells hn0] at h₀
    exact (add_check a b).mp h₀

/-- The borrows a subtraction's holds pin, read on a row. -/
theorem sub_cells_of {xs ys cells : List Poly} {n : ℕ} {a b : BitVec n}
    (pxs : ∀ p ∈ xs, Proper p.terms) (pys : ∀ p ∈ ys, Proper p.terms)
    (pcs : ∀ p ∈ cells, Proper p.terms) (lc : cells.length = n - 1)
    (ha : ∀ k, k < n → eval v (xs.getD k 0) = bit (a.getLsbD k))
    (hb : ∀ k, k < n → eval v (ys.getD k 0) = bit (b.getLsbD k))
    (holds : ∀ p ∈ defineChain xs ys cells true, eval v p = 0) :
    ∀ k, k + 1 < n → eval v (cells.getD k 0) = bit (Heka.borrow (k + 1) a b) := by
  rw [← sub_cells a b (fun j => eval v (cells.getD j 0))]
  intro k hk
  have h₀ := defineChain_roots v pxs pys pcs holds (k := k) (by omega)
  simp only [↓reduceIte] at h₀
  rwa [ha k (by omega), hb k (by omega)] at h₀

/-- `-` and `-%` on words (`sub`): the result's faces hold `a - b`; checked, where its check
vanishes on a row its gate is on, `-` does not refuse. -/
theorem lower_sub {e : Entry} {s : Site} {checked : Bool} (he : e.lowering = .sub checked) {n : ℕ}
    (hn : n ≤ 256) (hn0 : 0 < n) {a b : BitVec n} (hx : Hold v (s.op 0) (.word n a))
    (hy : Hold v (s.op 1) (.word n b)) (lx : (s.op 0).bits.length = n)
    (ly : (s.op 1).bits.length = n) (lc : s.cells.length = n - 1)
    (pcs : ∀ p ∈ s.cells, Proper p.terms) (holds : ∀ p ∈ (lower e s).holds, eval v p = 0) :
    Hold v (lower e s).out (.word n (a - b)) ∧
      (checked = true → GateOn v s → (∀ p ∈ (lower e s).checks, eval v p = 0) →
        subChecked a b = some (a - b)) := by
  have pxs : ∀ p ∈ (s.op 0).bits, Proper p.terms := hx.2.1
  have pys : ∀ p ∈ (s.op 1).bits, Proper p.terms := hy.2.1
  simp only [lower, he] at holds ⊢
  set c : ℕ → GF256 := fun j => eval v (s.cells.getD j 0) with hcdef
  have hcells : ∀ k, k + 1 < n → c k = bit (Heka.borrow (k + 1) a b) :=
    sub_cells_of v pxs pys pcs lc (fun k hk => (bitD_of_ready v hx lx hk).1)
      (fun k hk => (bitD_of_ready v hy ly hk).1) holds
  refine ⟨?_, ?_⟩
  · apply hold_word
    · intro q hq
      cases hnw : s.needWord with
      | false => simp [hnw] at hq
      | true =>
        simp only [hnw, ↓reduceIte, Option.mem_def, Option.some.injEq] at hq
        subst hq
        obtain ⟨ex, px⟩ := word_of_ready v hx hn hn0 (.inr lx)
        obtain ⟨ey, py⟩ := word_of_ready v hy hn hn0 (.inr ly)
        obtain ⟨ew, pw⟩ := eval_chainWord v (words := [(s.op 0).wordOf, (s.op 1).wordOf])
          (by simp [px, py]) pcs (by omega)
        refine ⟨?_, pw⟩
        rw [ew, lc]
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, ex, ey]
        exact sub_word hn a b c hcells
    · cases hnb : s.needBits with
      | false => exact .inl (by simp)
      | true =>
        simp only [↓reduceIte]
        refine .inr ⟨by simp [digits, ly], fun k hk => ?_⟩
        have hk' : k < n := by simpa [digits, ly] using hk
        simp only [digits, List.getElem_map, List.getElem_zipIdx, Option.map_some,
          Option.getD_some, zero_add]
        obtain ⟨ea, pa⟩ := bitD_of_ready v hx lx hk'
        have eb := bit_of_ready v hy (ly ▸ hk')
        obtain ⟨es, ps⟩ := add_eval v pa eb.2
        obtain ⟨ed, pd⟩ := eval_digit v (chainIn (s.cells.getD · 0) k) ps
          (proper_chainIn (proper_getD pcs) k)
        refine ⟨?_, pd⟩
        rw [ed, es, ea, eb.1, map_chainIn]
        exact sub_digit a b c hcells hk'
  · intro hchecked hg hchk
    subst hchecked
    simp only [↓reduceIte] at hchk
    obtain ⟨et, pt⟩ := eval_topChain v (borrow := true) ly lc pxs pys pcs
    have h₀ := check_vanishes v hg pt hchk
    rw [et] at h₀
    simp only [↓reduceIte] at h₀
    rw [(bitD_of_ready v hx lx (by omega)).1, (bitD_of_ready v hy ly (by omega)).1,
      sub_underflow a b c hcells hn0] at h₀
    exact (sub_check a b).mp h₀

/-- Wrapping unary `-%` on words (`negate`, unchecked): the result's faces hold `0 - x`. -/
theorem lower_negate {e : Entry} {s : Site} (he : e.lowering = .negate false) {n : ℕ}
    (hn : n ≤ 256) (hn0 : 0 < n) {x : BitVec n} (hx : Hold v (s.op 0) (.word n x))
    (lx : (s.op 0).bits.length = n) (lc : s.cells.length = n - 1)
    (pcs : ∀ p ∈ s.cells, Proper p.terms) (holds : ∀ p ∈ (lower e s).holds, eval v p = 0) :
    Hold v (lower e s).out (.word n (0 - x)) := by
  have pxs : ∀ p ∈ (s.op 0).bits, Proper p.terms := hx.2.1
  have pzs : ∀ p ∈ List.replicate (s.op 0).bits.length (0 : Poly), Proper p.terms := by
    intro p hp
    rw [List.eq_of_mem_replicate hp]
    exact (eval_zero v).2
  simp only [lower, he] at holds ⊢
  set c : ℕ → GF256 := fun j => eval v (s.cells.getD j 0) with hcdef
  have hcells : ∀ k, k + 1 < n → c k = bit (Heka.borrow (k + 1) 0 x) := by
    refine sub_cells_of v pzs pxs pcs lc (fun k _ => ?_) (fun k hk => (bitD_of_ready v hx lx hk).1)
      holds
    have hz : (List.replicate (s.op 0).bits.length (0 : Poly)).getD k 0 = 0 := by
      simp only [List.getD_eq_getElem?_getD, List.getElem?_replicate]
      split <;> rfl
    rw [hz, (eval_zero v).1]
    simp [bit]
  apply hold_word
  · intro q hq
    cases hnw : s.needWord with
    | false => simp [hnw] at hq
    | true =>
      simp only [hnw, ↓reduceIte, Option.mem_def, Option.some.injEq] at hq
      subst hq
      obtain ⟨ex, px⟩ := word_of_ready v hx hn hn0 (.inr lx)
      obtain ⟨ew, pw⟩ := eval_chainWord v (words := [(s.op 0).wordOf]) (by simp [px]) pcs
        (by omega)
      refine ⟨?_, pw⟩
      rw [ew, lc]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, ex]
      exact negate_word hn x c hcells
  · cases hnb : s.needBits with
    | false => exact .inl (by simp)
    | true =>
      simp only [↓reduceIte]
      refine .inr ⟨by simp [digits, lx], fun k hk => ?_⟩
      have hk' : k < n := by simpa [digits, lx] using hk
      simp only [digits, List.getElem_map, List.getElem_zipIdx, Option.map_none,
        Option.getD_none, zero_add]
      have ea := bit_of_ready v hx (lx ▸ hk')
      obtain ⟨ed, pd⟩ := eval_digit v (chainIn (s.cells.getD · 0) k) ea.2
        (proper_chainIn (proper_getD pcs) k)
      refine ⟨?_, pd⟩
      rw [ed, ea.1, map_chainIn]
      exact negate_digit x c hcells hk'

/-- Checked unary `-` on words (`negate`, checked): where its check vanishes on a row its gate is
on, the operand is zero and `-` does not refuse; the result's faces are zero, the word `-` gives. -/
theorem lower_negate_checked {e : Entry} {s : Site} (he : e.lowering = .negate true) {n : ℕ}
    (hn : n ≤ 256) (hn0 : 0 < n) (hw : e.width = n) {x : BitVec n}
    (hx : Hold v (s.op 0) (.word n x)) (rx : (s.op 0).word.isSome ∨ (s.op 0).bits.length = n) :
    Hold v (lower e s).out (.word n 0) ∧
      (GateOn v s → (∀ p ∈ (lower e s).checks, eval v p = 0) → negChecked x = some 0) := by
  simp only [lower, he, hw]
  refine ⟨?_, fun hg hchk => ?_⟩
  · apply hold_word
    · intro q hq
      cases hnw : s.needWord with
      | false => simp [hnw] at hq
      | true =>
        simp only [hnw, ↓reduceIte, Option.mem_def, Option.some.injEq] at hq
        subst hq
        exact ⟨(eval_zero v).1.trans (word_zero hn).symm, (eval_zero v).2⟩
    · cases hnb : s.needBits with
      | false => exact .inl (by simp)
      | true =>
        simp only [↓reduceIte]
        refine .inr ⟨by simp, fun k hk => ?_⟩
        simp only [List.getElem_replicate]
        exact ⟨(eval_zero v).1.trans (by simp [bit]), (eval_zero v).2⟩
  · obtain ⟨ex, px⟩ := word_of_ready v hx hn hn0 rx
    have h₀ := check_vanishes v hg px hchk
    rw [ex] at h₀
    exact (negate_check hn x).mp h₀

/-- `giveBit`'s faces of a one-bit result: the bit's face, as the word and as its one bit. -/
theorem hold_giveBit {s : Site} {q : Poly} {β : Bool} (he : eval v q = bit β)
    (hp : Proper q.terms) : Hold v (s.giveBit q) (.ofBool β) := by
  apply hold_word
  · intro p hp'
    simp only [Site.giveBit] at hp'
    split at hp'
    · cases hp'
      exact ⟨by rw [he, word_one, BitVec.getLsbD_ofBool]; simp, hp⟩
    · cases hp'
  · simp only [Site.giveBit]
    split
    · refine .inr ⟨rfl, fun k hk => ?_⟩
      have hk0 : k = 0 := by simpa using hk
      subst hk0
      exact ⟨by rw [List.getElem_cons_zero, he, BitVec.getLsbD_ofBool]; simp, hp⟩
    · exact .inl rfl

/-- `<`, `>`, `>=` and `<=` on words (`below`): the bit of the turned comparison, the borrow out
of the top of the operands' difference, complemented by `flip`. -/
theorem lower_below {e : Entry} {s : Site} {swap flip : Bool} (he : e.lowering = .below swap flip)
    {n : ℕ} (hn0 : 0 < n) {a b : BitVec n} (hx : Hold v (s.op 0) (.word n a))
    (hy : Hold v (s.op 1) (.word n b)) (lx : (s.op 0).bits.length = n)
    (ly : (s.op 1).bits.length = n) (lc : s.cells.length = n - 1)
    (pcs : ∀ p ∈ s.cells, Proper p.terms) (holds : ∀ p ∈ (lower e s).holds, eval v p = 0) :
    Hold v (lower e s).out
      (.ofBool (if flip then (if swap then a else b).ule (if swap then b else a)
        else (if swap then b else a).ult (if swap then a else b))) := by
  have pxs : ∀ p ∈ (s.op 0).bits, Proper p.terms := hx.2.1
  have pys : ∀ p ∈ (s.op 1).bits, Proper p.terms := hy.2.1
  cases swap with
  | false =>
    simp only [lower, he, Bool.false_eq_true, ↓reduceIte] at holds ⊢
    have hcells := sub_cells_of v pxs pys pcs lc (fun k hk => (bitD_of_ready v hx lx hk).1)
      (fun k hk => (bitD_of_ready v hy ly hk).1) holds
    obtain ⟨et, pt⟩ := eval_topChain v (borrow := true) ly lc pxs pys pcs
    simp only [↓reduceIte, (bitD_of_ready v hx lx (by omega : n - 1 < n)).1,
      (bitD_of_ready v hy ly (by omega : n - 1 < n)).1, sub_underflow a b _ hcells hn0] at et
    cases flip with
    | false => exact hold_giveBit v et pt
    | true =>
      simp only [↓reduceIte]
      obtain ⟨e₁, p₁⟩ := add_eval v (eval_one v).2 pt
      exact hold_giveBit v (by rw [e₁, (eval_one v).1, et, below_flip]) p₁
  | true =>
    simp only [lower, he, ↓reduceIte] at holds ⊢
    have hcells := sub_cells_of v pys pxs pcs lc (fun k hk => (bitD_of_ready v hy ly hk).1)
      (fun k hk => (bitD_of_ready v hx lx hk).1) holds
    obtain ⟨et, pt⟩ := eval_topChain v (borrow := true) lx lc pys pxs pcs
    simp only [↓reduceIte, (bitD_of_ready v hy ly (by omega : n - 1 < n)).1,
      (bitD_of_ready v hx lx (by omega : n - 1 < n)).1, sub_underflow b a _ hcells hn0] at et
    cases flip with
    | false => exact hold_giveBit v et pt
    | true =>
      simp only [↓reduceIte]
      obtain ⟨e₁, p₁⟩ := add_eval v (eval_one v).2 pt
      exact hold_giveBit v (by rw [e₁, (eval_one v).1, et, below_flip]) p₁

/-- `max` and `min` on words (`extreme`): the operand the bit
of `a < b` chooses, on the word face and on each bit face. -/
theorem lower_extreme {e : Entry} {s : Site} {greatest : Bool}
    (he : e.lowering = .extreme greatest) {n : ℕ} (hn : n ≤ 256) (hn0 : 0 < n) {a b : BitVec n}
    (hx : Hold v (s.op 0) (.word n a)) (hy : Hold v (s.op 1) (.word n b))
    (lx : (s.op 0).bits.length = n) (ly : (s.op 1).bits.length = n)
    (lc : s.cells.length = n - 1) (pcs : ∀ p ∈ s.cells, Proper p.terms)
    (holds : ∀ p ∈ (lower e s).holds, eval v p = 0) :
    Hold v (lower e s).out (.word n (if greatest then wordMax a b else wordMin a b)) := by
  have pxs : ∀ p ∈ (s.op 0).bits, Proper p.terms := hx.2.1
  have pys : ∀ p ∈ (s.op 1).bits, Proper p.terms := hy.2.1
  simp only [lower, he] at holds ⊢
  have hcells := sub_cells_of v pxs pys pcs lc (fun k hk => (bitD_of_ready v hx lx hk).1)
    (fun k hk => (bitD_of_ready v hy ly hk).1) holds
  obtain ⟨el, pl⟩ := eval_topChain v (borrow := true) ly lc pxs pys pcs
  simp only [↓reduceIte, (bitD_of_ready v hx lx (by omega : n - 1 < n)).1,
    (bitD_of_ready v hy ly (by omega : n - 1 < n)).1, sub_underflow a b _ hcells hn0] at el
  obtain ⟨ex, px⟩ := word_of_ready v hx hn hn0 (.inr lx)
  obtain ⟨ey, py⟩ := word_of_ready v hy hn hn0 (.inr ly)
  cases greatest with
  | true =>
    simp only [↓reduceIte]
    apply hold_word
    · intro q hq
      cases hnw : s.needWord with
      | false => simp [hnw] at hq
      | true =>
        simp only [hnw, ↓reduceIte, Option.mem_def, Option.some.injEq] at hq
        subst hq
        obtain ⟨ec, pc⟩ := eval_choose v pl py px
        exact ⟨by rw [ec, el, ey, ex, select_face, extreme_max], pc⟩
    · cases hnb : s.needBits with
      | false => exact .inl (by simp)
      | true =>
        simp only [↓reduceIte]
        refine .inr ⟨by simp [lx, ly], fun k hk => ?_⟩
        have hk' : k < n := by simpa [lx, ly] using hk
        have ea := bit_of_ready v hx (lx ▸ hk')
        have eb := bit_of_ready v hy (ly ▸ hk')
        simp only [List.getElem_map, List.getElem_zip]
        obtain ⟨ec, pc⟩ := eval_choose v pl eb.2 ea.2
        refine ⟨?_, pc⟩
        rw [ec, el, eb.1, ea.1, select_face]
        exact extreme_max (fun w : BitVec n => (bit (w.getLsbD k) : GF256)) a b
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    apply hold_word
    · intro q hq
      cases hnw : s.needWord with
      | false => simp [hnw] at hq
      | true =>
        simp only [hnw, ↓reduceIte, Option.mem_def, Option.some.injEq] at hq
        subst hq
        obtain ⟨ec, pc⟩ := eval_choose v pl px py
        exact ⟨by rw [ec, el, ex, ey, select_face, extreme_min], pc⟩
    · cases hnb : s.needBits with
      | false => exact .inl (by simp)
      | true =>
        simp only [↓reduceIte]
        refine .inr ⟨by simp [lx, ly], fun k hk => ?_⟩
        have hk' : k < n := by simpa [lx, ly] using hk
        have ea := bit_of_ready v hx (lx ▸ hk')
        have eb := bit_of_ready v hy (ly ▸ hk')
        simp only [List.getElem_map, List.getElem_zip]
        obtain ⟨ec, pc⟩ := eval_choose v pl ea.2 eb.2
        refine ⟨?_, pc⟩
        rw [ec, el, ea.1, eb.1, select_face]
        exact extreme_min (fun w : BitVec n => (bit (w.getLsbD k) : GF256)) a b

end Chains

end Heka.Sound
