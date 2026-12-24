-- SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
-- SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
-- SPDX-License-Identifier: MIT OR Apache-2.0

module

public import Heka.Sound.Held.Columns

/-!
# Gathers on a held seat

A gather picks the element its index names, and its step needs the trace to hold that element. The
index is a node that reads a fixed column with one-hot bits. The gather's faces sum, for each bit,
the bit times the gap from the first element to the element the bit's value names (`select_sum`).
On a row where the bits are each 0 or 1 and at most one is set, the sums are the word and bits of
the element the set bit names, or of the first element where none is set (`gather_word`,
`gather_bit`, `gather_hold`). C commits no node that reads a fixed column, which puts the index's
read on its own row, the gather's, where the bits carry the index's value. This gives the gather
its step (`computes_gather`).
-/

@[expose] public section

namespace Heka.Sound

open Statement Hekate Heka.Check

/-- A list whose entries off place `j` are zero sums to its entry at `j`. -/
theorem sum_single {α : Type} [AddCommMonoid α] {l : List α} {j : ℕ} (hj : j < l.length)
    (hz : ∀ i (hi : i < l.length), i ≠ j → l[i] = 0) : l.sum = l[j] := by
  induction l generalizing j with
  | nil => simp at hj
  | cons a l ih =>
    cases j with
    | zero =>
      have : l.sum = 0 := List.sum_eq_zero fun x hx => by
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
        exact hz (i + 1) (by simp; omega) (by omega)
      simp [this]
    | succ j =>
      have ha : a = 0 := hz 0 (by simp) (by omega)
      simp only [List.sum_cons, ha, zero_add, List.getElem_cons_succ]
      exact ih (by simp at hj; omega) fun i hi hij => by
        have := hz (i + 1) (by simp; omega) (by omega)
        rwa [List.getElem_cons_succ] at this

/-- A start plus, for each of a list of selectors each 0 or 1 and at most one of them 1, the
selector times the gap from the start to its term: the term of the set selector, or the start
where none is set. -/
theorem select_sum (V : ℕ → GF256) {f : Poly} (hf : Proper f.terms) {terms cells : List Poly}
    (hlen : terms.length = cells.length)
    (hterm : ∀ l (hl : l < terms.length) (hl' : l < cells.length), ∃ w, Proper w.terms ∧
      Proper cells[l].terms ∧ terms[l] = cells[l] * (w + f))
    (hon : ∀ j (hj : j < cells.length), eval V cells[j] = 0 ∨ eval V cells[j] = 1)
    (hone : ∀ i j (hi : i < cells.length) (hj : j < cells.length),
      eval V cells[i] = 1 → eval V cells[j] = 1 → i = j) :
    Proper (Poly.sum (f :: terms)).terms ∧
    ((∀ j (hj : j < cells.length), eval V cells[j] = 0) →
      eval V (Poly.sum (f :: terms)) = eval V f) ∧
    (∀ j (hj : j < cells.length) (hj' : j < terms.length) w, terms[j] = cells[j] * (w + f) →
      Proper w.terms → eval V cells[j] = 1 → eval V (Poly.sum (f :: terms)) = eval V w) := by
  have heval : ∀ l (hl : l < terms.length) (hl' : l < cells.length) w, Proper w.terms →
      terms[l] = cells[l] * (w + f) →
      eval V terms[l] = eval V cells[l] * (eval V w + eval V f) ∧ Proper terms[l].terms := by
    intro l hl hl' w hw ht
    obtain ⟨_, _, hc, _⟩ := hterm l hl hl'
    obtain ⟨ea, pa⟩ := add_eval V hw hf
    obtain ⟨em, pm⟩ := mul_eval V hc pa
    rw [ht]
    exact ⟨by rw [em, ea], pm⟩
  obtain ⟨e, p⟩ := sum_eval V (ps := f :: terms) (fun q hq => by
    rcases List.mem_cons.mp hq with rfl | hq
    · exact hf
    · obtain ⟨l, hl, rfl⟩ := List.getElem_of_mem hq
      obtain ⟨w, hw, -, ht⟩ := hterm l hl (by omega)
      exact (heval l hl (by omega) w hw ht).2)
  rw [List.map_cons, List.sum_cons] at e
  have hzero : ∀ l (hl : l < terms.length) (hl' : l < cells.length), eval V cells[l] = 0 →
      eval V terms[l] = 0 := by
    intro l hl hl' h0
    obtain ⟨w, hw, -, ht⟩ := hterm l hl hl'
    rw [(heval l hl hl' w hw ht).1, h0, zero_mul]
  refine ⟨p, fun hz => ?_, fun j hj hj' w ht hw h1 => ?_⟩
  · rw [e]
    have : (terms.map (eval V)).sum = 0 := List.sum_eq_zero fun y hy => by
      obtain ⟨l, hl, rfl⟩ := List.getElem_of_mem hy
      simp only [List.getElem_map]
      have hl' : l < terms.length := by simpa using hl
      exact hzero l hl' (by omega) (hz l (by omega))
    rw [this, add_zero]
  · rw [e, sum_single (j := j) (by simpa using hj') (fun l hl hlj => by
      simp only [List.getElem_map]
      have hl' : l < terms.length := by simpa using hl
      rcases hon l (by omega) with h0 | h1'
      · exact hzero l hl' (by omega) h0
      · exact absurd (hone l j (by omega) hj h1' h1) hlj)]
    simp only [List.getElem_map]
    rw [(heval j hj' hj w hw ht).1, h1, one_mul, ← add_assoc, add_comm (eval V f), add_assoc,
      CharTwo.add_self_eq_zero, add_zero]

/-- The gather's word on a row whose one-hot selectors pick element `a`, the first where none is
set: the face of the value G's run reads `a` as. -/
theorem gather_word {env : Env} {faces : Array Faces} {first : Graph.Arg} {f : Poly}
    (hf : argWord env faces first = .ok f) {picked : List (Poly × Graph.Arg)} {terms : List Poly}
    (hterms : picked.mapM (fun x => do pure (x.1 * ((← argWord env faces x.2) + f))) =
      .ok terms)
    {V : ℕ → GF256}
    (hon : ∀ j (hj : j < picked.length), eval V picked[j].1 = 0 ∨ eval V picked[j].1 = 1)
    (hone : ∀ i j (hi : i < picked.length) (hj : j < picked.length),
      eval V picked[i].1 = 1 → eval V picked[j].1 = 1 → i = j)
    (hcell : ∀ j (hj : j < picked.length), Proper picked[j].1.terms)
    {elements : List Graph.Arg} (hfm : first ∈ elements)
    (hpm : ∀ j (hj : j < picked.length), picked[j].2 ∈ elements)
    {consts : List Graph.Constant} (hc : env.cx.consts = consts.toArray)
    {pl : Graph.Placed} {r : Graph.Run} {ty : Graph.Scalar}
    (hvals : ∀ a ∈ elements, ∃ v, Graph.argOf consts pl r ty a = some v ∧ Fits v)
    (hnodes : ∀ m, Graph.Arg.node m ∈ elements → ∃ u, r.value pl m = some u ∧ Fits u ∧
      Hold V (faces.getD (m - env.base.nodes) default) u)
    {a : Graph.Arg}
    (hsel : ((∀ j (hj : j < picked.length), eval V picked[j].1 = 0) ∧ a = first) ∨
      ∃ j, ∃ hj : j < picked.length, eval V picked[j].1 = 1 ∧ a = picked[j].2)
    {v : Graph.Value} (hv : Graph.argOf consts pl r ty a = some v) :
    eval V (Poly.sum (f :: terms)) = face v ∧ Proper (Poly.sum (f :: terms)).terms := by
  have hword : ∀ b ∈ elements, ∀ w, argWord env faces b = .ok w → ∀ u,
      Graph.argOf consts pl r ty b = some u → eval V w = face u ∧ Proper w.terms := by
    intro b hb w hw u hu
    obtain ⟨u', hu', hfit⟩ := hvals b hb
    rw [hu, Option.some.injEq] at hu'
    subst hu'
    exact argWord_hold hw hc hu hfit fun m hm => by
      subst hm
      exact hnodes m hb
  obtain ⟨vf, hvf, -⟩ := hvals first hfm
  obtain ⟨ef, pf⟩ := hword first hfm f hf vf hvf
  obtain ⟨hlen, hall⟩ := mapM_ok_getElem hterms
  have hstep : ∀ l (hl : l < terms.length) (hl' : l < picked.length), ∃ w,
      argWord env faces picked[l].2 = .ok w ∧ terms[l] = picked[l].1 * (w + f) := by
    intro l hl hl'
    have := hall l hl' hl
    obtain ⟨w, hw, he⟩ := bind_ok.mp this
    simp only [pure, Except.pure, Except.ok.injEq] at he
    exact ⟨w, hw, he.symm⟩
  have hcells : (picked.map (·.1)).length = picked.length := by simp
  obtain ⟨p, hnone, hone'⟩ := select_sum V pf (cells := picked.map (·.1)) (terms := terms)
    (by rw [hlen, hcells])
    (fun l hl hl' => by
      have hl'' : l < picked.length := by simpa using hl'
      obtain ⟨w, hw, ht⟩ := hstep l hl hl''
      obtain ⟨vw, hvw, -⟩ := hvals _ (hpm l hl'')
      refine ⟨w, (hword _ (hpm l hl'') w hw vw hvw).2, by simpa using hcell l hl'', ?_⟩
      simpa using ht)
    (fun j hj => by simpa using hon j (by simpa using hj))
    (fun i j hi hj h1 h2 => hone i j (by simpa using hi) (by simpa using hj)
      (by simpa using h1) (by simpa using h2))
  refine ⟨?_, p⟩
  rcases hsel with ⟨hz, rfl⟩ | ⟨j, hj, h1, rfl⟩
  · rw [hvf, Option.some.injEq] at hv
    subst hv
    rw [hnone fun j hj => by simpa using hz j (by simpa using hj), ef]
  · obtain ⟨w, hw, ht⟩ := hstep j (by omega) hj
    obtain ⟨ew, pw⟩ := hword _ (hpm j hj) w hw v hv
    rw [hone' j (by simpa using hj) (by omega) w (by simpa using ht) pw (by simpa using h1), ew]

/-- Bit `k` of the gather on a row whose one-hot selectors pick element `a`, the first where none is
set: the bit of the value G's run reads `a` as. -/
theorem gather_bit {env : Env} {faces : Array Faces} {first : Graph.Arg} {k : ℕ} {f : Poly}
    (hf : argBit env faces first k = .ok f) {picked : List (Poly × Graph.Arg)}
    {terms : List Poly}
    (hterms : picked.mapM (fun x => do pure (x.1 * ((← argBit env faces x.2 k) + f))) =
      .ok terms)
    {V : ℕ → GF256}
    (hon : ∀ j (hj : j < picked.length), eval V picked[j].1 = 0 ∨ eval V picked[j].1 = 1)
    (hone : ∀ i j (hi : i < picked.length) (hj : j < picked.length),
      eval V picked[i].1 = 1 → eval V picked[j].1 = 1 → i = j)
    (hcell : ∀ j (hj : j < picked.length), Proper picked[j].1.terms)
    {elements : List Graph.Arg} (hfm : first ∈ elements)
    (hpm : ∀ j (hj : j < picked.length), picked[j].2 ∈ elements)
    {consts : List Graph.Constant} (hc : env.cx.consts = consts.toArray)
    {pl : Graph.Placed} {r : Graph.Run} {ty : Graph.Scalar}
    (hvals : ∀ a ∈ elements, ∃ v, Graph.argOf consts pl r ty a = some v ∧ Fits v)
    (hnodes : ∀ m, Graph.Arg.node m ∈ elements → ∃ u, r.value pl m = some u ∧ Fits u ∧
      Hold V (faces.getD (m - env.base.nodes) default) u)
    {a : Graph.Arg}
    (hsel : ((∀ j (hj : j < picked.length), eval V picked[j].1 = 0) ∧ a = first) ∨
      ∃ j, ∃ hj : j < picked.length, eval V picked[j].1 = 1 ∧ a = picked[j].2)
    {v : Graph.Value} (hv : Graph.argOf consts pl r ty a = some v) :
    eval V (Poly.sum (f :: terms)) = bit (v.number.testBit k) ∧
      Proper (Poly.sum (f :: terms)).terms := by
  have hbit : ∀ b ∈ elements, ∀ w, argBit env faces b k = .ok w → ∀ u,
      Graph.argOf consts pl r ty b = some u → eval V w = bit (u.number.testBit k) ∧
        Proper w.terms := by
    intro b hb w hw u hu
    exact argBit_hold hw hc hu fun m hm => by
      subst hm
      obtain ⟨u', hu', -, hh⟩ := hnodes m hb
      exact ⟨u', hu', hh⟩
  obtain ⟨vf, hvf, -⟩ := hvals first hfm
  obtain ⟨ef, pf⟩ := hbit first hfm f hf vf hvf
  obtain ⟨hlen, hall⟩ := mapM_ok_getElem hterms
  have hstep : ∀ l (hl : l < terms.length) (hl' : l < picked.length), ∃ w,
      argBit env faces picked[l].2 k = .ok w ∧ terms[l] = picked[l].1 * (w + f) := by
    intro l hl hl'
    have := hall l hl' hl
    obtain ⟨w, hw, he⟩ := bind_ok.mp this
    simp only [pure, Except.pure, Except.ok.injEq] at he
    exact ⟨w, hw, he.symm⟩
  have hcells : (picked.map (·.1)).length = picked.length := by simp
  obtain ⟨p, hnone, hone'⟩ := select_sum V pf (cells := picked.map (·.1)) (terms := terms)
    (by rw [hlen, hcells])
    (fun l hl hl' => by
      have hl'' : l < picked.length := by simpa using hl'
      obtain ⟨w, hw, ht⟩ := hstep l hl hl''
      obtain ⟨vw, hvw, -⟩ := hvals _ (hpm l hl'')
      refine ⟨w, (hbit _ (hpm l hl'') w hw vw hvw).2, by simpa using hcell l hl'', ?_⟩
      simpa using ht)
    (fun j hj => by simpa using hon j (by simpa using hj))
    (fun i j hi hj h1 h2 => hone i j (by simpa using hi) (by simpa using hj)
      (by simpa using h1) (by simpa using h2))
  refine ⟨?_, p⟩
  rcases hsel with ⟨hz, rfl⟩ | ⟨j, hj, h1, rfl⟩
  · rw [hvf, Option.some.injEq] at hv
    subst hv
    rw [hnone fun j hj => by simpa using hz j (by simpa using hj), ef]
  · obtain ⟨w, hw, ht⟩ := hstep j (by omega) hj
    obtain ⟨ew, pw⟩ := hbit _ (hpm j hj) w hw v hv
    rw [hone' j (by simpa using hj) (by omega) w (by simpa using ht) pw (by simpa using h1), ew]

/-- The gather's bits on a row whose one-hot selectors pick element `a`, the first where none is
set: one per bit of the value G's run reads `a` as, each that bit. -/
theorem gather_bits {env : Env} {faces : Array Faces} {first : Graph.Arg} {ty : Graph.Scalar}
    {picked : List (Poly × Graph.Arg)} {bs : List Poly}
    (hbs : (List.range (scalarBits ty)).mapM (fun j => do
      let f ← argBit env faces first j
      let terms ← picked.mapM fun (x : Poly × Graph.Arg) => do
        pure (x.1 * ((← argBit env faces x.2 j) + f))
      pure (Poly.sum (f :: terms))) = .ok bs)
    {V : ℕ → GF256}
    (hon : ∀ j (hj : j < picked.length), eval V picked[j].1 = 0 ∨ eval V picked[j].1 = 1)
    (hone : ∀ i j (hi : i < picked.length) (hj : j < picked.length),
      eval V picked[i].1 = 1 → eval V picked[j].1 = 1 → i = j)
    (hcell : ∀ j (hj : j < picked.length), Proper picked[j].1.terms)
    {elements : List Graph.Arg} (hfm : first ∈ elements)
    (hpm : ∀ j (hj : j < picked.length), picked[j].2 ∈ elements)
    {consts : List Graph.Constant} (hc : env.cx.consts = consts.toArray)
    {pl : Graph.Placed} {r : Graph.Run}
    (hvals : ∀ a ∈ elements, ∃ v, Graph.argOf consts pl r ty a = some v ∧ Fits v)
    (hnodes : ∀ m, Graph.Arg.node m ∈ elements → ∃ u, r.value pl m = some u ∧ Fits u ∧
      Hold V (faces.getD (m - env.base.nodes) default) u)
    {a : Graph.Arg}
    (hsel : ((∀ j (hj : j < picked.length), eval V picked[j].1 = 0) ∧ a = first) ∨
      ∃ j, ∃ hj : j < picked.length, eval V picked[j].1 = 1 ∧ a = picked[j].2)
    {v : Graph.Value} (hv : Graph.argOf consts pl r ty a = some v) (hsc : v.scalar = ty) :
    (∀ p ∈ bs, Proper p.terms) ∧ bs.length = v.width ∧
      ∀ k (hk : k < bs.length), eval V bs[k] = bit (v.number.testBit k) := by
  obtain ⟨hlen, hall⟩ := mapM_ok_getElem hbs
  have heach : ∀ k (hk : k < bs.length), eval V bs[k] = bit (v.number.testBit k) ∧
      Proper bs[k].terms := by
    intro k hk
    have := hall k (by rw [← hlen]; exact hk) hk
    obtain ⟨f, hf, this⟩ := bind_ok.mp this
    obtain ⟨terms, hterms, this⟩ := bind_ok.mp this
    simp only [List.getElem_range, pure, Except.pure, Except.ok.injEq] at hf hterms this
    rw [← this]
    exact gather_bit hf hterms hon hone hcell hfm hpm hc hvals hnodes hsel hv
  refine ⟨fun p hp => ?_, by rw [width_of_scalar hsc, ← List.length_range (n := scalarBits ty),
    ← hlen], fun k hk => (heach k hk).1⟩
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hp
  exact (heach k hk).2

/-- `gatherFaces` accepted, on a row where the index's one-hot bits read `n` and the elements'
faces hold their values: element `n` exists, and the faces hold the value G's run reads it as. -/
theorem gather_hold {env : Env} {o : Certificate.Offsets} {faces : Array Faces} {m : ℕ}
    {node : Graph.Node} {word bits : Bool} {out : Faces}
    (h : gatherFaces env o faces m node word bits = .ok out) {V : ℕ → GF256} {n : ℕ}
    (hcells : ∀ i c hot, node.args.head? = some (.node i) →
      (env.table.nodes[i - env.base.nodes]?).map (·.op) = some (.column c) →
      env.body.hots.find? (·.column == c) = some hot → HotOn V o hot n)
    {consts : List Graph.Constant} (hc : env.cx.consts = consts.toArray)
    {pl : Graph.Placed} {r : Graph.Run}
    (hvals : ∀ a ∈ node.args.tail, ∃ v, Graph.argOf consts pl r node.ty a = some v ∧ Fits v)
    (hnodes : ∀ m', Graph.Arg.node m' ∈ node.args.tail → ∃ u, r.value pl m' = some u ∧ Fits u ∧
      Hold V (faces.getD (m' - env.base.nodes) default) u) :
    (word = true → ∃ w, out.word = some w) ∧
      ∃ a, node.args.tail[n]? = some a ∧ ∀ v, Graph.argOf consts pl r node.ty a = some v →
        Hold V out v := by
  unfold gatherFaces at h
  simp only at h
  split at h
  · rename_i i elements hargs
    simp only [pure_bind] at h
    rw [hargs, List.tail_cons] at hvals hnodes ⊢
    split at h
    · rename_i first hfirst
      split at h
      · rename_i c hop
        split at h
        · rename_i hot hhot
          rw [Env.nodes_getElem?] at hop
          obtain ⟨h01, hone, hset, hnone⟩ := hcells i c hot (by rw [hargs]; rfl) hop hhot
          obtain ⟨picked, hpicked, h⟩ := bind_ok.mp h
          obtain ⟨hlen, hpick⟩ := mapM_ok_getElem hpicked
          have hlen' : picked.length = hot.values.length := by simp at hlen; omega
          have hpj : ∀ j (hj : j < picked.length), ∃ hj' : j < hot.values.length,
              hot.values[j].2 = 0 ∧ picked[j].1 = column o (hot.first + j) false ∧
              elements[hot.values[j].1]? = some picked[j].2 := by
            intro j hj
            have hj' : j < hot.values.length := by omega
            refine ⟨hj', ?_⟩
            have := hpick j (by simp; omega) hj
            simp only [List.getElem_zipIdx, Nat.zero_add] at this
            split at this
            · rename_i a ha
              simp only [pure, Except.pure, Except.ok.injEq] at this
              split at ha
              · rename_i h0
                rw [← this]
                exact ⟨by simpa using h0, rfl, ha⟩
              · cases ha
            · cases this
          have hcellv : ∀ j (hj : j < picked.length),
              eval V picked[j].1 = eval V (column o (hot.first + j) false) := fun j hj => by
            obtain ⟨_, _, hpc, _⟩ := hpj j hj
            rw [hpc]
          have hon : ∀ j (hj : j < picked.length), eval V picked[j].1 = 0 ∨
              eval V picked[j].1 = 1 := fun j hj => by
            rw [hcellv j hj]
            exact h01 j (by omega)
          have hone' : ∀ i j (hi : i < picked.length) (hj : j < picked.length),
              eval V picked[i].1 = 1 → eval V picked[j].1 = 1 → i = j := fun i j hi hj h1 h2 => by
            rw [hcellv i hi] at h1
            rw [hcellv j hj] at h2
            exact hone i j (by omega) (by omega) h1 h2
          have hcellp : ∀ j (hj : j < picked.length), Proper picked[j].1.terms := fun j hj => by
            obtain ⟨_, _, hpc, _⟩ := hpj j hj
            rw [hpc]
            exact (cell_eval V _ false).2
          have hfm : first ∈ elements := List.mem_of_mem_head? hfirst
          have hpm : ∀ j (hj : j < picked.length), picked[j].2 ∈ elements := fun j hj => by
            obtain ⟨_, _, _, hel⟩ := hpj j hj
            exact List.mem_of_getElem? hel
          obtain ⟨a, hna, hsel⟩ : ∃ a, elements[n]? = some a ∧
              (((∀ j (hj : j < picked.length), eval V picked[j].1 = 0) ∧ a = first) ∨
                ∃ j, ∃ hj : j < picked.length, eval V picked[j].1 = 1 ∧ a = picked[j].2) := by
            by_cases hall : ∀ j (hj : j < picked.length), eval V picked[j].1 = 0
            · have hn0 : n = 0 := hnone fun j hj => by
                rw [← hcellv j (by omega)]
                exact hall j (by omega)
              refine ⟨first, ?_, .inl ⟨hall, rfl⟩⟩
              rw [hn0, ← List.head?_eq_getElem?]
              exact hfirst
            · simp only [not_forall] at hall
              obtain ⟨j, hj, hne⟩ := hall
              have h1 := (hon j hj).resolve_left hne
              obtain ⟨hj', h20, -, hel⟩ := hpj j hj
              have hn := hset j hj' (by rw [← hcellv j hj]; exact h1)
              rw [h20, zero_mul, add_zero] at hn
              exact ⟨picked[j].2, by rw [hn]; exact hel, .inr ⟨j, hj, h1, rfl⟩⟩
          refine ⟨fun hw => ?_, a, hna, fun v hv => ?_⟩
          · split at h
            · obtain ⟨f, -, h⟩ := bind_ok.mp h
              obtain ⟨terms, -, h⟩ := bind_ok.mp h
              split at h
              · obtain ⟨bs, -, h⟩ := bind_ok.mp h
                simp only [pure, Except.pure, Except.ok.injEq] at h
                exact ⟨_, by rw [← h]⟩
              · simp only [pure, Except.pure, Except.ok.injEq] at h
                exact ⟨_, by rw [← h]⟩
            · contradiction
          have hsc : v.scalar = node.ty := by
            obtain ⟨o', -, ht⟩ := argOf_operand hv
            exact typed_scalar ht
          have hbitsOf : ∀ bs, (List.range (scalarBits node.ty)).mapM (fun j => do
              let f ← argBit env faces first j
              let terms ← picked.mapM fun (x : Poly × Graph.Arg) => do
                pure (x.1 * ((← argBit env faces x.2 j) + f))
              pure (Poly.sum (f :: terms))) = .ok bs →
              (∀ p ∈ bs, Proper p.terms) ∧ (bs = [] ∨ bs.length = v.width ∧
                ∀ k (hk : k < bs.length), eval V bs[k] = bit (v.number.testBit k)) := by
            intro bs hbs
            obtain ⟨hp, hl, he⟩ :=
              gather_bits hbs hon hone' hcellp hfm hpm hc hvals hnodes hsel hv hsc
            exact ⟨hp, .inr ⟨hl, he⟩⟩
          split at h
          · obtain ⟨f, hf, h⟩ := bind_ok.mp h
            obtain ⟨terms, hterms, h⟩ := bind_ok.mp h
            obtain ⟨ew, pw⟩ :=
              gather_word hf hterms hon hone' hcellp hfm hpm hc hvals hnodes hsel hv
            have hword : ∀ p ∈ some (Poly.sum (f :: terms)), eval V p = face v ∧
                Proper p.terms := fun p hp => by
              simp only [Option.mem_def, Option.some.injEq] at hp
              subst hp
              exact ⟨ew, pw⟩
            split at h
            · obtain ⟨bs, hbs, h⟩ := bind_ok.mp h
              simp only [pure, Except.pure, Except.ok.injEq] at h
              subst h
              obtain ⟨hp, hb⟩ := hbitsOf bs hbs
              exact ⟨hword, hp, hb⟩
            · simp only [pure, Except.pure, Except.ok.injEq] at h
              subst h
              exact ⟨hword, (fun p hp => by cases hp), .inl rfl⟩
          · split at h
            · obtain ⟨bs, hbs, h⟩ := bind_ok.mp h
              simp only [pure, Except.pure, Except.ok.injEq] at h
              subst h
              obtain ⟨hp, hb⟩ := hbitsOf bs hbs
              exact ⟨(fun p hp => by cases hp), hp, hb⟩
            · simp only [pure, Except.pure, Except.ok.injEq] at h
              subst h
              exact hold_empty _ _
        · cases h
      · cases h
    · cases h
  · cases h

/-- A gather's node step: `gatherFaces` on the faces before it, asked for its word where C commits
it, its placement then standing in for the faces it gives. -/
theorem nodeFaces_gather {env : Env} {o : Certificate.Offsets} {cap : ℕ} {pre : Array Faces}
    {node : Graph.Node} {k : ℕ} {face : Faces} {entry : Option Lowered}
    (h : nodeFaces env o cap pre node k = .ok (face, entry)) (hop : node.op = .gather) :
    ∃ word bits out, gatherFaces env o pre (env.base.nodes + k) node word bits = .ok out ∧
      ((ownFaces env o (env.base.nodes + k) node.ty).isSome = true → word = true) ∧
      face = (ownFaces env o (env.base.nodes + k) node.ty).getD out ∧
      entry = some ⟨[], [], out⟩ := by
  unfold nodeFaces at h
  simp only [hop, Env.faceAt_eq] at h
  obtain ⟨_, -, h⟩ := bind_ok.mp h
  obtain ⟨out, hout, h⟩ := bind_ok.mp h
  simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
  refine ⟨_, _, out, hout, fun hs => ?_, h.1.symm, h.2.symm⟩
  simp only [ownFaces] at hs
  simp [hs]

/-- `gatherFaces` accepted: the gather's first argument is a node, its index. -/
theorem gather_args {env : Env} {o : Certificate.Offsets} {faces : Array Faces} {m : ℕ}
    {node : Graph.Node} {word bits : Bool} {out : Faces}
    (h : gatherFaces env o faces m node word bits = .ok out) :
    ∃ i elements, node.args = .node i :: elements := by
  unfold gatherFaces at h
  simp only at h
  split at h
  · rename_i i elements hargs
    exact ⟨i, elements, hargs⟩
  · cases h

/-- `types` accepted, for a gather: each element reads as the gather's type. -/
theorem types_gather {g : Graph} (h : types g = .ok ()) {i : ℕ} {t : Graph.Table}
    (ht : g.tables[i]? = some t) {k : ℕ} (hk : k < t.nodes.length)
    (hop : t.nodes[k].op = .gather) :
    ∀ a ∈ t.nodes[k].args.tail, readsAs (Context.of g) t.nodes[k].ty a = true := by
  unfold types at h
  simp only at h
  obtain ⟨⟨⟩, -, h⟩ := bind_ok.mp h
  obtain ⟨⟨⟩, -, h⟩ := bind_ok.mp h
  obtain ⟨⟨⟩, hloop, -⟩ := bind_ok.mp h
  have hx := forIn_each (by yields) hloop (t, i) (List.mem_zipIdx_iff_getElem?.mpr ht)
  simp only at hx
  obtain ⟨⟨⟩, -, hx⟩ := bind_ok.mp hx
  obtain ⟨⟨⟩, -, hx⟩ := bind_ok.mp hx
  obtain ⟨⟨⟩, hnodes, -⟩ := bind_ok.mp hx
  have hy := forIn_each (by yields) hnodes (t.nodes[k], k)
    (List.mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem hk))
  simp only at hy
  obtain ⟨⟨⟩, -, hy⟩ := bind_ok.mp hy
  obtain ⟨⟨⟩, -, hy⟩ := bind_ok.mp hy
  obtain ⟨⟨⟩, -, hy⟩ := bind_ok.mp hy
  obtain ⟨⟨⟩, -, hy⟩ := bind_ok.mp hy
  rw [hop] at hy
  simp only at hy
  obtain ⟨⟨⟩, hreq, -⟩ := bind_ok.mp hy
  rw [require_ok] at hreq
  intro a ha
  cases hargs : t.nodes[k].args with
  | nil => rw [hargs] at ha; cases ha
  | cons x items =>
    rw [hargs] at hreq ha
    exact List.all_eq_true.mp hreq a ha

namespace Held

variable {H : Held}

/-- A live gather, on a run that agrees before it: G's run gives it the element its index's value
names, of its type and fitting it, good on its row. -/
theorem computes_gather (hf : H.Facts)
    {g : Graph} {pl : Graph.Placed} {tape : List (Option Graph.Value)}
    (wf : (H.sim g pl tape).WF) {k : ℕ} {node : Graph.Node}
    (hnode : H.env.table.nodes[k]? = some node) (hop : node.op = .gather)
    {q : ℕ} {it : Iteration}
    (hit : H.env.frames.at ((H.env.scopes[k]?).getD none) q = some it) {r : Graph.Run}
    (ha : (H.sim g pl tape).Agrees r ((H.env.scopes[k]?).getD none) q k)
    (ht : (H.sim g pl tape).Typed r) (hl : H.cl.Live H.env k q) :
    ∃ v, Graph.compute (H.sim g pl tape).scope it.inside r (H.env.base.nodes + k) node =
        .value v ∧ v.scalar = node.ty ∧ Fits v ∧ H.good tape k q v := by
  have hk : k < H.env.table.nodes.length := (List.getElem?_eq_some_iff.mp hnode).1
  have hnk : H.env.table.nodes[k] = node := (List.getElem?_eq_some_iff.mp hnode).2
  have hop' : H.env.table.nodes[k].op = .gather := by rw [hnk]; exact hop
  have hgr : H.env.cx.graph = g := wf.graph
  have hc : H.env.cx.consts = g.consts.toArray := by rw [consts_of hf, hgr]
  have hord := ordered_args hf.orderedOk hk
  have hargs := args_hold hf.trace hf.shapes hf.fit hf.pass hf.facesOk (copied hf) hf.rootsOk
    (closed hf) hf.inc hf.range hf.count hf.placedSome hf.inside hk (.inr (.inr (.inl hop')))
    hord (agrees_reads ha) hl
  have hR := row_lt hf hl
  obtain ⟨hfs, hes, hsteps⟩ := nodePass_steps hf.pass
  obtain ⟨face, hstep, hview⟩ := hsteps k (by omega) (by omega) hk
  obtain ⟨word, bits, out, hout, hwordc, hface, hentry⟩ := nodeFaces_gather hstep hop'
  obtain ⟨i, items, hai⟩ := gather_args hout
  have hai' : node.args = .node i :: items := by rw [← hnk]; exact hai
  have hi := hord i (by rw [hai]; exact List.mem_cons_self)
  obtain ⟨_, -, -, -, hreadsOf⟩ := closed hf
  obtain ⟨rs, hrs, hall⟩ := hreadsOf k q hl
  rw [stepReads_args hk (.inr (.inr (.inl hop'))) hit, Except.ok.injEq] at hrs
  subst hrs
  obtain ⟨tg, htg, htarget⟩ := hall ⟨(H.env.scopes[k]?).getD none, q, it.row + H.env.row k, .node i⟩
    (by rw [hai]; exact List.mem_map.mpr ⟨_, List.mem_cons_self, rfl⟩)
  obtain ⟨ki, qi, rfl⟩ := target_some rfl htg
  obtain ⟨hli, hrec⟩ := htarget ki qi rfl
  obtain ⟨mi, hmi, rfl, hbase, -, hloc, hrun⟩ := target_spec htg
  cases hmi
  obtain ⟨u, hu, -, hgood⟩ := ha (i - H.env.base.nodes) (by omega) qi hloc hli
  have hu' : r.value pl i = some u := by
    have hiu : H.env.base.nodes + (i - H.env.base.nodes) = i := by omega
    have := hu
    simp only [Held.sim] at this
    rwa [hiu] at this
  obtain ⟨iti, hiti⟩ : ∃ iti, H.env.frames.at
      ((H.env.scopes[i - H.env.base.nodes]?).getD none) qi = some iti := by
    unfold Env.runs at hrun
    split at hrun
    · rename_i iti hiti
      exact ⟨iti, hiti⟩
    · cases hrun
  have hcells : ∀ i' c hot, node.args.head? = some (.node i') →
      (H.env.table.nodes[i' - H.env.base.nodes]?).map (·.op) = some (.column c) →
      H.env.body.hots.find? (·.column == c) = some hot →
      HotOn (H.view (H.row k q)) H.o hot u.number := by
    intro i' c hot hhead hopc hhot
    rw [hai', List.head?_cons, Option.some.injEq, Graph.Arg.node.injEq] at hhead
    subst hhead
    have hki : i - H.env.base.nodes < H.env.table.nodes.length := by omega
    have hopi : H.env.table.nodes[i - H.env.base.nodes].op = .column c := by
      rw [List.getElem?_eq_getElem hki, Option.map_some, Option.some.injEq] at hopc
      exact hopc
    obtain ⟨col, hcolg, owner, counter, hfind, hun, -⟩ := column_some (hgood.2.2.1 c iti hopc hiti)
    have hcol : H.env.cx.columns[c]? = some col := by
      rw [hf.context]
      simpa [Context.of] using hcolg
    have hh : hot ∈ H.env.body.hots := List.mem_of_find?_eq_some hhot
    have hhc : hot.column = c := by simpa using List.find?_some hhot
    obtain ⟨owner', counter', hfind', hhr⟩ := valuesClasses_hot hf.pinsOk hf.classesOk
      hf.loopsLen
      (fun _ hk => scopes hf hk) hf.valuesOk hh (by rw [hhc]; exact hcol) hki
      (by rw [hhc]; exact hopi) hiti hli
    rw [hfind, Option.some.injEq, Prod.mk.injEq] at hfind'
    obtain ⟨-, rfl⟩ := hfind'
    have hrow : it.row + H.env.row k =
        iti.row + (H.env.body.rows[i - H.env.base.nodes]?).getD 0 := by
      obtain ⟨-, hnone⟩ := copied hf hrec
      have := hnone fun p hp hpk => by
        obtain ⟨nd, hnd, hcolp, -⟩ := facesHold_face hf.facesOk hp
        rw [hpk, List.getElem?_eq_getElem hki, Option.some.injEq] at hnd
        exact hcolp c (hnd ▸ hopi)
      simp only at this
      rw [this]
      simp [Env.frameRow, hiti, Env.row]
    have hrowk : H.row k q = H.blk * H.h.block + (it.row + H.env.row k) := by
      simp only [row, Env.frameRow, hit, Option.map_some, Option.getD_some]
    rw [hun, hrowk, hrow]
    exact hot_on hf (by rw [← hrow, ← hrowk]; exact hR) (hhr H.blk hf.inside)
  have htypes := types_gather hf.typesOk hf.tableAt hk hop'
  rw [← hf.context, hnk] at htypes
  have htail : ∀ a ∈ node.args.tail, a ∈ H.env.table.nodes[k].args := fun a ha' => by
    rw [hnk, hai']
    rw [hai', List.tail_cons] at ha'
    exact List.mem_cons_of_mem _ ha'
  have hvalsg : ∀ a ∈ node.args.tail, ∃ v, Graph.argOf g.consts pl r node.ty a = some v ∧
      Fits v := by
    intro a ha'
    obtain ⟨v, hv⟩ := readsAs_argOf (pl := pl) (r := r) hc
      (fun m v _ hv => typed_context hf wf ht m v hv) (htypes a ha') (fun m hm => by
        subst hm
        obtain ⟨v, hv, -⟩ := hargs m (htail _ ha')
        exact Option.isSome_iff_exists.mpr ⟨v, hv⟩)
    exact ⟨v, hv, argOf_fits (hf.arith _ (List.mem_of_getElem? hnode))
      (fun m u _ hu => Sim.run_fits wf ht hu) hv⟩
  have hnodesg : ∀ m, Graph.Arg.node m ∈ node.args.tail → ∃ u, r.value pl m = some u ∧ Fits u ∧
      Hold (H.view (H.row k q)) ((H.faces.extract 0 k).getD (m - H.env.base.nodes) default) u := by
    intro m hm
    obtain ⟨u, hu, -, hfu, hh⟩ := hargs m (htail _ hm)
    refine ⟨u, hu, hfu, ?_⟩
    obtain ⟨h1, h2⟩ := hord m (htail _ hm)
    have hlt : m - H.env.base.nodes < k := by omega
    have hsz : m - H.env.base.nodes < H.faces.size := by omega
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_extract]
    simpa [hlt, hsz, Array.getD_eq_getD_getElem?, view, row] using hh
  rw [hnk] at hout
  obtain ⟨hwsome, a, hna, hholdv⟩ := gather_hold hout (V := H.view (H.row k q)) (n := u.number)
    hcells hc (pl := pl) (r := r) hvalsg hnodesg
  have hna' : items[u.number]? = some a := by rwa [hai', List.tail_cons] at hna
  obtain ⟨v, hv, hfv⟩ := hvalsg a (by rw [hai', List.tail_cons]; exact List.mem_of_getElem? hna')
  have hsc : v.scalar = node.ty := by
    obtain ⟨o', -, ht'⟩ := argOf_operand hv
    exact typed_scalar ht'
  refine ⟨v, compute_gather hop hai' hu' hna' hv, hsc, hfv, hfv, ?_,
    fun c _ h => by simp [hnode, hop] at h, fun slot h => by simp [hnode, hop] at h,
    fun _ _ _ _ hna => absurd (asserted_prim hnode hna) (by simp [hop]),
    fun _ _ _ _ h => by simp [hnode, hop] at h⟩
  have hfk : H.faces.getD k default =
      ((ownFaces H.env H.o (H.env.base.nodes + k) node.ty).getD out).through
        (Arena.of H.t.ast rootCap tableBudget symbolTerms) := by
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by omega), Option.getD_some,
      hview, hface, hnk]
  rw [hfk, view_through]
  cases hown : ownFaces H.env H.o (H.env.base.nodes + k) node.ty with
  | none => exact hholdv v hv
  | some f =>
    simp only [Option.getD_some]
    obtain ⟨p, hfind, rfl⟩ : ∃ p, H.env.body.faces.find? (·.index == H.env.base.nodes + k) =
        some p ∧ f = placed H.o p node.ty false := by
      simp only [ownFaces, Option.map_eq_some_iff] at hown
      obtain ⟨p, hp, hf'⟩ := hown
      exact ⟨p, hp, hf'.symm⟩
    obtain ⟨w, hwo⟩ := hwsome (hwordc (by rw [hnk, hown]; rfl))
    obtain ⟨hwv, -, -⟩ := hholdv v hv
    obtain ⟨ew, pw⟩ := hwv w (by rw [hwo]; rfl)
    obtain ⟨-, hgroups, hdem⟩ := rooted hf
    have hp := List.mem_of_find?_eq_some hfind
    have hidx : p.index = H.env.base.nodes + k := by simpa using List.find?_some hfind
    obtain ⟨val, hvs, hvf, hvh⟩ := hf.placedSome p hp node
      (by rw [hidx, Nat.add_sub_cancel_left]; exact hnode) _ hR
    have := defined_hold hgroups hdem hk (low := ⟨[], [], out⟩)
      (by rw [Array.getElem?_eq_getElem (by omega), hentry]) hwo pw hfind (hf.count p hp)
      (runs_somewhere hf hk hl) hR (define_on hf hl) hfv ew
      ⟨val, by rw [hvs, hsc], hvf, by rw [hnk]; exact hvh⟩
    rwa [hnk] at this

end Held

end Heka.Sound
