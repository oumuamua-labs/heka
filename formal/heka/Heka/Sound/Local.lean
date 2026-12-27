-- SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
-- SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
-- SPDX-License-Identifier: MIT OR Apache-2.0

module

public import Heka.Sound.Committed
public import Heka.Sound.Dispatch

/-!
# Each node on its row

The node steps need each node's faces to hold its value on its own row, and the checker
builds those faces one node at a time. It gives every node of a table its faces from
the faces of the nodes before it (`nodeFaces`), and `nodePass` accepted is each node's
step accepted on the faces the pass holds before it (`nodePass_steps`). The pass holds
each face read through the table's arena (`viewed`), where a face equal to a shared node's
normal form becomes that node's symbol. On a row the symbol takes the node's value, and
a face read through the arena holds exactly the values the face holds (`rowView_through`).

A builtin or a select lowers through its entry (`nodeFaces_lowered`), on as many
cells as its groups count, each in normal form, and a quotient on its first `2n` bits
(`entry_cells`). This is what `dispatch_prim` and `select_hold` take. A committed value
is the one its word is tied to (`committed_hold`, through `face_inj`) or the one its bits
read (`bits_value`), and a constant's faces hold its value (`ofConst_hold`). Whole columns
holding a value's limbs read its face (`whole_face`). A fixed column's faces hold the value
`valuesClasses` gives it on the row, read off its placement (`column_placed_hold`) or
off one-hot bits with at most one set, whose sums read the set bit's value (`hot_sums`).
-/

@[expose] public section

namespace Heka.Sound

open Statement Hekate Heka.Check

section Pass

/-- States a loop passes through, each pushing one element onto each of two arrays from empty
ones: each state is the final arrays' prefix. -/
theorem pushes_prefix {α β : Type} {N : ℕ} {ss : List (Array α × Array β)} {A : Array α}
    {B : Array β} (h0 : ss[0]? = some (#[], #[])) (hN : ss[N]? = some (A, B))
    (hstep : ∀ i, i < N →
      ∃ s a b, ss[i]? = some s ∧ ss[i + 1]? = some (s.1.push a, s.2.push b)) :
    A.size = N ∧ B.size = N ∧ ∀ i, i ≤ N → ss[i]? = some (A.extract 0 i, B.extract 0 i) := by
  have hsize : ∀ i, i ≤ N → ∃ s, ss[i]? = some s ∧ s.1.size = i ∧ s.2.size = i := by
    intro i hi
    induction i with
    | zero => exact ⟨_, h0, rfl, rfl⟩
    | succ i ih =>
      obtain ⟨s, hs, h1, h2⟩ := ih (by omega)
      obtain ⟨s', a, b, hs', hnext⟩ := hstep i (by omega)
      rw [hs] at hs'
      cases hs'
      exact ⟨_, hnext, by simp [h1], by simp [h2]⟩
  have hpre : ∀ j, j ≤ N → ∀ i, i ≤ j → ∀ s s', ss[i]? = some s → ss[j]? = some s' →
      s'.1.toList.take i = s.1.toList ∧ s'.2.toList.take i = s.2.toList := by
    intro j hj
    induction j with
    | zero =>
      intro i hi s s' hs hs'
      obtain rfl : i = 0 := by omega
      rw [hs] at hs'
      cases hs'
      obtain ⟨s0, h, h1, h2⟩ := hsize 0 (by omega)
      rw [hs] at h
      cases h
      simp [Array.size_eq_zero_iff.mp h1, Array.size_eq_zero_iff.mp h2]
    | succ j ih =>
      intro i hi s s' hs hs'
      obtain ⟨t, a, b, ht, hnext⟩ := hstep j (by omega)
      rw [hs'] at hnext
      cases hnext
      by_cases hij : i = j + 1
      · subst hij
        rw [hs'] at hs
        cases hs
        obtain ⟨_, h, h1, h2⟩ := hsize j (by omega)
        rw [ht] at h
        cases h
        simp [Array.toList_push, h1, h2]
      · obtain ⟨_, h, h1, h2⟩ := hsize j (by omega)
        rw [ht] at h
        cases h
        obtain ⟨e1, e2⟩ := ih (by omega) i (by omega) s t hs ht
        refine ⟨?_, ?_⟩
        · rw [Array.toList_push, List.take_append_of_le_length (by simp [h1]; omega), e1]
        · rw [Array.toList_push, List.take_append_of_le_length (by simp [h2]; omega), e2]
  obtain ⟨sN, hsN, hA, hB⟩ := hsize N le_rfl
  rw [hN] at hsN
  cases hsN
  refine ⟨hA, hB, fun i hi => ?_⟩
  obtain ⟨s, hs, h1, h2⟩ := hsize i hi
  obtain ⟨e1, e2⟩ := hpre N le_rfl i hi s (A, B) hs hN
  rw [hs]
  obtain ⟨s1, s2⟩ := s
  simp only [Option.some.injEq, Prod.mk.injEq]
  refine ⟨Array.toList_inj.mp ?_, Array.toList_inj.mp ?_⟩
  · rw [Array.toList_extract, ← e1]
    simp
  · rw [Array.toList_extract, ← e2]
    simp

theorem push_extract {α : Type} {A : Array α} {k : ℕ} {a : α} (hk : k < A.size)
    (h : A.extract 0 (k + 1) = (A.extract 0 k).push a) : A[k] = a := by
  have h1 := congrArg (fun x : Array α => x[k]?) h
  rw [Array.getElem?_extract, Array.getElem?_push] at h1
  simp only [Nat.zero_add, Array.size_extract, Nat.min_eq_left hk.le] at h1
  simpa [hk, Nat.lt_succ_self] using h1

theorem viewed_through {env : Env} {ar : Arena} {m : ℕ} {f g : Faces}
    (h : viewed env ar m f = .ok g) : g = f.through ar := by
  unfold viewed at h
  obtain ⟨_, -, h⟩ := bind_ok.mp h
  simp only [pure, Except.pure, Except.ok.injEq] at h
  exact h.symm

/-- `nodePass` accepted: one face and one entry per node, each the node's step
on the faces of the nodes before it, its faces read through the arena. -/
theorem nodePass_steps {env : Env} {o : Certificate.Offsets} {ar : Arena} {faces : Array Faces}
    {entries : Array (Option Lowered)} (h : nodePass env o ar = .ok (faces, entries)) :
    faces.size = env.table.nodes.length ∧ entries.size = env.table.nodes.length ∧
      ∀ k (hf : k < faces.size) (he : k < entries.size) (hk : k < env.table.nodes.length),
        ∃ face, nodeFaces env o ar.cap (faces.extract 0 k) env.table.nodes[k] k =
          .ok (face, entries[k]) ∧ faces[k] = face.through ar := by
  unfold nodePass at h
  simp only at h
  obtain ⟨st, hloop, hfin⟩ := bind_ok.mp h
  simp only [pure, Except.pure, Except.ok.injEq] at hfin
  obtain ⟨ss, hlen, h0, hN, hstep⟩ := forIn_states (by yields) hloop
  rw [List.length_zipIdx] at hlen hN
  let proj : Array Faces × Array (Option Lowered) × ℕ → Array Faces × Array (Option Lowered) :=
    fun s => (s.1, s.2.1)
  let pairs := ss.map proj
  have hpair : ∀ i, pairs[i]? = (ss[i]?).map proj := fun _ => List.getElem?_map ..
  have hN' : pairs[env.table.nodes.length]? = some (faces, entries) := by
    rw [hpair, hN, ← hfin]
    rfl
  have hsteps : ∀ i (hi : i < env.table.nodes.length), ∃ s a b, ss[i]? = some s ∧
      pairs[i + 1]? = some (s.1.push a, s.2.1.push b) ∧
      ∃ face, nodeFaces env o ar.cap s.1 env.table.nodes[i] i = .ok (face, b) ∧
        a = face.through ar := by
    intro i hi
    obtain ⟨s, s', hs, hs', hf⟩ := hstep i (by rw [List.length_zipIdx]; exact hi)
    obtain ⟨⟨face, b⟩, hnf, hp⟩ := bind_ok.mp hf
    obtain ⟨a, hview, hp⟩ := bind_ok.mp hp
    obtain ⟨_, -, hp⟩ := bind_ok.mp hp
    simp only [pure, Except.pure, Except.ok.injEq, ForInStep.yield.injEq] at hp
    simp only [List.getElem_zipIdx, zero_add] at hnf hview
    refine ⟨s, a, b, hs, ?_, face, hnf, viewed_through hview⟩
    rw [hpair, hs', ← hp]
    rfl
  obtain ⟨hA, hB, hpre⟩ := pushes_prefix (by rw [hpair, h0]; rfl) hN' fun i hi =>
    let ⟨s, a, b, h1, h2, _⟩ := hsteps i hi
    ⟨(s.1, s.2.1), a, b, by rw [hpair, h1]; rfl, h2⟩
  refine ⟨hA, hB, fun k hf he hk => ?_⟩
  obtain ⟨s, a, b, hs, hs', face, hnf, ha⟩ := hsteps k hk
  have hk0 := hpre k hk.le
  rw [hpair, hs, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hk0
  rw [hpre (k + 1) hk, hk0.1, hk0.2] at hs'
  simp only [Option.some.injEq, Prod.mk.injEq] at hs'
  rw [hk0.1] at hnf
  rw [push_extract hf hs'.1, push_extract he hs'.2] at *
  exact ⟨face, hnf, ha⟩

/-- Faces hold a value on a row read through the arena
of the AST the row reads exactly where they hold it. -/
theorem rowView_through {ast : ConstraintAst GF256} {cap budget least : ℕ}
    {VT : ℕ → ℕ → GF256} {height row : ℕ} {f : Faces} {val : Graph.Value} :
    Hold (rowView ast VT height row) (f.through (Arena.of ast cap budget least)) val ↔
      Hold (rowView ast VT height row) f val :=
  hold_through _ fun _ _ hq => rowView_form ast cap budget least VT height row hq

end Pass

section Lowered

/-- The faces C commits node `m` of type `ty` with, as `nodeFaces` reads them. -/
def ownFaces (env : Env) (o : Certificate.Offsets) (m : ℕ) (ty : Graph.Scalar) : Option Faces :=
  (env.body.faces.find? (·.index == m)).map (placed o · ty false)

/-- Whether node `m`'s entry writes its result into the node's committed word. -/
def sharesWord (env : Env) (o : Certificate.Offsets) (m : ℕ) (ty : Graph.Scalar) (e : Entry) :
    Bool :=
  (ownFaces env o m ty).isSome && resultCell e.lowering &&
    ((env.body.cells.find? (·.index == m)).bind (·.word)).isNone

/-- The word and the bits node `m`'s entry gives its readers. -/
def entryNeeds (env : Env) (o : Certificate.Offsets) (m : ℕ) (ty : Graph.Scalar) (e : Entry) :
    Bool × Bool :=
  if (ownFaces env o m ty).isSome then (!sharesWord env o m ty e, false) else needsOf env m

/-- A builtin or a select `nodeFaces` lowers: its inputs, its entry and the site its lowering reads,
the faces it gives and the entry it keeps. -/
theorem nodeFaces_lowered {env : Env} {o : Certificate.Offsets} {cap : ℕ} {pre : Array Faces}
    {node : Graph.Node} {k : ℕ} {face : Faces} {entry : Option Lowered}
    (h : nodeFaces env o cap pre node k = .ok (face, entry))
    (hop : (∃ name, node.op = .prim name) ∨ node.op = .select)
    (hna : asserted env (env.base.nodes + k) = false) :
    ∃ inputs e s,
      node.args.mapM (inputOf env.cx) = some inputs ∧
      entryOf node.op node.ty inputs = some e ∧
      s.operands = operandFaces env pre e node.args ∧
      s.needWord = (entryNeeds env o (env.base.nodes + k) node.ty e).1 ∧
      s.needBits = (entryNeeds env o (env.base.nodes + k) node.ty e).2 ∧
      s.operands.length = e.operands ∧
      validates e s.operands s.needWord s.needBits = true ∧
      cellsFor env o (env.base.nodes + k) e
        ((ownFaces env o (env.base.nodes + k) node.ty).map (·.wordOf))
        (sharesWord env o (env.base.nodes + k) node.ty e) = .ok s.cells ∧
      gatingFor env o k e (lower e { s with gating := .always }) = .ok s.gating ∧
      face = (ownFaces env o (env.base.nodes + k) node.ty).getD (lower e s).out ∧
      entry = some (if sharesWord env o (env.base.nodes + k) node.ty e then
        { lower e s with out := ⟨none, []⟩ } else lower e s) := by
  unfold nodeFaces at h
  rcases hop with ⟨name, hn⟩ | hn <;> simp only [hn, hna, Env.faceAt_eq, Env.cellAt_eq] at h <;>
    simp only [Bool.or_false, Bool.or_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
  all_goals
    split at h
    · rename_i inputs hinputs
      split at h
      · rename_i e he
        obtain ⟨_, hreq, h⟩ := bind_ok.mp h
        obtain ⟨cells, hcells, h⟩ := bind_ok.mp h
        obtain ⟨_, -, h⟩ := bind_ok.mp h
        obtain ⟨gating, hgating, h⟩ := bind_ok.mp h
        simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨hface, hentry⟩ := h
        rw [require_ok, Bool.and_eq_true, beq_iff_eq] at hreq
        refine ⟨inputs, e, ⟨operandFaces env pre e node.args, cells,
          (entryNeeds env o (env.base.nodes + k) node.ty e).1,
          (entryNeeds env o (env.base.nodes + k) node.ty e).2, gating⟩, hinputs,
          by rw [hn]; exact he, rfl, rfl, rfl, hreq.1, hreq.2, hcells, hgating, ?_, ?_⟩
        · rw [← hface]
          rfl
        · rw [← hentry]
          rfl
      · cases h
    · cases h

end Lowered

section Cells

/-- The cells a lowering's leading bit groups take. -/
def leadBits : List Cell → ℕ
  | .bits c :: gs => c + leadBits gs
  | _ => 0

theorem leadBits_le {w : Cell → ℕ} (hw : ∀ c, w (.bits c) = c) :
    ∀ gs : List Cell, leadBits gs ≤ (gs.map w).sum
  | [] => by simp [leadBits]
  | .bits c :: gs => by
    have := leadBits_le hw gs
    simp only [leadBits, List.map_cons, List.sum_cons, hw]
    omega
  | .field t :: gs => by simp [leadBits]

/-- A fold that appends each bit group's cells, consecutive columns from a cursor, and one cell in
normal form for each field group: as many cells as the groups count, each in normal form, the
leading bit groups' the cursor's columns in order. -/
theorem fold_cells {f : List Poly × ℕ → Cell → Except Refusal (List Poly × ℕ)}
    {o : Certificate.Offsets}
    (hbits : ∀ acc cur c,
      f (acc, cur) (.bits c) = .ok (acc ++ (List.range c).map (fun j => column o (cur + j) false),
        cur + c))
    (hfield : ∀ acc cur t res, f (acc, cur) (.field t) = .ok res →
      ∃ q, Proper q.terms ∧ res = (acc ++ [q], cur)) :
    ∀ (groups : List Cell) (acc : List Poly) (cur : ℕ) (res : List Poly × ℕ),
      groups.foldlM f (acc, cur) = .ok res →
      ∃ rest, res.1 = acc ++ rest ∧ rest.length = (groups.map Cell.size).sum ∧
        (∀ p ∈ rest, Proper p.terms) ∧
        ∀ i, i < leadBits groups → rest.getD i 0 = column o (cur + i) false
  | [], acc, cur, res, h => by
    simp only [List.foldlM_nil, pure, Except.pure, Except.ok.injEq] at h
    subst h
    exact ⟨[], by simp, by simp, by simp, fun i hi => by simp [leadBits] at hi⟩
  | g :: gs, acc, cur, res, h => by
    rw [List.foldlM_cons] at h
    obtain ⟨s, hs, h⟩ := bind_ok.mp h
    cases g with
    | bits c =>
      rw [hbits] at hs
      cases hs
      obtain ⟨rest, hres, hlen, hprop, hlead⟩ := fold_cells hbits hfield gs _ _ res h
      refine ⟨(List.range c).map (fun j => column o (cur + j) false) ++ rest, by
        rw [hres, List.append_assoc], by simp [hlen, Cell.size], fun p hp => ?_, fun i hi => ?_⟩
      · rcases List.mem_append.mp hp with hp | hp
        · simp only [List.mem_map, List.mem_range] at hp
          obtain ⟨j, -, rfl⟩ := hp
          exact (cell_eval (fun _ => 0) _ false).2
        · exact hprop p hp
      · simp only [leadBits] at hi
        rw [List.getD_eq_getElem?_getD]
        by_cases hic : i < c
        · rw [List.getElem?_append_left (by simpa using hic)]
          simp [hic]
        · rw [List.getElem?_append_right (by simpa using Nat.le_of_not_lt hic)]
          simp only [List.length_map, List.length_range]
          rw [← List.getD_eq_getElem?_getD, hlead (i - c) (by omega)]
          congr 1
          omega
    | field t =>
      obtain ⟨q, hq, rfl⟩ := hfield acc cur t s hs
      obtain ⟨rest, hres, hlen, hprop, hlead⟩ := fold_cells hbits hfield gs _ _ res h
      refine ⟨q :: rest, by rw [hres]; simp, by simp [hlen, Cell.size]; omega, fun p hp => ?_,
        fun i hi => by simp [leadBits] at hi⟩
      rcases List.mem_cons.mp hp with rfl | hp
      · exact hq
      · exact hprop p hp

/-- The cells `cellsFor` gives an entry: as many as its groups count, each in normal form, and
those of its leading bit groups C's cell columns of the node in order, inside their count. -/
theorem cellsFor_spec {env : Env} {o : Certificate.Offsets} {m : ℕ} {e : Entry}
    {own : Option Poly} {shared : Bool} {cells : List Poly}
    (h : cellsFor env o m e own shared = .ok cells) (hown : ∀ w ∈ own, Proper w.terms) :
    cells.length = ((cellsOf e.lowering e.width).map Cell.size).sum ∧
    (∀ p ∈ cells, Proper p.terms) ∧
    (0 < leadBits (cellsOf e.lowering e.width) →
      ∃ p, env.body.cells.find? (·.index == m) = some p ∧
        leadBits (cellsOf e.lowering e.width) ≤ p.count ∧
        ∀ i, i < leadBits (cellsOf e.lowering e.width) →
          cells.getD i 0 = column o (p.first + i) false) := by
  unfold cellsFor at h
  simp only [Env.cellAt_eq] at h
  obtain ⟨⟨⟩, h1, h⟩ := bind_ok.mp h
  obtain ⟨⟨⟩, -, h⟩ := bind_ok.mp h
  obtain ⟨res, hfold, h⟩ := bind_ok.mp h
  simp only [pure, Except.pure, Except.ok.injEq] at h
  rw [require_ok, beq_iff_eq] at h1
  have hle : leadBits (cellsOf e.lowering e.width) ≤
      ((Option.map (fun p => (p.first, p.count))
        (env.body.cells.find? (·.index == m))).getD (0, 0)).2 := by
    rw [h1]
    exact leadBits_le (fun _ => rfl) _
  obtain ⟨rest, hres, hlen, hprop, hlead⟩ := fold_cells (o := o) (fun acc cur c => rfl)
    (fun acc cur t r hr => by
      simp only at hr
      split at hr
      · simp only [pure, Except.pure, Except.ok.injEq] at hr
        exact ⟨_, hown _ rfl, hr.symm⟩
      · simp only [pure, Except.pure, Except.ok.injEq] at hr
        exact ⟨_, (whole_eval (rowView ⟨#[], []⟩ (fun _ _ => 0) 1 0) o _ (.field t)
          (fun _ _ => 0) 1 0 rfl).2, hr.symm⟩
      · cases hr) _ _ _ _ hfold
  rw [← h, hres, List.nil_append]
  refine ⟨hlen, hprop, fun hpos => ?_⟩
  cases hheld : env.body.cells.find? (·.index == m) with
  | none =>
    rw [hheld] at hle
    simp at hle
    omega
  | some p =>
    rw [hheld] at hle hlead
    exact ⟨p, rfl, by simpa using hle, fun i hi => by simpa using hlead i hi⟩

theorem leadBits_quotient {lw : Lowering} {n : ℕ}
    (h : (∃ r, lw = .quotient r) ∨ ∃ r d, d ≠ 0 ∧ lw = .quotientBy r d) :
    2 * n ≤ leadBits (cellsOf lw n) := by
  rcases h with ⟨r, rfl⟩ | ⟨r, d, hd, rfl⟩
  · simp only [cellsOf, List.cons_append, leadBits]
    omega
  · obtain ⟨d', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd
    simp only [cellsOf, List.cons_append, leadBits]
    omega

/-- An entry's cells as its bridge takes them on a row: as many as its groups count, each in
normal form, and a quotient's first `2n` bits, C's cell columns, which its claims make `Bit`
columns; a quotient by zero has no cells, each read as 0. -/
theorem entry_cells {env : Env} {t : Table} {o : Certificate.Offsets} {P : ℕ → ℕ → GF256}
    {nv : ℕ} {pub : List GF256} (hP : t.Holds P nv pub) (hx : t.ExpanderFits)
    (hl : t.virtualLayout = expandedLayout t) {m : ℕ} {e : Entry} {own : Option Poly}
    {shared : Bool} {cells : List Poly} (h : cellsFor env o m e own shared = .ok cells)
    (hown : ∀ w ∈ own, Proper w.terms)
    (hclaims : ∀ p, env.body.cells.find? (·.index == m) = some p → ∀ j, j < p.count →
      t.virtualLayout[o.columns + (p.first + j)]? = some .bit)
    {r : ℕ} (hr : r < 2 ^ nv) :
    cells.length = ((cellsOf e.lowering e.width).map Cell.size).sum ∧
    (∀ p ∈ cells, Proper p.terms) ∧
    (((∃ rr, e.lowering = .quotient rr) ∨ ∃ rr d, e.lowering = .quotientBy rr d) →
      ∀ k, k < 2 * e.width →
        ∃ b, eval (rowView t.ast (t.virtualTrace P) (2 ^ nv) r) (cells.getD k 0) = bit b) := by
  obtain ⟨hlen, hprop, hlead⟩ := cellsFor_spec h hown
  refine ⟨hlen, hprop, fun hq k hk => ?_⟩
  by_cases hzero : ∃ rr, e.lowering = .quotientBy rr 0
  · obtain ⟨rr, hz⟩ := hzero
    rw [hz] at hlen
    simp only [cellsOf, List.map_nil, List.sum_nil, List.length_eq_zero_iff] at hlen
    subst hlen
    refine ⟨false, ?_⟩
    simp only [List.getD_nil]
    rw [(eval_zero _).1]
    simp [bit]
  · have hq' : (∃ rr, e.lowering = .quotient rr) ∨
        ∃ rr d, d ≠ 0 ∧ e.lowering = .quotientBy rr d := by
      rcases hq with h1 | ⟨rr, d, hd⟩
      · exact .inl h1
      · exact .inr ⟨rr, d, fun h0 => hzero ⟨rr, by rw [hd, h0]⟩, hd⟩
    have h2 := leadBits_quotient (n := e.width) hq'
    obtain ⟨p, hp, hcount, hcol⟩ := hlead (by omega)
    rw [hcol k (by omega)]
    rw [(eval_column (t.virtualTrace P) (2 ^ nv) r o _).1]
    exact Heka.bit_of_contains (cell_contains hP hx hl (hclaims p hp k (by omega)) hr)

end Cells

section Committed

/-- Two values of one type that fit it and take one word face are one value. -/
theorem face_inj {u w : Graph.Value} (hs : u.scalar = w.scalar) (hu : Fits u) (hw : Fits w)
    (hf : face u = face w) : u = w := by
  have hn : u.number = w.number := by
    have := congrArg Coords.toNat hf
    rw [face, face, Coords.toNat_ofNat _ (lt_of_lt_of_le hu.1
      (Nat.pow_le_pow_right (by norm_num) hu.2)),
      Coords.toNat_ofNat _ (lt_of_lt_of_le hw.1 (Nat.pow_le_pow_right (by norm_num) hw.2))] at this
    exact this
  cases u with
  | word a x =>
    cases w with
    | word b y =>
      simp only [Graph.Value.scalar, Graph.Scalar.word.injEq] at hs
      subst hs
      simp only [Graph.Value.number] at hn
      rw [BitVec.eq_of_toNat_eq hn]
    | field t c => simp [Graph.Value.scalar] at hs
  | field t c =>
    cases w with
    | word b y => simp [Graph.Value.scalar] at hs
    | field t' d =>
      simp only [Graph.Value.scalar, Graph.Scalar.field.injEq] at hs
      subst hs
      simp only [Graph.Value.number] at hn
      rw [hn]

/-- Faces holding a value of some type hold every value of that type their word reads, where it
fits: a committed value is the one its word is tied to. -/
theorem committed_hold (v : ℕ → GF256) {f : Faces} {u out : Graph.Value} (hu : Hold v f u)
    (fu : Fits u) (fo : Fits out) (hs : u.scalar = out.scalar)
    (hword : (f.word.isSome ∨ f.bits ≠ []) → eval v f.wordOf = face out) : Hold v f out := by
  by_cases hne : f.word.isSome ∨ f.bits ≠ []
  · obtain ⟨eu, -⟩ := eval_wordOf v hu fu hne
    rw [face_inj hs fu fo (eu.symm.trans (hword hne))] at hu
    exact hu
  · rw [not_or, ne_eq, not_not] at hne
    obtain ⟨hw, hb⟩ := hne
    have hw' : f.word = none := Option.not_isSome_iff_eq_none.mp hw
    refine ⟨?_, ?_, .inl hb⟩
    · intro p hp
      rw [hw'] at hp
      cases hp
    · intro p hp
      rw [hb] at hp
      cases hp

/-- A value faces hold on a row whose bits there are those of `u`, of
`u`'s type, both fitting: `u`. -/
theorem bits_value {V : ℕ → GF256} {f : Faces} {val u : Graph.Value} (hh : Hold V f val)
    (hne : f.bits ≠ [])
    (hbits : ∀ i (hi : i < f.bits.length), eval V f.bits[i] = bit (u.number.testBit i))
    (hs : val.scalar = u.scalar) (hv : Fits val) (hu : Fits u) : val = u := by
  rcases hh.2.2 with h0 | ⟨hlen, hval⟩
  · exact absurd h0 hne
  have hw : val.width = u.width := by
    cases val <;> cases u <;> simp_all [Graph.Value.scalar, Graph.Value.width]
  have hbit : ∀ a b : Bool, (bit a : GF256) = bit b → a = b := by
    intro a b h
    cases a <;> cases b <;> simp_all [bit]
  have hnum : val.number = u.number := by
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases hi : i < val.width
    · exact hbit _ _ ((hval i (by omega)).symm.trans (hbits i (by omega)))
    · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hv.1 (Nat.pow_le_pow_right (by norm_num)
        (by omega))), Nat.testBit_lt_two_pow (lt_of_lt_of_le hu.1
        (Nat.pow_le_pow_right (by norm_num) (by omega)))]
  exact face_inj hs hv hu (by simp only [face, hnum])

/-- A constant's faces at a width hold every value of that number and width. -/
theorem ofConst_hold (v : ℕ → GF256) {val : Graph.Value} (hv : Fits val) :
    Hold v (Faces.ofConst val.number val.width) val := by
  have hw : val.number < 2 ^ Coords.width GF256 :=
    lt_of_lt_of_le hv.1 (Nat.pow_le_pow_right (by norm_num) hv.2)
  refine ⟨fun p hp => ?_, fun p hp => ?_, .inr ⟨by simp [Faces.ofConst], fun k hk => ?_⟩⟩
  · simp only [Faces.ofConst, Option.mem_def, Option.some.injEq] at hp
    subst hp
    obtain ⟨e, pr⟩ := const_eval v hw
    exact ⟨by rw [e, face, coef], pr⟩
  · simp only [Faces.ofConst, List.mem_map, List.mem_range] at hp
    obtain ⟨k, -, rfl⟩ := hp
    split
    · exact (const_eval v one_lt_width).2
    · exact (const_eval v (Nat.two_pow_pos _)).2
  · simp only [Faces.ofConst, List.getElem_map, List.getElem_range]
    split
    · rename_i hb
      rw [(const_eval v one_lt_width).1, coef_one, hb]
      rfl
    · rename_i hb
      rw [(const_eval v (Nat.two_pow_pos _)).1, coef_zero]
      simp [bit, hb]

end Committed

section Select

theorem entryOf_select {ty : Graph.Scalar} {inputs : List Input} {e : Entry}
    (h : entryOf .select ty inputs = some e) :
    ∃ x y, inputs = [.term (.word 1), x, y] ∧ (x.scalar.map (· == ty)).getD true = true ∧
      (y.scalar.map (· == ty)).getD true = true ∧ e.lowering = .select ∧ e.operands = 3 ∧
      e.result = ty ∧ arithmetic ty = true ∧
      e.widths = [1, (x.scalar.map scalarBits).getD (scalarBits ty),
        (y.scalar.map scalarBits).getD (scalarBits ty)] := by
  unfold entryOf at h
  simp only [bind, Option.bind_eq_some_iff, guard] at h
  obtain ⟨_, h1, operand, hop, ⟨lw, k⟩, hlow, _, h2, _, h3, he⟩ := h
  have g1 := guard_some h1
  simp only [Bool.and_eq_true] at g1
  unfold selectOf at hlow
  split at hlow
  · rename_i x y
    dsimp only at hlow
    split at hlow
    · rename_i harms
      simp only [Option.some.injEq, Prod.mk.injEq] at hlow
      obtain ⟨rfl, rfl⟩ := hlow
      simp only [Bool.and_eq_true] at harms
      have he' := Option.some.inj he
      subst he'
      refine ⟨x, y, rfl, harms.1, harms.2, rfl, rfl, rfl, g1.2, ?_⟩
      simp [Input.scalar, scalarBits]
    · cases hlow
  · cases hlow

theorem width_of_scalar {val : Graph.Value} {ty : Graph.Scalar} (h : val.scalar = ty) :
    val.width = scalarBits ty := by
  cases val with
  | word w x =>
    simp only [Graph.Value.scalar] at h
    subst h
    rfl
  | field t c =>
    simp only [Graph.Value.scalar] at h
    subst h
    exact (towerBits_eq t).symm

theorem arm_width {i : Input} {ty : Graph.Scalar} (h : (i.scalar.map (· == ty)).getD true = true) :
    (i.scalar.map scalarBits).getD (scalarBits ty) = scalarBits ty := by
  cases hs : i.scalar with
  | none => rfl
  | some sc =>
    rw [hs] at h
    simp only [Option.map_some, Option.getD_some, beq_iff_eq] at h
    subst h
    rfl

/-- `if` on a bit by its entry: where the condition's faces hold a bit and the faces of the arm
it picks hold a value of the node's type, the lowering's faces hold that value. The other arm's
faces are read in normal form alone, whatever G's run gives that arm on the row, if anything. -/
theorem select_hold (v : ℕ → GF256) {ty : Graph.Scalar} {inputs : List Input} {e : Entry}
    {s : Site} (hen : entryOf .select ty inputs = some e)
    (hlen : s.operands.length = e.operands)
    (hval : validates e s.operands s.needWord s.needBits = true)
    {cb : BitVec 1} {val : Graph.Value} (hc : Hold v (s.op 0) (.word 1 cb))
    (hp : Hold v (s.op (if cb.getLsbD 0 then 1 else 2)) val) (fp : Fits val)
    (sp : val.scalar = ty) (ho : Formed (s.op (if cb.getLsbD 0 then 2 else 1))) :
    Hold v (lower e s).out val := by
  obtain ⟨x, y, rfl, hx, hy, hlw, hops, hres, harith, hwidths⟩ := entryOf_select hen
  have hns : ∀ a b t, e.lowering ≠ .index (.slice a b t) := by
    intro a b t h
    rw [hlw] at h
    cases h
  have r0 := ready_of_validates hval hns (k := 0) (by omega)
  have r1 := ready_of_validates hval hns (k := 1) (by omega)
  have r2 := ready_of_validates hval hns (k := 2) (by omega)
  rw [hlw, hwidths] at r0 r1 r2
  simp only [readsOf, List.getD_cons_zero, List.getD_cons_succ, arm_width hx, arm_width hy,
    beq_self_eq_true, ↓reduceIte, Nat.succ_ne_zero, beq_iff_eq] at r0 r1 r2
  have w0 : 0 < scalarBits ty := by
    cases ty with
    | word w =>
      simp only [arithmetic, Bool.and_eq_true, decide_eq_true_eq] at harith
      simp only [scalarBits]
      omega
    | field t => cases t <;> decide
    | int i => simp [arithmetic] at harith
  refine lower_select v hlw hc (r0.2 rfl) hp fp (by rw [hres]; exact width_of_scalar sp)
    (by rw [hres]; exact w0) ?_ ho
  rw [width_of_scalar sp]
  cases cb.getLsbD 0
  · exact r2
  · exact r1

end Select

section Columns

/-- A whole column on a row holding the limbs of a value of its
type reads the value's face. -/
theorem whole_face {ast : ConstraintAst GF256} (VT : ℕ → ℕ → GF256) (height R : ℕ)
    (o : Certificate.Offsets) {w : ℕ} {ty : Graph.Scalar} {val : Graph.Value}
    (hs : val.scalar = ty) (hfit : val.number < 2 ^ val.width)
    (hw : ∀ k, k < limbs ty →
      VT (o.columns + (w + k)) R = Coords.ofNat (limbOf ty val.number k)) :
    eval (rowView ast VT height R) (whole o w ty false) = face val ∧
      Proper (whole o w ty false).terms := by
  have hv : val.number < 2 ^ scalarBits ty := width_of_scalar hs ▸ hfit
  obtain ⟨ew, pw⟩ := whole_eval (rowView ast VT height R) o w ty VT height R rfl
  refine ⟨?_, pw⟩
  rw [ew, face]
  generalize val.number = v at hv hw ⊢
  split
  · rename_i h2
    have hg := limbs_two h2
    have h0 := hw 0 (by rw [hg]; decide)
    have h1 := hw 1 (by rw [hg]; decide)
    simp only [limbOf, h2, ↓reduceIte, beq_self_eq_true, Nat.add_zero] at h0
    simp only [limbOf, h2, ↓reduceIte, Nat.one_ne_zero, beq_iff_eq] at h1
    have hv' : v < 2 ^ 256 := by rw [hg] at hv; exact hv
    have hlo : v % 2 ^ 128 < 2 ^ 128 := Nat.mod_lt _ (Nat.two_pow_pos _)
    have hhi : v / 2 ^ 128 < 2 ^ 128 := by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← pow_add]
      exact hv'
    have hwd : Coords.width GF256 = 256 := rfl
    have clo : ColumnType.b128.Contains (VT (o.columns + w) R) := by
      rw [h0]
      show Coords.toNat _ < _
      rw [Coords.toNat_ofNat _ (by rw [hwd]; omega)]
      exact hlo
    have chi : ColumnType.b128.Contains (VT (o.columns + (w + 1)) R) := by
      rw [h1]
      show Coords.toNat _ < _
      rw [Coords.toNat_ofNat _ (by rw [hwd]; omega)]
      exact hhi
    rw [whole_gf256 clo chi, h0, h1, Coords.toNat_ofNat _ (by rw [hwd]; omega),
      Coords.toNat_ofNat _ (by rw [hwd]; omega), Nat.mod_add_div]
  · rename_i h2
    have h0 := hw 0 (limbs_pos _)
    simp only [limbOf, h2, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at h0
    exact h0

/-- A fixed column's placement on a row where its word holds the limbs of a value of its type and
its bits the value's bits holds the value. -/
theorem column_placed_hold {ast : ConstraintAst GF256} (VT : ℕ → ℕ → GF256) (height R : ℕ)
    {o : Certificate.Offsets} {p : Certificate.Place} {ty : Graph.Scalar} {val : Graph.Value}
    (hs : val.scalar = ty) (hfit : val.number < 2 ^ val.width)
    (hw : ∀ w, p.word = some w → ∀ k, k < limbs ty →
      VT (o.columns + (w + k)) R = Coords.ofNat (limbOf ty val.number k))
    (hb : ∀ k, k < p.count → VT (o.columns + (p.first + k)) R = bit (val.number.testBit k))
    (hc : p.count = 0 ∨ p.count = scalarBits ty) :
    Hold (rowView ast VT height R) (placed o p ty false) val := by
  refine placed_holds (rowView ast VT height R) (width_of_scalar hs)
    (fun w hw' => whole_face VT height R o hs hfit (hw w hw')) ?_
  rcases hc with h0 | hn
  · exact .inl h0
  · refine .inr ⟨hn, fun k hk => ?_⟩
    rw [(eval_column VT height R o _).1, hb k hk]

/-- A sum over a list in which each term is a weight times a 0 or 1, at most one of them 1: the
weight of that term, or zero. -/
theorem sum_one_hot {α : Type} (l : List α) (w on : α → GF256)
    (hon : ∀ x ∈ l, on x = 0 ∨ on x = 1)
    (hone : ∀ x ∈ l, ∀ y ∈ l, on x = 1 → on y = 1 → x = y) (hnd : l.Nodup) :
    (l.map fun x => w x * on x).sum = 0 ∧ (∀ x ∈ l, on x = 0) ∨
      ∃ x ∈ l, on x = 1 ∧ (l.map fun x => w x * on x).sum = w x := by
  induction l with
  | nil => exact .inl ⟨by simp, by simp⟩
  | cons a l ih =>
    have hnd' := (List.nodup_cons.mp hnd)
    rcases ih (fun x hx => hon x (List.mem_cons_of_mem _ hx))
      (fun x hx y hy => hone x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy)) hnd'.2
      with ⟨hs, hz⟩ | ⟨x, hx, hox, hs⟩
    · rcases hon a List.mem_cons_self with ha | ha
      · refine .inl ⟨by simp [hs, ha], fun y hy => ?_⟩
        rcases List.mem_cons.mp hy with rfl | hy
        · exact ha
        · exact hz y hy
      · exact .inr ⟨a, List.mem_cons_self, ha, by simp [hs, ha]⟩
    · rcases hon a List.mem_cons_self with ha | ha
      · exact .inr ⟨x, List.mem_cons_of_mem _ hx, hox, by simp [hs, ha]⟩
      · have := hone a List.mem_cons_self x (List.mem_cons_of_mem _ hx) ha hox
        subst this
        exact absurd hx hnd'.1

/-- Sums over a column's one-hot bits on a row where each is 0 or 1, at most one set, and the value
of the one set, or zero where none is, is `v`: the set bits' values sum to `v`'s word face, and the
set bits whose value has bit `i` to `v`'s bit there, each sum in normal form. -/
theorem hot_sums (V : ℕ → GF256) {values : List ℕ} {cells : List Poly}
    (hlen : cells.length = values.length) (hvals : ∀ c ∈ values, c < 2 ^ Coords.width GF256)
    (hprop : ∀ q ∈ cells, Proper q.terms) (hnd : cells.Nodup)
    (hon : ∀ j (hj : j < cells.length), eval V cells[j] = 0 ∨ eval V cells[j] = 1)
    (hone : ∀ i j (hi : i < cells.length) (hj : j < cells.length),
      eval V cells[i] = 1 → eval V cells[j] = 1 → i = j)
    {v : ℕ} (hv0 : (∀ j (hj : j < cells.length), eval V cells[j] = 0) → v = 0)
    (hv1 : ∀ j (hj : j < cells.length) (hj' : j < values.length), eval V cells[j] = 1 →
      v = values[j])
    {gw gb : ℕ × Poly → Poly} (hgw : ∀ c q, gw (c, q) = Poly.scale c q)
    (hgb : ∀ c q, gb (c, q) = q) :
    (eval V (Poly.sum (((values.zip cells).filter (·.1 != 0)).map gw)) = coef v ∧
      Proper (Poly.sum (((values.zip cells).filter (·.1 != 0)).map gw)).terms) ∧
    ∀ i, eval V (Poly.sum (((values.zip cells).filter (·.1.testBit i)).map gb)) =
        bit (v.testBit i) ∧
      Proper (Poly.sum (((values.zip cells).filter (·.1.testBit i)).map gb)).terms := by
  have hmem : ∀ x ∈ values.zip cells, ∃ j, ∃ hj : j < cells.length, ∃ hj' : j < values.length,
      x = (values[j], cells[j]) := by
    intro x hx
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
    have hj' : j < cells.length := by simp at hj; omega
    exact ⟨j, hj', by omega, by simp [List.getElem_zip]⟩
  have hon' : ∀ x ∈ values.zip cells, eval V x.2 = 0 ∨ eval V x.2 = 1 := by
    intro x hx
    obtain ⟨j, hj, -, rfl⟩ := hmem x hx
    exact hon j hj
  have hone' : ∀ x ∈ values.zip cells, ∀ y ∈ values.zip cells,
      eval V x.2 = 1 → eval V y.2 = 1 → x = y := by
    intro x hx y hy
    obtain ⟨i, hi, -, rfl⟩ := hmem x hx
    obtain ⟨j, hj, -, rfl⟩ := hmem y hy
    intro h1 h2
    obtain rfl := hone i j hi hj h1 h2
    rfl
  have hndz : (values.zip cells).Nodup := by
    have hm : (values.zip cells).map Prod.snd = cells := List.map_snd_zip (by omega)
    exact List.Nodup.of_map _ (hm ▸ hnd)
  have hset : ∀ j (hj : j < cells.length) (hj' : j < values.length),
      (values[j], cells[j]) ∈ values.zip cells := fun j hj hj' =>
    List.mem_iff_getElem.mpr ⟨j, by simp; omega, by simp [List.getElem_zip]⟩
  have sums : ∀ (P : ℕ × Poly → Bool) (w : ℕ × Poly → GF256),
      ((((values.zip cells).filter P).map fun x => w x * eval V x.2).sum = 0 ∧
        ∀ x ∈ (values.zip cells).filter P, eval V x.2 = 0) ∨
      ∃ x ∈ (values.zip cells).filter P, eval V x.2 = 1 ∧
        (((values.zip cells).filter P).map fun x => w x * eval V x.2).sum = w x :=
    fun P w => sum_one_hot _ w (fun x => eval V x.2)
      (fun x hx => hon' x (List.mem_of_mem_filter hx))
      (fun x hx y hy => hone' x (List.mem_of_mem_filter hx) y (List.mem_of_mem_filter hy))
      (hndz.filter P)
  have which : (∀ j (hj : j < cells.length), eval V cells[j] = 0) ∨
      ∃ j, ∃ hj : j < cells.length, ∃ hj' : j < values.length, eval V cells[j] = 1 := by
    by_cases h : ∀ j (hj : j < cells.length), eval V cells[j] = 0
    · exact .inl h
    · push Not at h
      obtain ⟨j, hj, hne⟩ := h
      exact .inr ⟨j, hj, by omega, (hon j hj).resolve_left hne⟩
  have cellOf : ∀ x ∈ values.zip cells, Proper x.2.terms := by
    intro x hx
    obtain ⟨j, hj, -, rfl⟩ := hmem x hx
    exact hprop _ (List.getElem_mem hj)
  constructor
  · have hscale : ∀ x ∈ (values.zip cells).filter (·.1 != 0),
        eval V (Poly.scale x.1 x.2) = coef x.1 * eval V x.2 ∧
          Proper (Poly.scale x.1 x.2).terms := by
      intro x hx
      have hm := List.mem_of_mem_filter hx
      obtain ⟨j, hj, hj', hxj⟩ := hmem x hm
      have h1 : x.1 < 2 ^ Coords.width GF256 := by
        rw [hxj]
        exact hvals _ (List.getElem_mem hj')
      exact scale_eval V h1 (cellOf x hm)
    obtain ⟨e, pe⟩ := sum_eval V (ps := ((values.zip cells).filter (·.1 != 0)).map gw)
      (fun q hq => by
        obtain ⟨⟨c, q'⟩, hx, rfl⟩ := List.mem_map.mp hq
        rw [hgw]
        exact (hscale (c, q') hx).2)
    refine ⟨?_, pe⟩
    rw [e, List.map_map]
    have hcongr : ((((values.zip cells).filter (·.1 != 0)).map (eval V ∘ gw))).sum =
        (((values.zip cells).filter (·.1 != 0)).map fun x => coef x.1 * eval V x.2).sum := by
      congr 1
      apply List.map_congr_left
      intro x hx
      obtain ⟨c, q⟩ := x
      rw [Function.comp_apply, hgw]
      exact (hscale (c, q) hx).1
    rw [hcongr]
    rcases sums (·.1 != 0) (fun x => coef x.1) with ⟨hs, hz⟩ | ⟨x, hx, hox, hs⟩
    · rw [hs]
      rcases which with hall | ⟨j, hj, hj', h1⟩
      · rw [hv0 hall, coef_zero]
      · by_cases h0 : values[j] = 0
        · rw [hv1 j hj hj' h1, h0, coef_zero]
        · have := hz _ (List.mem_filter.mpr ⟨hset j hj hj', by simpa using h0⟩)
          rw [this] at h1
          exact absurd h1 zero_ne_one
    · rw [hs]
      obtain ⟨j, hj, hj', rfl⟩ := hmem x (List.mem_of_mem_filter hx)
      rw [hv1 j hj hj' hox]
  · intro i
    obtain ⟨e, pe⟩ := sum_eval V (ps := ((values.zip cells).filter (·.1.testBit i)).map gb)
      (fun q hq => by
        obtain ⟨⟨c, q'⟩, hx, rfl⟩ := List.mem_map.mp hq
        rw [hgb]
        exact cellOf (c, q') (List.mem_of_mem_filter hx))
    refine ⟨?_, pe⟩
    rw [e, List.map_map]
    have hcongr : ((((values.zip cells).filter (·.1.testBit i)).map (eval V ∘ gb))).sum =
        (((values.zip cells).filter (·.1.testBit i)).map
          fun x => (fun _ => (1 : GF256)) x * eval V x.2).sum := by
      congr 1
      apply List.map_congr_left
      intro ⟨c, q⟩ _
      simp only [Function.comp_apply, hgb, one_mul]
    rw [hcongr]
    rcases sums (·.1.testBit i) (fun _ => 1) with ⟨hs, hz⟩ | ⟨x, hx, hox, hs⟩
    · rw [hs]
      rcases which with hall | ⟨j, hj, hj', h1⟩
      · rw [hv0 hall]
        simp [bit]
      · by_cases hb : values[j].testBit i = true
        · have := hz _ (List.mem_filter.mpr ⟨hset j hj hj', by simpa using hb⟩)
          rw [this] at h1
          exact absurd h1 zero_ne_one
        · rw [hv1 j hj hj' h1]
          simp [bit, hb]
    · rw [hs]
      obtain ⟨j, hj, hj', rfl⟩ := hmem x (List.mem_of_mem_filter hx)
      have hb : values[j].testBit i = true := by simpa using (List.mem_filter.mp hx).2
      rw [hv1 j hj hj' hox, hb]
      simp [bit]

end Columns

end Heka.Sound
