-- SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
-- SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
-- SPDX-License-Identifier: MIT OR Apache-2.0

module

public import Heka.Sound.Held.Columns
public import Heka.Sound.Held.Streams
public import Heka.Sound.Link
public import Heka.Sound.Tape

/-!
# What a key reads

A bus ties values only through keys, and the call steps need each key to read the value G's run
gives. An operand that a bus key takes as a value of type `ty`, read on a row where G's run agrees
with the trace, gets from G's run a fitting value of that type, which the key's slots read whole
there (`arg_keyed`). A key takes a node by its face's whole columns or its one bit column
(`keyColumns_face`), a node that reads a fixed column by the column's placement
(`keyColumns_column`), and a constant by its limbs, one slot for each limb of its type
(`argSlots_length`, `ownSlots_length`). Read the other way, a value that a node's own slots read
whole on a row is the one its faces hold there (`own_keyed_hold`).

A table function that answers by `args` answers its callers on two buses. On `args`,
the own slots of the inputs it keys, those its callers do not pass by tape (`mem_keyed`),
appear in slot order on the row where they are keyed (`keyedRow`, `answer_args_eq`).
On `ret`, its results' slots appear on the row where they are all ready (`readyRow`,
`answer_ret_eq`). `Env.seeds` reads both rows at the table's top (`seeds_answer`).

The trace of such a table's seat holds the tape G runs it on wherever each input takes
a value its readers hold (`Held.InputWant`, `tapeHeld_args`). The readers are the input's
own cells where C commits it (`Held.inputWant_live`), and otherwise the stream row that
reads it as an element (`Held.inputWant_element`). An input the table keys takes the value
its key slots read on the row where the inputs are keyed (`Held.keyed_want`). An input
passed by tape has no key, and the step of the call gives its value from the caller's tape.
-/

@[expose] public section

namespace Heka.Sound

open Statement Hekate Heka.Check

/-- `argSlots` accepted on a node: the node is of the type it is keyed as, and its slots are the
columns `keyColumns` gives it. -/
theorem argSlots_node {env : Env} {b : Certificate.Body} {o : Certificate.Offsets}
    {ty : Graph.Scalar} {m : ℕ} {sl : List Slot} (h : argSlots env b o ty (.node m) = .ok sl) :
    typedAs env ty (.node m) = true ∧ ∃ cs, keyColumns env b (m - env.base.nodes) = some cs ∧
      sl = cs.map fun c => .column (o.columns + c) := by
  simp only [argSlots] at h
  obtain ⟨⟨⟩, hty, h⟩ := bind_ok.mp h
  rw [require_ok] at hty
  split at h
  · rename_i cs hcs
    simp only [pure, Except.pure, Except.ok.injEq] at h
    exact ⟨hty, cs, hcs, h.symm⟩
  · simp [throw, throwThe, MonadExceptOf.throw] at h

/-- The columns a key takes a node that reads no fixed column by: its face's whole columns, or
its one bit column. -/
theorem keyColumns_face {env : Env} {b : Certificate.Body} {k : ℕ}
    (hk : k < env.table.nodes.length) (hcol : ∀ c, env.table.nodes[k].op ≠ .column c)
    {cs : List ℕ} (h : keyColumns env b k = some cs) :
    ∃ p, faceOf env k = some p ∧
      ((∃ w, p.word = some w ∧ cs = (List.range (limbs env.table.nodes[k].ty)).map (w + ·)) ∨
        (p.word = none ∧ p.count = 1 ∧ cs = [p.first])) := by
  have hw : wholeColumns env k = some cs := by
    unfold keyColumns at h
    simp only [Env.nodes_getElem?, List.getElem?_eq_getElem hk, Option.bind_eq_bind,
      Option.bind_some] at h
    cases hop : env.table.nodes[k].op with
    | column c => exact absurd hop (hcol c)
    | _ => simpa [hop] using h
  unfold wholeColumns at hw
  simp only [Option.bind_eq_bind, Env.nodes_getElem?, List.getElem?_eq_getElem hk] at hw
  cases hf : faceOf env k with
  | none => simp [hf] at hw
  | some p =>
    simp only [hf, Option.bind_some] at hw
    refine ⟨p, rfl, ?_⟩
    cases hpw : p.word with
    | some w =>
      simp only [hpw, pure, Option.some.injEq] at hw
      exact .inl ⟨w, rfl, hw.symm⟩
    | none =>
      simp only [hpw] at hw
      split at hw
      · rename_i hc
        simp only [pure, Option.some.injEq] at hw
        exact .inr ⟨rfl, by simpa using hc, hw.symm⟩
      · cases hw

/-- The columns a key takes a node reading fixed column `c` by: the column's placement's whole
columns, or its one bit column. -/
theorem keyColumns_column {env : Env} {b : Certificate.Body} {k : ℕ}
    (hk : k < env.table.nodes.length) {c : ℕ} (hop : env.table.nodes[k].op = .column c)
    {cs : List ℕ} (h : keyColumns env b k = some cs) :
    ∃ p, b.columns.find? (·.index == c) = some p ∧
      ((∃ w, p.word = some w ∧ cs = (List.range (limbs env.table.nodes[k].ty)).map (w + ·)) ∨
        (p.word = none ∧ p.count = 1 ∧ cs = [p.first])) := by
  unfold keyColumns at h
  simp only [Env.nodes_getElem?, List.getElem?_eq_getElem hk, Option.bind_eq_bind,
    Option.bind_some, hop] at h
  cases hf : b.columns.find? (·.index == c) with
  | none => simp [hf] at h
  | some p =>
    simp only [hf, Option.bind_some] at h
    refine ⟨p, rfl, ?_⟩
    cases hpw : p.word with
    | some w =>
      simp only [hpw, pure, Option.some.injEq] at h
      exact .inl ⟨w, rfl, h.symm⟩
    | none =>
      simp only [hpw] at h
      split at h
      · rename_i hc
        simp only [pure, Option.some.injEq] at h
        exact .inr ⟨rfl, by simpa using hc, h.symm⟩
      · cases h

/-- A key's slots for an operand number its type's limbs. -/
theorem argSlots_length {H : Held} (hf : H.Facts) {ty : Graph.Scalar} {a : Graph.Arg}
    {sl : List Slot} (h : argSlots H.env H.env.body H.o ty a = .ok sl) : sl.length = limbs ty := by
  have hone : ∀ {t : Graph.Scalar} {count : ℕ}, count = 1 → (count = 0 ∨ count = scalarBits t) →
      limbs t = 1 := by
    intro t count h1 hc
    rcases hc with hc | hc
    · omega
    · cases t with
      | field tw => cases tw <;> simp_all [scalarBits, towerBits]
      | word w => rfl
      | int i => rfl
  cases a with
  | node m =>
    obtain ⟨htyped, cs, hkc, rfl⟩ := argSlots_node h
    rw [List.length_map]
    have hk : m - H.env.base.nodes < H.env.table.nodes.length := by
      unfold keyColumns at hkc
      cases hn : H.env.table.nodes[m - H.env.base.nodes]? with
      | none => simp [hn] at hkc
      | some _ => exact (List.getElem?_eq_some_iff.mp hn).1
    have hty : H.env.table.nodes[m - H.env.base.nodes].ty = ty := by
      simp only [typedAs, Env.nodes_getElem?, List.getElem?_eq_getElem hk, Option.any_some,
        beq_iff_eq] at htyped
      exact htyped
    by_cases hcol : ∃ c, H.env.table.nodes[m - H.env.base.nodes].op = .column c
    · obtain ⟨c, hop⟩ := hcol
      obtain ⟨pc, hfind, hcs⟩ := keyColumns_column hk hop hkc
      rcases hcs with ⟨w, -, rfl⟩ | ⟨-, hc1, rfl⟩
      · simp [hty]
      · have hpc := List.mem_of_find?_eq_some hfind
        have hpci : pc.index = c := by simpa using List.find?_some hfind
        obtain ⟨hcount, -⟩ := valuesClasses_record hf.valuesOk hpc
        have htypes : types H.env.cx.graph = .ok () := hf.typesOk
        obtain ⟨col, hgcol, hcty⟩ := types_column htypes hf.tableAt hk hop
        have hcx : H.env.cx.columns[pc.index]? = some col := by
          rw [hpci, hf.context]
          simpa [Context.of] using hgcol
        rw [hcx] at hcount
        simp only [Option.map_some, Option.getD_some] at hcount
        rw [hcty, hty] at hcount
        rw [List.length_singleton, hone hc1 hcount]
    · obtain ⟨pf, hfo, hcs⟩ := keyColumns_face hk (fun c hc => hcol ⟨c, hc⟩) hkc
      rw [faceOf_eq] at hfo
      rcases hcs with ⟨w, -, rfl⟩ | ⟨-, hc1, rfl⟩
      · simp [hty]
      · have hpf := List.mem_of_find?_eq_some hfo
        have hpidx : pf.index = H.env.base.nodes + (m - H.env.base.nodes) := by
          simpa using List.find?_some hfo
        obtain ⟨node, hnode, -, hcount⟩ := facesHold_face hf.facesOk hpf
        rw [hpidx, Nat.add_sub_cancel_left, List.getElem?_eq_getElem hk,
          Option.some.injEq] at hnode
        subst hnode
        rw [hty] at hcount
        rw [List.length_singleton, hone hc1 hcount]
  | const cc =>
    simp only [argSlots] at h
    split at h
    · simp only [pure, Except.pure, Except.ok.injEq] at h
      subst h
      simp
    · simp [throw, throwThe, MonadExceptOf.throw] at h

/-- A node's own key slots number its type's limbs. -/
theorem ownSlots_length {H : Held} (hf : H.Facts) {m : ℕ} {sl : List Slot}
    (h : ownSlots H.env H.env.body H.o m = .ok sl) :
    ∃ node, H.env.table.nodes[m - H.env.base.nodes]? = some node ∧ sl.length = limbs node.ty := by
  unfold ownSlots at h
  split at h
  · rename_i node hnode
    rw [Env.nodes_getElem?] at hnode
    exact ⟨node, hnode, argSlots_length hf h⟩
  · simp [throw, throwThe, MonadExceptOf.throw] at h

/-- An operand a key takes as a value of type `ty`, read on a row where the run agrees with the
trace: G's run passes it a value of that type, fitting it, which its key's slots read whole there.
-/
theorem arg_keyed {H : Held} (hf : H.Facts) {g : Graph} {pl : Graph.Placed}
    {tape : List (Option Graph.Value)} (wf : (H.sim g pl tape).WF) {r : Graph.Run}
    {sc : Option ℕ} {q n : ℕ} (ha : (H.sim g pl tape).Agrees r sc q n) {a : Graph.Arg}
    {ty : Graph.Scalar} (harith : arithmetic ty = true) {sl : List Slot}
    (hsl : argSlots H.env H.env.body H.o ty a = .ok sl) {row : ℕ}
    (hread : ∀ m, a = .node m → ∃ k p, H.env.target ⟨sc, q, row, a⟩ = .ok (some (k, p)) ∧
      k < n ∧ H.cl.Live H.env k p ∧ H.cl.Reads H.env k p row) :
    ∃ v, Graph.argOf g.consts pl r ty a = some v ∧ Fits v ∧
      wholeOf ty (sl.map (slotOn (H.t.virtualTrace H.P) (H.blk * H.h.block + row))) = face v := by
  have hgr : H.env.cx.graph = g := wf.graph
  cases a with
  | node m =>
    obtain ⟨k, p, ht, hkn, hlive, hrec⟩ := hread m rfl
    obtain ⟨v, hv, hvs, hfit, hhold⟩ := read_hold hf.trace hf.shapes hf.fit hf.pass hf.facesOk
      (Held.copied hf) hf.rootsOk hf.inc hf.range hf.count hf.placedSome hf.inside
      (Held.fixed_hold hf) (Held.agrees_reads ha)
      (rd := ⟨sc, q, row, .node m⟩) rfl rfl ht hkn hlive hrec
    obtain ⟨mm, hmm, hkm, hlo, hhi, hloc, hruns⟩ := target_spec ht
    simp only [Graph.Arg.node.injEq] at hmm
    subst mm
    have hk : k < H.env.table.nodes.length := by omega
    have hbk : H.env.base.nodes + k = m := by omega
    obtain ⟨htyped, cs, hkc, hsl'⟩ := argSlots_node hsl
    rw [← hkm] at hkc
    have hnty : H.env.table.nodes[k].ty = ty := by
      simp only [typedAs, ← hkm, Env.nodes_getElem?, List.getElem?_eq_getElem hk,
        Option.any_some, beq_iff_eq] at htyped
      exact htyped
    have hvty : v.scalar = ty := by
      rw [hvs, ← hnty]
      simp [List.getElem?_eq_getElem hk]
    refine ⟨v, ?_, hfit, ?_⟩
    · rw [hbk] at hv
      simp [Graph.argOf, Graph.operand, hv, Graph.Operand.typed, hvty]
    · rw [hsl', List.map_map]
      have hcomp : (slotOn (H.t.virtualTrace H.P) (H.blk * H.h.block + row) ∘
          fun c => Slot.column (H.o.columns + c)) =
          fun c => H.t.virtualTrace H.P (H.o.columns + c) (H.blk * H.h.block + row) := rfl
      rw [hcomp]
      by_cases hcol : ∃ c, H.env.table.nodes[k].op = .column c
      · obtain ⟨c, hop⟩ := hcol
        obtain ⟨pc, hfind, hcs⟩ := keyColumns_column hk hop hkc
        have hpc : pc ∈ H.env.body.columns := List.mem_of_find?_eq_some hfind
        have hpci : pc.index = c := by simpa using List.find?_some hfind
        have htypes : types g = .ok () := by rw [← hgr]; exact hf.typesOk
        have htab : g.tables[H.env.index]? = some H.env.table := by
          rw [← hgr]
          exact hf.tableAt
        obtain ⟨col, hgcol, hcty⟩ := types_column htypes htab hk hop
        have hcxcol : H.env.cx.columns[c]? = some col := by
          rw [hf.context, hgr]
          simpa [Context.of] using hgcol
        obtain ⟨it, hit⟩ : ∃ it, H.env.frames.at ((H.env.scopes[k]?).getD none) p = some it := by
          unfold Env.runs at hruns
          cases hat : H.env.frames.at ((H.env.scopes[k]?).getD none) p with
          | none => rw [hat] at hruns; cases hruns
          | some it => exact ⟨it, rfl⟩
        obtain ⟨v', hv', -, hgood⟩ := ha k hkn p hloc hlive
        have hvv : v' = v := by
          have hv'' : r.value pl (H.env.base.nodes + k) = some v' := hv'
          rw [hv, Option.some.injEq] at hv''
          exact hv''.symm
        subst hvv
        have hcolv := hgood.2.2.1 c it (by simp [List.getElem?_eq_getElem hk, hop]) hit
        rw [hgr] at hcolv
        obtain ⟨col', hcol', owner, counter, hfit_, hnum, -⟩ := column_some hcolv
        rw [hgcol, Option.some.injEq] at hcol'
        subst hcol'
        obtain ⟨hin, hsteady⟩ := Held.column_read hf hk hop hit hlive hrec
        obtain ⟨owner', counter', hfind', hcr⟩ := valuesClasses_column hf.pinsOk hf.classesOk
          hf.loopsLen
          (fun _ hk => Held.scopes hf hk) hf.valuesOk hpc (by rw [hpci]; exact hcxcol) hk
          (by rw [hpci]; exact hop) hit hlive
        rw [hfit_, Option.some.injEq, Prod.mk.injEq] at hfind'
        obtain ⟨-, rfl⟩ := hfind'
        have hvs' : v'.scalar = col.ty := by rw [hcty, hnty]; exact hvty
        have hplaced := Held.column_placed hf hpc (by rw [hpci]; exact hcxcol)
          (columnRead_steady hpc (by rw [hpci]; exact hcxcol) (by rw [hpci]; exact hsteady)
            hf.inside (by rw [hnum]; exact hcr H.blk hf.inside))
          (Held.block_lt hf hin) hvs' hfit
        rw [← hcty] at hcs
        rw [← hnty, ← hcty]
        exact hold_keyed hplaced hvs' hfit hcs
      · obtain ⟨pf, hfo, hcs⟩ := keyColumns_face hk (fun c hc => hcol ⟨c, hc⟩) hkc
        rw [faceOf_eq] at hfo
        have hpmem : pf ∈ H.env.body.faces := List.mem_of_find?_eq_some hfo
        have hpidx : pf.index = H.env.base.nodes + k := by simpa using List.find?_some hfo
        rw [faces_committed hf.pass hf.facesOk hk hpmem hpidx hfo, rowView_through] at hhold
        rw [hnty] at hhold hcs
        exact hold_keyed hhold hvty hfit hcs
  | const cc =>
    simp only [argSlots] at hsl
    split at hsl
    · rename_i v hv
      simp only [pure, Except.pure, Except.ok.injEq] at hsl
      subst hsl
      have hargOf : Graph.argOf g.consts pl r ty (.const cc) = some v := by
        rw [← hv]
        unfold constAs
        rw [hgr]
        rfl
      obtain ⟨o, -, hot⟩ := argOf_operand hargOf
      have hvs := typed_scalar hot
      have hfit : Fits v := argOf_fits harith (fun _ _ h => by cases h) hargOf
      refine ⟨v, hargOf, hfit, ?_⟩
      rw [List.map_map]
      have hcomp : (slotOn (H.t.virtualTrace H.P) (H.blk * H.h.block + row) ∘
          fun j => Slot.const (limbOf ty v.number j)) =
          fun j => Coords.ofNat (limbOf ty v.number j) := rfl
      rw [hcomp]
      exact limbs_whole hvs hfit.1
    · simp [throw, throwThe, MonadExceptOf.throw] at hsl

/-- A node that reads no fixed column, keyed by its own slots: where its key's slots read a value
of its type whole on a row of the trace, its faces hold that value there. -/
theorem own_keyed_hold {H : Held} (hf : H.Facts) {k : ℕ} (hk : k < H.env.table.nodes.length)
    (hcol : ∀ c, H.env.table.nodes[k].op ≠ .column c) {sl : List Slot}
    (hsl : ownSlots H.env H.env.body H.o (H.env.base.nodes + k) = .ok sl) {R : ℕ}
    (hR : R < 2 ^ H.nv) {v : Graph.Value} (hvs : v.scalar = H.env.table.nodes[k].ty)
    (hfit : Fits v)
    (hw : wholeOf H.env.table.nodes[k].ty (sl.map (slotOn (H.t.virtualTrace H.P) R)) = face v) :
    Hold (H.view R) (H.faces.getD k default) v := by
  unfold ownSlots at hsl
  simp only [Nat.add_sub_cancel_left, Env.nodes_getElem?, List.getElem?_eq_getElem hk] at hsl
  obtain ⟨-, cs, hkc, hsl'⟩ := argSlots_node hsl
  rw [Nat.add_sub_cancel_left] at hkc
  obtain ⟨pf, hfo, hcs⟩ := keyColumns_face hk hcol hkc
  rw [faceOf_eq] at hfo
  have hpmem : pf ∈ H.env.body.faces := List.mem_of_find?_eq_some hfo
  have hpidx : pf.index = H.env.base.nodes + k := by simpa using List.find?_some hfo
  rw [faces_committed hf.pass hf.facesOk hk hpmem hpidx hfo, Held.view_through]
  have hnodep : H.env.table.nodes[pf.index - H.env.base.nodes]? = some H.env.table.nodes[k] := by
    rw [hpidx, Nat.add_sub_cancel_left, List.getElem?_eq_getElem hk]
  obtain ⟨u, hus, hfu, hhu⟩ := hf.placedSome pf hpmem _ hnodep R hR
  have hu := hold_keyed hhu hus hfu hcs
  rw [hsl', List.map_map] at hw
  have hcomp : (slotOn (H.t.virtualTrace H.P) R ∘ fun c => Slot.column (H.o.columns + c)) =
      fun c => H.t.virtualTrace H.P (H.o.columns + c) R := rfl
  rw [hcomp, hu] at hw
  have huv := face_inj (hus.trans hvs.symm) hfu hfit hw
  subst huv
  exact hhu

/-- The row a table function's results are all ready on at table top, where its `ret` answer
keys them. -/
def readyRow (env : Env) : ℕ :=
  (env.table.results.map fun
    | .node m => (env.ready none (m - env.base.nodes)).getD 0
    | .const _ => 0).foldl max 0

/-- Row a table function keys its inputs on in its
`args` answer, the last row any of them sits on. -/
def keyedRow (env : Env) : ℕ :=
  (env.keyed.map fun m => env.row (m - env.base.nodes)).foldl max 0

/-- Inputs that a table function keys in its `args` answer are those no caller passes by tape. -/
theorem mem_keyed {env : Env} {m : ℕ} :
    m ∈ env.keyed ↔ ∃ j, (inputsBySlot env.table env.base.nodes)[j]? = some m ∧
      env.cx.passes env.index j = false := by
  unfold Env.keyed
  rw [List.mem_map]
  constructor
  · rintro ⟨⟨m', j⟩, hx, rfl⟩
    obtain ⟨hz, hpass⟩ := List.mem_filter.mp hx
    have hpass' : (!env.cx.passes env.index j) = true := hpass
    exact ⟨j, List.mem_zipIdx_iff_getElem?.mp hz, by simpa using hpass'⟩
  · rintro ⟨j, hj, hpass⟩
    refine ⟨(m, j), List.mem_filter.mpr ⟨List.mem_zipIdx_iff_getElem?.mpr hj, ?_⟩, rfl⟩
    show (!env.cx.passes env.index j) = true
    rw [hpass]
    rfl

/-- `Env.seeds` accepted for a table function. Each of its results
is read at table top on the row they are all ready on, and, where it
answers by `args`, each input it keys on the row they are keyed on. -/
theorem seeds_answer {env : Env} {seeds : List Read} (h : env.seeds = .ok seeds)
    (h0 : env.index ≠ 0) :
    (∀ a ∈ env.table.results, (⟨none, 0, readyRow env, a⟩ : Read) ∈ seeds) ∧
    (env.table.protocol = .args → ∀ m ∈ env.keyed,
      (⟨none, 0, keyedRow env, .node m⟩ : Read) ∈ seeds) := by
  unfold Env.seeds at h
  simp only at h
  obtain ⟨r1, h1, h⟩ := bind_ok.mp h
  obtain ⟨r2, h2, h⟩ := bind_ok.mp h
  obtain ⟨r3, h3, h⟩ := bind_ok.mp h
  split at h
  · split at h
    · rename_i hargs
      simp only [↓reduceIte, pure, Except.pure, Except.ok.injEq] at h
      subst h
      refine ⟨fun a ha => ?_, fun _ m hm => ?_⟩
      · exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨a, ha, rfl⟩))
      · exact List.mem_append_right _ (List.mem_map.mpr ⟨m, hm, rfl⟩)
    · rename_i hargs
      simp only [Bool.false_eq_true, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at h
      subst h
      refine ⟨fun a ha => List.mem_append_right _ (List.mem_map.mpr ⟨a, ha, rfl⟩),
        fun hp => ?_⟩
      rw [hp] at hargs
      exact absurd rfl hargs
  · rename_i hpos
    exact absurd (by omega) hpos

/-- Answer on a table function's `args` bus, its table answering by `args`. It holds the own
slots of the inputs it keys, in slot order, on the row they are keyed on in every block. -/
theorem answer_args_eq {env : Env} {b : Certificate.Body} {o : Certificate.Offsets}
    {h : Certificate.Height} {opens : List ℕ} {ans : List Wanted}
    (hr : answers env b o h opens = .ok ans) (h0 : env.index ≠ 0)
    (hp : env.table.protocol = .args) {w : Wanted} (hw : w ∈ ans)
    (hb : w.bus = String.ofList env.table.name ++ "::args") :
    ∃ takenSl, env.keyed.mapM (ownSlots env b o) = .ok takenSl ∧
      w.slots = takenSl.flatten ∧ w.rows = everyBlock h [keyedRow env] := by
  obtain ⟨takenSl, givenSl, htaken, -, -, hans⟩ := answers_args hr h0 hp
  subst hans
  rw [List.mem_append] at hw
  rcases hw with hw | hw
  · have hw' := mem_ite_single hw
    subst hw'
    refine ⟨takenSl, htaken, rfl, ?_⟩
    simp only
    split
    · rename_i he
      simp [he] at hw
    · rfl
  · have hw' := mem_ite_single hw
    subst hw'
    exact absurd hb.symm (bus_apart (x := env.table.name) (y := env.table.name)).1

/-- An answer on a table function's `ret` bus, its table answering by `args`: its results' slots
on the row they are ready on in every block. -/
theorem answer_ret_eq {env : Env} {b : Certificate.Body} {o : Certificate.Offsets}
    {h : Certificate.Height} {opens : List ℕ} {ans : List Wanted}
    (hr : answers env b o h opens = .ok ans) (h0 : env.index ≠ 0)
    (hp : env.table.protocol = .args) {w : Wanted} (hw : w ∈ ans)
    (hb : w.bus = String.ofList env.table.name ++ "::ret") :
    ∃ givenSl : List (List Slot), givenSl.length = env.table.results.length ∧
      (∀ k (hk : k < env.table.results.length) (hg : k < givenSl.length),
        (∀ m, env.table.results[k] = .node m → ownSlots env b o m = .ok givenSl[k]) ∧
        (∀ cc, env.table.results[k] = .const cc → ∃ ty,
          argSlots env b o ty (.const cc) = .ok givenSl[k] ∧
          ∀ call ∈ env.cx.calls.toList, call.table = env.index → ∀ ty',
            (env.cx.nodes[call.results.1 + k]?).map (·.ty) = some ty' → ty' = ty)) ∧
      w.slots = givenSl.flatten ∧ w.rows = everyBlock h [readyRow env] := by
  obtain ⟨takenSl, givenSl, -, hglen, hgiven, hans⟩ := answers_args hr h0 hp
  subst hans
  rw [List.mem_append] at hw
  rcases hw with hw | hw
  · have hw' := mem_ite_single hw
    subst hw'
    exact absurd hb (bus_apart (x := env.table.name) (y := env.table.name)).1
  · have hw' := mem_ite_single hw
    subst hw'
    refine ⟨givenSl, hglen, hgiven, rfl, ?_⟩
    simp only
    split
    · rename_i he
      simp [he] at hw
    · rfl

/-- An input keyed by `ownSlots`: C places it in a face of its own, read off the columns its key
takes. -/
theorem input_face {env : Env} {b : Certificate.Body} {o : Certificate.Offsets} {k : ℕ}
    (hk : k < env.table.nodes.length) {slot : ℕ} (hop : env.table.nodes[k].op = .input slot)
    {sl : List Slot} (h : ownSlots env b o (env.base.nodes + k) = .ok sl) :
    ∃ p cs, faceOf env k = some p ∧
      ((∃ w, p.word = some w ∧ cs = (List.range (limbs env.table.nodes[k].ty)).map (w + ·)) ∨
        (p.word = none ∧ p.count = 1 ∧ cs = [p.first])) ∧
      sl = cs.map fun c => .column (o.columns + c) := by
  unfold ownSlots at h
  simp only [Nat.add_sub_cancel_left, Env.nodes_getElem?, List.getElem?_eq_getElem hk] at h
  obtain ⟨-, cs, hkc, hsl⟩ := argSlots_node h
  rw [Nat.add_sub_cancel_left] at hkc
  obtain ⟨p, hp, hcs⟩ := keyColumns_face hk (fun c hc => by rw [hop] at hc; cases hc) hkc
  exact ⟨p, cs, hp, hcs, hsl⟩

theorem boundaries_tape {env : Env} {cl : ClassLiveness} {t : Table} {o next : Certificate.Offsets}
    {declared : ℕ} {b : Certificate.Body} {opens : List ℕ}
    (h : boundaries env cl t o next declared b opens = .ok ()) : tape env = .ok () := by
  unfold boundaries at h
  simp only at h
  obtain ⟨⟨⟩, h1, -⟩ := bind_ok.mp h
  exact h1

/-- `types` accepted: only the main table streams a tape. -/
theorem types_tapes {g : Graph} (h : types g = .ok ()) {i : ℕ} {t : Graph.Table}
    (ht : g.tables[i]? = some t) (hi : i ≠ 0) : t.tapes = [] := by
  unfold types at h
  simp only at h
  obtain ⟨⟨⟩, -, h⟩ := bind_ok.mp h
  obtain ⟨⟨⟩, -, h⟩ := bind_ok.mp h
  obtain ⟨⟨⟩, hloop, -⟩ := bind_ok.mp h
  have hx := forIn_each (by yields) hloop (t, i) (List.mem_zipIdx_iff_getElem?.mpr ht)
  simp only at hx
  obtain ⟨⟨⟩, h1, -⟩ := bind_ok.mp hx
  rw [require_ok, Bool.or_eq_true, beq_iff_eq] at h1
  rcases h1 with h1 | h1
  · exact List.isEmpty_iff.mp h1
  · exact absurd h1 hi

/-- `pairOpened` on a table that answers by `args` opens nothing. -/
theorem pairOpened_args {env : Env} (hp : env.table.protocol = .args) {opens : List ℕ}
    (h : pairOpened env = .ok opens) : opens = [] := by
  unfold pairOpened at h
  simp only [hp, Bool.not_false, Bool.or_true, ↓reduceIte, pure, Except.pure,
    Except.ok.injEq] at h
  exact h.symm

/-- Stream `s` reads node `m` off its arguments in its iteration `j`. -/
def streamReads (env : Env) (s j m : ℕ) : Prop :=
  (env.table.nodes[s]?).map (·.op) = some .stream ∧
    env.table.tapes.find? (·.1 == env.base.nodes + s) = none ∧
    (env.table.nodes[s]?).bind (·.args[j]?) = some (.node m)

/-- Value that input `k` of a held seat may take on the tape. It has the input's type and
fits it. Where C commits the input, the input's faces hold the value on its row. Where
C commits it nowhere, the faces of the stream element that reads it hold the value. -/
def Held.InputWant (H : Held) (k : ℕ) (v : Graph.Value) : Prop :=
  v.scalar = ((H.env.table.nodes[k]?).map (·.ty)).getD (.int 0) ∧ Fits v ∧
    (faceOf H.env k ≠ none → H.row k 0 < 2 ^ H.nv →
      Hold (H.view (H.row k 0)) (H.faces.getD k default) v) ∧
    (faceOf H.env k = none → ∀ s j, streamReads H.env s j (H.env.base.nodes + k) →
      H.row s j < 2 ^ H.nv → Hold (H.view (H.row s j)) (H.faces.getD s default) v)

/-- Faces of an input or a stream that C commits nowhere are empty, and they hold every value. -/
theorem Held.faces_free {H : Held} (hf : H.Facts) {k : ℕ} (hk : k < H.env.table.nodes.length)
    (hop : (∃ s, H.env.table.nodes[k].op = .input s) ∨ H.env.table.nodes[k].op = .stream)
    (hfo : faceOf H.env k = none) (R : ℕ) (v : Graph.Value) :
    Hold (H.view R) (H.faces.getD k default) v := by
  rw [faces_kept hf.pass hk (by rcases hop with h | h; exact .inl h; exact .inr (.inr (.inl h)))]
  have hown : ownFaces H.env H.o (H.env.base.nodes + k) H.env.table.nodes[k].ty = none := by
    unfold ownFaces
    rw [faceOf_eq] at hfo
    rw [hfo]
    rfl
  rw [hown]
  exact hold_empty _ _

/-- Stream live in frame `q` of its scope runs in the iteration whose index is `q`. -/
theorem Held.stream_index {H : Held} (hf : H.Facts) {s q : ℕ} {it : Iteration}
    (hs : s < H.env.table.nodes.length) (hop : H.env.table.nodes[s].op = .stream)
    (hit : H.env.frames.at ((H.env.scopes[s]?).getD none) q = some it)
    (hlive : H.cl.Live H.env s q) : it.index = q := by
  obtain ⟨_, -, -, -, hreadsOf⟩ := Held.closed hf
  obtain ⟨rs, hrs, -⟩ := hreadsOf s q hlive
  obtain ⟨l, hhead, -⟩ := stepReads_stream hs hop hit hrs
  cases hsc : (H.env.scopes[s]?).getD none with
  | none =>
    rw [hsc] at hit
    cases q with
    | zero =>
      simp only [Frames.at, Option.some.injEq] at hit
      subst hit
      simp [Iteration.top] at hhead
    | succ q => simp [Frames.at] at hit
  | some e =>
    rw [hsc] at hit
    exact at_index (iterations_eq hf.context hf.classesOk hf.loopsLen) hf.loopsLen hit

/-- Input at table top whose tape value its readers hold (`Held.InputWant`), live in
a frame, is live in the table's one frame, and its faces hold the value on its row there. -/
theorem Held.inputWant_live {H : Held} (hf : H.Facts) {k slot : ℕ}
    (hk : k < H.env.table.nodes.length) (hop : H.env.table.nodes[k].op = .input slot)
    (hsc : (H.env.scopes[k]?).getD none = none) {v : Graph.Value} (hw : H.InputWant k v)
    {q : ℕ} (hlive : H.cl.Live H.env k q) :
    Hold (H.view (H.row k q)) (H.faces.getD k default) v := by
  obtain ⟨_, -, hruns, -, -⟩ := Held.closed hf
  have hq : q = 0 := by
    have hr := hruns k q hlive
    unfold Env.runs at hr
    rw [hsc] at hr
    cases hat0 : H.env.frames.at none q with
    | none =>
      rw [hat0] at hr
      cases hr
    | some it => exact (at_top hat0).1
  subst hq
  cases hfo : faceOf H.env k with
  | some pf => exact hw.2.2.1 (by rw [hfo]; simp) (Held.row_lt hf hlive)
  | none => exact Held.faces_free hf hk (.inl ⟨slot, hop⟩) hfo _ _

/-- Stream row live in a frame, whose element there is an input C commits nowhere with
a tape value its readers hold (`Held.InputWant`), holds that value in the stream's faces. -/
theorem Held.inputWant_element {H : Held} (hf : H.Facts) {s q a : ℕ} {it : Iteration}
    (hsop : (H.env.table.nodes[s]?).map (·.op) = some .stream)
    (hst : H.env.table.tapes.find? (·.1 == H.env.base.nodes + s) = none)
    (hit : H.env.frames.at ((H.env.scopes[s]?).getD none) q = some it)
    (hlive : H.cl.Live H.env s q)
    (harg : (H.env.table.nodes[s]?).bind (·.args[it.index]?) = some (.node a))
    (hnoface : H.env.body.faces.find? (·.index == a) = none) {v : Graph.Value}
    (hw : H.InputWant (a - H.env.base.nodes) v) :
    Hold (H.view (H.row s q)) (H.faces.getD s default) v := by
  have hs : s < H.env.table.nodes.length := by
    cases hn : H.env.table.nodes[s]? with
    | none =>
      rw [hn] at hsop
      cases hsop
    | some _ => exact (List.getElem?_eq_some_iff.mp hn).1
  have hop : H.env.table.nodes[s].op = .stream := by
    simpa [List.getElem?_eq_getElem hs] using hsop
  have hidx := Held.stream_index hf hs hop hit hlive
  have hamem : Graph.Arg.node a ∈ H.env.table.nodes[s].args := by
    rw [List.getElem?_eq_getElem hs, Option.bind_some] at harg
    exact List.mem_of_getElem? harg
  have hab := (ordered_args hf.orderedOk hs a hamem).1
  have hfo : faceOf H.env (a - H.env.base.nodes) = none := by
    rw [faceOf_eq, Nat.add_sub_cancel' hab]
    exact hnoface
  have hra : streamReads H.env s q (H.env.base.nodes + (a - H.env.base.nodes)) := by
    rw [Nat.add_sub_cancel' hab, ← hidx]
    exact ⟨hsop, hst, harg⟩
  exact hw.2.2.2 hfo s q hra (Held.row_lt hf hlive)

/-- Input that a table function keys in its `args` answer, whose own slots read a value of its type
whole on the row the inputs are keyed on, has that value held by its readers (`Held.InputWant`). -/
theorem Held.keyed_want {H : Held} (hf : H.Facts) (h0 : H.env.index ≠ 0)
    (hp : H.env.table.protocol = .args) {k : ℕ} (hk : k < H.env.table.nodes.length) {slot : ℕ}
    (hop : H.env.table.nodes[k].op = .input slot) (hmem : H.env.base.nodes + k ∈ H.env.keyed)
    {sl : List Slot} (hsl : ownSlots H.env H.env.body H.o (H.env.base.nodes + k) = .ok sl)
    {v : Graph.Value} (hvs : v.scalar = H.env.table.nodes[k].ty) (hfit : Fits v)
    (hw : wholeOf H.env.table.nodes[k].ty (sl.map (slotOn (H.t.virtualTrace H.P)
      (H.blk * H.h.block + keyedRow H.env))) = face v) :
    H.InputWant k v := by
  obtain ⟨_, _, opens, -, hbd⟩ := hf.boundariesOk
  have hscope := tape_top (boundaries_tape hbd)
  obtain ⟨seeds, hseeds, hruns, hseed, -⟩ := Held.closed hf
  have hinputs := (seeds_answer hseeds h0).2 hp
  have hty : ((H.env.table.nodes[k]?).map (·.ty)).getD (.int 0) = H.env.table.nodes[k].ty := by
    simp [List.getElem?_eq_getElem hk]
  obtain ⟨pf, cs, hfo, hcs, hsl'⟩ := input_face hk hop hsl
  refine ⟨by rw [hty]; exact hvs, hfit, fun _ hR => ?_,
    fun hno => absurd (hfo.symm.trans hno) (by simp)⟩
  have hsc : (H.env.scopes[k]?).getD none = none := by
    obtain ⟨ℓ, hℓ, he⟩ := input_mem (first := H.env.base.nodes) hk hop
    have := hscope (H.env.base.nodes + k) (by rw [← he]; exact List.getElem_mem hℓ)
    rwa [Nat.add_sub_cancel_left] at this
  obtain ⟨t, ht, hall⟩ := hseed _ (hinputs _ hmem)
  obtain ⟨k'', p', rfl⟩ := target_some rfl ht
  obtain ⟨mm, hmm, hkm, -, -, -, -⟩ := target_spec ht
  simp only [Graph.Arg.node.injEq] at hmm
  subst mm
  rw [Nat.add_sub_cancel_left] at hkm
  subst k''
  obtain ⟨hlive', hrec⟩ := hall _ p' rfl
  have hp0 : p' = 0 := by
    have hr := hruns _ p' hlive'
    unfold Env.runs at hr
    rw [hsc] at hr
    cases hat0 : H.env.frames.at none p' with
    | none =>
      rw [hat0] at hr
      cases hr
    | some it => exact (at_top hat0).1
  subst p'
  rw [faceOf_eq] at hfo
  have hpmem : pf ∈ H.env.body.faces := List.mem_of_find?_eq_some hfo
  have hpidx : pf.index = H.env.base.nodes + k := by simpa using List.find?_some hfo
  have hfaces := faces_committed hf.pass hf.facesOk hk hpmem hpidx hfo
  have hnodep : H.env.table.nodes[pf.index - H.env.base.nodes]? = some H.env.table.nodes[k] := by
    rw [hpidx, Nat.add_sub_cancel_left, List.getElem?_eq_getElem hk]
  obtain ⟨u, hus, hfu, hhu⟩ := hf.placedSome pf hpmem _ hnodep _ hR
  have hkeyed := copied_hold hf.trace hf.shapes hf.fit hf.rootsOk
    (fun p hp => (hf.range p hp).1) (Held.copied hf hrec) hfo (hf.count pf hpmem) hf.inside hfu
    (fun R hR => by
      obtain ⟨val, hvs, hvf, hvh⟩ := hf.placedSome pf hpmem _ hnodep R hR
      exact ⟨val, by rw [hvs, hus], hvf, by rw [hty]; exact hvh⟩)
    (by rw [hty]; exact hhu)
  rw [hty] at hkeyed
  have hu := hold_keyed hkeyed hus hfu hcs
  rw [hsl', List.map_map] at hw
  have hcomp : (slotOn (H.t.virtualTrace H.P) (H.blk * H.h.block + keyedRow H.env) ∘
      fun c => Slot.column (H.o.columns + c)) =
      fun c => H.t.virtualTrace H.P (H.o.columns + c) (H.blk * H.h.block + keyedRow H.env) :=
    rfl
  rw [hcomp, hu] at hw
  have huv := face_inj (hus.trans hvs.symm) hfu hfit hw
  subst huv
  rw [hfaces, Held.view_through]
  exact hhu

/-- Tape a table function that answers by `args` runs on, held by its seat's trace, where each
input takes its argument as a value of its type that its readers hold (`Held.InputWant`). -/
theorem tapeHeld_args {H : Held} (hf : H.Facts) (h0 : H.env.index ≠ 0)
    (hp : H.env.table.protocol = .args) {pl : Graph.Placed} (hpl : pl.table = H.env.table)
    (hpn : pl.node = H.env.base.nodes) {args : List Graph.Operand}
    {tape : List (Option Graph.Value)} (hbind : pl.bind args = some tape)
    (hwant : ∀ ℓ (h1 : ℓ < (inputsBySlot H.env.table H.env.base.nodes).length)
      (h2 : ℓ < args.length) k (hk : k < H.env.table.nodes.length),
      (inputsBySlot H.env.table H.env.base.nodes)[ℓ] = H.env.base.nodes + k →
      ∃ v, args[ℓ].typed H.env.table.nodes[k].ty = some v ∧ H.InputWant k v) :
    H.TapeHeld tape := by
  obtain ⟨_, _, opens, -, hbd⟩ := hf.boundariesOk
  have hscope := tape_top (boundaries_tape hbd)
  have hnd := tape_slots (boundaries_tape hbd) H.env.base.nodes 0
  rw [← hpl, ← hpn] at hnd
  obtain ⟨hilen, hat, hany⟩ := bind_tape hbind hnd
  rw [hpl, hpn] at hilen hat hany
  have hval : ∀ k slot (hk : k < H.env.table.nodes.length),
      H.env.table.nodes[k].op = .input slot → ∃ v, (tape[slot]?).join = some v ∧
        v.scalar = H.env.table.nodes[k].ty ∧ H.InputWant k v ∧
        (H.env.scopes[k]?).getD none = none := by
    intro k slot hk hop
    obtain ⟨ℓ, hℓ, he⟩ := input_mem (first := H.env.base.nodes) hk hop
    have hℓa : ℓ < args.length := by omega
    obtain ⟨k', slot', hk', he', hop', hts⟩ := hat ℓ hℓ hℓa
    have hkk : k' = k := by omega
    subst k
    rw [hop] at hop'
    cases hop'
    obtain ⟨v, htyped, hw⟩ := hwant ℓ hℓ hℓa k' hk' he
    have hsc : (H.env.scopes[k']?).getD none = none := by
      have := hscope (H.env.base.nodes + k') (by rw [← he]; exact List.getElem_mem hℓ)
      rwa [Nat.add_sub_cancel_left] at this
    exact ⟨v, by rw [hts, htyped]; rfl, typed_scalar htyped, hw, hsc⟩
  refine ⟨fun k node q slot hnode hop hlive => ?_,
    fun s q it a slot v hsop hst hit hlive harg hinput hnoface hv => ?_,
    fun s node q it m tp _ _ htp => ?_, fun opens hpo' k a slot v hmem => ?_,
    fun slot v hsv => ?_⟩
  · obtain ⟨hk, rfl⟩ := List.getElem?_eq_some_iff.mp hnode
    obtain ⟨v, hv, hvs, hw, hsc⟩ := hval k slot hk hop
    exact ⟨v, hv, hvs, hw.2.1, Held.inputWant_live hf hk hop hsc hw hlive⟩
  · cases hna : H.env.table.nodes[a - H.env.base.nodes]? with
    | none =>
      rw [hna] at hinput
      cases hinput
    | some na =>
      obtain ⟨hka, rfl⟩ := List.getElem?_eq_some_iff.mp hna
      rw [hna] at hinput
      simp only [Option.map_some, Option.some.injEq] at hinput
      obtain ⟨v', hv', -, hw, -⟩ := hval _ slot hka hinput
      rw [hv, Option.some.injEq] at hv'
      subst hv'
      exact Held.inputWant_element hf hsop hst hit hlive harg hnoface hw
  · rw [types_tapes (hf.context ▸ hf.typesOk) (by rw [← hf.context]; exact hf.tableAt) h0] at htp
    cases htp
  · rw [pairOpened_args hp hpo'] at hmem
    cases hmem
  · obtain ⟨ℓ, h1, h2, k, hk, he, -, htyped⟩ := hany slot v hsv
    obtain ⟨v', htyped', hw⟩ := hwant ℓ h1 h2 k hk he
    rw [htyped] at htyped'
    cases htyped'
    exact hw.2.1

end Heka.Sound
