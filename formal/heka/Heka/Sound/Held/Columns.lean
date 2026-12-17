-- SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
-- SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
-- SPDX-License-Identifier: MIT OR Apache-2.0

module

public import Heka.Sound.Held

/-!
# Fixed columns on a held seat

A node that reads a fixed column of G needs the column's value on its row, where its step reads
it. Such a node is live only in frames that stand in the column's loop (`stepReads_column`), and
there G's run gives it the column's value at the loop's counter (`column_value`). `values` holds
that value on the node's row in every block, in one of two ways. On the column's placement it
holds the word limb by limb and its bits, the column's own or views of its word's column
(`values_column`, `values_record`). On one-hot bits, each bit is 0 or 1, at most one is set, and
the value is the set bit's value, or zero where none is set (`values_hot`, `hot_on`). The node's
faces then hold G's value there (`column_hold`), which gives the node its step
(`computes_column`).
-/

@[expose] public section

namespace Heka.Sound

open Statement Hekate Heka.Check

/-- `reads` accepted, for a node reading fixed column `c` live in a frame: the frame stands in
the column's loop, and the read is on the node's row there with the value G's `column` gives. -/
theorem reads_live {env : Env} {live : Array (Array Bool)} {b : Certificate.Body} {c : ℕ}
    {rds : List (ℕ × ℕ)} (hr : reads env live b c = .ok rds) {col : Graph.Column}
    (hcol : env.cx.columns[c]? = some col) {k : ℕ} (hk : k < env.table.nodes.length)
    (hop : env.table.nodes[k].op = .column c) {q : ℕ} {it : Iteration}
    (hit : (env.frames.list ((env.scopes[k]?).getD none))[q]? = some it)
    (hl : ((live[k]?).bind (·[q]?)).getD false = true) :
    ∃ owner counter, it.inside.find? (·.1 == col.owner) = some (owner, counter) ∧
      (it.row + (b.rows[k]?).getD 0, col.shape.read counter) ∈ rds := by
  unfold reads at hr
  simp only [hcol] at hr
  have hmem : (env.table.nodes[k], k) ∈ env.table.nodes.zipIdx.filter (fun (node, _) =>
      match node.op with
      | .column c' => c' == c
      | _ => false) := by
    rw [List.mem_filter]
    refine ⟨List.mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem hk), ?_⟩
    simp [hop]
  obtain ⟨zs, hzs, hin⟩ := flatMapM_ok_mem hr _ hmem
  simp only at hzs
  have hfm : (it, q) ∈ (env.frames.list ((env.scopes[k]?).getD none)).zipIdx.filter
      (fun (_, p) => ((live[k]?).bind (·[p]?)).getD false) := by
    rw [List.mem_filter]
    exact ⟨List.mem_zipIdx_iff_getElem?.mpr hit, hl⟩
  obtain ⟨hlen, hall⟩ := mapM_ok_getElem hzs
  obtain ⟨i, hi, hiq⟩ := List.getElem_of_mem hfm
  have hy := hall i hi (by rw [hlen]; exact hi)
  rw [hiq] at hy
  simp only at hy
  split at hy
  · rename_i owner counter hfind
    simp only [pure, Except.pure, Except.ok.injEq] at hy
    refine ⟨owner, counter, hfind, ?_⟩
    rw [hy]
    exact hin _ (List.getElem_mem _)
  · cases hy

/-- The per-read checks `values` makes of a fixed column's placement on one row. -/
def ColumnRead (t : Table) (o : Certificate.Offsets) (n : ℕ) (p : Certificate.Place)
    (ty : Graph.Scalar) (row v : ℕ) : Prop :=
  (∀ w, p.word = some w → ∀ j, j < limbs ty → ∃ shape, t.pin (o.columns + (w + j)) = some shape ∧
    Coords.toNat (shape.valueAtRow row n) = limbOf ty v j) ∧
  (ownBits t o.columns p.word = true → ∀ j, j < p.count → ∃ shape,
    t.pin (o.columns + (p.first + j)) = some shape ∧
      Coords.toNat (shape.valueAtRow row n) = if v.testBit j then 1 else 0)

/-- `values` accepted, for a fixed column's placement: each live read of the column passes the
checks of `ColumnRead` on its row in every block. -/
theorem values_column {env : Env} {live : Array (Array Bool)} {t : Table}
    {o : Certificate.Offsets} {h : Certificate.Height} {n : ℕ} {b : Certificate.Body}
    (hv : values env live t o h n b = .ok ()) {p : Certificate.Place} (hp : p ∈ b.columns) :
    ∃ rds, reads env live b p.index = .ok rds ∧ ∀ row v, (row, v) ∈ rds → ∀ blk, blk < h.blocks →
      ColumnRead t o n p (((env.cx.columns[p.index]?).map (·.ty)).getD (.int 0))
        (blk * h.block + row) v := by
  unfold values at hv
  simp only at hv
  obtain ⟨⟨⟩, hcols, -⟩ := bind_ok.mp hv
  have hx := forIn_each (by yields) hcols p hp
  obtain ⟨⟨⟩, h1, hx⟩ := bind_ok.mp hx
  split at hx
  on_goal 1 => obtain ⟨⟨⟩, -, hx⟩ := bind_ok.mp hx
  all_goals
    obtain ⟨⟨⟩, hx, -⟩ := bind_ok.mp hx
    obtain ⟨rds, hrds, hx⟩ := bind_ok.mp hx
    refine ⟨rds, hrds, fun row v hrv blk hblk => ?_⟩
    obtain ⟨⟨⟩, hx, -⟩ := bind_ok.mp hx
    have hy := forIn_each (by yields) hx (row, v) hrv
    obtain ⟨⟨⟩, hy, -⟩ := bind_ok.mp hy
    obtain ⟨⟨⟩, hy, -⟩ := bind_ok.mp hy
    have hz := forIn_each (by yields) hy (blk * h.block + row)
      (List.mem_map.mpr ⟨blk, List.mem_range.mpr hblk, rfl⟩)
    obtain ⟨⟨⟩, hw, hz⟩ := bind_ok.mp hz
    refine ⟨fun w hpw j hj => ?_, fun hown j hj => ?_⟩
    · have h2 := forIn_each (by yields) hw w (by simp [hpw])
      obtain ⟨⟨⟩, h2, -⟩ := bind_ok.mp h2
      have h3 := forIn_each (by yields) h2 j (List.mem_range.mpr hj)
      obtain ⟨val, hval, h3⟩ := bind_ok.mp h3
      split at hval
      · rename_i shape hpin
        simp only [pure, Except.pure, Except.ok.injEq] at hval
        obtain ⟨⟨⟩, hreq, -⟩ := bind_ok.mp h3
        rw [require_ok, beq_iff_eq] at hreq
        refine ⟨shape, hpin, ?_⟩
        rw [hval, hreq]
        simp [limbOf]
      · cases hval
    · rw [hown] at hz
      simp only [↓reduceIte] at hz
      obtain ⟨⟨⟩, hz, -⟩ := bind_ok.mp hz
      have h3 := forIn_each (by yields) hz j (List.mem_range.mpr hj)
      obtain ⟨val, hval, h3⟩ := bind_ok.mp h3
      split at hval
      · rename_i shape hpin
        simp only [pure, Except.pure, Except.ok.injEq] at hval
        obtain ⟨⟨⟩, hreq, -⟩ := bind_ok.mp h3
        rw [require_ok, beq_iff_eq] at hreq
        exact ⟨shape, hpin, by rw [hval, hreq]⟩
      · cases hval

/-- `values` accepted: a fixed column's placement has no bits or one per bit of its value, and
bits that are not its own are views of its word's column. -/
theorem values_record {env : Env} {live : Array (Array Bool)} {t : Table}
    {o : Certificate.Offsets} {h : Certificate.Height} {n : ℕ} {b : Certificate.Body}
    (hv : values env live t o h n b = .ok ()) {p : Certificate.Place} (hp : p ∈ b.columns) :
    (p.count = 0 ∨
        p.count = scalarBits (((env.cx.columns[p.index]?).map (·.ty)).getD (.int 0))) ∧
      (ownBits t o.columns p.word = false → p.count ≠ 0 → ∃ w phys, p.word = some w ∧
        sourceOf t (o.columns + w) = some (.whole phys) ∧
        ∀ j, j < p.count → sourceOf t (o.columns + p.first + j) = some (.bit phys j)) := by
  unfold values at hv
  simp only at hv
  obtain ⟨⟨⟩, hcols, -⟩ := bind_ok.mp hv
  have hx := forIn_each (by yields) hcols p hp
  obtain ⟨⟨⟩, h1, hx⟩ := bind_ok.mp hx
  rw [require_ok, Bool.or_eq_true, beq_iff_eq, beq_iff_eq] at h1
  refine ⟨h1, fun hown hc => ?_⟩
  have hcond : (!ownBits t o.columns p.word && p.count != 0) = true := by
    simp [hown, hc]
  simp only [hcond, ↓reduceIte] at hx
  obtain ⟨⟨⟩, hviews, -⟩ := bind_ok.mp hx
  rw [require_ok] at hviews
  split at hviews
  · rename_i phys hw
    obtain ⟨w, hpw, hsw⟩ := Option.bind_eq_some_iff.mp hw
    refine ⟨w, phys, hpw, hsw, fun j hj => ?_⟩
    have := List.all_eq_true.mp hviews j (List.mem_range.mpr hj)
    simpa using this
  · cases hviews

/-- The per-read checks `values` makes of a fixed column's one-hot bits on one row. -/
def HotRead (t : Table) (o : Certificate.Offsets) (n : ℕ) (hot : Certificate.Hot) (row v : ℕ) :
    Prop :=
  ∃ on : List ℕ, on.length = hot.values.length ∧
    (∀ k (hk : k < on.length), ∃ shape, t.pin (o.columns + (hot.first + k)) = some shape ∧
      Coords.toNat (shape.valueAtRow row n) = on[k]) ∧
    on.all (· ≤ 1) = true ∧ (on.filter (· == 1)).length ≤ 1 ∧
    ((hot.values.map fun x => x.1 + x.2 * 2 ^ 128).zip on).foldl
      (fun x y => if y.2 = 1 then x ^^^ y.1 else x) 0 = v

/-- `values` accepted, for a fixed column's one-hot bits: each value's limbs lie below 2¹²⁸, and
each live read of the column passes the checks of `HotRead` on its row in every block. -/
theorem values_hot {env : Env} {live : Array (Array Bool)} {t : Table}
    {o : Certificate.Offsets} {h : Certificate.Height} {n : ℕ} {b : Certificate.Body}
    (hv : values env live t o h n b = .ok ()) {hot : Certificate.Hot} (hh : hot ∈ b.hots) :
    (hot.values.all fun (low, high) => low < 2 ^ 128 && high < 2 ^ 128) = true ∧
      ∃ rds, reads env live b hot.column = .ok rds ∧ ∀ row v, (row, v) ∈ rds →
        ∀ blk, blk < h.blocks → HotRead t o n hot (blk * h.block + row) v := by
  unfold values at hv
  simp only at hv
  obtain ⟨⟨⟩, -, hv⟩ := bind_ok.mp hv
  obtain ⟨⟨⟩, hv, -⟩ := bind_ok.mp hv
  have hx := forIn_each (by yields) hv hot hh
  obtain ⟨⟨⟩, h1, hx⟩ := bind_ok.mp hx
  rw [require_ok] at h1
  refine ⟨by simpa using h1, ?_⟩
  obtain ⟨⟨⟩, hx, -⟩ := bind_ok.mp hx
  obtain ⟨rds, hrds, hx⟩ := bind_ok.mp hx
  refine ⟨rds, hrds, fun row v hrv blk hblk => ?_⟩
  obtain ⟨⟨⟩, hx, -⟩ := bind_ok.mp hx
  have hy := forIn_each (by yields) hx (row, v) hrv
  obtain ⟨⟨⟩, hy, -⟩ := bind_ok.mp hy
  obtain ⟨⟨⟩, hy, -⟩ := bind_ok.mp hy
  have hz := forIn_each (by yields) hy (blk * h.block + row)
    (List.mem_map.mpr ⟨blk, List.mem_range.mpr hblk, rfl⟩)
  obtain ⟨on, hon, hz⟩ := bind_ok.mp hz
  obtain ⟨⟨⟩, hreq, -⟩ := bind_ok.mp hz
  rw [require_ok] at hreq
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hreq
  obtain ⟨⟨hall, hle⟩, hsum⟩ := hreq
  obtain ⟨hlen, hget⟩ := mapM_ok_getElem hon
  refine ⟨on, by simpa using hlen, fun k hk => ?_, by simpa using hall, hle, hsum⟩
  have hk' :
      k < (List.range (List.map (fun x => x.1 + x.2 * 2 ^ 128) hot.values).length).length := by
    rw [hlen] at hk
    exact hk
  have := hget k hk' hk
  simp only [List.getElem_range] at this
  split at this
  · rename_i shape hpin
    simp only [pure, Except.pure, Except.ok.injEq] at this
    exact ⟨shape, hpin, this⟩
  · cases this

/-- A shape reads one of its values, or zero. -/
theorem read_mem (shape : Graph.Shape) (row : ℕ) :
    shape.read row = 0 ∨ shape.read row ∈ shapeValues shape := by
  cases shape with
  | cadence stride count origin values =>
    simp only [Graph.Shape.read, shapeValues]
    split
    · rw [List.getD_eq_getElem?_getD]
      cases h : values[(row - origin) % stride]? with
      | none => left; rfl
      | some x => right; exact List.mem_of_getElem? h
    · left; rfl
  | segments runs values =>
    simp only [Graph.Shape.read, shapeValues]
    split
    · rename_i origin count value hlast
      split
      · right
        have := List.mem_of_getLast? hlast
        have := (List.mem_filter.mp this).1
        exact (List.of_mem_zip this).2
      · left; rfl
    · left; rfl
  | sparse rows values =>
    simp only [Graph.Shape.read, shapeValues]
    split
    · rename_i value hfind
      right
      exact (List.of_mem_zip (List.mem_of_find?_eq_some hfind)).2
    · left; rfl
  | dense values =>
    simp only [Graph.Shape.read, shapeValues]
    rw [List.getD_eq_getElem?_getD]
    cases h : values[row]? with
    | none => left; rfl
    | some x => right; exact List.mem_of_getElem? h

/-- `types` accepted: every fixed column's values, and zero, are values of its type. -/
theorem types_column_values {g : Graph} (h : types g = .ok ()) {c : ℕ} {col : Graph.Column}
    (hc : g.columns[c]? = some col) :
    (Graph.Value.ofNumber col.ty 0).isSome = true ∧
      ∀ v ∈ shapeValues col.shape, (Graph.Value.ofNumber col.ty v).isSome = true := by
  unfold types at h
  simp only at h
  obtain ⟨⟨⟩, -, h⟩ := bind_ok.mp h
  obtain ⟨⟨⟩, hloop, -⟩ := bind_ok.mp h
  have hx := forIn_each (by yields) hloop (col, c) (List.mem_zipIdx_iff_getElem?.mpr hc)
  obtain ⟨⟨⟩, hreq, -⟩ := bind_ok.mp hx
  rw [require_ok, Bool.and_eq_true, Bool.and_eq_true, List.all_eq_true] at hreq
  exact ⟨hreq.1.2, hreq.2⟩

/-- `types` accepted, for a node reading fixed column `c`: the column is G's and of the node's
type. -/
theorem types_column {g : Graph} (h : types g = .ok ()) {i : ℕ} {t : Graph.Table}
    (ht : g.tables[i]? = some t) {k : ℕ} (hk : k < t.nodes.length) {c : ℕ}
    (hop : t.nodes[k].op = .column c) :
    ∃ col, g.columns[c]? = some col ∧ col.ty = t.nodes[k].ty := by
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
  simp only [Context.of, List.getElem?_toArray] at hreq
  cases hcol : g.columns[c]? with
  | none => rw [hcol] at hreq; cases hreq
  | some col =>
    rw [hcol] at hreq
    simp only [Option.map_some, Option.getD_some, beq_iff_eq] at hreq
    exact ⟨col, rfl, hreq⟩

/-- G's fixed column on a row its loop stands on: the value its shape reads there, of the
column's type. -/
theorem column_value {g : Graph} (h : types g = .ok ()) {c : ℕ} {col : Graph.Column}
    (hc : g.columns[c]? = some col) {inside : List (ℕ × ℕ)} {owner counter : ℕ}
    (hfind : inside.find? (·.1 == col.owner) = some (owner, counter))
    (harith : arithmetic col.ty = true) :
    ∃ val, Graph.column g inside c = some val ∧ val.scalar = col.ty ∧
      val.number = col.shape.read counter ∧ Fits val := by
  obtain ⟨h0, hvals⟩ := types_column_values h hc
  have hsome : (Graph.Value.ofNumber col.ty (col.shape.read counter)).isSome = true := by
    rcases read_mem col.shape counter with h' | h'
    · rw [h']
      exact h0
    · exact hvals _ h'
  obtain ⟨val, hval⟩ := Option.isSome_iff_exists.mp hsome
  have hfind' : inside.find? (fun x => decide (x.1 = col.owner)) = some (owner, counter) := by
    rw [← hfind]
    congr 1
  refine ⟨val, ?_, ofNumber_scalar hval, ofNumber_number hval, ofNumber_fit hval harith⟩
  simp only [Graph.column, hc, hfind', bind, Option.bind_some, hval]

/-- G's fixed column read on a row: the column's value at the counter of its loop there. -/
theorem column_some {g : Graph} {inside : List (ℕ × ℕ)} {c : ℕ} {u : Graph.Value}
    (h : Graph.column g inside c = some u) :
    ∃ col, g.columns[c]? = some col ∧ ∃ owner counter,
      inside.find? (·.1 == col.owner) = some (owner, counter) ∧
      u.number = col.shape.read counter ∧
      Graph.Value.ofNumber col.ty (col.shape.read counter) = some u := by
  simp only [Graph.column, bind, Option.bind_eq_some_iff] at h
  obtain ⟨col, hcol, ⟨owner, counter⟩, hfind, hu⟩ := h
  refine ⟨col, hcol, owner, counter, ?_, ofNumber_number hu, hu⟩
  rw [← hfind]
  congr 1

/-- A bit the expander reads lies below bit 64: only words of up to 64 bits expand into bits. -/
theorem source_bit_lt {t : Table} (hx : t.ExpanderFits) {v c k : ℕ}
    (hs : sourceOf t v = some (.bit c k)) : k < 64 := by
  unfold sourceOf at hs
  cases hexp : t.expander with
  | none =>
    rw [hexp] at hs
    cases hs
  | some x =>
    rw [hexp] at hs
    have hwf : x.WellFormed t.layout := by simpa [Table.ExpanderFits, hexp] using hx
    have hmem := List.mem_of_getElem? hs
    unfold Expander.sources at hmem
    obtain ⟨e, he, hse⟩ := List.mem_flatMap.mp hmem
    have hexpd := hwf.1 e he
    unfold ExpansionEntry.sources at hse
    revert hexpd hse
    cases e.kind with
    | expandBits count storage =>
      intro hse hexpd
      simp only [List.mem_flatMap, List.mem_map, List.mem_range] at hse
      obtain ⟨i, -, k', hk', heq⟩ := hse
      cases heq
      simp only [EntryKind.Expandable, List.mem_cons, List.not_mem_nil, or_false] at hexpd
      rcases hexpd with rfl | rfl | rfl | rfl <;> simp only [ColumnType.width] at hk' <;> omega
    | passThrough count storage =>
      intro hse _
      simp at hse
    | controlBits count =>
      intro hse _
      simp only [List.mem_map, List.mem_range] at hse
      obtain ⟨i, -, heq⟩ := hse
      cases heq
      omega

/-- A node reading fixed column `c`: its faces are the column's, for the faces its readers take. -/
theorem faces_column {env : Env} {o : Certificate.Offsets} {faces : Array Faces}
    {entries : Array (Option Lowered)} {ar : Arena}
    (hpass : nodePass env o ar = .ok (faces, entries)) {k : ℕ}
    (hk : k < env.table.nodes.length) {c : ℕ} (hop : env.table.nodes[k].op = .column c) :
    faces.getD k default = (columnFaces env o c env.table.nodes[k].ty
      (needsOf env (env.base.nodes + k)).1 (needsOf env (env.base.nodes + k)).2).through ar := by
  obtain ⟨hfs, hes, hsteps⟩ := nodePass_steps hpass
  obtain ⟨face, h, hview⟩ := hsteps k (by omega) (by omega) hk
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by omega), Option.getD_some, hview]
  unfold nodeFaces at h
  simp only [hop, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
  exact (congrArg (Faces.through ar) h.1).symm

/-- Columns at distinct places are distinct polynomials. -/
theorem cells_nodup (o : Certificate.Offsets) (first n : ℕ) :
    ((List.range n).map fun j => column o (first + j) false).Nodup := by
  refine List.Nodup.map (fun a b hab => ?_) List.nodup_range
  simp only [column, Poly.cell, Poly.mk.injEq, List.cons.injEq, Prod.mk.injEq, and_true,
    Bool.false_eq_true, ↓reduceIte] at hab
  omega

/-- Xor-summing the values the set bits mark, where no bit is set: the start. -/
theorem hot_fold_none {vs os : List ℕ} (hz : ∀ j (hj : j < os.length), os[j] ≠ 1) (x : ℕ) :
    (vs.zip os).foldl (fun x y => if y.2 = 1 then x ^^^ y.1 else x) x = x := by
  induction vs generalizing os x with
  | nil => rfl
  | cons a vs ih =>
    cases os with
    | nil => rfl
    | cons b os =>
      have hb : b ≠ 1 := hz 0 (by simp)
      simp only [List.zip_cons_cons, List.foldl_cons, hb, ↓reduceIte]
      exact ih (fun j hj => hz (j + 1) (by simp; omega)) x

/-- Xor-summing the values the set bits mark, where bit `j` alone is set: its value. -/
theorem hot_fold_one {vs os : List ℕ} {j : ℕ} (hj : j < os.length) (hj' : j < vs.length)
    (h1 : os[j] = 1) (hz : ∀ i (hi : i < os.length), i ≠ j → os[i] ≠ 1) (x : ℕ) :
    (vs.zip os).foldl (fun x y => if y.2 = 1 then x ^^^ y.1 else x) x = x ^^^ vs[j] := by
  induction vs generalizing os x j with
  | nil => simp at hj'
  | cons a vs ih =>
    cases os with
    | nil => simp at hj
    | cons b os =>
      simp only [List.zip_cons_cons, List.foldl_cons]
      cases j with
      | zero =>
        simp only [List.getElem_cons_zero] at h1 ⊢
        simp only [h1, ↓reduceIte]
        exact hot_fold_none (fun i hi => hz (i + 1) (by simp; omega) (by omega)) _
      | succ j =>
        have hb : b ≠ 1 := hz 0 (by simp) (by omega)
        simp only [hb, ↓reduceIte, List.getElem_cons_succ]
        exact ih (by simp at hj; omega) (by simp at hj'; omega) (by simpa using h1)
          (fun i hi hij => by
            have := hz (i + 1) (by simp; omega) (by omega)
            rwa [List.getElem_cons_succ] at this) x

/-- Two set bits at different places count twice among the set bits. -/
theorem filter_two {l : List ℕ} {i j : ℕ} (hi : i < l.length) (hj : j < l.length) (hij : i < j)
    (h1 : l[i] = 1) (h2 : l[j] = 1) : 2 ≤ (l.filter (· == 1)).length := by
  induction l generalizing i j with
  | nil => simp at hi
  | cons a l ih =>
    cases i with
    | zero =>
      obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
      simp only [List.getElem_cons_zero] at h1
      simp only [List.getElem_cons_succ] at h2
      have hj' : j' < l.length := by simp at hj; omega
      have hmem : l[j'] ∈ l.filter (· == 1) :=
        List.mem_filter.mpr ⟨List.getElem_mem hj', by simp [h2]⟩
      have := List.length_pos_of_mem hmem
      simp only [List.filter_cons, h1, beq_self_eq_true, ↓reduceIte, List.length_cons]
      omega
    | succ i =>
      obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
      have := ih (i := i) (j := j') (by simp at hi; omega) (by simp at hj; omega) (by omega)
        (by simpa using h1) (by simpa using h2)
      have hle : (l.filter (· == 1)).length ≤ ((a :: l).filter (· == 1)).length := by
        simp only [List.filter_cons]
        split <;> simp
      omega

/-- One-hot bits on a row: each 0 or 1, at most one of them 1, the value of the one set being
`n`, or `n` zero where none is. -/
def HotOn (V : ℕ → GF256) (o : Certificate.Offsets) (hot : Certificate.Hot) (n : ℕ) : Prop :=
  (∀ j, j < hot.values.length → eval V (column o (hot.first + j) false) = 0 ∨
      eval V (column o (hot.first + j) false) = 1) ∧
  (∀ i j, i < hot.values.length → j < hot.values.length →
    eval V (column o (hot.first + i) false) = 1 → eval V (column o (hot.first + j) false) = 1 →
      i = j) ∧
  (∀ j (hj : j < hot.values.length), eval V (column o (hot.first + j) false) = 1 →
    n = hot.values[j].1 + hot.values[j].2 * 2 ^ 128) ∧
  ((∀ j, j < hot.values.length → eval V (column o (hot.first + j) false) = 0) → n = 0)

/-- A node reading fixed column `c` live in a frame: the column is G's, and the frame stands in
the column's loop. -/
theorem stepReads_column {env : Env} {k p : ℕ} (hk : k < env.table.nodes.length) {c : ℕ}
    (hop : env.table.nodes[k].op = .column c) {it : Iteration}
    (hit : env.frames.at ((env.scopes[k]?).getD none) p = some it) {rs : List Read}
    (h : env.stepReads k p = .ok rs) :
    ∃ col, env.cx.columns[c]? = some col ∧ ∃ owner counter,
      it.inside.find? (·.1 == col.owner) = some (owner, counter) := by
  unfold Env.stepReads at h
  simp only [List.getElem?_eq_getElem hk, hit, hop] at h
  cases hcol : env.cx.columns[c]? with
  | none =>
    rw [hcol] at h
    cases h
  | some col =>
    rw [hcol] at h
    simp only at h
    obtain ⟨⟨⟩, hreq, -⟩ := bind_ok.mp h
    rw [require_ok] at hreq
    obtain ⟨x, hx, hxo⟩ := List.any_eq_true.mp hreq
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp
      ((List.find?_isSome (p := (·.1 == col.owner))).mpr ⟨x, hx, hxo⟩)
    exact ⟨col, rfl, y.1, y.2, hy⟩

namespace Held

variable {H : Held}

/-- A fixed column's placement, on a live read's row in the held block: its faces hold each value
of the column's type whose bits are the value read. -/
theorem column_placed (hf : H.Facts)
    {p : Certificate.Place} (hp : p ∈ H.env.body.columns) {col : Graph.Column}
    (hcol : H.env.cx.columns[p.index]? = some col) {row : ℕ} {val : Graph.Value}
    (hread : ∀ rds, reads H.env H.lv.live H.env.body p.index = .ok rds →
      (row, val.number) ∈ rds)
    (hR : H.blk * H.h.block + row < 2 ^ H.nv) (hs : val.scalar = col.ty) (hfit : Fits val) :
    Hold (H.view (H.blk * H.h.block + row)) (placed H.o p col.ty false) val := by
  obtain ⟨rds, hrds, hall⟩ := values_column hf.valuesOk hp
  have hcr := hall row val.number (hread rds hrds) H.blk hf.inside
  obtain ⟨hcount, hviews⟩ := values_record hf.valuesOk hp
  simp only [hcol, Option.map_some, Option.getD_some] at hcr hcount
  obtain ⟨hw, hb⟩ := hcr
  have hpin : ∀ {c : ℕ} {shape : FixedShape}, H.t.pin c = some shape →
      H.t.virtualTrace H.P c (H.blk * H.h.block + row) =
        shape.valueAtRow (H.blk * H.h.block + row) H.n :=
    fun hpin => pinned_value hf.trace.2.2.2 hf.shapes hpin hR H.n
  refine column_placed_hold (H.t.virtualTrace H.P) (2 ^ H.nv) _ hs hfit.1
    (fun w hpw j hj => ?_) (fun j hj => ?_) hcount
  · obtain ⟨shape, hshape, hval⟩ := hw w hpw j hj
    rw [hpin hshape, ← hval, Coords.ofNat_toNat]
  · by_cases hown : ownBits H.t H.o.columns p.word = true
    · obtain ⟨shape, hshape, hval⟩ := hb hown j hj
      rw [hpin hshape, ← coef_toNat (shape.valueAtRow _ _), hval]
      cases val.number.testBit j <;> simp [coef_zero, coef_one, bit]
    · obtain ⟨w, phys, hpw, hsw, hsb⟩ := hviews (by simpa using hown) (by omega)
      have hsj := hsb j hj
      rw [← Nat.add_assoc, virtualTrace_source hsj, read_bit_face]
      obtain ⟨shape, hshape, hval⟩ := hw w hpw 0 (limbs_pos _)
      rw [Nat.add_zero] at hshape
      have hword := hpin hshape
      rw [virtualTrace_source hsw] at hword
      simp only [Source.read] at hword
      rw [hword, hval]
      by_cases h2 : (limbs col.ty == 2) = true
      · exfalso
        have hg := limbs_two h2
        have hc256 : p.count = 256 := by
          rcases hcount with h0 | h0
          · omega
          · rw [h0, hg]
            rfl
        have := source_bit_lt hf.expander (hsb 255 (by omega))
        omega
      · simp [limbOf, h2]

/-- A one-hot read `values` makes, on a row of the trace: the bits there each 0 or 1, at most one
set, the set bit's value, or zero where none is, the value read. -/
theorem hot_on (hf : H.Facts) {hot : Certificate.Hot} {R v : ℕ} (hR : R < 2 ^ H.nv)
    (hhr : HotRead H.t H.o H.n hot R v) : HotOn (H.view R) H.o hot v := by
  obtain ⟨on, hlen, hpins, hle, hone, hsum⟩ := hhr
  have hcell : ∀ j (hj : j < hot.values.length),
      eval (H.view R) (column H.o (hot.first + j) false) = coef (on[j]'(by omega)) := by
    intro j hj
    obtain ⟨shape, hshape, hval⟩ := hpins j (by omega)
    rw [view, (eval_column _ _ _ H.o _).1,
      pinned_value hf.trace.2.2.2 hf.shapes hshape hR H.n, ← hval, coef_toNat]
  have hon01 : ∀ j (hj : j < on.length), on[j] = 0 ∨ on[j] = 1 := by
    intro j hj
    have := List.all_eq_true.mp hle _ (List.getElem_mem hj)
    simp only [decide_eq_true_eq] at this
    omega
  have hset : ∀ j (hj : j < hot.values.length),
      eval (H.view R) (column H.o (hot.first + j) false) = 1 ↔ on[j]'(by omega) = 1 := by
    intro j hj
    rw [hcell j hj]
    rcases hon01 j (by omega) with h | h <;> rw [h]
    · simp only [coef_zero, zero_ne_one]
    · simp only [coef_one]
  have hunique : ∀ i j (hi : i < on.length) (hj : j < on.length), on[i] = 1 → on[j] = 1 →
      i = j := by
    intro i j hi hj h1 h2
    by_contra hij
    rcases Nat.lt_or_gt_of_ne hij with hlt | hlt
    · have := filter_two hi hj hlt h1 h2
      omega
    · have := filter_two hj hi hlt h2 h1
      omega
  refine ⟨fun j hj => ?_, fun i j hi hj h1 h2 => ?_, fun j hj h1 => ?_, fun hz => ?_⟩
  · rw [hcell j hj]
    rcases hon01 j (by omega) with h | h <;> rw [h]
    · exact .inl coef_zero
    · exact .inr coef_one
  · exact hunique i j (by omega) (by omega) ((hset i hi).mp h1) ((hset j hj).mp h2)
  · rw [← hsum, hot_fold_one (by omega) (by simpa using hj) ((hset j hj).mp h1)
      (fun i hi hij h1' => hij (hunique i j hi (by omega) h1' ((hset j hj).mp h1))) 0,
      Nat.zero_xor]
    simp
  · rw [← hsum]
    refine hot_fold_none (fun j hj h1 => ?_) 0
    have := hz j (by omega)
    rw [hcell j (by omega), h1, coef_one] at this
    exact one_ne_zero this

/-- A fixed column's one-hot bits, on a live read's row in the held block: the sums over them
hold each value of type `ty` whose bits are the value read. -/
theorem column_hots (hf : H.Facts)
    {hot : Certificate.Hot} (hh : hot ∈ H.env.body.hots) {row : ℕ} {ty : Graph.Scalar}
    {val : Graph.Value} (hs : val.scalar = ty)
    (hread : ∀ rds, reads H.env H.lv.live H.env.body hot.column = .ok rds →
      (row, val.number) ∈ rds)
    (hR : H.blk * H.h.block + row < 2 ^ H.nv)
    {values : List ℕ} (hvs : values = hot.values.map fun x => x.1 + x.2 * 2 ^ 128)
    {cells : List Poly}
    (hcs : cells = (List.range values.length).map fun j => column H.o (hot.first + j) false)
    {gw gb : ℕ × Poly → Poly} (hgw : ∀ c q, gw (c, q) = Poly.scale c q)
    (hgb : ∀ c q, gb (c, q) = q) (needWord needBits : Bool) :
    Hold (H.view (H.blk * H.h.block + row))
      ⟨if needWord then some (Poly.sum (((values.zip cells).filter (·.1 != 0)).map gw)) else none,
        if needBits then (List.range (scalarBits ty)).map
          (fun j => Poly.sum (((values.zip cells).filter (·.1.testBit j)).map gb)) else []⟩
      val := by
  obtain ⟨hlimbs, rds, hrds, hall⟩ := values_hot hf.valuesOk hh
  obtain ⟨h01, hone, hset, hnone⟩ :=
    hot_on hf hR (hall row val.number (hread rds hrds) H.blk hf.inside)
  have hvlen : values.length = hot.values.length := by rw [hvs]; simp
  have hclen : cells.length = values.length := by rw [hcs]; simp
  have hcj : ∀ j (hj : j < cells.length), cells[j] = column H.o (hot.first + j) false := by
    intro j hj
    simp only [hcs, List.getElem_map, List.getElem_range]
  obtain ⟨⟨ew, pw⟩, hbits⟩ := hot_sums (H.view (H.blk * H.h.block + row))
    (values := values) (cells := cells) (v := val.number) hclen
    (fun c hc => by
      rw [hvs] at hc
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hc
      have := List.all_eq_true.mp hlimbs x hx
      simp only [Bool.and_eq_true, decide_eq_true_eq] at this
      show _ < 2 ^ 256
      omega)
    (fun q hq => by
      rw [hcs] at hq
      obtain ⟨j, -, rfl⟩ := List.mem_map.mp hq
      exact (eval_column (ast := H.t.ast) (H.t.virtualTrace H.P) (2 ^ H.nv) 0 H.o _).2)
    (hcs ▸ cells_nodup H.o hot.first values.length)
    (fun j hj => by rw [hcj j hj]; exact h01 j (by omega))
    (fun i j hi hj h1 h2 => by
      rw [hcj i hi] at h1
      rw [hcj j hj] at h2
      exact hone i j (by omega) (by omega) h1 h2)
    (fun hz => hnone fun j hj => by
      have := hz j (by omega)
      rwa [hcj j (by omega)] at this)
    (fun j hj hj' h1 => by
      rw [hcj j hj] at h1
      rw [hset j (by omega) h1]
      simp [hvs])
    hgw hgb
  refine ⟨fun p hp => ?_, fun p hp => ?_, ?_⟩
  · cases needWord
    · simp at hp
    · simp only [↓reduceIte, Option.mem_def, Option.some.injEq] at hp
      subst hp
      exact ⟨ew, pw⟩
  · cases needBits
    · simp at hp
    · simp only [↓reduceIte, List.mem_map, List.mem_range] at hp
      obtain ⟨i, -, rfl⟩ := hp
      exact (hbits i).2
  · cases needBits
    · exact .inl rfl
    · refine .inr ⟨by simp [width_of_scalar hs], fun k hk => ?_⟩
      simp only [↓reduceIte, List.getElem_map, List.getElem_range]
      exact (hbits k).1

/-- A live node reading fixed column `c` in frame `q`, where the column's loop stands at
`counter`: its faces hold, on its row, each value of the column's type whose bits are the
column's value there. -/
theorem column_hold (hf : H.Facts)
    {k : ℕ} (hk : k < H.env.table.nodes.length) {c : ℕ}
    (hop : H.env.table.nodes[k].op = .column c) {q : ℕ} {it : Iteration}
    (hit : H.env.frames.at ((H.env.scopes[k]?).getD none) q = some it)
    (hl : isLive H.lv.live k q = true) {col : Graph.Column}
    (hcol : H.env.cx.columns[c]? = some col) (hty : col.ty = H.env.table.nodes[k].ty)
    {owner counter : ℕ} (hfind : it.inside.find? (·.1 == col.owner) = some (owner, counter))
    {val : Graph.Value} (hs : val.scalar = col.ty) (hn : val.number = col.shape.read counter)
    (hfit : Fits val) :
    Hold (H.view (H.row k q)) (H.faces.getD k default) val := by
  have hlist := list_of_at hit
  have hR := row_lt hf hl
  have hrow : H.row k q = H.blk * H.h.block + (it.row + (H.env.body.rows[k]?).getD 0) := by
    simp only [row, Env.frameRow, hit, Option.map_some, Option.getD_some, Env.row]
  have hread : ∀ c' rds, c' = c → reads H.env H.lv.live H.env.body c' = .ok rds →
      (it.row + (H.env.body.rows[k]?).getD 0, val.number) ∈ rds := by
    intro c' rds hc' hr
    subst hc'
    obtain ⟨owner', counter', hfind', hmem⟩ := reads_live hr hcol hk hop hlist hl
    rw [hfind, Option.some.injEq, Prod.mk.injEq] at hfind'
    obtain ⟨-, rfl⟩ := hfind'
    rw [hn]
    exact hmem
  rw [hrow] at hR ⊢
  rw [faces_column hf.pass hk hop, view_through]
  unfold columnFaces
  simp only []
  have hplaced : ∀ p, H.env.body.columns.find? (·.index == c) = some p →
      Hold (H.view (H.blk * H.h.block + (it.row + (H.env.body.rows[k]?).getD 0)))
        (placed H.o p H.env.table.nodes[k].ty false) val := by
    intro p hfix
    have hp := List.mem_of_find?_eq_some hfix
    have hpc : p.index = c := by simpa using List.find?_some hfix
    rw [← hty]
    exact column_placed hf hp (by rw [hpc]; exact hcol)
      (fun rds hr => hread _ rds hpc hr) hR hs hfit
  split
  · rename_i hot hhot
    have hh : hot ∈ H.env.body.hots := List.mem_of_find?_eq_some hhot
    have hc : hot.column = c := by simpa using List.find?_some hhot
    split
    · exact column_hots hf hh (hs.trans hty) (fun rds hr => hread _ rds hc hr) hR rfl rfl
        (fun _ _ => rfl) (fun _ _ => rfl) _ _
    · rename_i hne
      cases hfix : H.env.body.columns.find? (·.index == c) with
      | none => simp [hfix] at hne
      | some p => exact hplaced p hfix
  · rename_i p _ hfix
    exact hplaced p hfix
  · exact hold_empty _ _

/-- A live node reading a fixed column, on a run that agrees before it: G's run gives it the
column's value at the counter of the column's loop, of its type and fitting it, good on its
row. -/
theorem computes_column (hf : H.Facts)
    {g : Graph} {pl : Graph.Placed} {tape : List (Option Graph.Value)}
    (wf : (H.sim g pl tape).WF) {k : ℕ} {node : Graph.Node}
    (hnode : H.env.table.nodes[k]? = some node) {c : ℕ} (hop : node.op = .column c)
    {q : ℕ} {it : Iteration}
    (hit : H.env.frames.at ((H.env.scopes[k]?).getD none) q = some it) (r : Graph.Run)
    (hl : isLive H.lv.live k q = true) :
    ∃ v, Graph.compute (H.sim g pl tape).scope it.inside r (H.env.base.nodes + k) node =
        .value v ∧ v.scalar = node.ty ∧ Fits v ∧ H.good tape k q v := by
  have hk : k < H.env.table.nodes.length := (List.getElem?_eq_some_iff.mp hnode).1
  have hnk : H.env.table.nodes[k] = node := (List.getElem?_eq_some_iff.mp hnode).2
  have hop' : H.env.table.nodes[k].op = .column c := by rw [hnk]; exact hop
  have hgr : H.env.cx.graph = g := wf.graph
  obtain ⟨_, -, -, -, hsteps⟩ := liveness_closed hf.liveOk
  obtain ⟨rs, hrs, -⟩ := hsteps k q hl
  obtain ⟨col, hcol, owner, counter, hfind⟩ := stepReads_column hk hop' hit hrs
  obtain ⟨col', hcolg, hty⟩ := types_column hf.typesOk hf.tableAt hk hop'
  have hsame : col' = col := by
    have : H.env.cx.columns[c]? = H.env.cx.graph.columns[c]? := by
      rw [hf.context]
      simp [Context.of]
    rw [this, hcolg, Option.some.injEq] at hcol
    exact hcol
  subst hsame
  have harith : arithmetic col'.ty = true := by
    rw [hty]
    exact hf.arith _ (List.getElem_mem hk)
  obtain ⟨val, hval, hvs, hvn, hfit⟩ := column_value hf.typesOk hcolg hfind harith
  refine ⟨val, compute_column hop (hgr ▸ hval), by rw [hvs, hty, hnk], hfit, hfit,
    column_hold hf hk hop' hit hl hcol hty hfind hvs hvn hfit,
    fun c' it' hc' hit' => ?_, fun slot h => by simp [hnode, hop] at h,
    fun _ _ _ _ hna => absurd (asserted_prim hnode hna) (by simp [hop]),
    fun _ _ _ _ h => by simp [hnode, hop] at h⟩
  rw [hnode, Option.map_some, hop, Option.some.injEq, Graph.Op.column.injEq] at hc'
  rw [hit, Option.some.injEq] at hit'
  subst hc' hit'
  exact hval

end Held

end Heka.Sound
