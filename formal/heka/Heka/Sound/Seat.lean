-- SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
-- SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
-- SPDX-License-Identifier: MIT OR Apache-2.0

module

public import Heka.Sound.Nodes

/-!
# A seat's records

Every node's step uses the same facts about its seat, and they are read off the checks once here.
A seat is a table of G at its index, seated where C places it (`seated_spec`). Each of its nodes is
G's node at the table's base, of a type whose values the trace holds (`context_nodes`,
`types_arith`). Its face records are its own nodes in increasing order, each found by its index
(`records_faces`, `find_index`), and `fits` types every column a record claims (`face_layout`,
`tail_layout`).

A committed value's placement then holds some fitting value of its node's type on every row of a
trace Π's table holds on (`placed_some`). Its claims type its columns, its packed roots tie its
bits to its word (`packed_vanish`), and the tails above its bits hold zero, each tail held by the
group of roots `demanded` asks for (`tails_zero`).
-/

@[expose] public section

namespace Heka.Sound

open Statement Hekate Heka.Check

variable {ast : ConstraintAst GF256}

section Seats

/-- A seat of table `p` of Π: a table of G at its index, which C seats there with its records. -/
theorem seated_spec {g : Graph} {c : Certificate} {p : ℕ} {s : Seated}
    (h : s ∈ seated g c p) :
    g.tables[s.index]? = some s.table ∧
      c.seats[s.index]? = some (.placed p s.offsets s.height s.body) := by
  unfold seated at h
  rw [List.mem_mergeSort] at h
  rw [List.mem_filterMap] at h
  obtain ⟨⟨⟨t, seat⟩, i⟩, hmem, hs⟩ := h
  rw [List.mem_zipIdx_iff_getElem?] at hmem
  simp only [List.getElem?_zip_eq_some] at hmem
  obtain ⟨ht, hseat⟩ := hmem
  cases seat with
  | placed q o hh b =>
    simp only at hs
    split at hs
    · rename_i hq
      simp only [Option.some.injEq] at hs
      subst hs
      simp only [beq_iff_eq] at hq
      subst hq
      exact ⟨ht, hseat⟩
    · cases hs
  | native _ _ => simp at hs
  | unplaced => simp at hs

theorem flatMap_getElem?_sum {α β : Type} (f : α → List β) :
    ∀ (l : List α) (i k : ℕ) (hi : i < l.length), k < (f l[i]).length →
      (l.flatMap f)[((l.take i).map (fun a => (f a).length)).sum + k]? = (f l[i])[k]?
  | [], i, k, hi, _ => by simp at hi
  | a :: l, 0, k, _, hk => by
    simp only [List.flatMap_cons, List.take_zero, List.map_nil, List.sum_nil, zero_add,
      List.getElem_cons_zero] at hk ⊢
    rw [List.getElem?_append_left hk]
  | a :: l, i + 1, k, hi, hk => by
    simp only [List.flatMap_cons, List.take_succ_cons, List.map_cons, List.sum_cons,
      List.getElem_cons_succ] at hk ⊢
    rw [Nat.add_assoc, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]
    exact flatMap_getElem?_sum f l i k (by simpa using hi) hk

/-- G's node `k` of table `i`, by its global index. -/
theorem context_nodes {g : Graph} {i k : ℕ} {t : Graph.Table} (ht : g.tables[i]? = some t)
    (hk : k < t.nodes.length) :
    (Context.of g).nodes[(base g i).nodes + k]? = some t.nodes[k] := by
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp ht
  simp only [Context.of, base, List.getElem?_toArray]
  rw [flatMap_getElem?_sum Graph.Table.nodes g.tables i k hi hk, List.getElem?_eq_getElem hk]

/-- G's effect `k` of table `i`, by its global index. -/
theorem context_effects {g : Graph} {i k : ℕ} {t : Graph.Table} (ht : g.tables[i]? = some t)
    (hk : k < t.effects.length) :
    (Context.of g).effects[(base g i).effects + k]? = some t.effects[k] := by
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp ht
  simp only [Context.of, base, List.getElem?_toArray]
  rw [flatMap_getElem?_sum Graph.Table.effects g.tables i k hi hk, List.getElem?_eq_getElem hk]

/-- `types` accepted: every node of G of a type whose values the trace holds. -/
theorem types_arith {g : Graph} (h : types g = .ok ()) {t : Graph.Table} (ht : t ∈ g.tables)
    {node : Graph.Node} (hn : node ∈ t.nodes) : arithmetic node.ty = true := by
  unfold types at h
  simp only at h
  obtain ⟨⟨⟩, -, h⟩ := bind_ok.mp h
  obtain ⟨⟨⟩, -, h⟩ := bind_ok.mp h
  obtain ⟨⟨⟩, hloop, -⟩ := bind_ok.mp h
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ht
  have hmem : (g.tables[i], i) ∈ g.tables.zipIdx := by
    rw [List.mem_iff_getElem]
    exact ⟨i, by simpa using hi, by simp⟩
  have hx := forIn_each (by yields) hloop _ hmem
  simp only at hx
  obtain ⟨⟨⟩, -, hx⟩ := bind_ok.mp hx
  obtain ⟨⟨⟩, -, hx⟩ := bind_ok.mp hx
  obtain ⟨⟨⟩, hnodes, -⟩ := bind_ok.mp hx
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hn
  have hmk : (g.tables[i].nodes[k], k) ∈ g.tables[i].nodes.zipIdx := by
    rw [List.mem_iff_getElem]
    exact ⟨k, by simpa using hk, by simp⟩
  have hy := forIn_each (by yields) hnodes _ hmk
  obtain ⟨⟨⟩, hreq, -⟩ := bind_ok.mp hy
  exact require_ok.mp hreq

theorem arith_bits_le {ty : Graph.Scalar} (h : arithmetic ty = true) : scalarBits ty ≤ 256 := by
  cases ty with
  | word w =>
    simp only [arithmetic, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [scalarBits]
    omega
  | field t => rw [scalarBits, towerBits_eq]; exact bits_le t
  | int i => simp [arithmetic] at h

end Seats

section Records

theorem increasing_head : ∀ {a : ℕ} {l : List ℕ}, increasing (a :: l) = true → ∀ x ∈ l, a < x
  | a, [], _, x, hx => by cases hx
  | a, b :: l, h, x, hx => by
    simp only [increasing, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases List.mem_cons.mp hx with rfl | hx
    · exact h.1
    · exact lt_trans h.1 (increasing_head h.2 x hx)

theorem increasing_tail {a : ℕ} {l : List ℕ} (h : increasing (a :: l) = true) :
    increasing l = true := by
  cases l with
  | nil => rfl
  | cons b l =>
    simp only [increasing, Bool.and_eq_true] at h
    exact h.2

/-- The record a list of records increasing in index holds for an index: the one of that index. -/
theorem find_index {α : Type} {idx : α → ℕ} :
    ∀ {l : List α}, increasing (l.map idx) = true → ∀ {x : α}, x ∈ l →
      l.find? (idx · == idx x) = some x
  | [], _, x, hx => by cases hx
  | a :: l, h, x, hx => by
    simp only [List.map_cons] at h
    rw [List.find?_cons]
    rcases List.mem_cons.mp hx with rfl | hx
    · simp
    · have hlt := increasing_head h (idx x) (List.mem_map_of_mem hx)
      have hne : (idx a == idx x) = false := by simp; omega
      rw [hne]
      exact find_index (increasing_tail h) hx

/-- `records` accepted: the face records are the table's own nodes, in increasing order, one row
recorded per node. -/
theorem records_faces {cx : Context} {index : ℕ} {table : Graph.Table} {b : Certificate.Body}
    (h : records cx index table b = .ok ()) :
    b.rows.length = table.nodes.length ∧ increasing (b.faces.map (·.index)) = true ∧
      ∀ p ∈ b.faces, (base cx.graph index).nodes ≤ p.index ∧
        p.index < (base cx.graph index).nodes + table.nodes.length := by
  unfold records at h
  simp only at h
  obtain ⟨⟨⟩, -, h⟩ := bind_ok.mp h
  obtain ⟨⟨⟩, -, h⟩ := bind_ok.mp h
  obtain ⟨⟨⟩, -, h⟩ := bind_ok.mp h
  obtain ⟨⟨⟩, hrows, h⟩ := bind_ok.mp h
  obtain ⟨⟨⟩, hloop, -⟩ := bind_ok.mp h
  rw [require_ok, beq_iff_eq] at hrows
  have hx := forIn_each (by yields) hloop _ List.mem_cons_self
  obtain ⟨⟨⟩, hreq, -⟩ := bind_ok.mp hx
  rw [require_ok, Bool.and_eq_true] at hreq
  refine ⟨hrows, hreq.1, fun p hp => ?_⟩
  have := List.all_eq_true.mp hreq.2 p.index (List.mem_map_of_mem hp)
  simp only [inRange, Bool.and_eq_true, decide_eq_true_eq] at this
  exact this

/-- `records` accepted: every loop record gives its iterations rows. -/
theorem records_blocks {cx : Context} {index : ℕ} {table : Graph.Table} {b : Certificate.Body}
    (h : records cx index table b = .ok ()) : ∀ l ∈ b.loops, 0 < l.block := by
  unfold records at h
  simp only at h
  obtain ⟨⟨⟩, -, h⟩ := bind_ok.mp h
  obtain ⟨⟨⟩, hb, -⟩ := bind_ok.mp h
  rw [require_ok, List.all_eq_true] at hb
  intro l hl
  simpa using hb l hl

end Records

section Claims

theorem forM_each {α : Type} {f : α → Except Refusal Unit} :
    ∀ {l : List α}, l.forM f = .ok () → ∀ x ∈ l, f x = .ok ()
  | [], _, x, hx => by cases hx
  | a :: l, h, x, hx => by
    change (f a >>= fun _ => l.forM f) = Except.ok () at h
    obtain ⟨⟨⟩, ha, h⟩ := bind_ok.mp h
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ha
    · exact forM_each h x hx

/-- `fits` accepted: every claim's column inside the table and of a type its fit accepts. -/
theorem fits_claim {table : ℕ} {layout : List ColumnType} {first width : ℕ} {cs : List Claim}
    (h : fits table layout first width cs = .ok ()) {c : Claim} (hc : c ∈ cs) :
    c.column < width ∧ ∃ ty, layout[first + c.column]? = some ty ∧ c.fit.accepts ty = true := by
  have hx := forM_each h c hc
  obtain ⟨⟨⟩, h1, hx⟩ := bind_ok.mp hx
  rw [require_ok, decide_eq_true_eq] at h1
  refine ⟨h1, ?_⟩
  split at hx
  · rename_i ty hty
    rw [require_ok] at hx
    exact ⟨ty, by simpa using hty, hx⟩
  · cases hx

/-- A face's columns as `fits` holds them: each bit on a `Bit` column, each limb of its word on a
column its type's word fits. -/
theorem face_layout {cx : Context} {b : Certificate.Body} {table : ℕ} {layout : List ColumnType}
    {first width : ℕ} (hfits : ∀ cs ∈ claims cx b, fits table layout first width cs = .ok ())
    {p : Certificate.Place} (hp : p ∈ b.faces) :
    (∀ k, k < p.count → layout[first + (p.first + k)]? = some .bit) ∧
      ∀ w, p.word = some w → ∀ k, k < limbs (((cx.nodes[p.index]?).map (·.ty)).getD (.int 0)) →
        ∃ cty, layout[first + (w + k)]? = some cty ∧
          (wordFit (((cx.nodes[p.index]?).map (·.ty)).getD (.int 0))).accepts cty = true := by
  have hcs : placeClaims "face" p (limbs (((cx.nodes[p.index]?).map (·.ty)).getD (.int 0)))
      (wordFit (((cx.nodes[p.index]?).map (·.ty)).getD (.int 0))) ∈ claims cx b := by
    unfold claims
    simp only [List.mem_append, List.mem_map]
    left; left; left; left; left; left; left
    exact ⟨p, hp, rfl⟩
  have hf := hfits _ hcs
  refine ⟨fun k hk => ?_, fun w hw k hk => ?_⟩
  · obtain ⟨-, ty, hty, hacc⟩ := fits_claim hf (by
      unfold placeClaims
      exact List.mem_append_right _ (List.mem_map.mpr ⟨k, List.mem_range.mpr hk, rfl⟩))
    simp only [Fit.accepts, beq_iff_eq] at hacc
    subst hacc
    exact hty
  · have hm : ∃ c ∈ placeClaims "face" p
        (limbs (((cx.nodes[p.index]?).map (·.ty)).getD (.int 0)))
        (wordFit (((cx.nodes[p.index]?).map (·.ty)).getD (.int 0))),
        c.column = w + k ∧ c.fit = wordFit (((cx.nodes[p.index]?).map (·.ty)).getD (.int 0)) := by
      unfold placeClaims
      simp only [hw, Option.map_some, Option.getD_some]
      exact ⟨_, List.mem_append_left _ (List.mem_map.mpr ⟨k, List.mem_range.mpr hk, rfl⟩),
        rfl, rfl⟩
    obtain ⟨c, hc, hcol, hfit⟩ := hm
    obtain ⟨-, ty, hty, hacc⟩ := fits_claim hf hc
    rw [hcol] at hty
    rw [hfit] at hacc
    exact ⟨ty, hty, hacc⟩

/-- A tail's columns as `fits` holds them: each a `Bit` column. -/
theorem tail_layout {cx : Context} {b : Certificate.Body} {table : ℕ} {layout : List ColumnType}
    {first width : ℕ} (hfits : ∀ cs ∈ claims cx b, fits table layout first width cs = .ok ())
    {z : ℕ × ℕ} (hz : z ∈ b.tails) : ∀ j, j < z.2 → layout[first + (z.1 + j)]? = some .bit := by
  intro j hj
  have hcs : bitClaims "tail" z.1 z.2 ∈ claims cx b := by
    unfold claims
    simp only [List.mem_append, List.mem_map]
    left; right
    exact ⟨z, hz, rfl⟩
  obtain ⟨-, ty, hty, hacc⟩ := fits_claim (hfits _ hcs) (by
    unfold bitClaims
    exact List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩)
  simp only [Fit.accepts, beq_iff_eq] at hacc
  subst hacc
  exact hty

end Claims

section Placements

/-- The template of a group of packed roots: the node's whole word against its bits packed. -/
theorem packed_template {env : Env} {o : Certificate.Offsets} {faces : Array Faces}
    {entries : Array (Option Lowered)} {r : Certificate.Roots} {m : ℕ}
    (hk : r.kind = .packed) (hd : r.demand = .node m) {wants : List (List Poly)}
    (h : groupTemplates env o faces entries r = .ok wants) :
    ∃ p w, env.body.faces.find? (·.index == m) = some p ∧ p.word = some w ∧
      wants = [[whole o w (((env.table.nodes[m - env.base.nodes]?).map (·.ty)).getD (.int 0))
        false + pack ((List.range p.count).map fun j => column o (p.first + j) false)]] := by
  unfold groupTemplates at h
  simp only [hk, hd] at h
  split at h
  · rename_i p hp
    split at h
    · rename_i w hw
      simp only [pure, Except.pure, Except.ok.injEq] at h
      exact ⟨p, w, hp, hw, h.symm⟩
    · cases h
  · cases h

/-- The template of a group of tail roots: the tail's bits packed. -/
theorem tail_template {env : Env} {o : Certificate.Offsets} {faces : Array Faces}
    {entries : Array (Option Lowered)} {r : Certificate.Roots} {t : ℕ}
    (hk : r.kind = .tail) (hd : r.demand = .tail t) {wants : List (List Poly)}
    (h : groupTemplates env o faces entries r = .ok wants) :
    ∃ first count, env.body.tails[t]? = some (first, count) ∧
      wants = [[pack ((List.range count).map fun j => column o (first + j) false)]] := by
  unfold groupTemplates at h
  simp only [hk, hd] at h
  split at h
  · rename_i first count hz
    simp only [pure, Except.pure, Except.ok.injEq] at h
    exact ⟨first, count, hz, h.symm⟩
  · cases h

/-- `demanded` accepted: each tail C names has a group of tail roots. -/
theorem demanded_tails {env : Env} {lv : Liveness} {entries : Array (Option Lowered)}
    (h : demanded env lv entries = .ok ()) {t : ℕ} (ht : t < env.body.tails.length) :
    ∃ r ∈ env.body.roots, r.kind = .tail ∧ r.demand = .tail t := by
  unfold demanded at h
  simp only at h
  obtain ⟨⟨⟩, hloop, -⟩ := bind_ok.mp h
  have hx := forIn_each (by yields) hloop (env.body.tails[t], t)
    (by
      rw [List.mem_iff_getElem]
      exact ⟨t, by simpa using ht, by simp⟩)
  obtain ⟨⟨⟩, hreq, -⟩ := bind_ok.mp hx
  rw [require_ok, List.any_eq_true] at hreq
  obtain ⟨r, hr, hkd⟩ := hreq
  simp only [Bool.and_eq_true, beq_iff_eq] at hkd
  exact ⟨r, hr, hkd.1, hkd.2⟩

/-- Every tail C names holds zero on every row of a trace Π's table holds on: its group of tail
roots `demanded` asks for packs its bits, which are `Bit` columns, to zero. -/
theorem tails_zero {env : Env} {lv : Liveness} {t : Table} {o : Certificate.Offsets}
    {faces : Array Faces} {entries : Array (Option Lowered)} {P : ℕ → ℕ → GF256} {nv : ℕ}
    {pub : List GF256} (hP : t.Holds P nv pub) (hx : t.ExpanderFits)
    (hl : t.virtualLayout = expandedLayout t)
    (hgroups : ∀ r ∈ env.body.roots, (∀ m, r.kind = .entry → r.demand = .node m → False) →
      ∃ wants, groupTemplates env o faces entries r = .ok wants ∧ ∃ w ∈ wants,
        (∀ p ∈ w, Proper p.terms) ∧
          ∀ row, row < 2 ^ nv → ∀ p ∈ w, eval (rowView t.ast (t.virtualTrace P) (2 ^ nv) row) p = 0)
    (hdem : demanded env lv entries = .ok ())
    (hbits : ∀ z ∈ env.body.tails, ∀ j, j < z.2 →
      t.virtualLayout[o.columns + (z.1 + j)]? = some .bit) :
    ∀ z ∈ env.body.tails, ∀ j, j < z.2 → ∀ r, r < 2 ^ nv →
      t.virtualTrace P (o.columns + (z.1 + j)) r = 0 := by
  intro z hz j hj r hr
  obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hz
  obtain ⟨rt, hrt, hkind, hdemand⟩ := demanded_tails hdem hidx
  obtain ⟨wants, hwants, w, hw, hpw, hvan⟩ :=
    hgroups rt hrt (fun m hk' _ => by rw [hkind] at hk'; cases hk')
  obtain ⟨first, count, hz', rfl⟩ := tail_template hkind hdemand hwants
  rw [List.getElem?_eq_getElem hidx, Option.some.injEq] at hz'
  rw [List.mem_singleton] at hw
  subst hw
  rw [hz'] at hj ⊢
  have hb : ∀ j', j' < count → t.virtualLayout[o.columns + (first + j')]? = some .bit := by
    intro j' hj'
    have := hbits _ hz j'
    rw [hz'] at this
    exact this hj'
  exact tail_zero hP hx hl hb (hpw _ List.mem_cons_self) hr (hvan r hr _ List.mem_cons_self) j hj

/-- A committed value's packed roots, where C gives it a group of them, vanish on every row: its
whole word against its bits packed. -/
theorem packed_vanish {env : Env} {o : Certificate.Offsets} {faces : Array Faces}
    {entries : Array (Option Lowered)} {VT : ℕ → ℕ → GF256} {height : ℕ}
    (hgroups : ∀ r ∈ env.body.roots, (∀ m, r.kind = .entry → r.demand = .node m → False) →
      ∃ wants, groupTemplates env o faces entries r = .ok wants ∧ ∃ w ∈ wants,
        (∀ p ∈ w, Proper p.terms) ∧
          ∀ row, row < height → ∀ p ∈ w, eval (rowView ast VT height row) p = 0)
    {p : Certificate.Place} (hfind : env.body.faces.find? (·.index == p.index) = some p)
    {node : Graph.Node} (hnode : env.table.nodes[p.index - env.base.nodes]? = some node) :
    ∀ w, p.word = some w →
      (env.body.roots.any fun r => r.kind == .packed && r.demand == .node p.index) = true →
      ∀ r, r < height → eval (rowView ast VT height r)
        (whole o w node.ty false +
          pack ((List.range p.count).map fun j => column o (p.first + j) false)) = 0 := by
  intro w hw hany r hr
  rw [List.any_eq_true] at hany
  obtain ⟨rt, hrt, hkd⟩ := hany
  simp only [Bool.and_eq_true, beq_iff_eq] at hkd
  obtain ⟨wants, hwants, w', hw', -, hvan⟩ :=
    hgroups rt hrt (fun m hk' _ => by rw [hkd.1] at hk'; cases hk')
  obtain ⟨p', w'', hfind', hw'', rfl⟩ := packed_template hkd.1 hkd.2 hwants
  rw [hfind, Option.some.injEq] at hfind'
  subst hfind'
  rw [hw, Option.some.injEq] at hw''
  subst hw''
  rw [List.mem_singleton] at hw'
  subst hw'
  rw [hnode] at hvan
  exact hvan r hr _ List.mem_cons_self

/-- A committed value's placement holds, on every row of a trace Π's table holds on, some value
of its node's type that fits it: its claims type its columns, its packed roots and its tails'
roots vanish there. -/
theorem placed_some {env : Env} {lv : Liveness} {t : Table} {o : Certificate.Offsets}
    {faces : Array Faces} {entries : Array (Option Lowered)} {P : ℕ → ℕ → GF256} {nv : ℕ}
    {pub : List GF256} (hP : t.Holds P nv pub) (hx : t.ExpanderFits)
    (hl : t.virtualLayout = expandedLayout t)
    (hshapes : (t.fixed.all fun f => !(f.shape matches .lastRow | .custom _)) = true)
    (hfh : facesHold env t o = .ok ())
    (hgroups : ∀ r ∈ env.body.roots, (∀ m, r.kind = .entry → r.demand = .node m → False) →
      ∃ wants, groupTemplates env o faces entries r = .ok wants ∧ ∃ w ∈ wants,
        (∀ p ∈ w, Proper p.terms) ∧
          ∀ row, row < 2 ^ nv → ∀ p ∈ w, eval (rowView t.ast (t.virtualTrace P) (2 ^ nv) row) p = 0)
    (hdem : demanded env lv entries = .ok ()) {width : ℕ}
    (hfits : ∀ cs ∈ claims env.cx env.body,
      fits env.index t.virtualLayout o.columns width cs = .ok ())
    (hinc : increasing (env.body.faces.map (·.index)) = true)
    (hcx : ∀ k, k < env.table.nodes.length →
      env.cx.nodes[env.base.nodes + k]? = env.table.nodes[k]?)
    (hrange : ∀ p ∈ env.body.faces, env.base.nodes ≤ p.index ∧
      p.index < env.base.nodes + env.table.nodes.length)
    (harith : ∀ node ∈ env.table.nodes, arithmetic node.ty = true)
    {p : Certificate.Place} (hp : p ∈ env.body.faces) {node : Graph.Node}
    (hnode : env.table.nodes[p.index - env.base.nodes]? = some node) {R : ℕ}
    (hR : R < 2 ^ nv) :
    ∃ val : Graph.Value, val.scalar = node.ty ∧ Fits val ∧
      Hold (rowView t.ast (t.virtualTrace P) (2 ^ nv) R) (placed o p node.ty false) val := by
  have hfind := find_index hinc hp
  obtain ⟨hbits, hword⟩ := face_layout hfits hp
  obtain ⟨h1, h2⟩ := hrange p hp
  have hcxp : env.cx.nodes[p.index]? = some node := by
    have := hcx (p.index - env.base.nodes) (by omega)
    rwa [Nat.add_sub_cancel' h1, hnode] at this
  rw [hcxp] at hword
  simp only [Option.map_some, Option.getD_some] at hword
  have hty : ∀ i, node.ty ≠ .int i := by
    intro i hi
    have := harith node (List.mem_of_getElem? hnode)
    rw [hi] at this
    simp [arithmetic] at this
  obtain ⟨val, hs, hlt, hhold⟩ := placed_hold hP hx hl hshapes hfh hp hnode hty hbits hword
    (packed_vanish hgroups hfind hnode) hR
    (fun z hz j hj => tails_zero hP hx hl hgroups hdem (fun z' hz' => tail_layout hfits hz') z hz
      j hj R hR)
  refine ⟨val, hs, ⟨hlt, ?_⟩, hhold⟩
  rw [width_of_scalar hs]
  exact arith_bits_le (harith node (List.mem_of_getElem? hnode))

end Placements

end Heka.Sound
