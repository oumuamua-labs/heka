-- SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
-- SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
-- SPDX-License-Identifier: MIT OR Apache-2.0

module

public import Heka.Sound.Local
public import Heka.Sound.Passes.Rows
public import Heka.Sound.Program
public import Heka.Sound.Unrolled

/-!
# Copies

A committed value is often read live on a later row than its own, and the step that reads it needs
the value on that row. Copy roots carry it there. On a row where the copies' gate is set, the root
equates the placement's word on the next row with its word on this one, and the placement on the
next row then holds the value it held on this one (`copy_step`). Row by row, the value is carried
from its own row to the row it is read on (`copy_carries`).

The checker supplies the premises. `copiesClasses` accepted gives each live read of
a committed value its own row at or before the read, with the copies' gate set on every
row in between, in every block (`copiesClasses_read`, through `carried_rows`). `roots`
accepted makes the copy roots vanish on every row (`copy_template`, `gated_vanish`),
and a fixed control bit reads its shape at any height (`pinned_value`). Together
these give `copied_hold`, which carries the value to every row it is read on.

A value kept in no column has no copies, and its reader finds it on the node's own row alone.
A fixed column of G has no copies either, but it sits in columns Π fixes, which hold a value
on every row. Where its node is read past its own row, `copiesClasses` accepted gives each of
those columns one value on both rows, in every block (`ColumnSteady`, through `steady_rows`),
and the node's faces then hold there the value they hold on its own row (`Held.fixed_hold`).
-/

@[expose] public section

namespace Heka.Sound

open Statement Hekate Heka.Check

variable {ast : ConstraintAst GF256}

section Shift

/-- A cell of the next row, read on a row below the last, is the cell read on the row after. -/
theorem column_next (VT : ℕ → ℕ → GF256) {height r : ℕ} (hr : r + 1 < height)
    (o : Certificate.Offsets) (c : ℕ) :
    eval (rowView ast VT height r) (column o c true) =
      eval (rowView ast VT height (r + 1)) (column o c false) := by
  rw [(eval_column VT height (r + 1) o c).1]
  obtain ⟨e, -⟩ := cell_eval (rowView ast VT height r) (o.columns + c) true
  rw [column, e, rowView, assign_cell (ProgramCell.read VT height r) _ ⟨o.columns + c, true⟩]
  simp [ProgramCell.read, Nat.ne_of_lt hr]

theorem whole_next (VT : ℕ → ℕ → GF256) {height r : ℕ} (hr : r + 1 < height)
    (o : Certificate.Offsets) (w : ℕ) (ty : Graph.Scalar) :
    eval (rowView ast VT height r) (whole o w ty true) =
      eval (rowView ast VT height (r + 1)) (whole o w ty false) := by
  have h128 : 2 ^ 128 < 2 ^ Coords.width GF256 := two_pow_lt_width (by norm_num)
  have pc : ∀ c next, Proper (column o c next).terms :=
    fun c next => (cell_eval (fun _ => 0) _ next).2
  unfold whole
  split
  · obtain ⟨s1, ps1⟩ := scale_eval (rowView ast VT height r) h128 (pc (w + 1) true)
    obtain ⟨a1, -⟩ := add_eval (rowView ast VT height r) (pc w true) ps1
    obtain ⟨s2, ps2⟩ := scale_eval (rowView ast VT height (r + 1)) h128 (pc (w + 1) false)
    obtain ⟨a2, -⟩ := add_eval (rowView ast VT height (r + 1)) (pc w false) ps2
    rw [a1, a2, s1, s2, column_next VT hr, column_next VT hr]
  · exact column_next VT hr o w

/-- A placement's word on the next row, read on a row below the last, is its word read on the row
after. -/
theorem wordOf_next (VT : ℕ → ℕ → GF256) {height r : ℕ} (hr : r + 1 < height)
    (o : Certificate.Offsets) (p : Certificate.Place) (ty : Graph.Scalar) (hc : p.count ≤ 256) :
    eval (rowView ast VT height r) (placed o p ty true).wordOf =
      eval (rowView ast VT height (r + 1)) (placed o p ty false).wordOf := by
  cases hw : p.word with
  | some w =>
    simp only [Faces.wordOf, placed, hw, Option.map_some, Option.getD_some]
    exact whole_next VT hr o w ty
  | none =>
    simp only [Faces.wordOf, placed, hw, Option.map_none, Option.getD_none]
    let bits (next : Bool) := (List.range p.count).map fun k => column o (p.first + k) next
    have hlen : ∀ next, (bits next).length ≤ 256 := by simp [bits, hc]
    have hpr : ∀ next, ∀ b ∈ bits next, Proper b.terms := by
      intro next b hb
      simp only [bits, List.mem_map, List.mem_range] at hb
      obtain ⟨k, -, rfl⟩ := hb
      exact (cell_eval (fun _ => 0) _ next).2
    obtain ⟨e1, -⟩ := eval_pack (rowView ast VT height r) _ (hlen true) (hpr true)
    obtain ⟨e2, -⟩ := eval_pack (rowView ast VT height (r + 1)) _ (hlen false) (hpr false)
    rw [e1, e2]
    simp only [bits, List.length_map, List.length_range]
    apply pack_congr
    intro k hk
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hk,
      Option.map_some, Option.getD_some]
    exact column_next VT hr o _

/-- A placement's word, from its whole column or its bits packed, is in normal form. -/
theorem placed_proper (o : Certificate.Offsets) (p : Certificate.Place) (ty : Graph.Scalar)
    (next : Bool) (hc : p.count ≤ 256) : Proper (placed o p ty next).wordOf.terms := by
  have pc : ∀ c next, Proper (column o c next).terms :=
    fun c next => (cell_eval (fun _ => 0) _ next).2
  cases hw : p.word with
  | some w =>
    simp only [Faces.wordOf, placed, hw, Option.map_some, Option.getD_some]
    unfold whole
    split
    · exact (add_eval (fun _ => 0) (pc w next)
        (scale_eval (fun _ => 0) (two_pow_lt_width (by norm_num)) (pc (w + 1) next)).2).2
    · exact pc w next
  | none =>
    simp only [Faces.wordOf, placed, hw, Option.map_none, Option.getD_none]
    refine (eval_pack (fun _ => 0) _ (by simp [hc]) fun b hb => ?_).2
    simp only [List.mem_map, List.mem_range] at hb
    obtain ⟨k, -, rfl⟩ := hb
    exact pc _ next

/-- A placement read through the arena gives its word in normal form. -/
theorem placed_through_proper (o : Certificate.Offsets) (p : Certificate.Place)
    (ty : Graph.Scalar) (next : Bool) (hc : p.count ≤ 256) (ar : Arena) :
    Proper ((placed o p ty next).through ar).wordOf.terms := by
  cases hw : p.word with
  | some w =>
    have h := placed_proper o p ty next hc
    simp only [Faces.wordOf, placed, hw, Option.map_some, Option.getD_some] at h
    simp only [Faces.wordOf, Faces.through, placed, hw, Option.map_some, Option.getD_some]
    exact symbolOf_proper ar h
  | none =>
    simp only [Faces.wordOf, Faces.through, placed, hw, Option.map_none, Option.getD_none]
    refine (eval_pack (fun _ => 0) _ (by simp [hc]) fun b hb => ?_).2
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hb
    obtain ⟨k, -, rfl⟩ := List.mem_map.mp ha
    exact symbolOf_proper ar (cell_eval (fun _ => 0) _ next).2

end Shift

section Carry

/-- A copy root vanishing on row `R` below the last carries a placement's value to row `R + 1`,
where the placement holds a value of the same type. -/
theorem copy_step (VT : ℕ → ℕ → GF256) {height R : ℕ} (hR : R + 1 < height)
    {o : Certificate.Offsets} {p : Certificate.Place} {ty : Graph.Scalar} (hc : p.count ≤ 256)
    (hroot : eval (rowView ast VT height R)
      ((placed o p ty true).wordOf + (placed o p ty false).wordOf) = 0)
    {val val' : Graph.Value} (hv : Fits val) (hv' : Fits val') (hs : val'.scalar = val.scalar)
    (hold : Hold (rowView ast VT height R) (placed o p ty false) val)
    (hold' : Hold (rowView ast VT height (R + 1)) (placed o p ty false) val') :
    Hold (rowView ast VT height (R + 1)) (placed o p ty false) val := by
  refine committed_hold _ hold' hv' hv hs fun hne => ?_
  obtain ⟨ew, pw⟩ := eval_wordOf _ hold hv hne
  obtain ⟨ea, -⟩ := add_eval (rowView ast VT height R) (placed_proper o p ty true hc) pw
  rw [ea] at hroot
  rw [← wordOf_next VT hR o p ty hc, ← ew]
  exact CharTwo.add_eq_zero.mp hroot

/-- Copy roots vanishing on every row from `start` up to the one before `stop` carry a
placement's value from row `start` to row `stop`, where on each row after `start` the placement
holds some value of the same type. -/
theorem copy_carries (VT : ℕ → ℕ → GF256) {height : ℕ} {o : Certificate.Offsets}
    {p : Certificate.Place} {ty : Graph.Scalar} (hc : p.count ≤ 256) {start stop : ℕ}
    (hstop : stop < height) (hle : start ≤ stop)
    (hroot : ∀ R, start ≤ R → R < stop → eval (rowView ast VT height R)
      ((placed o p ty true).wordOf + (placed o p ty false).wordOf) = 0)
    {val : Graph.Value} (hv : Fits val)
    (hsome : ∀ R, start < R → R ≤ stop → ∃ val' : Graph.Value, val'.scalar = val.scalar ∧
      Fits val' ∧ Hold (rowView ast VT height R) (placed o p ty false) val')
    (hold : Hold (rowView ast VT height start) (placed o p ty false) val) :
    Hold (rowView ast VT height stop) (placed o p ty false) val := by
  induction stop, hle using Nat.le_induction with
  | base => exact hold
  | succ m hm ih =>
    have ihm := ih (by omega) (fun R h1 h2 => hroot R h1 (by omega))
      (fun R h1 h2 => hsome R h1 (by omega))
    obtain ⟨val', hs, hv', hold'⟩ := hsome (m + 1) (by omega) le_rfl
    exact copy_step VT hstop hc (hroot m hm (by omega)) hv hv' hs ihm hold'

end Carry

section Accepted

/-- A flag a fold of `setIfInBounds` leaves set was set before it or by one of its elements. -/
theorem setIfInBounds_marks {α : Type} (f : α → ℕ) :
    ∀ (xs : List α) (a : Array Bool) (k : ℕ),
      ((xs.foldl (fun a x => a.setIfInBounds (f x) true) a)[k]?).getD false = true →
        (a[k]?).getD false = true ∨ ∃ x ∈ xs, f x = k
  | [], a, k, h => .inl h
  | x :: xs, a, k, h => by
    rcases setIfInBounds_marks f xs _ k h with h | ⟨y, hy, hk⟩
    · by_cases hx : f x = k
      · exact .inr ⟨x, List.mem_cons_self, hx⟩
      · left
        simp only at h
        rw [Array.getElem?_setIfInBounds] at h
        simpa [hx] using h
    · exact .inr ⟨y, List.mem_cons_of_mem _ hy, hk⟩

/-- A fold of `setIfInBounds` sets every flag in bounds that one of its elements names. -/
theorem setIfInBounds_marked {α : Type} (f : α → ℕ) :
    ∀ (xs : List α) (a : Array Bool) (k : ℕ), k < a.size → (∃ x ∈ xs, f x = k) →
      ((xs.foldl (fun a x => a.setIfInBounds (f x) true) a)[k]?).getD false = true
  | [], a, k, _, ⟨x, hx, _⟩ => by cases hx
  | x :: xs, a, k, hk, ⟨y, hy, hyk⟩ => by
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hy with rfl | hy
    · have keep : ∀ (zs : List α) (b : Array Bool), k < b.size → b[k]? = some true →
          ((zs.foldl (fun a x => a.setIfInBounds (f x) true) b)[k]?).getD false = true := by
        intro zs
        induction zs with
        | nil => intro b _ hb; simp [hb]
        | cons z zs ih =>
          intro b hb hbk
          simp only [List.foldl_cons]
          refine ih _ (by simpa using hb) ?_
          rw [Array.getElem?_setIfInBounds]
          split <;> simp_all
      refine keep xs _ (by simpa using hk) ?_
      rw [Array.getElem?_setIfInBounds]
      simp [hyk, hk]
    · exact setIfInBounds_marked f xs _ k (by simpa using hk) ⟨y, hy, hyk⟩

/-- Copy gates set root by root, each step changing a node's gate only to the gate of a copy root
of that node: the gate a node ends with is its initial one or one of its copy roots'. -/
theorem gates_from {base : ℕ} {G : Type}
    {step : Array (Option G) → Certificate.Roots → Array (Option G)}
    {gateOf : Certificate.Roots → G}
    (hstep : ∀ a r k, ((step a r)[k]?).join ≠ (a[k]?).join →
      r.kind = .copy ∧ ∃ m, r.demand = .node m ∧ m - base = k ∧
        ((step a r)[k]?).join = some (gateOf r)) :
    ∀ (rs : List Certificate.Roots) (a : Array (Option G)) (k : ℕ) (g : G),
      ((rs.foldl step a)[k]?).join = some g →
        (a[k]?).join = some g ∨ ∃ r ∈ rs, r.kind = .copy ∧ ∃ m, r.demand = .node m ∧
          m - base = k ∧ gateOf r = g
  | [], a, k, g, h => .inl h
  | r :: rs, a, k, g, h => by
    rcases gates_from hstep rs (step a r) k g h with h | ⟨r', hr', hc, m, hd, hk, hg⟩
    · by_cases hne : ((step a r)[k]?).join = (a[k]?).join
      · exact .inl (hne ▸ h)
      · obtain ⟨hc, m, hd, hk, hgate⟩ := hstep a r k hne
        rw [hgate, Option.some.injEq] at h
        exact .inr ⟨r, List.mem_cons_self, hc, m, hd, hk, h⟩
    · exact .inr ⟨r', List.mem_cons_of_mem _ hr', hc, m, hd, hk, hg⟩

/-- Gate `copyGates` gives node `k`, where it gives one, is the gate of a copy root of `k`. -/
theorem copyGates_origin {env : Env} {b : Certificate.Body} {k : ℕ} {g : Certificate.Gate}
    (hg : ((copyGates env b)[k]?).join = some g) :
    ∃ r ∈ b.roots, r.kind = .copy ∧ ∃ m, r.demand = .node m ∧ m - env.base.nodes = k ∧
      r.gate = g := by
  have hfrom := gates_from (base := env.base.nodes) (gateOf := Certificate.Roots.gate)
    ?hstep b.roots _ k g hg
  case hstep =>
    intro a r j hne
    generalize hkind : r.kind = kind at hne ⊢
    generalize hdem : r.demand = dem at hne ⊢
    cases kind <;> cases dem
    all_goals (try exact absurd rfl hne)
    simp only at hne ⊢
    rw [Array.getElem?_setIfInBounds] at hne ⊢
    split at hne
    · rename_i hc
      split at hne
      · rename_i hlt
        refine ⟨trivial, _, rfl, hc, ?_⟩
        rw [hc] at hlt
        simp [hc, hlt]
      · rename_i hge
        rw [hc] at hge
        rw [Array.getElem?_eq_none (by omega)] at hne
        exact absurd rfl hne
    · exact absurd rfl hne
  rcases hfrom with h0 | hr
  · rw [Array.getElem?_replicate] at h0
    split at h0 <;> simp at h0
  · exact hr

/-- Copies of a node keep their gate on every row from `own` up to
the one before `read`, in every block. Their gate is always on, or
a selector whose fixed control bit is set on each of those rows. -/
def CopiesHeld (t : Table) (o : Certificate.Offsets) (h : Certificate.Height) (n : ℕ)
    (b : Certificate.Body) (gate : Option Certificate.Gate) (own read : ℕ) : Prop :=
  gate = some .always ∨ ∃ s s' control shape, gate = some (.bit s) ∧
    b.gates.find? (·.1 == s) = some (s', control) ∧ t.pin (o.columns + control) = some shape ∧
    ∀ r, own ≤ r → r < read → ∀ blk, blk < h.blocks → shape.valueAtRow (blk * h.block + r) n ≠ 0

/-- Fixed column `c` of G reads on row `read` as on row `own`, in every block: each column
of the table that holds it (`columnCells`) and Π fixes takes one value on both rows. -/
def ColumnSteady (env : Env) (t : Table) (o : Certificate.Offsets) (h : Certificate.Height)
    (n c own read : ℕ) : Prop :=
  ∀ x ∈ columnCells env.cx t o.columns env.body c, ∀ shape, t.pin (o.columns + x) = some shape →
    ∀ blk, blk < h.blocks →
      shape.valueAtRow (blk * h.block + read) n = shape.valueAtRow (blk * h.block + own) n

/-- Read of node `k` in frame `q` on row `row` that the copies check serves. Where C
gives `k` a face record, the read is on or after the node's own row, and a read past
it lies inside the block with the copies' gate set on every row between. Where C
gives none, the read is on the node's own row, or the node reads a fixed column of G
that reads on row `row`, inside the block, as on the node's own (`ColumnSteady`). -/
def CopiedRead (env : Env) (t : Table) (o : Certificate.Offsets) (h : Certificate.Height) (n : ℕ)
    (k q row : ℕ) : Prop :=
  ((∃ p ∈ env.body.faces, p.index - env.base.nodes = k) →
    env.frameRow ((env.scopes[k]?).getD none) q + env.row k ≤ row ∧
      (env.frameRow ((env.scopes[k]?).getD none) q + env.row k < row → row < h.block ∧
        CopiesHeld t o h n env.body ((copyGates env env.body)[k]?).join
          (env.frameRow ((env.scopes[k]?).getD none) q + env.row k) row)) ∧
    ((∀ p ∈ env.body.faces, p.index - env.base.nodes ≠ k) →
      row = env.frameRow ((env.scopes[k]?).getD none) q + env.row k ∨
        ∃ c, (env.table.nodes[k]?).map (·.op) = some (.column c) ∧ row < h.block ∧
          ColumnSteady env t o h n c (env.frameRow ((env.scopes[k]?).getD none) q + env.row k)
            row)

/-- Where `carried` accepts, the last row read is inside the block, and the copies' gate is
always on, or a selector whose fixed control bit is set on every row from the node's own up
to the one before the last read, in every block, and whose pin is one of the seat's own. -/
theorem carried_rows {env : Env} {t : Table} {o : Certificate.Offsets} {h : Certificate.Height}
    {n : ℕ} {fs : List FixedColumn} (hfs : SeatPins t fs) {cutBound : ℕ}
    {gate : Option Certificate.Gate} {k own read : ℕ}
    (hc : carried env o h n (fixedRows fs h n) (pinSlots o.columns (fixedRows fs h n)) cutBound
      gate k own read = .ok ()) :
    read < h.block ∧ CopiesHeld t o h n env.body gate own read ∧
      ∀ s s' control, gate = some (.bit s) →
        env.body.gates.find? (·.1 == s) = some (s', control) →
        ∀ g, t.fixed.find? (·.col = o.columns + control) = some g → g ∈ fs := by
  unfold carried at hc
  simp only [Env.gateAt_eq, pinSlots, fixedReadAt_keyedBy] at hc
  obtain ⟨⟨⟩, hlt, hc⟩ := bind_ok.mp hc
  rw [require_ok, decide_eq_true_eq] at hlt
  refine ⟨hlt, ?_⟩
  unfold CopiesHeld
  rcases gate with _ | _ | _ | s | _ | _
  · cases hc
  · exact ⟨.inl rfl, fun _ _ _ hg => by cases hg⟩
  · cases hc
  · simp only at hc
    cases hfind : env.body.gates.find? (·.1 == s) with
    | none =>
      rw [hfind] at hc
      cases hc
    | some sc =>
      obtain ⟨s', control⟩ := sc
      rw [hfind] at hc
      simp only at hc
      obtain ⟨F, hF, hc⟩ := bind_ok.mp hc
      obtain ⟨f, hf, rfl, hpin, huniq⟩ := fixedRead_ok hfs hF
      refine ⟨?_, fun s₁ s₁' control₁ hg hfind₁ g hg' => ?_⟩
      · cases hrows : rowClasses h cutBound [FixedRead.of h n f] own (read - own) with
        | none =>
          rw [hrows] at hc
          cases hc
        | some rows =>
          rw [hrows] at hc
          simp only at hc
          obtain ⟨⟨⟩, hc, -⟩ := bind_ok.mp hc
          refine .inr ⟨s, s', control, f.shape, rfl, hfind, hpin, fun r h1 h2 blk hblk => ?_⟩
          obtain ⟨at0, hr, hbv⟩ := rowClasses_each hrows (by yields) hc hblk
            (show r - own < read - own by omega)
          obtain ⟨⟨⟩, hreq, -⟩ := bind_ok.mp hr
          rw [require_ok, bne_iff_ne] at hreq
          have hv := hbv _ List.mem_cons_self
          simp only [FixedRead.of] at hv hreq
          rw [show own + (r - own) = r by omega] at hv
          rw [hv]
          exact hreq
      · cases hg
        rw [hfind] at hfind₁
        cases hfind₁
        rw [huniq g hg']
        exact hf
  · cases hc
  · cases hc

/-- Where `steady` accepts, the last row read is inside the block, and each of its
columns is one of the seat's own pins and holds, on every row from the node's own
through that last row, in every block, the value it holds on the node's own row. -/
theorem steady_rows {env : Env} {t : Table} {o : Certificate.Offsets} {h : Certificate.Height}
    {n : ℕ} {fs : List FixedColumn} (hfs : SeatPins t fs) {cutBound : ℕ} {cols : List ℕ}
    {k own read : ℕ}
    (hc : steady env o h n (fixedRows fs h n) (pinSlots o.columns (fixedRows fs h n)) cutBound
      cols k own read = .ok ()) :
    read < h.block ∧ ∀ x ∈ cols, ∃ f ∈ fs, t.pin (o.columns + x) = some f.shape ∧
      ∀ r, own ≤ r → r ≤ read → ∀ blk, blk < h.blocks →
        f.shape.valueAtRow (blk * h.block + r) n =
          f.shape.valueAtRow (blk * h.block + own) n := by
  unfold steady at hc
  simp only [pinSlots, fixedReadAt_keyedBy] at hc
  obtain ⟨⟨⟩, hlt, hc⟩ := bind_ok.mp hc
  rw [require_ok, decide_eq_true_eq] at hlt
  obtain ⟨reads, hreads, hc⟩ := bind_ok.mp hc
  refine ⟨hlt, fun x hx => ?_⟩
  obtain ⟨f, hf, hF, hpin⟩ := mapM_fixedRead hfs hreads hx
  refine ⟨f, hf, hpin, fun r h1 h2 blk hblk => ?_⟩
  split at hc
  rotate_left
  · cases hc
  rename_i rows hrows
  obtain ⟨⟨⟩, hc, -⟩ := bind_ok.mp hc
  obtain ⟨e, he, hbv⟩ := rowPairs_each hrows (by yields) hc hblk
    (show r - own < read - own + 1 by omega)
  obtain ⟨⟨⟩, he, -⟩ := bind_ok.mp he
  obtain ⟨⟨⟩, hreq, -⟩ := bind_ok.mp (forIn_each (by yields) he _ hF)
  rw [require_ok, beq_iff_eq] at hreq
  obtain ⟨hon, hfrom⟩ := hbv _ hF
  simp only [FixedRead.of] at hon hfrom hreq
  rw [show own + (r - own) = r by omega] at hon
  rw [hon, hfrom]
  exact hreq

end Accepted

section Roots

/-- Every gated group of roots holds on every row G's run needs it on, in every
block of height `h`, under the shape Π fixes to the control bit of its selector. -/
structure Gated (env : Env) (t : Table) (o : Certificate.Offsets) (h : Certificate.Height)
    (n : ℕ) (b : Certificate.Body) : Prop where
  /-- Each row a transition is needed on has its next row in its block. -/
  transitions : ∀ r ∈ b.roots, r.kind = .transition →
    ∃ rows, needed env b r = .ok rows ∧ ∀ row ∈ rows, row + 1 < h.block
  /-- Each gated group other than a pin's reads a selector whose control bit Π
  fixes to a shape set on every row the group is needed on, in every block. -/
  groups : ∀ r ∈ b.roots, r.kind ≠ .pin → ∀ s, r.gate = .bit s →
    ∃ s' control shape rows, b.gates.find? (·.1 == s) = some (s', control) ∧
      t.pin (o.columns + control) = some shape ∧ needed env b r = .ok rows ∧
      ∀ row ∈ rows, row < h.block ∧ ∀ blk, blk < h.blocks →
        shape.valueAtRow (blk * h.block + row) n ≠ 0

/-- Each frame of the scope `neededIn` names gives `needed`
the row its group is needed on there, where the frame needs it. -/
theorem needed_mem {env : Env} {b : Certificate.Body} {r : Certificate.Roots} {rows : List ℕ}
    (hn : needed env b r = .ok rows) :
    ∃ scope at_, neededIn env b r = .ok (scope, at_) ∧ ∀ it ∈ env.frames.list scope,
      ∃ o, at_ it = .ok o ∧ ∀ row, o = some row → it.row + row ∈ rows := by
  unfold needed at hn
  obtain ⟨⟨scope, at_⟩, hin, hn⟩ := bind_ok.mp hn
  refine ⟨scope, at_, hin, fun it hit => ?_⟩
  obtain ⟨o', ho', hmem⟩ := filterMapM_ok hn it hit
  obtain ⟨o, ho, hpure⟩ := bind_ok.mp ho'
  simp only [pure, Except.pure, Except.ok.injEq] at hpure
  exact ⟨o, ho, fun row hrow => hmem _ (by rw [← hpure, hrow]; rfl)⟩

/-- `neededIn` names the scope of a group a loop owns by that loop counted from
the table's first, and accepts the group only where the loop is one of the table's. -/
theorem within_ok {o : Option ℕ} {first count : ℕ} {err : ℕ → Refusal} {sc : Option ℕ}
    {at_ at' : Iteration → Except Refusal (Option ℕ)}
    (h : (do
      let lift ← (match o with
        | none => pure none
        | some l =>
          if (decide (first ≤ l) && decide (l - first < count)) = true then
            pure (some (l - first))
          else throw (err l) : Except Refusal (Option ℕ))
      pure (lift, at')) = .ok (sc, at_)) :
    at_ = at' ∧ sc = o.map (· - first) ∧
      ∀ l, sc = some l → o = some (first + l) ∧ l < count := by
  obtain ⟨lift, hlift, h⟩ := bind_ok.mp h
  simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  cases o with
  | none =>
    simp only [pure, Except.pure, Except.ok.injEq] at hlift
    subst hlift
    exact ⟨rfl, rfl, fun _ h => by cases h⟩
  | some l =>
    simp only at hlift
    split at hlift
    · rename_i hc
      simp only [pure, Except.pure, Except.ok.injEq] at hlift
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      subst hlift
      refine ⟨rfl, rfl, fun _ h => ?_⟩
      obtain rfl := Option.some.inj h
      exact ⟨by congr 1; omega, by omega⟩
    · simp [throw, throwThe, MonadExceptOf.throw] at hlift

/-- A gated group of one root vanishing on a row its gate sets: the root itself vanishes there. -/
theorem gated_vanish {env : Env} {o : Certificate.Offsets} {g : Certificate.Gate} {x : Poly}
    {ws : List Poly} (hg : gatedBy env o g [x] = .ok ws) (hx : Proper x.terms) {V : ℕ → GF256}
    (hws : ∀ p ∈ ws, eval V p = 0)
    (hon : ∀ s c, g = .bit s → Check.control env o s = .ok c → eval V c ≠ 0) :
    eval V x = 0 := by
  unfold gatedBy at hg
  split at hg
  · simp only [pure, Except.pure, Except.ok.injEq] at hg
    subst hg
    exact hws x List.mem_cons_self
  · rename_i s
    obtain ⟨c, hc, hg⟩ := bind_ok.mp hg
    simp only [pure, Except.pure, Except.ok.injEq, List.map_cons, List.map_nil] at hg
    subst hg
    have hpc : Proper c.terms := by
      unfold Check.control at hc
      split at hc
      · simp only [pure, Except.pure, Except.ok.injEq] at hc
        subst hc
        exact (cell_eval V _ false).2
      · cases hc
    obtain ⟨e, -⟩ := mul_eval V hpc hx
    have h0 := hws _ List.mem_cons_self
    rw [e] at h0
    exact (mul_eq_zero.mp h0).resolve_left (hon s c rfl hc)
  · cases hg

/-- A gated group of roots vanishing on a row its gate sets: each of its
roots vanishes there. -/
theorem gated_vanish_all {env : Env} {o : Certificate.Offsets} {g : Certificate.Gate}
    {xs ws : List Poly} (hg : gatedBy env o g xs = .ok ws) (hx : ∀ x ∈ xs, Proper x.terms)
    {V : ℕ → GF256} (hws : ∀ p ∈ ws, eval V p = 0)
    (hon : ∀ s c, g = .bit s → Check.control env o s = .ok c → eval V c ≠ 0) :
    ∀ x ∈ xs, eval V x = 0 := by
  intro x hxm
  unfold gatedBy at hg
  split at hg
  · simp only [pure, Except.pure, Except.ok.injEq] at hg
    subst hg
    exact hws x hxm
  · rename_i s
    obtain ⟨c, hc, hg⟩ := bind_ok.mp hg
    simp only [pure, Except.pure, Except.ok.injEq] at hg
    subst hg
    have hpc : Proper c.terms := by
      unfold Check.control at hc
      split at hc
      · simp only [pure, Except.pure, Except.ok.injEq] at hc
        subst hc
        exact (cell_eval V _ false).2
      · cases hc
    obtain ⟨e, -⟩ := mul_eval V hpc (hx x hxm)
    have h0 := hws _ (List.mem_map_of_mem hxm)
    rw [e] at h0
    exact (mul_eq_zero.mp h0).resolve_left (hon s c rfl hc)
  · cases hg

/-- The control bit of a selector: the column C places it on. -/
theorem control_column {env : Env} {o : Certificate.Offsets} {s : ℕ} {c : Poly}
    (h : Check.control env o s = .ok c) :
    ∃ s' col, env.body.gates.find? (·.1 == s) = some (s', col) ∧ c = column o col false := by
  unfold Check.control at h
  rw [Env.gateAt_eq] at h
  split at h
  · rename_i s' col hfind
    simp only [pure, Except.pure, Except.ok.injEq] at h
    exact ⟨s', col, hfind, h.symm⟩
  · cases h

/-- The template of a group of copy roots: its node's word on the next row against its word on
this row, under the group's gate. -/
theorem copy_template {env : Env} {o : Certificate.Offsets} {faces : Array Faces}
    {entries : Array (Option Lowered)} {r : Certificate.Roots} {m : ℕ}
    (hk : r.kind = .copy) (hd : r.demand = .node m) {wants : List (List Poly)}
    (h : groupTemplates env o faces entries r = .ok wants) :
    ∃ p, env.body.faces.find? (·.index == m) = some p ∧ ∃ ws, wants = [ws] ∧
      gatedBy env o r.gate
        [(placed o p (((env.table.nodes[m - env.base.nodes]?).map (·.ty)).getD (.int 0))
            true).wordOf +
          (placed o p (((env.table.nodes[m - env.base.nodes]?).map (·.ty)).getD (.int 0))
            false).wordOf] = .ok ws := by
  unfold groupTemplates at h
  simp only [hk, hd, Env.faceAt_eq, Env.nodes_getElem?] at h
  cases hfind : List.find? (fun x => x.index == m) env.body.faces with
  | none =>
    rw [hfind] at h
    cases h
  | some p =>
    rw [hfind] at h
    simp only [pure, Except.pure, bind, Except.bind] at h
    split at h
    · cases h
    · rename_i ws hws
      simp only [Except.ok.injEq] at h
      exact ⟨p, rfl, ws, h.symm, hws⟩

/-- A column Π fixes holds its shape's value on every row, the same at every height. -/
theorem pinned_value {t : Table} {VT : ℕ → ℕ → GF256} {nv : ℕ}
    (hfix : List.Forall (fun f => f.Holds VT nv) t.fixed)
    (hshapes : (t.fixed.all fun f => !(f.shape matches .lastRow | .custom _)) = true)
    {c : ℕ} {shape : FixedShape} (hpin : t.pin c = some shape) {r : ℕ} (hr : r < 2 ^ nv)
    (n : ℕ) : VT c r = shape.valueAtRow r n := by
  unfold Table.pin at hpin
  obtain ⟨f, hf, rfl⟩ := Option.map_eq_some_iff.mp hpin
  have hmem := List.mem_of_find?_eq_some hf
  have hcol : f.col = c := by simpa using List.find?_some hf
  have hval := (List.forall_iff_forall_mem.mp hfix) f hmem r hr
  have hkind := List.all_eq_true.mp hshapes f hmem
  rw [hcol] at hval
  rw [hval]
  obtain ⟨col, shape⟩ := f
  cases shape with
  | lastRow => simp at hkind
  | custom bits => simp at hkind
  | _ => exact valueAtRow_height rfl r nv n

/-- Gate held on the rows from `own` up to `read` is held on the rows of any range inside them. -/
theorem copiesHeld_mono {t : Table} {o : Certificate.Offsets} {h : Certificate.Height} {n : ℕ}
    {b : Certificate.Body} {gate : Option Certificate.Gate} {own read own' read' : ℕ}
    (hown : own ≤ own') (hread : read' ≤ read) (hc : CopiesHeld t o h n b gate own read) :
    CopiesHeld t o h n b gate own' read' := by
  unfold CopiesHeld at hc ⊢
  rcases hc with hg | ⟨s, s', control, shape, hg, hfind, hpin, hon⟩
  · exact .inl hg
  · exact .inr ⟨s, s', control, shape, hg, hfind, hpin,
      fun r h1 h2 => hon r (by omega) (by omega)⟩

end Roots

section Copied

/-- Committed value read live on a later row than its own, carried there by
its copies. Its placement holds the value on its own row of a block, and some
value of its type on every row of the trace. With the read one its copies
serve (`CopiedRead`) and `roots` accepted, it holds the value on that row. -/
theorem copied_hold {env : Env} {cl : ClassLiveness} {t : Table} {o : Certificate.Offsets}
    {h : Certificate.Height} {n : ℕ} {P : ℕ → ℕ → GF256} {nv : ℕ} {pub : List GF256}
    (hP : t.Holds P nv pub)
    (hshapes : (t.fixed.all fun f => !(f.shape matches .lastRow | .custom _)) = true)
    (hfit : h.blocks * h.block ≤ 2 ^ nv)
    {cap budget least : ℕ} (hroots : roots env cl t o (Arena.of t.ast cap budget least) = .ok ())
    (hbase : ∀ p ∈ env.body.faces, env.base.nodes ≤ p.index) {k q row : ℕ}
    (hcopy : CopiedRead env t o h n k q row)
    {p : Certificate.Place}
    (hfind : env.body.faces.find? (·.index == env.base.nodes + k) = some p)
    (hc : p.count ≤ 256) {blk : ℕ} (hblk : blk < h.blocks) {val : Graph.Value} (hv : Fits val)
    (hsome : ∀ R, R < 2 ^ nv → ∃ val' : Graph.Value, val'.scalar = val.scalar ∧ Fits val' ∧
      Hold (rowView t.ast (t.virtualTrace P) (2 ^ nv) R)
        (placed o p (((env.table.nodes[k]?).map (·.ty)).getD (.int 0)) false) val')
    (hold : Hold (rowView t.ast (t.virtualTrace P) (2 ^ nv)
      (blk * h.block + (env.frameRow ((env.scopes[k]?).getD none) q + env.row k)))
      (placed o p (((env.table.nodes[k]?).map (·.ty)).getD (.int 0)) false) val) :
    Hold (rowView t.ast (t.virtualTrace P) (2 ^ nv) (blk * h.block + row))
      (placed o p (((env.table.nodes[k]?).map (·.ty)).getD (.int 0)) false) val := by
  set VT := t.virtualTrace P
  set ty := ((env.table.nodes[k]?).map (·.ty)).getD (.int 0)
  have hpmem := List.mem_of_find?_eq_some hfind
  have hpidx : p.index = env.base.nodes + k := by simpa using List.find?_some hfind
  obtain ⟨hle, hpast⟩ := hcopy.1 ⟨p, hpmem, by omega⟩
  rcases Nat.eq_or_lt_of_le hle with heq | hlt
  · rw [← heq]
    exact hold
  obtain ⟨hlast, hgate⟩ := hpast hlt
  have hsome_gate : ∃ g, ((copyGates env env.body)[k]?).join = some g := by
    rcases hgate with hg | ⟨s, -, -, -, hg, -⟩
    · exact ⟨_, hg⟩
    · exact ⟨_, hg⟩
  obtain ⟨g, hg⟩ := hsome_gate
  rw [hg] at hgate
  obtain ⟨r, hr, hkind, m, hdem, hmk, hrg⟩ := copyGates_origin hg
  obtain ⟨faces, entries, -, -, hgroups, -, -⟩ := roots_hold hroots hP.2.1
  obtain ⟨wants, hwants, w, hw, -, hvan⟩ :=
    hgroups r hr (fun m' hk' _ => by rw [hkind] at hk'; cases hk')
  obtain ⟨p', hfind', ws, rfl, hgated⟩ := copy_template hkind hdem hwants
  rw [List.mem_singleton] at hw
  subst hw
  have hm : m = env.base.nodes + k := by
    have := hbase p' (List.mem_of_find?_eq_some hfind')
    have hp'idx : p'.index = m := by simpa using List.find?_some hfind'
    omega
  subst hm
  rw [hfind] at hfind'
  cases hfind'
  rw [Nat.add_sub_cancel_left, hrg] at hgated
  have hstop : blk * h.block + row < 2 ^ nv := by
    have : blk * h.block + h.block ≤ h.blocks * h.block := by
      rw [← Nat.succ_mul]
      exact Nat.mul_le_mul_right _ hblk
    omega
  have hxp : Proper ((placed o p ty true).wordOf + (placed o p ty false).wordOf).terms :=
    (add_eval (fun _ => 0) (placed_proper o p ty true hc) (placed_proper o p ty false hc)).2
  refine copy_carries VT hc hstop (by omega) (fun R h1 h2 => ?_) hv
    (fun R h1 h2 => hsome R (by omega)) hold
  refine gated_vanish hgated hxp (fun x hx => hvan R (by omega) x hx) (fun s c hs hctl => ?_)
  subst hs
  rcases hgate with hg | ⟨s', s'', control, shape, hg, hgfind, hpin, hon⟩
  · cases hg
  · cases hg
    obtain ⟨s3, col, hcfind, rfl⟩ := control_column hctl
    rw [hgfind, Option.some.injEq, Prod.mk.injEq] at hcfind
    obtain ⟨-, rfl⟩ := hcfind
    rw [(eval_column VT (2 ^ nv) R o control).1,
      pinned_value (VT := VT) hP.2.2.2 hshapes hpin (by omega) n]
    have := hon (R - blk * h.block) (by omega) (by omega) blk hblk
    rwa [show blk * h.block + (R - blk * h.block) = R by omega] at this

end Copied

end Heka.Sound
