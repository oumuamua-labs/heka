-- SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
-- SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
-- SPDX-License-Identifier: MIT OR Apache-2.0

module

public import Heka.Sound.Passes.Frames

/-!
# Rows of a pass

Checks that read a fixed column of Π, as the gate check reads a selector's control bit,
read it on rows of a pass in every block of the table. Made once per class, such a check
needs the column to take one value on the rows of the class's passes and on each class of
blocks. The row of a pass is its row form read at the pass (`passRow_form`), at most the row
of the class's last pass (`row_le_last`), which lets one row bound every row of the class.
The loop's cut reads such a column on the loop's own rows alone (`rowRead_follows`),
with its breakpoints among them, its period where its repeating rows meet them, and
the residues at which neighboring passes may read it differently. A column that repeats
by no period there follows as well the one read the cut makes of all such columns,
which holds all their breakpoints (`fixedReads_follows`). A fixed column read fewer than
`passSpan` rows past a pass's first therefore takes one value on each class of the loop
(`fixed_row_stable`) and on each class of rows `rowClasses` names (`rowClasses_cover`),
and the check made on the first pass and block of each class stands for all of them.
-/

@[expose] public section

namespace Heka.Sound

open Statement Hekate Heka.Check

variable {fixed : List FixedRead}
variable {cutBound : ℕ}

section Rows

/-- Row form `rowForm` gives a loop's passes, read at
one of its passes, is the row of the pass's frame. -/
theorem passRow_form {cx : Context} {index : ℕ} {table : Graph.Table} {base : Base}
    {b : Certificate.Body} {lcs : Array LoopClasses}
    (h : passClasses cx index table base b fixed cutBound = .ok lcs)
    (hlen : b.loops.length = table.loops.length) :
    ∀ k (hk : k < lcs.size) y, IsPass lcs[k] y →
      (rowForm lcs table.loops.length (some k)).1 +
          (List.zipWith (· * ·) (rowForm lcs table.loops.length (some k)).2 y).sum =
        (passFrame lcs table.loops.length (some k) y).row := by
  have hsize := (passClasses_at h hlen).1
  have hpb := passClasses_parents h hlen
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hk y hy
    obtain ⟨D, hD, w, hw, j, -, rfl⟩ := (pass_iff h hlen hk y).mp hy
    obtain ⟨hDl, -, -, hpass⟩ := runsIn_boxes h hlen hk D hD
    obtain ⟨-, -, -, -, -, -, htop, -⟩ := loop_at h hlen (by omega) hk
    have hwl : w.length = D.length := length_of_points hw
    have hfl := rowForm_length h hlen k hk
    rw [rowForm_at hpb hk (by omega)] at hfl ⊢
    simp only [List.length_append, List.length_singleton] at hfl
    rw [List.zipWith_append (by omega), List.sum_append]
    cases hq : lcs[k].parent with
    | none =>
      have hD0 : D = [] := List.eq_nil_of_length_eq_zero (by
        have := (htop hq).1
        rw [this] at hDl
        simpa using hDl)
      subst hD0
      simp only [points, List.mem_singleton] at hw
      subst hw
      have hwp : ([] : List ℕ) ∈ passList lcs table.loops.length lcs[k].parent := by
        rw [hq]
        simp [passList]
      rw [frame_snoc h hlen hk hwp j]
      simp [hq, rowForm, passFrame, passRow, Nat.mul_comm]
    | some p =>
      obtain ⟨hp, hall⟩ := hpass p hq
      have hwp : w ∈ passList lcs table.loops.length lcs[k].parent := by
        rw [hq]
        exact ((passList_spec h hlen p hp).1 w).mpr (hall w hw)
      rw [frame_snoc h hlen hk hwp j]
      have hpk := hpb k hk p hq
      have hrec := ih p hpk hp w (hall w hw)
      simp only [hq, List.zipWith_cons_cons, List.zipWith_nil_right, List.sum_cons,
        List.sum_nil] at hrec ⊢
      rw [← hrec, Nat.mul_comm lcs[k].block j]
      omega

/-- Each coordinate of a point of a box is at most the last value of its progression. -/
theorem points_le : ∀ {B : List Progression} {x : List ℕ}, x ∈ points B →
    List.Forall₂ (· ≤ ·) x (B.map fun Q => Q.first + (Q.count - 1) * Q.step)
  | [], x, hx => by
    simp only [points, List.mem_singleton] at hx
    subst hx
    exact .nil
  | Q :: B, x, hx => by
    obtain ⟨v, hv, x', hx', rfl⟩ := mem_points_cons.mp hx
    obtain ⟨m, hm, rfl⟩ := List.mem_range'.mp hv
    refine .cons ?_ (points_le hx')
    have := Nat.mul_le_mul_right Q.step (show m ≤ Q.count - 1 by omega)
    show Q.first + Q.step * m ≤ Q.first + (Q.count - 1) * Q.step
    rw [Nat.mul_comm Q.step m]
    omega

/-- Weighted sum `s · x` grows with each coordinate of `x`. -/
theorem zipWith_sum_le (s : List ℕ) : ∀ {x x' : List ℕ}, List.Forall₂ (· ≤ ·) x x' →
    (List.zipWith (· * ·) s x).sum ≤ (List.zipWith (· * ·) s x').sum
  | _, _, .nil => by simp
  | _, _, .cons (a := a) (b := a') hle hrest => by
    cases s with
    | nil => simp
    | cons c s =>
      simp only [List.zipWith_cons_cons, List.sum_cons]
      have := zipWith_sum_le s hrest
      have := Nat.mul_le_mul_left c hle
      omega

/-- Each coordinate of a point at or below another, read by index, is at or below the other's. -/
theorem getD_le_of_le : ∀ {x x' : List ℕ}, List.Forall₂ (· ≤ ·) x x' → ∀ i,
    x.getD i 0 ≤ x'.getD i 0
  | _, _, .nil, _ => le_refl _
  | _, _, .cons hab _, 0 => by simpa using hab
  | _, _, .cons _ hrest, i + 1 => by simpa using getD_le_of_le hrest i

/-- Row `passRow` gives a point grows with each of its coordinates. -/
theorem passRow_mono (lcs : Array LoopClasses) {x x' : List ℕ} (h : List.Forall₂ (· ≤ ·) x x') :
    ∀ fuel o, passRow lcs x fuel o ≤ passRow lcs x' fuel o
  | _, none => by simp [passRow]
  | 0, some _ => by simp [passRow]
  | fuel + 1, some k => by
    simp only [passRow]
    cases lcs[k]? with
    | none => simp
    | some lc =>
      have h1 := Nat.mul_le_mul_right lc.block (getD_le_of_le h (lc.dims.length - 1))
      have h2 := passRow_mono lcs h fuel lc.parent
      dsimp only
      omega

/-- Point of box `B` at the indices `g` gives its progressions lies `g` steps past each first. -/
theorem pointAt_map (g : Progression → ℕ) : ∀ B : List Progression,
    pointAt B (B.map g) = B.map fun Q => Q.first + g Q * Q.step
  | [] => rfl
  | Q :: B => by
    have ih := pointAt_map g B
    simp only [pointAt] at ih ⊢
    simp only [List.map_cons, List.zipWith_cons_cons, ih]

/-- Row of each point of box `B` lies at or before the row of the box's last point. -/
theorem passRow_le_last (lcs : Array LoopClasses) (fuel : ℕ) (o : Option ℕ)
    {B : List Progression} {y : List ℕ} (hy : y ∈ points B) :
    passRow lcs y fuel o ≤ passRow lcs (pointAt B (B.map (·.count - 1))) fuel o := by
  rw [pointAt_map]
  exact passRow_mono lcs (points_le hy) fuel o

/-- Row of a pass of loop `p` lies at or past the row of its pass of an enclosing loop `m`. -/
theorem passRow_enclosing_le {lcs : Array LoopClasses} (hpb : ParentsBefore lcs) {m : ℕ}
    (x : List ℕ) :
    ∀ F p, p < F → Encloses lcs m F p → passRow lcs x F (some m) ≤ passRow lcs x F (some p)
  | 0, _, hpF, _ => absurd hpF (Nat.not_lt_zero _)
  | F + 1, p, hpF, he => by
    rcases he with rfl | ⟨lc, q, hlc, hq, he⟩
    · exact le_refl _
    · have hqp := parent_lt hpb hlc hq
      have hmq := encloses_le hpb F q he
      have ih := passRow_enclosing_le hpb x F q (by omega) he
      rw [passRow_fuel hpb x (F₁ := F + 1) (F₂ := F) (by omega) (by omega)]
      simp only [passRow, hlc, hq]
      omega

/-- Row of a pass of loop `p` runs past the row of its pass of an enclosing loop
`m` by at least as much at a point at or above another, coordinate by coordinate. -/
theorem passRow_ahead_le {lcs : Array LoopClasses} (hpb : ParentsBefore lcs) {m : ℕ}
    {x x' : List ℕ} (hx : List.Forall₂ (· ≤ ·) x x') :
    ∀ F p, p < F → Encloses lcs m F p →
      passRow lcs x F (some p) + passRow lcs x' F (some m) ≤
        passRow lcs x' F (some p) + passRow lcs x F (some m)
  | 0, _, hpF, _ => absurd hpF (Nat.not_lt_zero _)
  | F + 1, p, hpF, he => by
    rcases he with rfl | ⟨lc, q, hlc, hq, he⟩
    · omega
    · have hqp := parent_lt hpb hlc hq
      have hmq := encloses_le hpb F q he
      have ih := passRow_ahead_le hpb hx F q (by omega) he
      have hfuel : ∀ z, passRow lcs z (F + 1) (some m) = passRow lcs z F (some m) := fun z =>
        passRow_fuel hpb z (by omega) (by omega)
      have hd := Nat.mul_le_mul_right lc.block (getD_le_of_le hx (lc.dims.length - 1))
      rw [hfuel x, hfuel x']
      simp only [passRow, hlc, hq]
      omega

/-- Row of a pass of loop `p` runs past the row of its pass of an enclosing
loop `m` by as much at two points alike on every counter below `m`. -/
theorem passRow_ahead_eq {cx : Context} {index : ℕ} {table : Graph.Table} {base : Base}
    {b : Certificate.Body} {lcs : Array LoopClasses}
    (h : passClasses cx index table base b fixed cutBound = .ok lcs)
    (hlen : b.loops.length = table.loops.length) {m : ℕ} (hm : m < lcs.size) {x x' : List ℕ}
    (hx : ∀ i, lcs[m].dims.length ≤ i → x.getD i 0 = x'.getD i 0) :
    ∀ F p, p < F → p < lcs.size → Encloses lcs m F p →
      passRow lcs x F (some p) + passRow lcs x' F (some m) =
        passRow lcs x' F (some p) + passRow lcs x F (some m)
  | 0, _, hpF, _, _ => absurd hpF (Nat.not_lt_zero _)
  | F + 1, p, hpF, hpl, he => by
    have hpb := passClasses_parents h hlen
    rcases he with rfl | ⟨lc, q, hlc, hq, he⟩
    · omega
    · have hqp := parent_lt hpb hlc hq
      have hmq := encloses_le hpb F q he
      have ih := passRow_ahead_eq h hlen hm hx F q (by omega) (by omega) he
      have hfuel : ∀ z, passRow lcs z (F + 1) (some m) = passRow lcs z F (some m) := fun z =>
        passRow_fuel hpb z (by omega) (by omega)
      have hlcp : lcs[p] = lc := Option.some.inj ((Array.getElem?_eq_getElem hpl).symm.trans hlc)
      obtain ⟨-, -, -, -, -, -, -, hpar, -⟩ :=
        loop_at h hlen (by have := (passClasses_at h hlen).1; omega) hpl
      obtain ⟨hql, hdims, -⟩ := hpar q (by rw [hlcp]; exact hq)
      obtain ⟨hma, ms, hms, -⟩ := chain_prefix h hlen F m q he hql
      have hd : x.getD (lc.dims.length - 1) 0 = x'.getD (lc.dims.length - 1) 0 := by
        apply hx
        rw [← hlcp, hdims, hms]
        simp
      rw [hfuel x, hfuel x']
      simp only [passRow, hlc, hq]
      rw [hd]
      omega

/-- Index tuple of the last point of box `B`, each of whose
progressions holds a value, lies in the box of their counts. -/
theorem lasts_box : ∀ {B : List Progression}, (∀ Q ∈ B, 0 < Q.count) →
    (B.map (·.count - 1)) ∈ ipoints (B.map (·.count))
  | [], _ => by simp [ipoints]
  | Q :: B, h => by
    simp only [List.map_cons]
    exact mem_ipoints_cons.mpr ⟨Q.count - 1, by have := h Q List.mem_cons_self; omega, _,
      lasts_box (fun Q' hQ' => h Q' (List.mem_cons_of_mem _ hQ')), rfl⟩

/-- Row of each pass of a pass class lies at or before the row of the class's last pass. -/
theorem row_le_last {cx : Context} {index : ℕ} {table : Graph.Table} {base : Base}
    {b : Certificate.Body} {lcs : Array LoopClasses}
    (h : passClasses cx index table base b fixed cutBound = .ok lcs)
    (hlen : b.loops.length = table.loops.length) {l : ℕ} (hl : l < lcs.size)
    {C : PassClass} (hC : C ∈ lcs[l].classes) (hm : C.member = true) {y : List ℕ}
    (hy : y ∈ points C.box) :
    (passFrame lcs table.loops.length (some l) y).row ≤
      passRow lcs (pointAt C.box (C.box.map (·.count - 1))) table.loops.length (some l) := by
  have hcut := classes_cut h hlen hl C hC
  have hlast := pointAt_mem (lasts_box (count_of_cutBox hcut))
  rw [← passRow_form h hlen l hl y ⟨C, hC, hm, hy⟩]
  have := passRow_form h hlen l hl _ ⟨C, hC, hm, hlast⟩
  simp only [passFrame] at this
  rw [← this]
  rw [pointAt_map]
  have := zipWith_sum_le (rowForm lcs table.loops.length (some l)).2 (points_le hy)
  omega

/-- Row `q * H + r` lies at or below row `x` of block `blk` exactly where
it lies at or below row `x'`, where `r` falls on one side of both. -/
theorem fold_side {H B blk x x' q r : ℕ} (hr : r < H) (hblk : blk < B) (hx : x < H)
    (hx' : x' < H) (hside : q * H + r < B * H → (r ≤ x ↔ r ≤ x')) :
    q * H + r ≤ blk * H + x ↔ q * H + r ≤ blk * H + x' := by
  rcases Nat.lt_trichotomy blk q with hlt | rfl | hgt
  · have := Nat.mul_le_mul_right H (show blk + 1 ≤ q by omega)
    rw [Nat.add_mul, Nat.one_mul] at this
    constructor <;> intro <;> omega
  · have hB := Nat.mul_le_mul_right H (show blk + 1 ≤ B by omega)
    rw [Nat.add_mul, Nat.one_mul] at hB
    have := hside (by omega)
    constructor <;> intro <;> omega
  · have := Nat.mul_le_mul_right H (show q + 1 ≤ blk by omega)
    rw [Nat.add_mul, Nat.one_mul] at this
    constructor <;> intro <;> omega

/-- Period of each fixed shape of Π (`fixedPeriod`) is positive. -/
theorem fixedPeriod_pos (s : FixedShape) : 0 < fixedPeriod s := by
  cases s with
  | segments segs =>
    exact foldl_lcm_pos (fun s => max s.stride 1) (fun _ => by omega) segs 1 Nat.one_pos
  | _ => simp [fixedPeriod]

/-- Number at most a member of `L` lies below
the largest member plus two, the form of `passSpan`. -/
theorem lt_foldl_max {L : List ℕ} {x y : ℕ} (hy : y ∈ L) (hxy : x ≤ y) :
    x < L.foldl max 0 + 2 := by
  have : y ≤ L.foldl max 0 := le_foldl_max id L 0 y hy
  omega

/-- Row a check reads on a pass of loop `k`, counted from the pass's first, lies inside
`passSpan` where it is a row of the pass, of a node or call of the loop, or of a child's run. -/
theorem lt_passSpan {table : Graph.Table} {base : Base} {b : Certificate.Body} {k : ℕ}
    {l : Certificate.Loop} {x : ℕ}
    (hx : x ≤ l.block ∨ (∃ m, b.rows[m]? = some x ∧ scope table (base.nodes + m) = some k) ∨
      (∃ (c : Graph.Call) (bc : Certificate.Call), (c, bc) ∈ table.calls.zip b.calls ∧
        c.owner = some (base.loops + k) ∧ bc.row = x) ∨
      ∃ (L : Graph.Loop) (bl : Certificate.Loop), (L, bl) ∈ table.loops.zip b.loops ∧
        L.parent = some (base.loops + k) ∧ x ≤ bl.start + bl.rows) :
    x < passSpan table base b k l := by
  unfold passSpan
  simp only
  rcases hx with hx | ⟨m, hm, hs⟩ | ⟨c, bc, hc, ho, rfl⟩ | ⟨L, bl, hL, hp, hx⟩
  · exact lt_foldl_max (List.mem_append_left _ (List.mem_append_left _ List.mem_cons_self)) hx
  · refine lt_foldl_max (List.mem_append_left _ (List.mem_append_left _ (List.mem_cons_of_mem _
      (List.mem_map.mpr ⟨(x, m), List.mem_filter.mpr ⟨List.mem_zipIdx_iff_getElem?.mpr hm,
        by simp [hs]⟩, rfl⟩)))) (Nat.le_refl x)
  · exact lt_foldl_max (List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr
      ⟨(c, bc), List.mem_filter.mpr ⟨hc, by simp [ho]⟩, rfl⟩))) (Nat.le_refl _)
  · exact lt_foldl_max (List.mem_append_right _ (List.mem_map.mpr
      ⟨(L, bl), List.mem_filter.mpr ⟨hL, by simp [hp]⟩, rfl⟩)) hx

/-- Rows `[a, z)` holding the row at place `x` of block `blk`,
with `x` in `[lo, hi)`, meet those places (`spanMeets`). -/
theorem spanMeets_of_mem {B blocks lo hi a z blk x : ℕ} (hblk : blk < blocks) (hlo : lo ≤ x)
    (hhi : x < hi) (hxB : x < B) (ha : a ≤ blk * B + x) (hz : blk * B + x < z) :
    spanMeets B blocks lo hi (a, z) = true := by
  have hblkB : blk * B + B ≤ blocks * B := by
    have := Nat.mul_le_mul_right B (show blk + 1 ≤ blocks by omega)
    rwa [Nat.add_mul, Nat.one_mul] at this
  have hq := Nat.div_add_mod' a B
  have hr := Nat.mod_lt a (show 0 < B by omega)
  unfold spanMeets
  simp only
  rw [ite_eq_right (show ¬(min z (blocks * B) ≤ a ∨ hi ≤ lo) by omega)]
  by_cases hBz : B ≤ min z (blocks * B) - a
  · rw [ite_eq_left hBz]
  rw [ite_eq_right hBz]
  have hge : a / B ≤ blk := by
    by_contra hlt
    have := Nat.mul_le_mul_right B (show blk + 1 ≤ a / B by omega)
    rw [Nat.add_mul, Nat.one_mul] at this
    omega
  have hle : blk ≤ a / B + 1 := by
    by_contra hgt
    have := Nat.mul_le_mul_right B (show a / B + 2 ≤ blk by omega)
    rw [Nat.add_mul] at this
    omega
  rcases (show blk = a / B ∨ blk = a / B + 1 by omega) with rfl | rfl
  · split_ifs <;> simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] <;> omega
  · rw [Nat.add_mul, Nat.one_mul] at ha hz hblkB
    split_ifs <;> simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] <;> omega

/-- Fixed column whose read is not live on places `[lo, hi)` of its
blocks holds 0 on each of them in every block (`FixedRead.live`). -/
theorem value_of_not_live {F : FixedRead} {lo hi : ℕ} (hlive : F.live lo hi = false) {blk x : ℕ}
    (hblk : blk < F.blocks) (hlo : lo ≤ x) (hhi : x < hi) (hxB : x < F.block) :
    F.shape.valueAtRow (blk * F.block + x) F.numVars = 0 := by
  have hout : ∀ a z, spanMeets F.block F.blocks lo hi (a, z) = false →
      blk * F.block + x < a ∨ z ≤ blk * F.block + x := by
    intro a z hm
    by_contra hin
    rw [spanMeets_of_mem hblk hlo hhi hxB (by omega) (by omega)] at hm
    cases hm
  unfold FixedRead.live at hlive
  cases hsh : F.shape with
  | cadence stride count origin values =>
    rw [hsh] at hlive
    have hpos := hout _ _ hlive
    simp [FixedShape.valueAtRow, cadenceValueAt, hpos]
  | segments segs =>
    rw [hsh] at hlive
    simp only [List.any_eq_false] at hlive
    simp only [FixedShape.valueAtRow]
    split
    · rename_i s hlast
      have hmem : s ∈ segs := (List.takeWhile_sublist _).subset (List.mem_of_getLast? hlast)
      have hpos := hout _ _ (by simpa using hlive s hmem)
      simp [cadenceValueAt, hpos]
    · rfl
  | _ =>
    rw [hsh] at hlive
    simp at hlive

/-- Offset of row `ρ` past `o` modulo `S` is the residue of `ρ` moved back by that of `o`. -/
theorem sub_mod_residue {S o ρ : ℕ} (hS : 0 < S) (h : o ≤ ρ) :
    (ρ - o) % S = (ρ % S + (S - o % S)) % S := by
  have ho := Nat.mod_lt o hS
  have hdo := Nat.div_add_mod o S
  apply Nat.ModEq.add_right_cancel' o
  show (ρ - o + o) % S = (ρ % S + (S - o % S) + o) % S
  rw [Nat.sub_add_cancel h]
  have hsum : ρ % S + (S - o % S) + o = ρ % S + S * (o / S + 1) := by
    rw [Nat.mul_add, Nat.mul_one]
    omega
  rw [hsum, Nat.add_mul_mod_self_left, Nat.mod_mod]

/-- Fixed column of Π, read in block `blk` on the places of a loop's rows
inside the block, follows its read `rowRead` there, where the read lists each
breakpoint of the column inside the table's blocks at its place in its block. -/
theorem rowRead_follows {F : FixedRead}
    (hbr : ∀ bk ∈ fixedBreaks F.numVars F.shape, bk < F.blocks * F.block →
      bk % F.block ∈ F.breaks)
    {blk : ℕ} (hblk : blk < F.blocks) (span : ℕ) (form : ℕ × List ℕ) (dims : List ℕ) :
    Follows (fun x => F.shape.valueAtRow (blk * F.block + x) F.numVars)
      (rowRead span form dims F) form.1 (min (form.1 + width form.2 dims + span) F.block) := by
  have hblkB : blk * F.block + F.block ≤ F.blocks * F.block := by
    have := Nat.mul_le_mul_right F.block (show blk + 1 ≤ F.blocks by omega)
    rwa [Nat.add_mul, Nat.one_mul] at this
  have hmem : ∀ bk ∈ fixedBreaks F.numVars F.shape, bk < F.blocks * F.block →
      form.1 < bk % F.block → bk % F.block < form.1 + width form.2 dims + span →
        bk % F.block ∈ (rowRead span form dims F).breaks := by
    intro bk hbk hlt h₁ h₂
    exact Array.mem_def.mpr
      ((mem_breaksIn F.rising).mpr ⟨Array.mem_def.mp (hbr bk hbk hlt), h₁, h₂⟩)
  have hside : ∀ x y, form.1 ≤ x → x < min (form.1 + width form.2 dims + span) F.block →
      form.1 ≤ y → y < min (form.1 + width form.2 dims + span) F.block →
      (∀ b ∈ (rowRead span form dims F).breaks, b ≤ x ↔ b ≤ y) →
      ∀ bk ∈ fixedBreaks F.numVars F.shape,
        bk ≤ blk * F.block + x ↔ bk ≤ blk * F.block + y := by
    intro x y hx hxh hy hyh hs bk hbk
    have hH : 0 < F.block := by omega
    have hqr := Nat.div_add_mod' bk F.block
    rw [← hqr]
    refine fold_side (Nat.mod_lt _ hH) hblk (by omega) (by omega) fun hlow => ?_
    have hlt : bk < F.blocks * F.block := by omega
    by_cases h₁ : form.1 < bk % F.block
    · by_cases h₂ : bk % F.block < form.1 + width form.2 dims + span
      · exact hs _ (hmem bk hbk hlt h₁ h₂)
      · constructor <;> intro <;> omega
    · constructor <;> intro <;> omega
  refine ⟨fun x y hx hxh hy hyh hs hmod => ?_, fun k ds hds x hx hxc hs hres => ?_⟩
  · cases hlive : F.live form.1 (form.1 + width form.2 dims + span) with
    | false =>
      dsimp only
      rw [value_of_not_live hlive hblk hx (by omega) (by omega),
        value_of_not_live hlive hblk hy (by omega) (by omega)]
    | true =>
      have hP := fixedPeriod_pos F.shape
      have hper : (rowRead span form dims F).period = fixedPeriod F.shape := by
        simp [rowRead, hlive]
      rw [hper, show max (fixedPeriod F.shape) 1 = fixedPeriod F.shape by omega] at hmod
      dsimp only
      refine fixed_stable F.numVars F.shape _ _ (hside x y hx hxh hy hyh hs) ?_
      rw [Nat.add_mod, hmod, ← Nat.add_mod]
  · cases hlive : F.live form.1 (form.1 + width form.2 dims + span) with
    | false =>
      simp [rowRead, hlive] at hds
    | true =>
      have hdif : (rowRead span form dims F).differs = form.2.map F.differs := by
        simp [rowRead, hlive]
      have hper : (rowRead span form dims F).period = fixedPeriod F.shape := by
        simp [rowRead, hlive]
      have hstep : (rowRead span form dims F).steps = form.2 := rfl
      rw [hdif] at hds
      rw [hper] at hres
      rw [hstep] at hxc hs ⊢
      have hFd : F.differs (form.2.getD k 0) = some ds := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_map] at hds
        rw [List.getD_eq_getElem?_getD]
        cases hk : form.2[k]? with
        | none =>
          rw [hk] at hds
          simp at hds
        | some c =>
          rw [hk] at hds
          simpa using hds
      have cross : ∀ e ∈ fixedBreaks F.numVars F.shape, blk * F.block + x < e →
          e ≤ blk * F.block + x + form.2.getD k 0 → False := by
        intro e he h₁ h₂
        have hlow : (e - blk * F.block + blk * F.block) % F.block = e - blk * F.block := by
          rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
        rw [Nat.sub_add_cancel (by omega)] at hlow
        have hb := hs _ (hmem e he (by omega) (by omega) (by omega))
        rw [hlow] at hb
        have := hb.mpr (by omega)
        omega
      have hrow : ∀ S, 0 < S → ¬(1 < F.blocks ∧ F.block % S ≠ 0) → ∀ u,
          (blk * F.block + u) % S = u % S := by
        intro S hS hdiv u
        by_cases hb₁ : 1 < F.blocks
        · have hdvd : S ∣ F.block := Nat.dvd_of_mod_eq_zero (by omega)
          rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd (Dvd.dvd.mul_left hdvd blk), Nat.zero_add,
            Nat.mod_mod]
        · rw [show blk = 0 by omega, Nat.zero_mul, Nat.zero_add]
      unfold FixedRead.differs at hFd
      cases hsh : F.shape with
      | cadence stride count origin values =>
        rw [hsh] at hFd cross hres
        simp only at hFd
        simp only [FixedShape.valueAtRow, cadenceValueAt]
        by_cases hmal : stride = 0 ∨ values.length ≠ stride
        · rw [ite_eq_left hmal, ite_eq_left hmal]
        rw [ite_eq_right hmal] at hFd
        rw [ite_eq_right hmal, ite_eq_right hmal]
        by_cases hdiv : 1 < F.blocks ∧ F.block % stride ≠ 0
        · rw [ite_eq_left hdiv] at hFd
          cases hFd
        rw [ite_eq_right hdiv, Option.some.injEq] at hFd
        subst hFd
        have hS : 0 < stride := by omega
        have hor := (Nat.mod_lt origin hS).le
        simp only [fixedPeriod, show max (max stride 1) 1 = stride by omega] at hres
        have hV : values.getD ((x % stride + stride - origin % stride) % stride) 0 =
            values.getD ((x % stride + form.2.getD k 0 + stride - origin % stride) % stride) 0 := by
          by_contra hne
          exact hres
            (List.mem_filter.mpr ⟨List.mem_range.mpr (Nat.mod_lt _ hS), by simpa using hne⟩)
        rw [Nat.add_sub_assoc hor, Nat.add_sub_assoc hor] at hV
        rw [← Nat.add_assoc]
        by_cases hin₁ : blk * F.block + x < origin ∨ origin + stride * count ≤ blk * F.block + x
        · by_cases hin₂ : blk * F.block + x + form.2.getD k 0 < origin ∨
              origin + stride * count ≤ blk * F.block + x + form.2.getD k 0
          · rw [ite_eq_left hin₁, ite_eq_left hin₂]
          · exact (cross origin (by simp [fixedBreaks]) (by omega) (by omega)).elim
        · by_cases hin₂ : blk * F.block + x + form.2.getD k 0 < origin ∨
              origin + stride * count ≤ blk * F.block + x + form.2.getD k 0
          · exact (cross (origin + stride * count) (by simp [fixedBreaks]) (by omega)
              (by omega)).elim
          · rw [ite_eq_right hin₁, ite_eq_right hin₂, sub_mod_residue hS (by omega),
              sub_mod_residue hS (by omega), hrow stride hS hdiv, Nat.add_assoc,
              hrow stride hS hdiv, Nat.add_mod x, Nat.mod_add_mod, ← Nat.add_mod]
            have hnorm : (x % stride + form.2.getD k 0 + (stride - origin % stride)) % stride =
                ((x + form.2.getD k 0) % stride + (stride - origin % stride)) % stride := by
              rw [Nat.mod_add_mod (x + form.2.getD k 0), Nat.add_assoc (x % stride),
                Nat.mod_add_mod x, Nat.add_assoc x]
            rw [hnorm, Nat.mod_add_mod x] at hV
            exact hV
      | periodic period values =>
        rw [hsh] at hFd hres
        simp only at hFd
        by_cases hcmp : period < 2 ∨ (1 < F.blocks ∧ F.block % period ≠ 0)
        · rw [ite_eq_left hcmp] at hFd
          cases hFd
        rw [ite_eq_right hcmp, Option.some.injEq] at hFd
        subst hFd
        have hP : 0 < period := by omega
        have hdiv : ¬(1 < F.blocks ∧ F.block % period ≠ 0) := fun h => hcmp (.inr h)
        simp only [fixedPeriod, show max (max period 1) 1 = period by omega] at hres
        have hV : values.getD (x % period) 0 =
            values.getD ((x % period + form.2.getD k 0) % period) 0 := by
          by_contra hne
          exact hres
            (List.mem_filter.mpr ⟨List.mem_range.mpr (Nat.mod_lt _ hP), by simpa using hne⟩)
        simp only [FixedShape.valueAtRow]
        rw [hrow period hP hdiv, hrow period hP hdiv, hV, Nat.mod_add_mod]
      | _ =>
        rw [hsh] at hFd
        simp at hFd

/-- Function following the read `rowRead` makes of a column of `fixed` follows a read of
`fixedReads` with the same first row, steps and window, the merged one where its period is 1. -/
theorem fixedReads_follows {α : Type} {f : ℕ → α} {span : ℕ} {form : ℕ × List ℕ}
    {dims : List ℕ} {fixed : List FixedRead} {F : FixedRead} (hF : F ∈ fixed) {lo hi : ℕ}
    (h : Follows f (rowRead span form dims F) lo hi) :
    ∃ R ∈ fixedReads span form dims fixed, Follows f R lo hi ∧ R.base = form.1 ∧
      R.steps = form.2 ∧ R.window = span := by
  have hmap : rowRead span form dims F ∈ fixed.map (rowRead span form dims) :=
    List.mem_map.mpr ⟨F, hF, rfl⟩
  unfold fixedReads
  by_cases hp : (rowRead span form dims F).period ≤ 1
  · refine ⟨_, List.mem_cons_self, h.of_period_one hp rfl fun b hb => ?_, rfl, rfl, rfl⟩
    exact mem_rising.mpr (List.mem_flatMap.mpr
      ⟨_, List.mem_filter.mpr ⟨hmap, decide_eq_true hp⟩, Array.mem_def.mp hb⟩)
  · exact ⟨_, List.mem_cons_of_mem _
      (List.mem_filter.mpr ⟨hmap, decide_eq_true (by omega)⟩), h, rfl, rfl, rfl⟩

/-- Fixed column of Π read on a row of a pass, fewer than `passSpan` rows past
the pass's first and inside its block, takes one value on each pass class of its loop. -/
theorem fixed_row_stable {cx : Context} {index : ℕ} {table : Graph.Table} {base : Base}
    {b : Certificate.Body} {fs : List FixedColumn} {h : Certificate.Height} {n : ℕ}
    {lcs : Array LoopClasses}
    (hp : passClasses cx index table base b (fixedRows fs h n) cutBound = .ok lcs)
    (hlen : b.loops.length = table.loops.length) {l : ℕ} (hl : l < lcs.size)
    (hlt : l < table.loops.length) {C : PassClass} (hC : C ∈ lcs[l].classes)
    (hm : C.member = true) {y y' : List ℕ} (hy : y ∈ points C.box) (hy' : y' ∈ points C.box)
    {f : FixedColumn} (hf : f ∈ fs) {off : ℕ}
    (hoff : off < passSpan table base b l (b.loops[l]'(hlen ▸ hlt)))
    (hin : (passFrame lcs table.loops.length (some l) y).row + off < h.block)
    (hin' : (passFrame lcs table.loops.length (some l) y').row + off < h.block) {blk : ℕ}
    (hblk : blk < h.blocks) :
    f.shape.valueAtRow (blk * h.block + ((passFrame lcs table.loops.length (some l) y).row + off))
        n =
      f.shape.valueAtRow
        (blk * h.block + ((passFrame lcs table.loops.length (some l) y').row + off)) n := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, ⟨_, _, hreads, -⟩, -⟩ := loop_at hp hlen hlt hl
  set F : FixedRead := FixedRead.of h n f with hF
  set span := passSpan table base b l (b.loops[l]'(hlen ▸ hlt))
  set R := rowRead span (rowForm lcs table.loops.length (some l)) lcs[l].dims F with hR
  have hbr : ∀ bk ∈ fixedBreaks F.numVars F.shape, bk < F.blocks * F.block →
      bk % F.block ∈ F.breaks := by
    intro bk hbk hbl
    simp only [hF, FixedRead.of, mem_rising, List.mem_map, List.mem_filter, decide_eq_true_eq]
    exact ⟨bk, ⟨hbk, hbl⟩, rfl⟩
  obtain ⟨R', hR', hfol', hbase, hsteps, hwin⟩ :=
    fixedReads_follows (fixed := fixedRows fs h n) (List.mem_map.mpr ⟨f, hf, rfl⟩)
      (rowRead_follows hbr hblk span (rowForm lcs table.loops.length (some l)) lcs[l].dims)
  have hRin : R' ∈ lcs[l].reads := by
    rw [hreads]
    exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_right _ hR'))
  have hevR : ∀ z, R'.eval z = R.eval z := fun z => by
    simp only [BoxRead.eval, hbase, hsteps, hR, rowRead]
  have hB := classes_cut hp hlen hl C hC
  have he : R.eval y = (passFrame lcs table.loops.length (some l) y).row :=
    passRow_form hp hlen l hl y ⟨C, hC, hm, hy⟩
  have he' : R.eval y' = (passFrame lcs table.loops.length (some l) y').row :=
    passRow_form hp hlen l hl y' ⟨C, hC, hm, hy'⟩
  have hw := sum_le_width lcs[l].dims (rowForm lcs table.loops.length (some l)).2 y
    (mem_of_cutBox hB hy)
  have hw' := sum_le_width lcs[l].dims (rowForm lcs table.loops.length (some l)).2 y'
    (mem_of_cutBox hB hy')
  have hev : ∀ z, R.eval z = (rowForm lcs table.loops.length (some l)).1 +
      (List.zipWith (· * ·) (rowForm lcs table.loops.length (some l)).2 z).sum := fun _ => rfl
  have hfol := cutBox_follows _ _ _ hB y hy y' hy' R' hRin _ _ _ hfol' hbase.ge off
    (hwin ▸ hoff)
    (lt_min (by rw [hevR, hev]; omega) (by rw [hevR, he]; exact hin))
    (lt_min (by rw [hevR, hev]; omega) (by rw [hevR, he']; exact hin'))
  rw [hevR, hevR, he, he'] at hfol
  exact hfol

/-- Fixed columns `fs` a seat pins in table `t`, among
the table's, which pins no column twice (`FixedColumn.ValidAll`). -/
structure SeatPins (t : Table) (fs : List FixedColumn) : Prop where
  sub : ∀ f ∈ fs, f ∈ t.fixed
  nodup : (t.fixed.map (·.col)).Nodup

/-- Read `fixedRows` holds for column `x` is that of a fixed column of the seat, the one
table `t` pins the column with, which is also the first `t` lists for the column. -/
theorem find_pin {t : Table} {fs : List FixedColumn} (hfs : SeatPins t fs)
    {h : Certificate.Height} {n x : ℕ} {F : FixedRead}
    (hF : (fixedRows fs h n).find? (·.col = x) = some F) :
    ∃ f ∈ fs, F = FixedRead.of h n f ∧ t.pin x = some f.shape ∧
      ∀ g, t.fixed.find? (·.col = x) = some g → g = f := by
  unfold fixedRows at hF
  rw [List.find?_map] at hF
  obtain ⟨f, hf, rfl⟩ := Option.map_eq_some_iff.mp hF
  have hfx : f.col = x := by
    have := List.find?_some hf
    simp only [Function.comp_apply, FixedRead.of] at this
    exact of_decide_eq_true this
  have hfm : f ∈ fs := List.mem_of_find?_eq_some hf
  have huniq : ∀ g, t.fixed.find? (·.col = x) = some g → g = f := by
    intro g hg
    have hgx : g.col = x := by simpa using List.find?_some hg
    exact List.inj_on_of_nodup_map hfs.nodup (List.mem_of_find?_eq_some hg) (hfs.sub f hfm)
      (hgx.trans hfx.symm)
  refine ⟨f, hfm, rfl, ?_, huniq⟩
  obtain ⟨g, hg⟩ := Option.isSome_iff_exists.mp
    (List.find?_isSome.mpr ⟨f, hfs.sub f hfm, by simpa using hfx⟩ :
      (t.fixed.find? (·.col = x)).isSome)
  unfold Table.pin
  rw [hg, huniq g hg]
  rfl

/-- `fixedRead` among the seat's reads gives the read of a fixed column of
the seat, the one table `t` pins the column with, first for the column. -/
theorem fixedRead_ok {t : Table} {fs : List FixedColumn} (hfs : SeatPins t fs)
    {h : Certificate.Height} {n x : ℕ} {e : Refusal} {F : FixedRead}
    (hF : fixedRead (fixedRows fs h n) x e = .ok F) :
    ∃ f ∈ fs, F = FixedRead.of h n f ∧ t.pin x = some f.shape ∧
      ∀ g, t.fixed.find? (·.col = x) = some g → g = f := by
  unfold fixedRead at hF
  split at hF
  · rename_i r hr
    simp only [pure, Except.pure, Except.ok.injEq] at hF
    subst hF
    exact find_pin hfs hr
  · cases hF

/-- Reads `fixedRead` finds for each of columns `cols` from `o` on, all found, hold for each
column the read of the seat's fixed column table `t` pins it with. -/
theorem mapM_fixedRead {t : Table} {fs : List FixedColumn} (hfs : SeatPins t fs)
    {h : Certificate.Height} {n o : ℕ} {e : ℕ → Refusal} {cols : List ℕ} {reads : List FixedRead}
    (hr : cols.mapM (fun c => fixedRead (fixedRows fs h n) (o + c) (e c)) = .ok reads)
    {c : ℕ} (hc : c ∈ cols) :
    ∃ f ∈ fs, FixedRead.of h n f ∈ reads ∧ t.pin (o + c) = some f.shape := by
  obtain ⟨F, hF, hFx⟩ := mapM_each _ hr c hc
  obtain ⟨f, hf, rfl, hpin, -⟩ := fixedRead_ok hfs hFx
  exact ⟨f, hf, hF, hpin⟩

/-- Where `rowClasses` names rows, each of rows `row` through `row + count - 1` of every
block lies in a class it names by its first row, on which each read of `reads` holds one value. -/
theorem rowClasses_cover {h : Certificate.Height} {cutBound : ℕ} {reads : List FixedRead}
    {row count : ℕ} {rows : List ℕ} (hrows : rowClasses h cutBound reads row count = some rows)
    {blk r : ℕ} (hblk : blk < h.blocks) (hr : r < count) :
    ∃ at0 ∈ rows, ∀ F ∈ reads, F.shape.valueAtRow (blk * h.block + (row + r)) F.numVars =
      F.shape.valueAtRow at0 F.numVars := by
  unfold rowClasses at hrows
  obtain ⟨boxes, hboxes, rfl⟩ := Option.map_eq_some_iff.mp hrows
  rw [(cutBoxWithin_eq _ _ _ hboxes).1]
  have hpt : [blk, r] ∈ ipoints [h.blocks, count] := mem_ipoints_cons.mpr ⟨blk, hblk, [r],
    mem_ipoints_cons.mpr ⟨r, hr, [], by simp [ipoints], rfl⟩, rfl⟩
  obtain ⟨B, hB, hx⟩ := List.mem_flatMap.mp ((cutBox_perm [h.blocks, count] _).mem_iff.mpr hpt)
  have h0 := first_mem hB
  refine ⟨_, List.mem_map.mpr ⟨B, hB, rfl⟩, fun F hF => ?_⟩
  have hst := cutBox_stable (List.mem_map.mpr ⟨F, hF, rfl⟩) Nat.one_pos (by simp)
    (fixedPeriod_pos F.shape)
    ((fixed_stable F.numVars F.shape).mono (fun b hb => by
      show b ∈ F.all.toList
      rw [F.all_eq]
      exact Array.mem_def.mp (mem_rising.mpr hb)) dvd_rfl)
    hB hx h0
  simp only [BoxRead.eval] at hst
  have hev : blk * h.block + (row + r) =
      row + (List.zipWith (· * ·) [h.block, 1] [blk, r]).sum := by
    simp only [List.zipWith_cons_cons, List.zipWith_nil_right, List.sum_cons, List.sum_nil]
    ring
  rw [hev]
  exact hst

/-- Where a loop over the rows `rowClasses` names accepts, each of rows
`row` through `row + count - 1` of every block has one among them whose
step accepted and on which each read of `reads` holds as on it. -/
theorem rowClasses_each {h : Certificate.Height} {cutBound : ℕ} {reads : List FixedRead}
    {row count : ℕ} {rows : List ℕ} (hrows : rowClasses h cutBound reads row count = some rows)
    {ε : Type} {f : ℕ → Unit → Except ε (ForInStep Unit)}
    (hy : ∀ a s s', f a s ≠ .ok (.done s')) (hb : forIn rows () f = .ok ())
    {blk r : ℕ} (hblk : blk < h.blocks) (hr : r < count) :
    ∃ at0, f at0 () = .ok (.yield ()) ∧ ∀ F ∈ reads,
      F.shape.valueAtRow (blk * h.block + (row + r)) F.numVars =
        F.shape.valueAtRow at0 F.numVars := by
  obtain ⟨at0, hat0, hbv⟩ := rowClasses_cover hrows hblk hr
  exact ⟨at0, forIn_each hy hb _ hat0, hbv⟩

/-- Where `rowPairs` names rows, each of rows `row` through `row + count - 1` of
every block lies in a class it names by two rows: each read of `reads` holds on
the second as on the row, and on the first as on row `row` of the row's block. -/
theorem rowPairs_cover {h : Certificate.Height} {cutBound : ℕ} {reads : List FixedRead}
    {row count : ℕ} {rows : List (ℕ × ℕ)}
    (hrows : rowPairs h cutBound reads row count = some rows)
    {blk r : ℕ} (hblk : blk < h.blocks) (hr : r < count) :
    ∃ e ∈ rows, ∀ F ∈ reads,
      F.shape.valueAtRow (blk * h.block + (row + r)) F.numVars =
          F.shape.valueAtRow e.2 F.numVars ∧
        F.shape.valueAtRow (blk * h.block + row) F.numVars =
          F.shape.valueAtRow e.1 F.numVars := by
  unfold rowPairs at hrows
  obtain ⟨boxes, hboxes, rfl⟩ := Option.map_eq_some_iff.mp hrows
  rw [(cutBoxWithin_eq _ _ _ hboxes).1]
  have hpt : [blk, r] ∈ ipoints [h.blocks, count] := mem_ipoints_cons.mpr ⟨blk, hblk, [r],
    mem_ipoints_cons.mpr ⟨r, hr, [], by simp [ipoints], rfl⟩, rfl⟩
  obtain ⟨B, hB, hx⟩ := List.mem_flatMap.mp ((cutBox_perm [h.blocks, count] _).mem_iff.mpr hpt)
  have h0 := first_mem hB
  refine ⟨_, List.mem_map.mpr ⟨B, hB, rfl⟩, fun F hF => ?_⟩
  have hstable : Stable (fun x => F.shape.valueAtRow x F.numVars) F.all.toList
      (fixedPeriod F.shape) :=
    (fixed_stable F.numVars F.shape).mono (fun b hb => by
      rw [F.all_eq]
      exact Array.mem_def.mp (mem_rising.mpr hb)) dvd_rfl
  have hon := cutBox_stable
    (r := ⟨F.all, F.all_eq ▸ rising_lt _, fixedPeriod F.shape, row, [h.block, 1], 1, []⟩)
    (List.mem_flatMap.mpr ⟨F, hF, List.mem_cons_self⟩) Nat.one_pos (by simp)
    (fixedPeriod_pos F.shape) hstable hB hx h0
  have hfrom := cutBox_stable
    (r := ⟨F.all, F.all_eq ▸ rising_lt _, fixedPeriod F.shape, row, [h.block, 0], 1, []⟩)
    (List.mem_flatMap.mpr ⟨F, hF, List.mem_cons_of_mem _ List.mem_cons_self⟩) Nat.one_pos
    (by simp) (fixedPeriod_pos F.shape) hstable hB hx h0
  simp only [BoxRead.eval] at hon hfrom
  have hev : blk * h.block + (row + r) =
      row + (List.zipWith (· * ·) [h.block, 1] [blk, r]).sum := by
    simp only [List.zipWith_cons_cons, List.zipWith_nil_right, List.sum_cons, List.sum_nil]
    ring
  have hev' : blk * h.block + row =
      row + (List.zipWith (· * ·) [h.block, 0] [blk, r]).sum := by
    simp only [List.zipWith_cons_cons, List.zipWith_nil_right, List.sum_cons, List.sum_nil]
    ring
  rw [hev, hev']
  exact ⟨hon, hfrom⟩

/-- Where a loop over the rows `rowPairs` names accepts, each of rows `row` through
`row + count - 1` of every block has a pair among them whose step accepted: each read of
`reads` holds on its second as on the row, and on its first as on row `row` of the block. -/
theorem rowPairs_each {h : Certificate.Height} {cutBound : ℕ} {reads : List FixedRead}
    {row count : ℕ} {rows : List (ℕ × ℕ)}
    (hrows : rowPairs h cutBound reads row count = some rows)
    {ε : Type} {f : ℕ × ℕ → Unit → Except ε (ForInStep Unit)}
    (hy : ∀ a s s', f a s ≠ .ok (.done s')) (hb : forIn rows () f = .ok ())
    {blk r : ℕ} (hblk : blk < h.blocks) (hr : r < count) :
    ∃ e, f e () = .ok (.yield ()) ∧ ∀ F ∈ reads,
      F.shape.valueAtRow (blk * h.block + (row + r)) F.numVars =
          F.shape.valueAtRow e.2 F.numVars ∧
        F.shape.valueAtRow (blk * h.block + row) F.numVars =
          F.shape.valueAtRow e.1 F.numVars := by
  obtain ⟨e, he, hbv⟩ := rowPairs_cover hrows hblk hr
  exact ⟨e, forIn_each hy hb _ he, hbv⟩

end Rows

end Heka.Sound
