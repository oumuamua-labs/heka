-- SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
-- SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
-- SPDX-License-Identifier: MIT OR Apache-2.0

module

public import Heka.Check.Classes

/-!
# Classes of passes, proved

A check made once for a class stands for each of its passes where the classes hold
every pass exactly once and every column the check reads takes one value on each class.
The boxes' points, listed box by box, are a permutation of the points (`cutBox_perm`), as
the pieces of one coordinate are (`cut_perm`). Every column a read covers takes one value
on each box as the read describes it (`cutBox_follows`, `Follows`), one value between
its breakpoints and modulo its period, and one value on a row and the row one step
on wherever its residue is not among the read's differing ones. `shape_stable` proves
the first part of every shape of G and `fixed_stable` of every fixed column shape of Π,
and the boxes `cutBoxWithin` builds within its budget are `cutBox`'s (`cutBoxWithin_eq`).

G's run numbers a pass by the passes before it and a call's ranks by the runs before
it, and the checks compare these counts on the classes. `lexCount` counts the points of
a box before a point (`lexCount_count`), and the count of the points of chosen boxes of
one cut before a point is affine on each box of a finer one (`run_affine`), the classes
of a loop refining its parent's (`cutBox_refines`) and each piece on a coordinate having
the step `cutSteps` names (`step_cutBox`). An affine count is its value at a box's origin
plus its steps along the box's corners (`corners_eq`), which is where the checks read it.
-/

@[expose] public section

namespace Heka.Sound

open Statement Hekate Heka.Check

/-- `f` takes one value on any two rows no breakpoint
of `breaks` separates that agree modulo `period`. -/
def Stable {α : Type} (f : ℕ → α) (breaks : List ℕ) (period : ℕ) : Prop :=
  ∀ x y, (∀ b ∈ breaks, b ≤ x ↔ b ≤ y) → x % period = y % period → f x = f y

theorem Stable.mono {α : Type} {f : ℕ → α} {breaks breaks' : List ℕ} {period period' : ℕ}
    (h : Stable f breaks period) (hb : ∀ b ∈ breaks, b ∈ breaks') (hp : period ∣ period') :
    Stable f breaks' period' := by
  intro x y hside hmod
  refine h x y (fun b hmem => hside b (hb b hmem)) ?_
  rw [← Nat.mod_mod_of_dvd x hp, ← Nat.mod_mod_of_dvd y hp, hmod]

theorem lt_ceil {i m s : ℕ} (hs : 0 < s) : i < (m + s - 1) / s ↔ i * s < m := by
  rw [Nat.lt_div_iff_mul_lt hs]
  omega

theorem dvd_foldl_lcm {β : Type} (f : β → ℕ) : ∀ (l : List β) (m : ℕ),
    m ∣ l.foldl (fun a b => Nat.lcm a (f b)) m ∧
      ∀ b ∈ l, f b ∣ l.foldl (fun a b => Nat.lcm a (f b)) m
  | [], m => ⟨Nat.dvd_refl m, fun _ hb => by cases hb⟩
  | a :: l, m => by
    simp only [List.foldl_cons]
    obtain ⟨h1, h2⟩ := dvd_foldl_lcm f l (Nat.lcm m (f a))
    refine ⟨Nat.dvd_trans (Nat.dvd_lcm_left m (f a)) h1, fun b hb => ?_⟩
    rcases List.mem_cons.mp hb with rfl | hb
    · exact Nat.dvd_trans (Nat.dvd_lcm_right m (f b)) h1
    · exact h2 b hb

theorem foldl_lcm_pos {β : Type} (f : β → ℕ) (hf : ∀ b, 0 < f b) : ∀ (l : List β) (m : ℕ),
    0 < m → 0 < l.foldl (fun a b => Nat.lcm a (f b)) m
  | [], _, hm => hm
  | a :: l, _, hm => foldl_lcm_pos f hf l _ (Nat.lcm_pos hm (hf a))

theorem takeWhile_congr {α : Type} {p q : α → Bool} : ∀ {l : List α}, (∀ a ∈ l, p a = q a) →
    l.takeWhile p = l.takeWhile q
  | [], _ => rfl
  | a :: l, h => by
    rw [List.takeWhile_cons, List.takeWhile_cons, h a List.mem_cons_self,
      takeWhile_congr fun b hb => h b (List.mem_cons_of_mem a hb)]

section Cut

theorem mem_residues {s lo hi x : ℕ} (hs : 0 < s) :
    x ∈ (residues s lo hi).flatMap (fun P => List.range' P.first P.count P.step) ↔
      lo ≤ x ∧ x < hi := by
  simp only [residues, List.flatMap_map, List.mem_flatMap, List.mem_range, List.mem_range']
  constructor
  · rintro ⟨r, hr, i, hi', rfl⟩
    rw [lt_ceil hs, Nat.mul_comm] at hi'
    omega
  · rintro ⟨hlo, hhi⟩
    have hd := Nat.div_add_mod (x - lo) s
    have hm := Nat.mod_lt (x - lo) hs
    refine ⟨(x - lo) % s, by omega, (x - lo) / s, ?_, by omega⟩
    rw [lt_ceil hs, Nat.mul_comm]
    omega

theorem nodup_residues {s lo hi : ℕ} (hs : 0 < s) :
    ((residues s lo hi).flatMap (fun P => List.range' P.first P.count P.step)).Nodup := by
  simp only [residues, List.flatMap_map]
  rw [List.nodup_flatMap]
  refine ⟨fun _ _ => List.nodup_range' (step := s) hs, ?_⟩
  refine List.Pairwise.imp_of_mem ?_ List.pairwise_lt_range
  intro r r' hr hr' hlt a ha ha'
  rw [List.mem_range] at hr hr'
  simp only [List.mem_range'] at ha ha'
  obtain ⟨i, -, rfl⟩ := ha
  obtain ⟨j, -, hj⟩ := ha'
  have h1 : (lo + r + s * i) % s = (lo + r) % s := Nat.add_mul_mod_self_left _ _ _
  have h2 : (lo + r' + s * j) % s = (lo + r') % s := Nat.add_mul_mod_self_left _ _ _
  rw [hj, h2] at h1
  have h3 : r' % s = r % s := Nat.ModEq.add_left_cancel' lo h1
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h3
  omega

theorem step_between {s : ℕ} : ∀ (bs : List ℕ) {lo hi : ℕ}, ∀ P ∈ between s lo bs hi, P.step = s
  | [], lo, hi, P, hP => by
    simp only [between, residues, List.mem_map] at hP
    obtain ⟨_, -, rfl⟩ := hP
    rfl
  | c :: bs, lo, hi, P, hP => by
    rw [between, List.mem_append] at hP
    rcases hP with hP | hP
    · simp only [residues, List.mem_map] at hP
      obtain ⟨_, -, rfl⟩ := hP
      rfl
    · exact step_between bs P hP

theorem mem_between {s : ℕ} (hs : 0 < s) : ∀ (bs : List ℕ) {lo hi : ℕ},
    List.Pairwise (· ≤ ·) (lo :: bs) → (∀ b ∈ bs, b ≤ hi) → ∀ x,
      x ∈ (between s lo bs hi).flatMap (fun P => List.range' P.first P.count P.step) ↔
        lo ≤ x ∧ x < hi
  | [], _, _, _, _, _ => mem_residues hs
  | c :: bs, lo, hi, hsort, hbound, x => by
    have hloc : lo ≤ c := List.rel_of_pairwise_cons hsort List.mem_cons_self
    have hchi : c ≤ hi := hbound c List.mem_cons_self
    rw [between, List.flatMap_append, List.mem_append, mem_residues hs,
      mem_between hs bs (List.Pairwise.of_cons hsort)
        (fun b hb => hbound b (List.mem_cons_of_mem c hb)) x]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> omega
    · rintro ⟨h1, h2⟩
      by_cases h : x < c
      · exact .inl ⟨h1, h⟩
      · exact .inr ⟨by omega, h2⟩

theorem nodup_between {s : ℕ} (hs : 0 < s) : ∀ (bs : List ℕ) {lo hi : ℕ},
    List.Pairwise (· ≤ ·) (lo :: bs) → (∀ b ∈ bs, b ≤ hi) →
      ((between s lo bs hi).flatMap (fun P => List.range' P.first P.count P.step)).Nodup
  | [], _, _, _, _ => nodup_residues hs
  | c :: bs, lo, hi, hsort, hbound => by
    have hsort' := List.Pairwise.of_cons hsort
    have hbound' : ∀ b ∈ bs, b ≤ hi := fun b hb => hbound b (List.mem_cons_of_mem c hb)
    rw [between, List.flatMap_append, List.nodup_append]
    refine ⟨nodup_residues hs, nodup_between hs bs hsort' hbound', ?_⟩
    intro a ha b hb hab
    have h1 := ((mem_residues hs).mp ha).2
    have h2 := ((mem_between hs bs hsort' hbound' b).mp hb).1
    omega

theorem side_between {s : ℕ} (hs : 0 < s) : ∀ (bs : List ℕ) {lo hi : ℕ},
    List.Pairwise (· ≤ ·) (lo :: bs) → (∀ b ∈ bs, b ≤ hi) →
    ∀ P ∈ between s lo bs hi, ∀ x ∈ List.range' P.first P.count P.step,
      ∀ y ∈ List.range' P.first P.count P.step, ∀ b ∈ bs, b ≤ x ↔ b ≤ y
  | [], _, _, _, _, _, _, _, _, _, _, b, hb => by cases hb
  | c :: bs, lo, hi, hsort, hbound, P, hP, x, hx, y, hy, b, hb => by
    have hsort' := List.Pairwise.of_cons hsort
    have hbound' : ∀ b ∈ bs, b ≤ hi := fun b hb => hbound b (List.mem_cons_of_mem c hb)
    have hcb : ∀ b ∈ bs, c ≤ b := fun b hb => List.rel_of_pairwise_cons hsort' hb
    rw [between, List.mem_append] at hP
    rcases hP with hP | hP
    · have hxr := (mem_residues hs).mp (List.mem_flatMap.mpr ⟨P, hP, hx⟩)
      have hyr := (mem_residues hs).mp (List.mem_flatMap.mpr ⟨P, hP, hy⟩)
      rcases List.mem_cons.mp hb with rfl | hb
      · constructor <;> intro <;> omega
      · have := hcb b hb
        constructor <;> intro <;> omega
    · rcases List.mem_cons.mp hb with rfl | hb
      · have hxr := (mem_between hs bs hsort' hbound' x).mp (List.mem_flatMap.mpr ⟨P, hP, hx⟩)
        have hyr := (mem_between hs bs hsort' hbound' y).mp (List.mem_flatMap.mpr ⟨P, hP, hy⟩)
        constructor <;> intro <;> omega
      · exact side_between hs bs hsort' hbound' P hP x hx y hy b hb

theorem cut_sorted (count : ℕ) (breaks : List ℕ) :
    List.Pairwise (· ≤ ·) (0 :: (breaks.filter (· < count)).mergeSort (· ≤ ·)) :=
  List.pairwise_cons.mpr ⟨fun b _ => Nat.zero_le b, List.pairwise_mergeSort' (· ≤ ·) _⟩

theorem cut_bound (count : ℕ) (breaks : List ℕ) :
    ∀ b ∈ (breaks.filter (· < count)).mergeSort (· ≤ ·), b ≤ count := by
  intro b hb
  have := (List.mem_filter.mp (List.mem_mergeSort.mp hb)).2
  simp only [decide_eq_true_eq] at this
  omega

/-- `cut` holds every pass exactly once: its classes' passes,
listed class by class, are a permutation of the passes. -/
theorem cut_perm (count period : ℕ) (breaks : List ℕ) :
    ((cut count period breaks).flatMap fun P => List.range' P.first P.count P.step).Perm
      (List.range count) := by
  have hs : 0 < max period 1 := by omega
  unfold cut
  rw [List.perm_ext_iff_of_nodup
    (nodup_between hs _ (cut_sorted count breaks) (cut_bound count breaks)) List.nodup_range]
  intro x
  rw [mem_between hs _ (cut_sorted count breaks) (cut_bound count breaks) x, List.mem_range]
  constructor
  · rintro ⟨-, h⟩
    exact h
  · intro h
    exact ⟨Nat.zero_le x, h⟩

/-- Two passes of one class of `cut` lie on one side of every break and agree modulo the period. -/
theorem cut_class {count period : ℕ} {breaks : List ℕ} {P : Progression}
    (hP : P ∈ cut count period breaks) {x y : ℕ} (hx : x ∈ List.range' P.first P.count P.step)
    (hy : y ∈ List.range' P.first P.count P.step) :
    (∀ b ∈ breaks, b ≤ x ↔ b ≤ y) ∧ x % max period 1 = y % max period 1 := by
  have hs : 0 < max period 1 := by omega
  unfold cut at hP
  have hsort := cut_sorted count breaks
  have hbound := cut_bound count breaks
  have hxc := ((mem_between hs _ hsort hbound x).mp (List.mem_flatMap.mpr ⟨P, hP, hx⟩)).2
  have hyc := ((mem_between hs _ hsort hbound y).mp (List.mem_flatMap.mpr ⟨P, hP, hy⟩)).2
  refine ⟨fun b hb => ?_, ?_⟩
  · by_cases hbc : b < count
    · exact side_between hs _ hsort hbound P hP x hx y hy b
        (List.mem_mergeSort.mpr (List.mem_filter.mpr ⟨hb, by simpa using hbc⟩))
    · constructor <;> intro <;> omega
  · have hstep := step_between _ P hP
    rw [hstep] at hx hy
    simp only [List.mem_range'] at hx hy
    obtain ⟨i, -, rfl⟩ := hx
    obtain ⟨j, -, rfl⟩ := hy
    rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left]

end Cut

section Columns

theorem eq_iff_of_side {v x y : ℕ} (h1 : v ≤ x ↔ v ≤ y) (h2 : v + 1 ≤ x ↔ v + 1 ≤ y) :
    x = v ↔ y = v := by
  constructor
  · intro h
    have := h1.mp (by omega)
    have := h2.not.mp (by omega)
    omega
  · intro h
    have := h1.mpr (by omega)
    have := h2.not.mpr (by omega)
    omega

theorem point_stable {α : Type} (v : ℕ) (a b : α) :
    Stable (fun x => if x = v then a else b) [v, v + 1] 1 := by
  intro x y hside _
  have hxy := eq_iff_of_side (hside v (by simp)) (hside (v + 1) (by simp))
  by_cases hx : x = v
  · simp only [hx, hxy.mp hx, ↓reduceIte]
  · simp only [hx, mt hxy.mpr hx, ↓reduceIte]

theorem getD_stable {α : Type} (l : List α) (d : α) :
    Stable (fun x => l.getD x d) (List.range (l.length + 1)) 1 := by
  intro x y hside _
  by_cases hx : x < l.length
  · have h1 := hside x (List.mem_range.mpr (by omega))
    have h2 := hside (x + 1) (List.mem_range.mpr (by omega))
    have := h1.mp (Nat.le_refl x)
    have := h2.not.mp (by omega)
    have hxy : x = y := by omega
    rw [hxy]
  · have hy := (hside l.length (List.mem_range.mpr (by omega))).mp (by omega)
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_none (show l.length ≤ x by omega),
      List.getElem?_eq_none hy]

theorem cadence_read_stable (stride count origin : ℕ) (values : List ℕ) :
    Stable (Graph.Shape.cadence stride count origin values).read
      [origin, origin + stride * count] (max stride 1) := by
  intro x y hside hmod
  have h1 := hside origin (by simp)
  have h2 := hside (origin + stride * count) (by simp)
  simp only [Graph.Shape.read]
  by_cases hs : 0 < stride
  · rw [show max stride 1 = stride by omega] at hmod
    have hdiv : ∀ z, origin ≤ z →
        ((z - origin) / stride < count ↔ z < origin + stride * count) := by
      intro z hz
      rw [Nat.div_lt_iff_lt_mul hs, Nat.mul_comm count stride]
      omega
    have hc : (origin ≤ x ∧ 0 < stride ∧ (x - origin) / stride < count) ↔
        (origin ≤ y ∧ 0 < stride ∧ (y - origin) / stride < count) := by
      constructor
      · rintro ⟨ho, -, hd⟩
        have hoy := h1.mp ho
        have hx2 := (hdiv x ho).mp hd
        have hy2 : ¬ origin + stride * count ≤ y := fun h => by have := h2.mpr h; omega
        exact ⟨hoy, hs, (hdiv y hoy).mpr (by omega)⟩
      · rintro ⟨ho, -, hd⟩
        have hox := h1.mpr ho
        have hy2 := (hdiv y ho).mp hd
        have hx2 : ¬ origin + stride * count ≤ x := fun h => by have := h2.mp h; omega
        exact ⟨hox, hs, (hdiv x hox).mpr (by omega)⟩
    by_cases hcx : origin ≤ x ∧ 0 < stride ∧ (x - origin) / stride < count
    · rw [ite_eq_left hcx, ite_eq_left (hc.mp hcx)]
      have hm : (x - origin) % stride = (y - origin) % stride := by
        refine Nat.ModEq.add_right_cancel' origin ?_
        rw [Nat.sub_add_cancel hcx.1, Nat.sub_add_cancel (hc.mp hcx).1]
        exact hmod
      rw [hm]
    · rw [ite_eq_right hcx, ite_eq_right (fun h => hcx (hc.mpr h))]
  · rw [ite_eq_right (fun h => hs h.2.1), ite_eq_right (fun h => hs h.2.1)]

theorem segments_read_stable (runs : List (ℕ × ℕ)) (values : List ℕ) :
    Stable (Graph.Shape.segments runs values).read
      (runs.flatMap fun (origin, count) => [origin, origin + count]) 1 := by
  intro x y hside _
  have hruns : ∀ o c, (o, c) ∈ runs → (o ≤ x ↔ o ≤ y) ∧ (o + c ≤ x ↔ o + c ≤ y) := by
    intro o c hoc
    exact ⟨hside o (List.mem_flatMap.mpr ⟨(o, c), hoc, by simp⟩),
      hside (o + c) (List.mem_flatMap.mpr ⟨(o, c), hoc, by simp⟩)⟩
  have hfilter : ((runs.zip values).filter fun ((origin, _), _) => decide (origin ≤ x)) =
      ((runs.zip values).filter fun ((origin, _), _) => decide (origin ≤ y)) := by
    refine List.filter_congr ?_
    rintro ⟨⟨o, c⟩, v⟩ hmem
    simp only [decide_eq_decide]
    exact (hruns o c (List.of_mem_zip hmem).1).1
  simp only [Graph.Shape.read]
  rw [hfilter]
  cases hl : ((runs.zip values).filter fun ((origin, _), _) => decide (origin ≤ y)).getLast? with
  | none => rfl
  | some e =>
    obtain ⟨⟨o, c⟩, v⟩ := e
    have hmem := List.mem_of_getLast? hl
    rw [List.mem_filter] at hmem
    obtain ⟨hz, hoy⟩ := hmem
    simp only [decide_eq_true_eq] at hoy
    obtain ⟨ho, hc⟩ := hruns o c (List.of_mem_zip hz).1
    have hox := ho.mpr hoy
    have hxy : x - o < c ↔ y - o < c := by
      constructor
      · intro h
        have : ¬ o + c ≤ x := by omega
        have := hc.not.mp this
        omega
      · intro h
        have : ¬ o + c ≤ y := by omega
        have := hc.not.mpr this
        omega
    simp only
    by_cases h : x - o < c
    · rw [ite_eq_left h, ite_eq_left (hxy.mp h)]
    · rw [ite_eq_right h, ite_eq_right (mt hxy.mpr h)]

theorem sparse_read_stable (rows values : List ℕ) :
    Stable (Graph.Shape.sparse rows values).read (rows.flatMap fun row => [row, row + 1]) 1 := by
  intro x y hside _
  simp only [Graph.Shape.read]
  have hfind : (rows.zip values).find? (fun e => decide (e.1 = x)) =
      (rows.zip values).find? (fun e => decide (e.1 = y)) := by
    refine List.find?_congr ?_
    rintro ⟨r, v⟩ hmem
    have hr := (List.of_mem_zip hmem).1
    have hxy := eq_iff_of_side (hside r (List.mem_flatMap.mpr ⟨r, hr, by simp⟩))
      (hside (r + 1) (List.mem_flatMap.mpr ⟨r, hr, by simp⟩))
    simp only [decide_eq_decide]
    rw [eq_comm (a := r), eq_comm (a := r)]
    exact hxy
  rw [hfind]

/-- Every shape of G takes one value on any two rows its
breakpoints do not separate that agree modulo its period. -/
theorem shape_stable : ∀ s : Graph.Shape, Stable s.read (shapeBreaks s) (shapePeriod s)
  | .cadence stride count origin values => cadence_read_stable stride count origin values
  | .segments runs values => segments_read_stable runs values
  | .sparse rows values => sparse_read_stable rows values
  | .dense values => fun x y hside hmod => by
    simp only [Graph.Shape.read]
    exact getD_stable values 0 x y hside hmod

theorem cadenceValueAt_stable (stride count origin : ℕ) (values : List GF256) :
    Stable (fun row => cadenceValueAt row stride count origin values)
      [origin, origin + stride * count] (max stride 1) := by
  intro x y hside hmod
  have h1 := hside origin (by simp)
  have h2 := hside (origin + stride * count) (by simp)
  simp only [cadenceValueAt]
  by_cases hbad : stride = 0 ∨ values.length ≠ stride
  · rw [ite_eq_left hbad, ite_eq_left hbad]
  · rw [ite_eq_right hbad, ite_eq_right hbad]
    rw [show max stride 1 = stride by omega] at hmod
    have hout : (x < origin ∨ origin + stride * count ≤ x) ↔
        (y < origin ∨ origin + stride * count ≤ y) := by
      constructor
      · rintro (h | h)
        · exact .inl (by have := h1.not.mp (by omega); omega)
        · exact .inr (h2.mp h)
      · rintro (h | h)
        · exact .inl (by have := h1.not.mpr (by omega); omega)
        · exact .inr (h2.mpr h)
    by_cases hx : x < origin ∨ origin + stride * count ≤ x
    · rw [ite_eq_left hx, ite_eq_left (hout.mp hx)]
    · rw [ite_eq_right hx, ite_eq_right (mt hout.mpr hx)]
      have hox : origin ≤ x := by omega
      have hoy : origin ≤ y := by have := mt hout.mpr hx; omega
      have hm : (x - origin) % stride = (y - origin) % stride := by
        refine Nat.ModEq.add_right_cancel' origin ?_
        rw [Nat.sub_add_cancel hox, Nat.sub_add_cancel hoy]
        exact hmod
      rw [hm]

/-- Every fixed column shape of Π, in a table of `2 ^ numVars` rows, takes one value
on any two rows its breakpoints do not separate that agree modulo its period. -/
theorem fixed_stable (numVars : ℕ) : ∀ s : FixedShape,
    Stable (fun row => s.valueAtRow row numVars) (fixedBreaks numVars s) (fixedPeriod s)
  | .firstRow => by
    simp only [FixedShape.valueAtRow, fixedBreaks, fixedPeriod]
    exact point_stable 0 1 0
  | .lastRow => by
    simp only [FixedShape.valueAtRow, fixedBreaks, fixedPeriod]
    refine (point_stable (2 ^ numVars - 1) 0 1).mono ?_ (Nat.dvd_refl 1)
    have := Nat.one_le_two_pow (n := numVars)
    intro b hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb ⊢
    omega
  | .custom bits => by
    simp only [FixedShape.valueAtRow, fixedBreaks, fixedPeriod]
    exact point_stable (bitsToNat bits) 1 0
  | .periodic period values => by
    simp only [FixedShape.valueAtRow, fixedBreaks, fixedPeriod]
    by_cases hp : period = 0
    · subst hp
      simp only [Nat.mod_zero, ↓reduceIte]
      exact getD_stable values 0
    · rw [ite_eq_right hp, show max period 1 = period by omega]
      intro x y _ hmod
      simp only [hmod]
  | .sparse entries => by
    simp only [FixedShape.valueAtRow, fixedBreaks, fixedPeriod]
    intro x y hside _
    simp only
    have hfilter : (entries.filter fun e => decide (e.1 = x)) =
        (entries.filter fun e => decide (e.1 = y)) := by
      refine List.filter_congr ?_
      rintro ⟨r, v⟩ hmem
      have hxy := eq_iff_of_side (hside r (List.mem_flatMap.mpr ⟨(r, v), hmem, by simp⟩))
        (hside (r + 1) (List.mem_flatMap.mpr ⟨(r, v), hmem, by simp⟩))
      simp only [decide_eq_decide]
      rw [eq_comm (a := r), eq_comm (a := r)]
      exact hxy
    rw [hfilter]
  | .dense values => by
    simp only [FixedShape.valueAtRow, fixedBreaks, fixedPeriod]
    exact getD_stable values 0
  | .cadence stride count origin values => by
    simp only [FixedShape.valueAtRow, fixedBreaks, fixedPeriod]
    exact cadenceValueAt_stable stride count origin values
  | .segments segs => by
    simp only [FixedShape.valueAtRow, fixedBreaks, fixedPeriod]
    intro x y hside hmod
    have htake : (segs.takeWhile fun s => decide (s.origin ≤ x)) =
        (segs.takeWhile fun s => decide (s.origin ≤ y)) := by
      refine takeWhile_congr fun s hs => ?_
      simp only [decide_eq_decide]
      exact hside s.origin (List.mem_flatMap.mpr ⟨s, hs, by simp⟩)
    simp only
    rw [htake]
    cases hl : (segs.takeWhile fun s => decide (s.origin ≤ y)).getLast? with
    | none => rfl
    | some s =>
      have hs : s ∈ segs := (List.takeWhile_sublist _).subset (List.mem_of_getLast? hl)
      refine (cadenceValueAt_stable s.stride s.count s.origin s.values).mono ?_ ?_ x y hside hmod
      · intro b hb
        exact List.mem_flatMap.mpr ⟨s, hs, hb⟩
      · exact (dvd_foldl_lcm (fun s => max s.stride 1) segs 1).2 s hs

end Columns

section Passes

/-- Value `i` lies at or past the first value whose row reaches `row`
exactly where its own row `base + c * i` reaches `row`. -/
theorem firstReaching_le {base c row i : ℕ} (hc : 0 < c) :
    firstReaching base c row ≤ i ↔ row ≤ base + c * i := by
  unfold firstReaching
  split
  · constructor
    · intro
      omega
    · intro
      exact Nat.zero_le i
  · have h := lt_ceil (i := i) (m := row - base) hc
    constructor
    · intro hle
      by_contra hn
      have := h.mpr (by rw [Nat.mul_comm]; omega)
      omega
    · intro hle
      by_contra hn
      have := h.mp (by omega)
      rw [Nat.mul_comm] at this
      omega

theorem cycle_mod {P s a x y : ℕ} (h : x % (P / Nat.gcd s P) = y % (P / Nat.gcd s P)) :
    (a + x * s) % P = (a + y * s) % P := by
  have hdvd : P ∣ P / Nat.gcd s P * s := by
    calc P = P / Nat.gcd s P * Nat.gcd s P := (Nat.div_mul_cancel (Nat.gcd_dvd_right s P)).symm
      _ ∣ P / Nat.gcd s P * s := Nat.mul_dvd_mul_left _ (Nat.gcd_dvd_left s P)
  have hm : x * s ≡ y * s [MOD P / Nat.gcd s P * s] := Nat.ModEq.mul_right' s h
  exact Nat.ModEq.add_left a (Nat.ModEq.of_dvd hdvd hm)

theorem cycle_pos (step period : ℕ) : 0 < cycle step period := by
  unfold cycle
  have hp : 0 < max period 1 := by omega
  exact Nat.div_pos (Nat.gcd_le_right _ hp) (Nat.gcd_pos_of_pos_right _ hp)

/-- Period a read puts on its outer coordinate is positive. -/
theorem pieceCycle_pos (r : BoxRead) (n w : ℕ) : 0 < r.pieceCycle n w := by
  unfold BoxRead.pieceCycle
  split
  · omega
  · exact cycle_pos _ _

end Passes

section Boxes

/-- Index points of box `[0, n₁) × ⋯ × [0, n_d)` in lexicographic order. -/
def ipoints : List ℕ → List (List ℕ)
  | [] => [[]]
  | n :: ns => (List.range n).flatMap fun i => (ipoints ns).map (i :: ·)

theorem eval_cons (r : BoxRead) (i : ℕ) (is : List ℕ) :
    r.eval (i :: is) =
      r.base + r.steps.headD 0 * i + (List.zipWith (· * ·) r.steps.tail is).sum := by
  obtain ⟨br, hbr, p, b, cs, wn, ds⟩ := r
  cases cs with
  | nil => simp [BoxRead.eval]
  | cons c cs => simp [BoxRead.eval, Nat.add_assoc]

theorem inner_eval (r : BoxRead) (x : ℕ) (keep : Bool) (is : List ℕ) :
    (r.inner x keep).eval is =
      r.base + r.steps.headD 0 * x + (List.zipWith (· * ·) r.steps.tail is).sum := rfl

theorem sum_le_width : ∀ (ns cs is : List ℕ), is ∈ ipoints ns →
    (List.zipWith (· * ·) cs is).sum ≤ width cs ns
  | [], cs, is, h => by
    simp only [ipoints, List.mem_singleton] at h
    subst h
    simp
  | n :: ns, cs, is, h => by
    simp only [ipoints, List.mem_flatMap, List.mem_range, List.mem_map] at h
    obtain ⟨i, hi, is', his', rfl⟩ := h
    cases cs with
    | nil => simp
    | cons c cs =>
      have h1 := sum_le_width ns cs is' his'
      have h2 : c * i ≤ c * (n - 1) := Nat.mul_le_mul_left c (by omega)
      simp only [List.zipWith_cons_cons, List.sum_cons, width] at h1 ⊢
      omega

theorem flatMap_swap {α β γ : Type} (f : α → β → List γ) (l₂ : List β) : ∀ l₁ : List α,
    (l₁.flatMap fun a => l₂.flatMap fun b => f a b).Perm
      (l₂.flatMap fun b => l₁.flatMap fun a => f a b)
  | [] => by simp
  | a :: l₁ => by
    simp only [List.flatMap_cons]
    exact ((flatMap_swap f l₂ l₁).append_left _).trans (List.flatMap_append_perm l₂ _ _)

theorem box_slice {I : List (List Progression)} {ns : List ℕ}
    (hI : (I.flatMap points).Perm (ipoints ns)) (xs : List ℕ) :
    (I.flatMap fun B => xs.flatMap fun i => (points B).map (i :: ·)).Perm
      (xs.flatMap fun i => (ipoints ns).map (i :: ·)) := by
  refine (flatMap_swap (fun B i => (points B).map (i :: ·)) xs I).trans ?_
  refine List.Perm.flatMap_left _ fun i _ => ?_
  rw [← List.map_flatMap]
  exact hI.map _

theorem flatMap_cut_perm (n L : ℕ) (brks : List ℕ) (g : ℕ → List (List ℕ)) :
    ((cut n L brks).flatMap fun Q => (List.range' Q.first Q.count Q.step).flatMap g).Perm
      ((List.range n).flatMap g) := by
  have h := List.Perm.flatMap_right g (cut_perm n L brks)
  rwa [List.flatMap_assoc] at h

/-- `cutBox` lists every point of its box exactly once: its boxes'
points, listed box by box, are a permutation of the points. -/
theorem cutBox_perm : ∀ (ns : List ℕ) (reads : List BoxRead),
    ((cutBox ns reads).flatMap points).Perm (ipoints ns)
  | [], _ => by simp [cutBox, points, ipoints]
  | n :: ns, reads => by
    simp only [cutBox, ipoints, List.flatMap_assoc, List.flatMap_map, points]
    exact (List.Perm.flatMap_left _ fun Q _ => box_slice (cutBox_perm ns _) _).trans
      (flatMap_cut_perm _ _ _ _)

theorem mem_of_cutBox {ns : List ℕ} {reads : List BoxRead} {B : List Progression}
    (hB : B ∈ cutBox ns reads) {x : List ℕ} (hx : x ∈ points B) : x ∈ ipoints ns :=
  (cutBox_perm ns reads).subset (List.mem_flatMap.mpr ⟨B, hB, hx⟩)

theorem mem_of_cut {n L : ℕ} {brks : List ℕ} {Q : Progression} (hQ : Q ∈ cut n L brks) {x : ℕ}
    (hx : x ∈ List.range' Q.first Q.count Q.step) : x < n :=
  List.mem_range.mp ((cut_perm n L brks).subset (List.mem_flatMap.mpr ⟨Q, hQ, hx⟩))

/-- Function `f` follows read `r` on rows `[lo, hi)`, taking one value on two rows
of one residue modulo its period that no breakpoint separates, and one value on a row
and the row one step on along a coordinate where no breakpoint separates them and
the first row's residue is not among those `r.differs` names for that coordinate. -/
def Follows {α : Type} (f : ℕ → α) (r : BoxRead) (lo hi : ℕ) : Prop :=
  (∀ x y, lo ≤ x → x < hi → lo ≤ y → y < hi → (∀ b ∈ r.breaks, b ≤ x ↔ b ≤ y) →
    x % max r.period 1 = y % max r.period 1 → f x = f y) ∧
  ∀ k ds, r.differs.getD k none = some ds → ∀ x, lo ≤ x → x + r.steps.getD k 0 < hi →
    (∀ b ∈ r.breaks, b ≤ x ↔ b ≤ x + r.steps.getD k 0) → x % max r.period 1 ∉ ds →
      f x = f (x + r.steps.getD k 0)

/-- Function following a read of period at most 1 follows every read
that names no residues and holds the first read's breakpoints. -/
theorem Follows.of_period_one {α : Type} {f : ℕ → α} {r r' : BoxRead} {lo hi : ℕ}
    (h : Follows f r lo hi) (hp : r.period ≤ 1) (hd : r'.differs = [])
    (hb : ∀ b ∈ r.breaks, b ∈ r'.breaks) : Follows f r' lo hi := by
  refine ⟨fun x y hx hxh hy hyh hs _ => h.1 x y hx hxh hy hyh (fun b hb' => hs b (hb b hb')) ?_,
    fun k ds hds => ?_⟩
  · rw [show max r.period 1 = 1 by omega, Nat.mod_one, Nat.mod_one]
  · simp [hd] at hds

/-- First row `residueRows` lists agrees with `e` modulo `P`. -/
theorem residueFirst_mod {base P : ℕ} (e : ℕ) (hP : 0 < P) :
    (base + (e % P + P - base % P) % P) % P = e % P := by
  have hb := Nat.mod_lt base hP
  rw [Nat.add_mod, Nat.mod_mod, Nat.add_mod_mod,
    show base % P + (e % P + P - base % P) = e % P + P by omega, Nat.add_mod_right, Nat.mod_mod]

/-- Row of `[base, base + span)` agreeing with `e` modulo `P` is one that `residueRows` lists. -/
theorem mem_residueRows {base span P e ρ : ℕ} (hP : 0 < P) (hlo : base ≤ ρ)
    (hhi : ρ < base + span) (hρ : ρ % P = e % P) : ρ ∈ residueRows base span P e := by
  unfold residueRows
  simp only [List.mem_map, List.mem_range]
  set first := base + (e % P + P - base % P) % P with hfirst
  have he := Nat.mod_lt e hP
  have hfm : first % P = e % P := by rw [hfirst]; exact residueFirst_mod e hP
  have hfle : first ≤ ρ := by
    have hlt : (e % P + P - base % P) % P < P := Nat.mod_lt _ hP
    by_contra hgt
    have hd : (first - ρ) % P = 0 :=
      Nat.sub_mod_eq_zero_of_mod_eq (show first % P = ρ % P by rw [hfm, hρ])
    have hlt' : first - ρ < P := by omega
    rw [Nat.mod_eq_of_lt hlt'] at hd
    omega
  refine ⟨(ρ - first) / P, ?_, ?_⟩
  · have h1 : (ρ - first) / P * P ≤ ρ - first := Nat.div_mul_le_self _ _
    refine Nat.lt_of_lt_of_le (Nat.lt_succ_self _) ?_
    rw [Nat.le_div_iff_mul_le hP, Nat.succ_mul]
    omega
  · have hd : (ρ - first) % P = 0 := Nat.sub_mod_eq_zero_of_mod_eq (by rw [hfm, hρ])
    have := Nat.div_add_mod (ρ - first) P
    rw [hd, Nat.add_zero, Nat.mul_comm] at this
    omega

/-- Each row `residueRows` lists agrees with `e` modulo `P` and lies in `[base, base + span)`. -/
theorem residueRows_mod {base span P e ρ : ℕ} (hP : 0 < P) (h : ρ ∈ residueRows base span P e) :
    ρ % P = e % P ∧ base ≤ ρ ∧ ρ < base + span := by
  unfold residueRows at h
  simp only [List.mem_map, List.mem_range] at h
  obtain ⟨k, hk, rfl⟩ := h
  set first := base + (e % P + P - base % P) % P with hfirst
  have hb := Nat.mod_lt base hP
  have hfm : first % P = e % P := by rw [hfirst]; exact residueFirst_mod e hP
  have hlt : (e % P + P - base % P) % P < P := Nat.mod_lt _ hP
  refine ⟨by rw [Nat.add_mul_mod_self_right, hfm], by omega, ?_⟩
  have := (Nat.lt_div_iff_mul_lt hP).mp hk
  omega

/-- Entries of a rising array grow with their position. -/
theorem rising_le {a : Array ℕ} (ha : a.toList.Pairwise (· < ·)) {i j : ℕ} (hij : i ≤ j)
    (hj : j < a.size) : a[i]'(lt_of_le_of_lt hij hj) ≤ a[j] := by
  rcases Nat.eq_or_lt_of_le hij with rfl | hlt
  · exact le_rfl
  · have := List.pairwise_iff_getElem.mp ha i j (by simp; omega) (by simpa using hj) hlt
    simp only [Array.getElem_toList] at this
    exact this.le

/-- `lowerBound.go` on a rising array, started where each entry before `lo` falls short of `x`
and each from `hi` on reaches it, stops between them at the first entry that reaches `x`. -/
theorem lowerBound_go {a : Array ℕ} (ha : a.toList.Pairwise (· < ·)) (x : ℕ) :
    ∀ m lo hi, hi - lo = m → hi ≤ a.size → lo ≤ hi →
      (∀ i (h : i < a.size), i < lo → a[i] < x) →
      (∀ i (h : i < a.size), hi ≤ i → x ≤ a[i]) →
      lo ≤ lowerBound.go a x lo hi ∧ lowerBound.go a x lo hi ≤ hi ∧
        (∀ i (h : i < a.size), i < lowerBound.go a x lo hi → a[i] < x) ∧
        (∀ i (h : i < a.size), lowerBound.go a x lo hi ≤ i → x ≤ a[i]) := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro lo hi hm hhi hle hbelow habove
    rw [lowerBound.go]
    split
    · rename_i hlt
      split
      · rename_i hless
        have hmid : (lo + hi) / 2 < a.size := by omega
        rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hmid, Option.getD_some]
          at hless
        obtain ⟨h1, h2, h3, h4⟩ := ih (hi - ((lo + hi) / 2 + 1)) (by omega) ((lo + hi) / 2 + 1) hi
          rfl hhi (by omega) (fun i hi' hil => by
            rcases Nat.lt_or_ge i lo with hil' | hil'
            · exact hbelow i hi' hil'
            · exact lt_of_le_of_lt (rising_le ha (show i ≤ (lo + hi) / 2 by omega) hmid) hless)
          habove
        exact ⟨by omega, h2, h3, h4⟩
      · rename_i hge
        have hmid : (lo + hi) / 2 < a.size := by omega
        rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hmid, Option.getD_some]
          at hge
        obtain ⟨h1, h2, h3, h4⟩ := ih ((lo + hi) / 2 - lo) (by omega) lo ((lo + hi) / 2) rfl
          (by omega) (by omega) hbelow (fun i hi' hi1 => by
            rcases Nat.lt_or_ge i hi with hih | hih
            · exact le_trans (Nat.le_of_not_lt hge) (rising_le ha hi1 hi')
            · exact habove i hi' hih)
        exact ⟨h1, by omega, h3, h4⟩
    · exact ⟨le_rfl, by omega, hbelow, fun i hi' hi1 => habove i hi' (by omega)⟩

/-- `lowerBound` on a rising array gives the first position whose entry reaches `x`. -/
theorem lowerBound_spec {a : Array ℕ} (ha : a.toList.Pairwise (· < ·)) (x : ℕ) :
    lowerBound a x ≤ a.size ∧ (∀ i (h : i < a.size), i < lowerBound a x → a[i] < x) ∧
      (∀ i (h : i < a.size), lowerBound a x ≤ i → x ≤ a[i]) := by
  obtain ⟨-, h1, h2, h3⟩ := lowerBound_go ha x _ 0 a.size rfl le_rfl (Nat.zero_le _)
    (fun i _ hi => absurd hi (Nat.not_lt_zero i)) (fun i h hi => absurd h (by omega))
  exact ⟨h1, h2, h3⟩

/-- `breaksIn` of a rising array holds exactly its entries in `[lo, hi)`. -/
theorem mem_breaksIn {a : Array ℕ} (ha : a.toList.Pairwise (· < ·)) {lo hi b : ℕ} :
    b ∈ (breaksIn a lo hi).toList ↔ b ∈ a.toList ∧ lo ≤ b ∧ b < hi := by
  obtain ⟨hs1, hb1, ha1⟩ := lowerBound_spec ha lo
  obtain ⟨hs2, hb2, ha2⟩ := lowerBound_spec ha hi
  unfold breaksIn
  rw [Array.toList_extract, List.extract_eq_take_drop, List.mem_iff_getElem, List.mem_iff_getElem]
  constructor
  · rintro ⟨k, hk, rfl⟩
    simp only [List.length_take, List.length_drop, Array.length_toList] at hk
    simp only [List.getElem_take, List.getElem_drop, Array.getElem_toList]
    have hk' : lowerBound a lo + k < a.size := by omega
    exact ⟨⟨_, by simpa using hk', by simp⟩, ha1 _ hk' (by omega), hb2 _ hk' (by omega)⟩
  · rintro ⟨⟨k, hk, rfl⟩, hlo, hhi⟩
    simp only [Array.length_toList] at hk
    simp only [Array.getElem_toList] at hlo hhi
    have hk1 : lowerBound a lo ≤ k := by
      by_contra hlt
      have := hb1 k hk (by omega)
      omega
    have hk2 : k < lowerBound a hi := by
      by_contra hge
      have := ha2 k hk (by omega)
      omega
    refine ⟨k - lowerBound a lo, ?_, ?_⟩
    · simp only [List.length_take, List.length_drop, Array.length_toList]
      omega
    · simp only [List.getElem_take, List.getElem_drop]
      congr 1
      omega

/-- First value whose rows reach a row grows with the row. -/
theorem firstReaching_mono {base c x y : ℕ} (hc : 0 < c) (hxy : x ≤ y) :
    firstReaching base c x ≤ firstReaching base c y :=
  (firstReaching_le hc).mpr (le_trans hxy ((firstReaching_le hc).mp le_rfl))

/-- `reachBreaks.go` gives the breaks `acc` holds and, for each breakpoint
from position `i` on short of the last value's rows' end, every value
whose rows reach across it and the first whose rows all lie past it. -/
theorem mem_reachBreaks_go {n w : ℕ} {r : BoxRead} {c : ℕ} (hc : 0 < c) {β : ℕ} :
    ∀ (m i : ℕ) (acc : Array ℕ), r.breaks.size - i = m →
      (β ∈ (reachBreaks.go n w r c i acc).toList ↔ β ∈ acc.toList ∨
        ∃ j, ∃ hj : j < r.breaks.size, i ≤ j ∧
          r.breaks[j] < r.base + c * (n - 1) + w + r.window ∧
          firstReaching r.base c (r.breaks[j] + 1 - (w + r.window)) ≤ β ∧
          β < min (firstReaching r.base c r.breaks[j] + 1) n) := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro i acc hm
    rw [reachBreaks.go]
    by_cases hsz : i < r.breaks.size
    swap
    · rw [dite_eq_right hsz]
      refine ⟨.inl, ?_⟩
      rintro (h | ⟨j, hj, hij, -⟩)
      · exact h
      · omega
    rw [dite_eq_left hsz]
    dsimp only
    by_cases hend : r.base + c * (n - 1) + w + r.window ≤ r.breaks[i]
    · rw [ite_eq_left hend]
      refine ⟨.inl, ?_⟩
      rintro (h | ⟨j, hj, hij, hb, -⟩)
      · exact h
      · exact absurd (le_trans hend (rising_le r.rising hij hj)) (not_le.mpr hb)
    rw [ite_eq_right hend]
    have hreach : r.breaks[i] ≤ r.base + c * firstReaching r.base c r.breaks[i] :=
      (firstReaching_le hc).mp le_rfl
    generalize hlo : firstReaching r.base c (r.breaks[i] + 1 - (w + r.window)) = lo
    generalize hhi : min (firstReaching r.base c r.breaks[i] + 1) n = hi
    have hrange : β ∈ List.range' lo (hi - lo) ↔ lo ≤ β ∧ β < hi := by
      rw [List.mem_range'_1]
      omega
    have hdec : r.breaks.size - max (i + 1) (lowerBound r.breaks (r.base + c * (hi - 1) + 1)) <
        m := by
      omega
    have hown : lo ≤ β → β < hi → ∃ j, ∃ hj : j < r.breaks.size, i ≤ j ∧
        r.breaks[j] < r.base + c * (n - 1) + w + r.window ∧
        firstReaching r.base c (r.breaks[j] + 1 - (w + r.window)) ≤ β ∧
        β < min (firstReaching r.base c r.breaks[j] + 1) n := fun h1 h2 =>
      ⟨i, hsz, le_rfl, by omega, by rw [hlo]; exact h1, by rw [hhi]; exact h2⟩
    have hcover : ∀ j (hj : j < r.breaks.size), i ≤ j →
        (hi = n ∨ r.breaks[j] < r.base + c * (hi - 1) + 1) →
        firstReaching r.base c (r.breaks[j] + 1 - (w + r.window)) ≤ β →
        β < min (firstReaching r.base c r.breaks[j] + 1) n → lo ≤ β ∧ β < hi := by
      intro j hj hij hcase h1 h2
      have hbj : r.breaks[i] ≤ r.breaks[j] := rising_le r.rising hij hj
      refine ⟨hlo ▸ le_trans (firstReaching_mono hc (by omega)) h1, ?_⟩
      have hβn : β < n := lt_of_lt_of_le h2 (min_le_right _ _)
      rcases hcase with hn | hlt
      · omega
      · have hβj := lt_of_lt_of_le h2 (min_le_left _ _)
        have hle := (firstReaching_le hc).mpr
          (show r.breaks[j] ≤ r.base + c * (hi - 1) by omega)
        omega
    split
    · rename_i hn
      rw [Array.toList_appendList, List.mem_append, hrange]
      constructor
      · rintro (h | h)
        · exact .inl h
        · exact .inr (hown h.1 h.2)
      · rintro (h | ⟨j, hj, hij, -, h1, h2⟩)
        · exact .inl h
        · exact .inr (hcover j hj hij (.inl hn) h1 h2)
    · rename_i hn
      rw [ih _ hdec (max (i + 1) (lowerBound r.breaks (r.base + c * (hi - 1) + 1))) _ rfl,
        Array.toList_appendList, List.mem_append, hrange]
      constructor
      · rintro ((h | h) | ⟨j, hj, hij, hrest⟩)
        · exact .inl h
        · exact .inr (hown h.1 h.2)
        · exact .inr ⟨j, hj, by omega, hrest⟩
      · rintro (h | ⟨j, hj, hij, hb, h1, h2⟩)
        · exact .inl (.inl h)
        · by_cases hj' : max (i + 1) (lowerBound r.breaks (r.base + c * (hi - 1) + 1)) ≤ j
          · exact .inr ⟨j, hj, hj', hb, h1, h2⟩
          refine .inl (.inr (hcover j hj hij (.inr ?_) h1 h2))
          rcases Nat.lt_or_ge j (lowerBound r.breaks (r.base + c * (hi - 1) + 1)) with hlb | hlb
          · exact (lowerBound_spec r.rising _).2.1 j hj hlb
          · clear hown hcover
            have hji : j ≤ i := by omega
            have hbji : r.breaks[j] ≤ r.breaks[i] := rising_le r.rising hji hsz
            have hfr : hi - 1 = firstReaching r.base c r.breaks[i] := by omega
            rw [hfr]
            omega

/-- Value `β` is one of `reachBreaks` exactly where some breakpoint past the first row has `β`
among the values whose rows reach across it and the first whose rows all lie past it. -/
theorem mem_reachBreaks_iff {n w : ℕ} {r : BoxRead} (hc : 0 < r.steps.headD 0) {β : ℕ} :
    β ∈ reachBreaks n w r ↔ ∃ b ∈ r.breaks, r.base < b ∧
      firstReaching r.base (r.steps.headD 0) (b + 1 - (w + r.window)) ≤ β ∧
      β < min (firstReaching r.base (r.steps.headD 0) b + 1) n := by
  unfold reachBreaks
  dsimp only
  rw [ite_eq_right (Nat.pos_iff_ne_zero.mp hc), mem_reachBreaks_go hc _ _ #[] rfl]
  obtain ⟨-, hbelow, habove⟩ := lowerBound_spec r.rising (r.base + 1)
  constructor
  · rintro (h | ⟨j, hj, hij, -, h1, h2⟩)
    · simp at h
    · exact ⟨r.breaks[j], Array.getElem_mem hj, habove j hj hij, h1, h2⟩
  · rintro ⟨b, hb, hbase, h1, h2⟩
    obtain ⟨j, hj, rfl⟩ := Array.mem_iff_getElem.mp hb
    refine .inr ⟨j, hj, ?_, ?_, h1, h2⟩
    · by_contra hlt
      have := hbelow j hj (by omega)
      omega
    · have hβn : β < n := lt_of_lt_of_le h2 (min_le_right _ _)
      have := (firstReaching_le hc).mp (show firstReaching r.base (r.steps.headD 0)
        (r.breaks[j] + 1 - (w + r.window)) ≤ n - 1 by omega)
      omega

/-- Every value below `n` from the first whose rows reach across breakpoint `b`
to the first whose rows all lie past it, past the first value, is one of `reachBreaks`. -/
theorem mem_reachBreaks {n w : ℕ} {r : BoxRead} (hc : 0 < r.steps.headD 0) {b : ℕ}
    (hb : b ∈ r.breaks) {β : ℕ} (hβ : 0 < β)
    (hlo : firstReaching r.base (r.steps.headD 0) (b + 1 - (w + r.window)) ≤ β)
    (hhi : β < min (firstReaching r.base (r.steps.headD 0) b + 1) n) : β ∈ reachBreaks n w r := by
  refine (mem_reachBreaks_iff hc).mpr ⟨b, hb, ?_, hlo, hhi⟩
  by_contra hle
  simp only [firstReaching, show b ≤ r.base by omega, ↓reduceIte] at hhi
  omega

/-- Value `j + 1` is one of `differBreaks` where a row of value `j` within
the read's reach agrees modulo the period with a residue of `ds`. -/
theorem mem_differBreaks {n w : ℕ} {r : BoxRead} {ds : List ℕ} (hc : 0 < r.steps.headD 0)
    {j s e : ℕ} (hj : j + 2 ≤ n) (hs : s < w + r.window) (he : e ∈ ds)
    (hx : (r.base + r.steps.headD 0 * j + s) % max r.period 1 = e % max r.period 1) :
    j + 1 ∈ differBreaks n w r ds := by
  unfold differBreaks
  rw [ite_eq_right_iff.mpr (fun h => absurd h (by omega))]
  have hP : 0 < max r.period 1 := by omega
  have hcj : r.steps.headD 0 * j ≤ r.steps.headD 0 * (n - 2) := Nat.mul_le_mul_left _ (by omega)
  refine List.mem_flatMap.mpr ⟨e, he, List.mem_flatMap.mpr ⟨r.base + r.steps.headD 0 * j + s,
    mem_residueRows hP (by omega) (by omega) hx, ?_⟩⟩
  refine List.mem_map.mpr ⟨j, List.mem_range'_1.mpr ⟨?_, ?_⟩, rfl⟩
  · rw [firstReaching_le hc]
    omega
  · have hq : j ≤ (r.base + r.steps.headD 0 * j + s - r.base) / r.steps.headD 0 := by
      rw [Nat.le_div_iff_mul_le hc, Nat.mul_comm]
      omega
    have := Nat.le_min.mpr ⟨hq, show j ≤ n - 2 by omega⟩
    omega

/-- `differBreaks` lists exactly the values after one with a row within
the read's reach that agrees modulo the period with a residue of `ds`. -/
theorem mem_differBreaks_iff {n w : ℕ} {r : BoxRead} {ds : List ℕ} (hc : 0 < r.steps.headD 0)
    {β : ℕ} : β ∈ differBreaks n w r ds ↔ ∃ j, β = j + 1 ∧ j + 2 ≤ n ∧ ∃ t < w + r.window,
      ∃ e ∈ ds, (r.base + r.steps.headD 0 * j + t) % max r.period 1 = e % max r.period 1 := by
  constructor
  · intro h
    unfold differBreaks at h
    by_cases hn : n < 2
    · simp [hn] at h
    rw [ite_eq_right_iff.mpr (fun h => absurd h (by omega))] at h
    simp only [List.mem_flatMap, List.mem_map, List.mem_range'_1] at h
    obtain ⟨e, he, ρ, hρ, j, ⟨hj1, hj2⟩, rfl⟩ := h
    have hP : 0 < max r.period 1 := by omega
    obtain ⟨hρm, hρlo, hρhi⟩ := residueRows_mod hP hρ
    have hj1' := (firstReaching_le (base := r.base) (row := ρ + 1 - (w + r.window)) hc).mp hj1
    have hcj : r.steps.headD 0 * j ≤ ρ - r.base := by
      have := (Nat.le_div_iff_mul_le hc).mp (show j ≤ (ρ - r.base) / r.steps.headD 0 by omega)
      rw [Nat.mul_comm]
      exact this
    refine ⟨j, rfl, by omega, ρ - (r.base + r.steps.headD 0 * j), by omega, e, he, ?_⟩
    rw [show r.base + r.steps.headD 0 * j + (ρ - (r.base + r.steps.headD 0 * j)) = ρ by omega]
    exact hρm
  · rintro ⟨j, rfl, hj, t, ht, e, he, hx⟩
    exact mem_differBreaks hc hj ht he hx

/-- Rows `s` and `s'` past values `u < v` of a coordinate of step `c` lie on one side of `b` where
no value from the first whose rows of reach `w` cross `b` to the first past it lies in `(u, v]`. -/
theorem breaks_side {base c b w n u v : ℕ} (hc : 0 < c) (huv : u < v) (hvn : v < n)
    (hbr : ∀ β, firstReaching base c (b + 1 - w) ≤ β → β < min (firstReaching base c b + 1) n →
      u < β → β ≤ v → False)
    {s s' : ℕ} (hs : s < w) (hs' : s' < w) :
    b ≤ base + c * u + s ↔ b ≤ base + c * v + s' := by
  have hL : ∀ i, firstReaching base c (b + 1 - w) ≤ i ↔ b + 1 - w ≤ base + c * i :=
    fun i => firstReaching_le hc
  have hR : ∀ i, firstReaching base c b ≤ i ↔ b ≤ base + c * i := fun i => firstReaching_le hc
  have hLR : firstReaching base c (b + 1 - w) ≤ firstReaching base c b := by
    rw [hL]
    have := (hR (firstReaching base c b)).mp le_rfl
    omega
  have hcuv : c * u < c * v := Nat.mul_lt_mul_of_pos_left huv hc
  by_cases hv : v < firstReaching base c (b + 1 - w)
  · have h1 : ¬ (b + 1 - w ≤ base + c * v) := fun h => by
      have := (hL v).mpr h
      omega
    constructor <;> intro <;> omega
  · by_cases hu : firstReaching base c b ≤ u
    · have h1 := (hR u).mp hu
      have h2 : c * u ≤ c * v := Nat.mul_le_mul_left c (by omega)
      constructor <;> intro <;> omega
    · exfalso
      exact hbr (max (u + 1) (firstReaching base c (b + 1 - w))) (le_max_right _ _)
        (by
          have := Nat.le_min.mpr
            ⟨show max (u + 1) (firstReaching base c (b + 1 - w)) ≤ firstReaching base c b by omega,
              show max (u + 1) (firstReaching base c (b + 1 - w)) ≤ v by omega⟩
          omega)
        (by omega) (by omega)

/-- Description of `f` by read `r` holds for its inner read on rows inside its own,
where the inner read keeps its breakpoints or none of them falls among those rows. -/
theorem Follows.inner {α : Type} {f : ℕ → α} {r : BoxRead} {lo hi : ℕ} (h : Follows f r lo hi)
    (x : ℕ) (keep : Bool) {lo' hi' : ℕ} (hlo : lo ≤ lo') (hhi : hi' ≤ hi)
    (hslab : keep = false → ∀ b ∈ r.breaks, ∀ y z, lo' ≤ y → y < hi' → lo' ≤ z → z < hi' →
      (b ≤ y ↔ b ≤ z)) :
    Follows f (r.inner x keep) lo' hi' := by
  have hside : ∀ y z, lo' ≤ y → y < hi' → lo' ≤ z → z < hi' →
      (∀ b ∈ (r.inner x keep).breaks, b ≤ y ↔ b ≤ z) → ∀ b ∈ r.breaks, b ≤ y ↔ b ≤ z := by
    intro y z hy hy' hz hz' hs b hb
    cases keep with
    | true => exact hs b (by simpa [BoxRead.inner] using hb)
    | false => exact hslab rfl b hb y z hy hy' hz hz'
  refine ⟨fun y z hy hy' hz hz' hs hm => h.1 y z (by omega) (by omega) (by omega) (by omega)
    (hside y z hy hy' hz hz' hs) hm, ?_⟩
  intro k ds hds y hy hyk hs hm
  simp only [BoxRead.inner] at hds hyk hs hm ⊢
  split at hds
  · rw [List.getD_eq_getElem?_getD, List.getElem?_tail, ← List.getD_eq_getElem?_getD] at hds
    have hk : r.steps.tail.getD k 0 = r.steps.getD (k + 1) 0 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_tail, ← List.getD_eq_getElem?_getD]
    rw [hk] at hyk hs ⊢
    exact h.2 (k + 1) ds hds y (by omega) (by omega)
      (hside y (y + r.steps.getD (k + 1) 0) hy (by omega) (by omega) hyk
        (by simpa [BoxRead.inner] using hs)) hm
  · exfalso
    have hnone : ∀ (l : List (Option (List ℕ))) (k : ℕ),
        (l.map fun _ => (none : Option (List ℕ))).getD k none = none := by
      intro l k
      rw [List.getD_eq_getElem?_getD, List.getElem?_map]
      cases l[k]? <;> rfl
    rw [hnone] at hds
    exact absurd hds (by simp)

/-- Read that breaks a coordinate between neighbors names residues for it and moves on it. -/
theorem compares_some {n w : ℕ} {r : BoxRead} {ds : List ℕ} (h : r.compares n w = some ds) :
    r.differs.getD 0 none = some ds ∧ r.steps.headD 0 ≠ 0 := by
  unfold BoxRead.compares at h
  rcases hd : r.differs with _ | ⟨d, ds'⟩
  · simp [hd] at h
  · simp only [hd, List.headD_cons] at h
    cases d with
    | none => simp at h
    | some e =>
      simp only at h
      split at h
      · rename_i hcond
        simp only [Option.some.injEq] at h
        subst h
        exact ⟨rfl, hcond.1⟩
      · simp at h

/-- No break of a `cut` falls after one value of a class and at or before another. -/
theorem no_break_between {n L : ℕ} {brks : List ℕ} {Q : Progression} (hQ : Q ∈ cut n L brks)
    {u v : ℕ} (hu : u ∈ List.range' Q.first Q.count Q.step)
    (hv : v ∈ List.range' Q.first Q.count Q.step) {β : ℕ} (hβ : β ∈ brks) (huβ : u < β)
    (hβv : β ≤ v) : False := by
  have := (cut_class hQ hu hv).1 β hβ
  omega

/-- Every column a read covers takes one value on each row of its window at the points of each
box of `cutBox`, wherever the read describes the column (`Follows`) on rows from its base. -/
theorem cutBox_follows {α : Type} : ∀ (ns : List ℕ) (reads : List BoxRead) (B : List Progression),
    B ∈ cutBox ns reads → ∀ x ∈ points B, ∀ y ∈ points B, ∀ r ∈ reads, ∀ (f : ℕ → α)
      (lo hi : ℕ), Follows f r lo hi → lo ≤ r.base → ∀ off < r.window, r.eval x + off < hi →
        r.eval y + off < hi → f (r.eval x + off) = f (r.eval y + off)
  | [], reads, B, hB, x, hx, y, hy, r, _, f, lo, hi, _, _, off, _, _, _ => by
    simp only [cutBox, List.mem_singleton] at hB
    subst hB
    simp only [points, List.mem_singleton] at hx hy
    subst hx hy
    rfl
  | n :: ns, reads, B, hB, x, hx, y, hy, r, hr, f, lo, hi, hf, hlo, off, hoff, hxh, hyh => by
    simp only [cutBox, List.mem_flatMap, List.mem_map] at hB
    obtain ⟨Q, hQ, B', hB', rfl⟩ := hB
    simp only [points, List.mem_flatMap, List.mem_map] at hx hy
    obtain ⟨i, hiQ, x', hx', rfl⟩ := hx
    obtain ⟨i', hiQ', y', hy', rfl⟩ := hy
    rw [eval_cons] at hxh hyh
    rw [eval_cons, eval_cons]
    set c := r.steps.headD 0 with hc_def
    set w := width r.steps.tail ns with hw_def
    set brks := reads.flatMap fun r => r.pieceBreaks n (width r.steps.tail ns) with hbrks
    have hreach : ∀ β ∈ reachBreaks n w r, β ∈ brks := fun β hβ =>
      List.mem_flatMap.mpr ⟨r, hr, List.mem_append_left _ hβ⟩
    have hx'w := sum_le_width ns r.steps.tail x' (mem_of_cutBox hB' hx')
    have hy'w := sum_le_width ns r.steps.tail y' (mem_of_cutBox hB' hy')
    have hcount : 0 < Q.count := by
      obtain ⟨t, ht, -⟩ := List.mem_range'.mp hiQ
      omega
    have hfirst : Q.first ∈ List.range' Q.first Q.count Q.step :=
      List.mem_range'.mpr ⟨0, hcount, by simp⟩
    have hQge : ∀ k ∈ List.range' Q.first Q.count Q.step, Q.first ≤ k := by
      intro k hk
      obtain ⟨t, -, rfl⟩ := List.mem_range'.mp hk
      omega
    have hside : 0 < c → ∀ u v, u < v → v < n → (∀ β ∈ brks, u < β → β ≤ v → False) →
        ∀ b ∈ r.breaks, ∀ s s', s < w + r.window → s' < w + r.window →
          (b ≤ r.base + c * u + s ↔ b ≤ r.base + c * v + s') := by
      intro hcpos u v huv hvn hnb b hb s s' hs hs'
      exact breaks_side hcpos huv hvn (fun β h1 h2 h3 h4 =>
        hnb β (hreach β (mem_reachBreaks hcpos hb (by omega) h1 h2)) h3 h4) hs hs'
    have hA : ∀ k ∈ List.range' Q.first Q.count Q.step, ∀ s < w + r.window,
        r.base + c * k + s < hi → f (r.base + c * k + s) = f (r.base + c * Q.first + s) := by
      intro k hk s hs hkh
      by_cases hc0 : c = 0
      · simp [hc0]
      have hcpos : 0 < c := Nat.pos_of_ne_zero hc0
      have hkn := mem_of_cut hQ hk
      cases hcmp : r.compares n w with
      | some ds =>
        obtain ⟨hds, -⟩ := compares_some hcmp
        have hdiff : ∀ β ∈ differBreaks n w r ds, β ∈ brks := fun β hβ =>
          List.mem_flatMap.mpr ⟨r, hr, by
            show β ∈ reachBreaks n w r ++ ((r.compares n w).map (differBreaks n w r)).getD []
            rw [hcmp]
            exact List.mem_append_right _ hβ⟩
        have key : ∀ j, Q.first ≤ j → j ≤ k →
            f (r.base + c * j + s) = f (r.base + c * Q.first + s) := by
          intro j hj1 hj2
          induction j, hj1 using Nat.le_induction with
          | base => rfl
          | succ j hj ih =>
            rw [← ih (by omega)]
            have hnb : ∀ β ∈ brks, j < β → β ≤ j + 1 → False := fun β hβ h1 h2 =>
              no_break_between hQ hfirst hk hβ (by omega) (by omega)
            have hcj : c * (j + 1) ≤ c * k := Nat.mul_le_mul_left c hj2
            have h2 := hf.2 0 ds hds (r.base + c * j + s) (by omega) (by
              rw [← List.headD_eq_getD, ← hc_def]
              rw [Nat.mul_succ] at hcj
              omega) (by
              intro b hb
              rw [← List.headD_eq_getD, ← hc_def,
                show r.base + c * j + s + c = r.base + c * (j + 1) + s by ring]
              exact hside hcpos j (j + 1) (by omega) (by omega) hnb b hb s s hs hs) (by
              intro hm
              exact hnb (j + 1) (hdiff _ (mem_differBreaks hcpos (by omega) hs hm
                (Nat.mod_mod _ _).symm)) (by omega)
                le_rfl)
            rw [← List.headD_eq_getD, ← hc_def,
              show r.base + c * j + s + c = r.base + c * (j + 1) + s by ring] at h2
            exact h2.symm
        exact key k (hQge k hk) le_rfl
      | none =>
        by_cases hkf : k = Q.first
        · rw [hkf]
        have hlt : Q.first < k := lt_of_le_of_ne (hQge k hk) (Ne.symm hkf)
        have hcyc : r.pieceCycle n w = cycle c r.period := by
          unfold BoxRead.pieceCycle
          rw [hcmp]
          rfl
        have hdvd : cycle c r.period ∣
            reads.foldl (fun m r => Nat.lcm m (r.pieceCycle n (width r.steps.tail ns))) 1 := by
          have := (dvd_foldl_lcm (fun r : BoxRead => r.pieceCycle n (width r.steps.tail ns))
            reads 1).2 r hr
          rwa [show r.pieceCycle n (width r.steps.tail ns) = cycle c r.period from hcyc] at this
        have hLpos := foldl_lcm_pos (fun r : BoxRead => r.pieceCycle n (width r.steps.tail ns))
          (fun r => pieceCycle_pos r _ _) reads 1 Nat.one_pos
        have hmod := (cut_class hQ hk hfirst).2
        rw [show max (reads.foldl (fun m r => Nat.lcm m (r.pieceCycle n (width r.steps.tail ns)))
          1) 1 = reads.foldl (fun m r => Nat.lcm m (r.pieceCycle n (width r.steps.tail ns))) 1
          by omega] at hmod
        have hcy : k % cycle c r.period = Q.first % cycle c r.period := by
          rw [← Nat.mod_mod_of_dvd k hdvd, ← Nat.mod_mod_of_dvd Q.first hdvd, hmod]
        refine hf.1 _ _ (by omega) hkh (by omega) (by
          have : c * Q.first ≤ c * k := Nat.mul_le_mul_left c (le_of_lt hlt)
          omega) (fun b hb => (hside hcpos Q.first k hlt hkn (fun β hβ h1 h2 =>
            no_break_between hQ hfirst hk hβ h1 h2) b hb s s hs hs).symm) ?_
        have := cycle_mod (a := r.base + s) (s := c) (P := max r.period 1) hcy
        rw [show r.base + c * k + s = r.base + s + k * c by ring,
          show r.base + c * Q.first + s = r.base + s + Q.first * c by ring]
        exact this
    set keep := (Q.count == 1 || c == 0) with hkeep
    have hr' : r.inner Q.first keep ∈
        reads.map (fun r => r.inner Q.first (Q.count == 1 || r.steps.headD 0 == 0)) :=
      List.mem_map_of_mem hr
    have hf' : Follows f (r.inner Q.first keep) (r.base + c * Q.first)
        (if keep then hi else min hi (r.base + c * Q.first + w + r.window)) := by
      refine hf.inner Q.first keep (by omega) (by split <;> omega) ?_
      intro hk b hb y z hy hy' hz hz'
      rw [ite_eq_right_of_eq_false _ _ (by simp [hk])] at hy' hz'
      have hk' : ¬ (Q.count = 1 ∨ c = 0) := by
        simpa [hkeep, Bool.or_eq_false_iff] using hk
      have hstep : 0 < Q.step := by
        rw [step_between _ Q hQ]
        omega
      have hsecond : Q.first + Q.step ∈ List.range' Q.first Q.count Q.step :=
        List.mem_range'.mpr ⟨1, by omega, by simp⟩
      have hnb : ∀ β ∈ brks, Q.first < β → β ≤ Q.first + Q.step → False :=
        fun β hβ h1 h2 => no_break_between hQ hfirst hsecond hβ h1 h2
      have h1 := hside (by omega) Q.first (Q.first + Q.step) (by omega)
        (mem_of_cut hQ hsecond) hnb b hb (y - (r.base + c * Q.first)) 0 (by omega) (by omega)
      have h2 := hside (by omega) Q.first (Q.first + Q.step) (by omega)
        (mem_of_cut hQ hsecond) hnb b hb (z - (r.base + c * Q.first)) 0 (by omega) (by omega)
      rw [show r.base + c * Q.first + (y - (r.base + c * Q.first)) = y by omega] at h1
      rw [show r.base + c * Q.first + (z - (r.base + c * Q.first)) = z by omega] at h2
      exact h1.trans h2.symm
    have hcf : c * Q.first ≤ c * i := Nat.mul_le_mul_left c (hQge i hiQ)
    have hcf' : c * Q.first ≤ c * i' := Nat.mul_le_mul_left c (hQge i' hiQ')
    have hIH := cutBox_follows ns _ B' hB' x' hx' y' hy' _ hr' f _ _ hf' le_rfl off hoff
      (by rw [inner_eval, ← hc_def]; split <;> [omega; exact Nat.lt_min.mpr ⟨by omega, by omega⟩])
      (by rw [inner_eval, ← hc_def]; split <;> [omega; exact Nat.lt_min.mpr ⟨by omega, by omega⟩])
    rw [inner_eval, inner_eval, ← hc_def] at hIH
    have hx1 := hA i hiQ ((List.zipWith (· * ·) r.steps.tail x').sum + off) (by omega) (by omega)
    have hy1 := hA i' hiQ' ((List.zipWith (· * ·) r.steps.tail y').sum + off) (by omega) (by omega)
    rw [← Nat.add_assoc, ← Nat.add_assoc] at hx1 hy1
    rw [hx1, hy1]
    exact hIH

/-- List whose every entry is `none` reads `none` at every index. -/
theorem getD_none_of_all {l : List (Option (List ℕ))} (h : ∀ d ∈ l, d = none) (k : ℕ) :
    l.getD k none = none := by
  rw [List.getD_eq_getElem?_getD]
  cases hk : l[k]? with
  | none => rfl
  | some d => exact h d (List.mem_of_getElem? hk)

/-- On each box of `cutBox`, a read of positive window lies on one side of each of its
breakpoints at every point, and agrees modulo its period where it never compares neighbors. -/
theorem cutBox_value {ns : List ℕ} {reads : List BoxRead} {B : List Progression}
    (hB : B ∈ cutBox ns reads) {x y : List ℕ} (hx : x ∈ points B) (hy : y ∈ points B)
    {r : BoxRead} (hr : r ∈ reads) (hw : 0 < r.window) :
    (∀ b ∈ r.breaks, b ≤ r.eval x ↔ b ≤ r.eval y) ∧
      ((∀ d ∈ r.differs, d = none) →
        r.eval x % max r.period 1 = r.eval y % max r.period 1) := by
  refine ⟨fun b hb => ?_, fun hnone => ?_⟩
  · have h := cutBox_follows _ reads B hB x hx y hy r hr (fun v => decide (b ≤ v)) 0
      (r.eval x + r.eval y + 1)
      ⟨fun u v _ _ _ _ hs _ => by simp only [hs b hb], fun _ _ _ u _ _ hs _ => by
        simp only [hs b hb]⟩ (Nat.zero_le _) 0 hw (by omega) (by omega)
    simpa using h
  · exact cutBox_follows _ reads B hB x hx y hy r hr (fun v => v % max r.period 1) 0
      (r.eval x + r.eval y + 1) ⟨fun _ _ _ _ _ _ _ hm => hm, fun k ds hds => by
        rw [getD_none_of_all hnone k] at hds
        cases hds⟩ (Nat.zero_le _) 0 hw (by omega) (by omega)

/-- Every column stable on the breakpoints and period of a read that never
compares neighbors takes one value on the points of each box of `cutBox`. -/
theorem cutBox_stable {α : Type} {ns : List ℕ} {reads : List BoxRead} {r : BoxRead}
    (hr : r ∈ reads) (hw : 0 < r.window) (hd : ∀ d ∈ r.differs, d = none) (hpos : 0 < r.period)
    {f : ℕ → α} (hf : Stable f r.breaks.toList r.period) {B : List Progression}
    (hB : B ∈ cutBox ns reads) {x y : List ℕ} (hx : x ∈ points B) (hy : y ∈ points B) :
    f (r.eval x) = f (r.eval y) := by
  obtain ⟨hside, hmod⟩ := cutBox_value hB hx hy hr hw
  have := hmod hd
  rw [show max r.period 1 = r.period by omega] at this
  exact hf _ _ (fun b hb => hside b (Array.mem_def.mpr hb)) this

end Boxes

section Counting

theorem pointAt_cons (Q : Progression) (C : List Progression) (i : ℕ) (t : List ℕ) :
    pointAt (Q :: C) (i :: t) = (Q.first + i * Q.step) :: pointAt C t := rfl

theorem mul_step_lt {u t s : ℕ} (h : u < t) : u * s + s ≤ t * s := by
  have := Nat.mul_le_mul_right s (show u + 1 ≤ t by omega)
  rw [Nat.add_mul, Nat.one_mul] at this
  exact this

theorem contains_iff {Q : Progression} (hs : 0 < Q.step) {v : ℕ} :
    Q.contains v = true ↔ ∃ t < Q.count, v = Q.first + t * Q.step := by
  unfold Progression.contains
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
  constructor
  · rintro ⟨⟨hle, hmod⟩, hlt⟩
    refine ⟨(v - Q.first) / Q.step, hlt, ?_⟩
    have := Nat.div_add_mod (v - Q.first) Q.step
    rw [hmod, Nat.add_zero, Nat.mul_comm] at this
    omega
  · rintro ⟨t, ht, rfl⟩
    refine ⟨⟨by omega, ?_⟩, ?_⟩
    · rw [Nat.add_sub_cancel_left, Nat.mul_mod_left]
    · rw [Nat.add_sub_cancel_left, Nat.mul_div_cancel _ hs]
      exact ht

theorem below_eq_of {Q : Progression} (hs : 0 < Q.step) {v k : ℕ} (hk : k ≤ Q.count)
    (hlt : ∀ u < k, Q.first + u * Q.step < v) (hge : k < Q.count → v ≤ Q.first + k * Q.step) :
    below Q v = k := by
  unfold below
  by_cases hv : v ≤ Q.first
  · rw [ite_eq_left hv]
    by_contra hne
    have := hlt 0 (by omega)
    omega
  · rw [ite_eq_right hv]
    have hup : k ≤ (v - Q.first + Q.step - 1) / Q.step := by
      rcases Nat.eq_zero_or_pos k with rfl | hkpos
      · exact Nat.zero_le _
      · have := hlt (k - 1) (by omega)
        have h2 := (lt_ceil (i := k - 1) (m := v - Q.first) hs).mpr (by omega)
        omega
    by_cases hkc : k < Q.count
    · have hle := hge hkc
      have h3 : ¬ k < (v - Q.first + Q.step - 1) / Q.step := by
        rw [lt_ceil hs]
        omega
      omega
    · omega

theorem below_self {Q : Progression} (hs : 0 < Q.step) {t : ℕ} (ht : t < Q.count) :
    below Q (Q.first + t * Q.step) = t :=
  below_eq_of hs (Nat.le_of_lt ht) (fun u hu => by have := mul_step_lt (s := Q.step) hu; omega)
    (fun _ => Nat.le_refl _)

theorem contains_self {Q : Progression} (hs : 0 < Q.step) {t : ℕ} (ht : t < Q.count) :
    Q.contains (Q.first + t * Q.step) = true :=
  (contains_iff hs).mpr ⟨t, ht, rfl⟩

theorem contains_iff_mem {Q : Progression} {v : ℕ} :
    Q.contains v = true ↔ v ∈ List.range' Q.first Q.count Q.step := by
  rw [List.mem_range']
  rcases Nat.eq_zero_or_pos Q.step with h0 | hs
  · unfold Progression.contains
    rw [h0]
    simp only [Nat.mod_zero, Nat.div_zero, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
      Nat.zero_mul, Nat.add_zero]
    constructor
    · rintro ⟨⟨hle, hz⟩, hc⟩
      exact ⟨0, hc, by omega⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨⟨le_refl _, Nat.sub_self _⟩, by omega⟩
  · rw [contains_iff hs]
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ⟨t, ht, by ring⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨i, hi, by ring⟩

theorem mem_range'_one {P : Progression} (hP : P.count = 1 ∨ P.step = 0) {v : ℕ} :
    v ∈ List.range' P.first P.count P.step ↔ v = P.first ∧ 0 < P.count := by
  rw [List.mem_range']
  constructor
  · rintro ⟨i, hi, rfl⟩
    rcases hP with h1 | h0
    · obtain rfl : i = 0 := by omega
      exact ⟨by simp, hi⟩
    · exact ⟨by simp [h0], by omega⟩
  · rintro ⟨rfl, hc⟩
    exact ⟨0, hc, by simp⟩

theorem mem_range'_modEq {P : Progression} {v : ℕ} (h : v ∈ List.range' P.first P.count P.step) :
    v ≡ P.first [MOD P.step] ∧ P.first ≤ v ∧ v ≤ P.first + (P.count - 1) * P.step := by
  obtain ⟨i, hi, rfl⟩ := List.mem_range'.mp h
  refine ⟨Nat.add_mul_mod_self_left _ _ _, by omega, ?_⟩
  have : P.step * i ≤ P.step * (P.count - 1) := Nat.mul_le_mul_left _ (by omega)
  rw [Nat.mul_comm (P.count - 1)]
  omega

theorem mem_range'_of_modEq {P : Progression} {v : ℕ}
    (hm : v ≡ P.first [MOD P.step]) (hlo : P.first ≤ v)
    (hhi : v ≤ P.first + (P.count - 1) * P.step) (hc : 0 < P.count) :
    v ∈ List.range' P.first P.count P.step := by
  rw [List.mem_range']
  have hdvd : P.step ∣ v - P.first := (Nat.modEq_iff_dvd' hlo).mp hm.symm
  refine ⟨(v - P.first) / P.step, ?_, ?_⟩
  · have : (v - P.first) / P.step ≤ P.count - 1 :=
      Nat.div_le_of_le_mul (by rw [Nat.mul_comm]; omega)
    omega
  · rw [Nat.mul_div_cancel' hdvd]
    omega

/-- `inter` holds exactly the indices progressions `Q` and `R` share. -/
theorem mem_inter {Q R : Progression} {v : ℕ} :
    (∃ I, Q.inter R = some I ∧ v ∈ List.range' I.first I.count I.step) ↔
      v ∈ List.range' Q.first Q.count Q.step ∧ v ∈ List.range' R.first R.count R.step := by
  unfold Progression.inter
  by_cases h0 : Q.count = 0 ∨ R.count = 0
  · simp only [h0, ↓reduceIte, reduceCtorEq, false_and, exists_false, false_iff, not_and]
    intro hv
    rcases h0 with h0 | h0
    · simp [h0] at hv
    · simp [h0]
  simp only [h0, ↓reduceIte]
  by_cases h1 : Q.count = 1 ∨ Q.step = 0
  · simp only [h1, ↓reduceIte]
    by_cases hR : R.contains Q.first = true
    · simp only [hR, ↓reduceIte, Option.some.injEq, exists_eq_left', List.range'_one,
        List.mem_singleton, mem_range'_one h1]
      rw [contains_iff_mem] at hR
      constructor
      · rintro rfl
        exact ⟨⟨rfl, by omega⟩, hR⟩
      · rintro ⟨⟨rfl, -⟩, -⟩
        rfl
    · simp only [hR, Bool.false_eq_true, ↓reduceIte, reduceCtorEq, false_and, exists_false,
        false_iff, not_and]
      rw [contains_iff_mem] at hR
      intro hQ hR'
      obtain ⟨rfl, -⟩ := (mem_range'_one h1).mp hQ
      exact hR hR'
  simp only [h1, ↓reduceIte]
  by_cases h2 : R.count = 1 ∨ R.step = 0
  · simp only [h2, ↓reduceIte]
    by_cases hQ : Q.contains R.first = true
    · simp only [hQ, ↓reduceIte, Option.some.injEq, exists_eq_left', List.range'_one,
        List.mem_singleton, mem_range'_one h2]
      rw [contains_iff_mem] at hQ
      constructor
      · rintro rfl
        exact ⟨hQ, rfl, by omega⟩
      · rintro ⟨-, rfl, -⟩
        rfl
    · simp only [hQ, Bool.false_eq_true, ↓reduceIte, reduceCtorEq, false_and, exists_false,
        false_iff, not_and]
      rw [contains_iff_mem] at hQ
      intro hQ' hR'
      obtain ⟨rfl, -⟩ := (mem_range'_one h2).mp hR'
      exact hQ hQ'
  simp only [h2, ↓reduceIte]
  have hs : 0 < Q.step := by omega
  have ht : 0 < R.step := by omega
  by_cases h3 : Q.first ≡ R.first [MOD Nat.gcd Q.step R.step]
  · simp only [h3, ↓reduceDIte]
    have hkx := (Nat.chineseRemainder' h3).2
    generalize (Nat.chineseRemainder' h3).1 = k at hkx ⊢
    have hl : 0 < Nat.lcm Q.step R.step := Nat.lcm_pos hs ht
    have hQl := Nat.dvd_lcm_left Q.step R.step
    have hRl := Nat.dvd_lcm_right Q.step R.step
    generalize hldef : Nat.lcm Q.step R.step = l at hl hQl hRl ⊢
    generalize hlo : max Q.first R.first = lo
    generalize hx : lo + (k % l + l - lo % l) % l = x
    generalize hhi : min (Q.first + (Q.count - 1) * Q.step)
      (R.first + (R.count - 1) * R.step) = hi
    have hxk : x ≡ k [MOD l] := by
      show x % l = k % l
      have hdm := Nat.div_add_mod lo l
      have hr := Nat.mod_lt lo hl
      have hk := Nat.mod_lt k hl
      rw [← hx, Nat.add_mod_mod, show lo + (k % l + l - lo % l) = k % l + l * (lo / l + 1) by
        rw [Nat.mul_add, Nat.mul_one]
        omega, Nat.add_mul_mod_self_left, Nat.mod_mod]
    have hxQ : x ≡ Q.first [MOD Q.step] := (hxk.of_dvd hQl).trans hkx.1
    have hxR : x ≡ R.first [MOD R.step] := (hxk.of_dvd hRl).trans hkx.2
    have hxlo : lo ≤ x ∧ x < lo + l := by
      have := Nat.mod_lt (k % l + l - lo % l) hl
      omega
    have hboth : v ∈ List.range' Q.first Q.count Q.step ∧
        v ∈ List.range' R.first R.count R.step ↔ v ≡ x [MOD l] ∧ x ≤ v ∧ v ≤ hi := by
      constructor
      · rintro ⟨hvQ, hvR⟩
        obtain ⟨hmQ, hloQ, hhiQ⟩ := mem_range'_modEq hvQ
        obtain ⟨hmR, hloR, hhiR⟩ := mem_range'_modEq hvR
        have hvk : v ≡ k [MOD l] := by
          have := Nat.modEq_and_modEq_iff_modEq_lcm.mp
            ⟨hmQ.trans hkx.1.symm, hmR.trans hkx.2.symm⟩
          rwa [hldef] at this
        have hxv : x ≤ v := by
          by_contra hlt
          have hmod : (x - v) % l = 0 := Nat.sub_mod_eq_zero_of_mod_eq (hxk.trans hvk.symm)
          have : x - v < l := by omega
          rw [Nat.mod_eq_of_lt this] at hmod
          omega
        exact ⟨hvk.trans hxk.symm, hxv, by omega⟩
      · rintro ⟨hvx, hxv, hvhi⟩
        exact ⟨mem_range'_of_modEq ((hvx.of_dvd hQl).trans hxQ) (by omega) (by omega) (by omega),
          mem_range'_of_modEq ((hvx.of_dvd hRl).trans hxR) (by omega) (by omega) (by omega)⟩
    rw [hboth]
    by_cases hxhi : x ≤ hi
    · simp only [hxhi, ↓reduceIte, Option.some.injEq, exists_eq_left']
      have hq := Nat.div_mul_le_self (hi - x) l
      constructor
      · intro hv
        obtain ⟨hm, hxv, hvhi⟩ := mem_range'_modEq (P := ⟨x, l, (hi - x) / l + 1⟩) hv
        dsimp only at hm hxv hvhi
        rw [Nat.add_sub_cancel] at hvhi
        exact ⟨hm, hxv, by omega⟩
      · rintro ⟨hm, hxv, hvhi⟩
        obtain ⟨m, hm'⟩ := (Nat.modEq_iff_dvd' hxv).mp hm.symm
        have hml : m ≤ (hi - x) / l := (Nat.le_div_iff_mul_le hl).mpr (by
          rw [Nat.mul_comm]
          omega)
        have := Nat.mul_le_mul_left l hml
        refine mem_range'_of_modEq (P := ⟨x, l, (hi - x) / l + 1⟩) hm hxv ?_ (Nat.succ_pos _)
        dsimp only
        rw [Nat.add_sub_cancel, Nat.mul_comm ((hi - x) / l)]
        omega
    · simp only [hxhi, ↓reduceIte, reduceCtorEq, false_and, exists_false, false_iff, not_and]
      intro hvx hxv hvhi
      omega
  · simp only [h3, ↓reduceDIte, reduceCtorEq, false_and, exists_false, false_iff, not_and]
    intro hvQ hvR
    apply h3
    have hQ := (mem_range'_modEq hvQ).1.of_dvd (Nat.gcd_dvd_left Q.step R.step)
    have hR := (mem_range'_modEq hvR).1.of_dvd (Nat.gcd_dvd_right Q.step R.step)
    exact hQ.symm.trans hR

theorem mem_residues_iff {s lo hi : ℕ} {P : Progression} :
    P ∈ residues s lo hi ↔
      ∃ ρ, ρ < min s (hi - lo) ∧ P = ⟨lo + ρ, s, (hi - lo - ρ + s - 1) / s⟩ := by
  simp only [residues, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨ρ, hρ, rfl⟩
    exact ⟨ρ, hρ, rfl⟩
  · rintro ⟨ρ, hρ, rfl⟩
    exact ⟨ρ, hρ, rfl⟩

theorem mem_between_iff {s : ℕ} : ∀ (bs : List ℕ) {lo hi : ℕ} {P : Progression},
    P ∈ between s lo bs hi ↔ ∃ l h, (l, h) ∈ (lo :: bs).zip (bs ++ [hi]) ∧
      ∃ ρ, ρ < min s (h - l) ∧ P = ⟨l + ρ, s, (h - l - ρ + s - 1) / s⟩
  | [], lo, hi, P => by
    simp only [between, mem_residues_iff, List.nil_append, List.zip_cons_cons, List.zip_nil_left,
      List.mem_singleton, Prod.mk.injEq]
    constructor
    · intro h
      exact ⟨lo, hi, ⟨rfl, rfl⟩, h⟩
    · rintro ⟨l, h, ⟨rfl, rfl⟩, hres⟩
      exact hres
  | b :: bs, lo, hi, P => by
    rw [between, List.mem_append, mem_residues_iff, mem_between_iff bs]
    simp only [List.cons_append, List.zip_cons_cons, List.mem_cons, Prod.mk.injEq]
    constructor
    · rintro (h | ⟨l, h, hlh, hres⟩)
      · exact ⟨lo, b, .inl ⟨rfl, rfl⟩, h⟩
      · exact ⟨l, h, .inr hlh, hres⟩
    · rintro ⟨l, h, (⟨rfl, rfl⟩ | hlh), hres⟩
      · exact .inl hres
      · exact .inr ⟨l, h, hlh, hres⟩

theorem intervals_ordered : ∀ (bs : List ℕ) {lo hi : ℕ}, List.Pairwise (· ≤ ·) (lo :: bs) →
    (∀ b ∈ bs, b ≤ hi) →
      List.Pairwise (fun i j : ℕ × ℕ => i.2 ≤ j.1) ((lo :: bs).zip (bs ++ [hi]))
  | [], _, _, _, _ => by simp
  | b :: bs, lo, hi, hsort, hbound => by
    simp only [List.cons_append, List.zip_cons_cons]
    have hsort' := List.Pairwise.of_cons hsort
    refine List.Pairwise.cons ?_ (intervals_ordered bs hsort'
      (fun c hc => hbound c (List.mem_cons_of_mem b hc)))
    rintro ⟨j₁, j₂⟩ hj
    have hj₁ := (List.of_mem_zip hj).1
    rcases List.mem_cons.mp hj₁ with rfl | hj₁
    · exact Nat.le_refl _
    · exact List.rel_of_pairwise_cons hsort' hj₁

theorem pairwise_trichotomy {α : Type} {R : α → α → Prop} : ∀ {l : List α}, List.Pairwise R l →
    ∀ {a b : α}, a ∈ l → b ∈ l → a = b ∨ R a b ∨ R b a
  | [], _, _, _, ha, _ => by cases ha
  | x :: l, h, a, b, ha, hb => by
    rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
    · exact .inl rfl
    · exact .inr (.inl (List.rel_of_pairwise_cons h hb'))
    · exact .inr (.inr (List.rel_of_pairwise_cons h ha'))
    · exact pairwise_trichotomy (List.Pairwise.of_cons h) ha' hb'

/-- Two residue classes of intervals that are one or lie apart are one class, or the second
counts its indices below each index of the first affinely and holds none of them. -/
theorem piece_align {s : ℕ} (hs : 0 < s) {l₁ h₁ ρ₁ l₂ h₂ ρ₂ : ℕ}
    (hρ₁ : ρ₁ < min s (h₁ - l₁)) (hρ₂ : ρ₂ < min s (h₂ - l₂))
    (hI : (l₁ = l₂ ∧ h₁ = h₂) ∨ h₁ ≤ l₂ ∨ h₂ ≤ l₁) :
    (l₁ = l₂ ∧ h₁ = h₂ ∧ ρ₁ = ρ₂) ∨ ∃ a m, ∀ t < (h₁ - l₁ - ρ₁ + s - 1) / s,
      below ⟨l₂ + ρ₂, s, (h₂ - l₂ - ρ₂ + s - 1) / s⟩ (l₁ + ρ₁ + t * s) = a + m * t ∧
      (⟨l₂ + ρ₂, s, (h₂ - l₂ - ρ₂ + s - 1) / s⟩ : Progression).contains (l₁ + ρ₁ + t * s) =
        false := by
  rcases hI with ⟨rfl, rfl⟩ | hlt | hgt
  · by_cases hρ : ρ₁ = ρ₂
    · exact .inl ⟨rfl, rfl, hρ⟩
    · right
      have hnot : ∀ t, (⟨l₁ + ρ₂, s, (h₁ - l₁ - ρ₂ + s - 1) / s⟩ : Progression).contains
          (l₁ + ρ₁ + t * s) = false := by
        intro t
        rw [Bool.eq_false_iff]
        intro hc
        obtain ⟨u, -, heq⟩ := (contains_iff hs).mp hc
        have h1 : (ρ₁ + t * s) % s = (ρ₂ + u * s) % s := by
          simp only at heq
          congr 1
          omega
        rw [Nat.add_mul_mod_self_right, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega),
          Nat.mod_eq_of_lt (by omega)] at h1
        exact hρ h1
      by_cases h21 : ρ₂ < ρ₁
      · refine ⟨1, 1, fun t ht => ⟨?_, hnot t⟩⟩
        have hts := (lt_ceil hs).mp ht
        rw [show 1 + 1 * t = t + 1 by omega]
        refine below_eq_of hs ?_ (fun u hu => ?_) (fun _ => ?_)
        · show t + 1 ≤ (h₁ - l₁ - ρ₂ + s - 1) / s
          rw [Nat.le_div_iff_mul_le hs, Nat.add_mul, Nat.one_mul]
          omega
        · show l₁ + ρ₂ + u * s < l₁ + ρ₁ + t * s
          have := Nat.mul_le_mul_right s (show u ≤ t by omega)
          omega
        · show l₁ + ρ₁ + t * s ≤ l₁ + ρ₂ + (t + 1) * s
          rw [Nat.add_mul, Nat.one_mul]
          omega
      · refine ⟨0, 1, fun t ht => ⟨?_, hnot t⟩⟩
        have hts := (lt_ceil hs).mp ht
        rw [show 0 + 1 * t = t by omega]
        refine below_eq_of hs ?_ (fun u hu => ?_) (fun _ => ?_)
        · show t ≤ (h₁ - l₁ - ρ₂ + s - 1) / s
          rw [Nat.le_div_iff_mul_le hs]
          omega
        · show l₁ + ρ₂ + u * s < l₁ + ρ₁ + t * s
          have := mul_step_lt (s := s) hu
          omega
        · show l₁ + ρ₁ + t * s ≤ l₁ + ρ₂ + t * s
          omega
  · right
    refine ⟨0, 0, fun t ht => ⟨?_, ?_⟩⟩
    · have hts := (lt_ceil hs).mp ht
      rw [show 0 + 0 * t = 0 by omega]
      refine below_eq_of hs (Nat.zero_le _) (fun u hu => absurd hu (by omega)) (fun _ => ?_)
      show l₁ + ρ₁ + t * s ≤ l₂ + ρ₂ + 0 * s
      omega
    · have hts := (lt_ceil hs).mp ht
      rw [Bool.eq_false_iff]
      intro hc
      obtain ⟨u, -, heq⟩ := (contains_iff hs).mp hc
      simp only at heq
      omega
  · right
    refine ⟨(h₂ - l₂ - ρ₂ + s - 1) / s, 0, fun t ht => ⟨?_, ?_⟩⟩
    · rw [show (h₂ - l₂ - ρ₂ + s - 1) / s + 0 * t = (h₂ - l₂ - ρ₂ + s - 1) / s by omega]
      refine below_eq_of hs (Nat.le_refl _) (fun u hu => ?_) (fun h => absurd h (Nat.lt_irrefl _))
      have := (lt_ceil hs).mp hu
      show l₂ + ρ₂ + u * s < l₁ + ρ₁ + t * s
      omega
    · rw [Bool.eq_false_iff]
      intro hc
      obtain ⟨u, hu, heq⟩ := (contains_iff hs).mp hc
      have := (lt_ceil hs).mp hu
      simp only at heq hu
      omega

/-- Two pieces of one `cut` are one piece, or the second counts its
indices below each index of the first affinely and holds none of them. -/
theorem cut_align {n L : ℕ} {brks : List ℕ} {P₁ P₂ : Progression} (h₁ : P₁ ∈ cut n L brks)
    (h₂ : P₂ ∈ cut n L brks) :
    P₁ = P₂ ∨ ∃ a m, ∀ t < P₁.count, below P₂ (P₁.first + t * P₁.step) = a + m * t ∧
      P₂.contains (P₁.first + t * P₁.step) = false := by
  have hs : 0 < max L 1 := by omega
  have hord := intervals_ordered _ (cut_sorted n brks) (cut_bound n brks)
  unfold cut at h₁ h₂
  rw [mem_between_iff] at h₁ h₂
  obtain ⟨l₁, k₁, hI₁, ρ₁, hρ₁, rfl⟩ := h₁
  obtain ⟨l₂, k₂, hI₂, ρ₂, hρ₂, rfl⟩ := h₂
  have hI : (l₁ = l₂ ∧ k₁ = k₂) ∨ k₁ ≤ l₂ ∨ k₂ ≤ l₁ := by
    rcases pairwise_trichotomy hord hI₁ hI₂ with heq | hle | hge
    · simp only [Prod.mk.injEq] at heq
      exact .inl heq
    · exact .inr (.inl hle)
    · exact .inr (.inr hge)
  rcases piece_align hs hρ₁ hρ₂ hI with ⟨rfl, rfl, rfl⟩ | h
  · exact .inl rfl
  · exact .inr h

/-- Count of the points of one box of a `cutBox` before a point of
another is affine in the index tuple of that point in its box. -/
theorem lexCount_affine : ∀ (ns : List ℕ) (reads : List BoxRead) {C D : List Progression},
    C ∈ cutBox ns reads → D ∈ cutBox ns reads →
    ∃ a ms, ∀ t ∈ ipoints (C.map (·.count)),
      lexCount D (pointAt C t) = a + (List.zipWith (· * ·) ms t).sum
  | [], _, C, D, hC, hD => by
    simp only [cutBox, List.mem_singleton] at hC hD
    subst hC hD
    exact ⟨0, [], fun t _ => by simp [lexCount]⟩
  | n :: ns, reads, C, D, hC, hD => by
    simp only [cutBox, List.mem_flatMap, List.mem_map] at hC hD
    obtain ⟨Q, hQ, C', hC', rfl⟩ := hC
    obtain ⟨R, hR, D', hD', rfl⟩ := hD
    have hsQ : 0 < Q.step := by
      rw [step_between _ Q hQ]
      omega
    rcases cut_align hQ hR with rfl | ⟨a, m, hal⟩
    · obtain ⟨a', ms', h'⟩ := lexCount_affine ns _ hC' hD'
      refine ⟨a', (D'.map (·.count)).prod :: ms', fun t ht => ?_⟩
      simp only [List.map_cons, ipoints, List.mem_flatMap, List.mem_range, List.mem_map] at ht
      obtain ⟨i, hi, t', ht', rfl⟩ := ht
      rw [pointAt_cons, lexCount, below_self hsQ hi, contains_self hsQ hi, h' t' ht']
      simp only [↓reduceIte, List.zipWith_cons_cons, List.sum_cons]
      rw [Nat.mul_comm i]
      omega
    · refine ⟨a * (D'.map (·.count)).prod, [m * (D'.map (·.count)).prod], fun t ht => ?_⟩
      simp only [List.map_cons, ipoints, List.mem_flatMap, List.mem_range, List.mem_map] at ht
      obtain ⟨i, hi, t', -, rfl⟩ := ht
      obtain ⟨hb, hc⟩ := hal i hi
      rw [pointAt_cons, lexCount, hb, hc]
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero, List.zipWith_cons_cons,
        List.zipWith_nil_left, List.sum_cons, List.sum_nil]
      rw [Nat.add_mul, Nat.mul_right_comm m i]

/-- Whether point `x` comes before point `y` in lexicographic order. -/
def lexLt : List ℕ → List ℕ → Bool
  | a :: as, b :: bs => a < b || (a == b && lexLt as bs)
  | _, _ => false

theorem sum_const {α : Type} (k : ℕ) : ∀ l : List α, (l.map fun _ => k).sum = l.length * k
  | [] => by simp
  | _ :: l => by
    rw [List.map_cons, List.sum_cons, sum_const k l, List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

theorem length_points : ∀ B : List Progression, (points B).length = (B.map (·.count)).prod
  | [] => rfl
  | Q :: B => by
    simp only [points, List.length_flatMap, List.length_map, length_points B, List.map_cons,
      List.prod_cons]
    rw [sum_const, List.length_range']

theorem below_le (Q : Progression) (v : ℕ) : below Q v ≤ Q.count := by
  unfold below
  split <;> omega

theorem below_spec {Q : Progression} (hs : 0 < Q.step) (v : ℕ) :
    (∀ u < below Q v, Q.first + u * Q.step < v) ∧
      (below Q v < Q.count → v ≤ Q.first + below Q v * Q.step) := by
  unfold below
  split
  · exact ⟨fun u hu => absurd hu (Nat.not_lt_zero _), fun _ => by omega⟩
  · rename_i hv
    refine ⟨fun u hu => ?_, fun h => ?_⟩
    · have hu' : u < (v - Q.first + Q.step - 1) / Q.step := by omega
      have := (lt_ceil hs).mp hu'
      omega
    · have hq : min Q.count ((v - Q.first + Q.step - 1) / Q.step) =
          (v - Q.first + Q.step - 1) / Q.step := by omega
      rw [hq]
      have := (lt_ceil (i := (v - Q.first + Q.step - 1) / Q.step) (m := v - Q.first) hs).not.mp
        (Nat.lt_irrefl _)
      omega

theorem below_succ {f s c v : ℕ} (hs : 0 < s) (hfv : f < v) :
    below ⟨f, s, c + 1⟩ v = below ⟨f + s, s, c⟩ v + 1 := by
  obtain ⟨h1, h2⟩ := below_spec (Q := ⟨f + s, s, c⟩) hs v
  have hle := below_le ⟨f + s, s, c⟩ v
  simp only at h1 h2 hle
  refine below_eq_of (Q := ⟨f, s, c + 1⟩) hs (by simp only; omega) (fun u hu => ?_) (fun h => ?_)
  · simp only
    rcases u with _ | u
    · simp only [Nat.zero_mul, Nat.add_zero]
      exact hfv
    · have := h1 u (by omega)
      rw [Nat.add_mul, Nat.one_mul]
      omega
  · simp only at h ⊢
    have := h2 (by omega)
    rw [Nat.add_mul, Nat.one_mul]
    omega

theorem below_zero_of {Q : Progression} {v : ℕ} (hv : v ≤ Q.first) : below Q v = 0 := by
  unfold below
  rw [ite_eq_left hv]

theorem contains_false_of {Q : Progression} (hs : 0 < Q.step) {v : ℕ} (hv : v < Q.first) :
    Q.contains v = false := by
  rw [Bool.eq_false_iff]
  intro hc
  obtain ⟨t, -, rfl⟩ := (contains_iff hs).mp hc
  omega

theorem contains_succ {f s c v : ℕ} (hs : 0 < s) (hfv : v ≠ f) :
    (⟨f, s, c + 1⟩ : Progression).contains v = (⟨f + s, s, c⟩ : Progression).contains v := by
  rw [Bool.eq_iff_iff, contains_iff hs, contains_iff hs]
  constructor
  · rintro ⟨t, ht, rfl⟩
    rcases t with _ | t
    · simp at hfv
    · refine ⟨t, by simp only at ht ⊢; omega, ?_⟩
      simp only
      rw [Nat.add_mul, Nat.one_mul]
      omega
  · rintro ⟨t, ht, rfl⟩
    refine ⟨t + 1, by simp only at ht ⊢; omega, ?_⟩
    simp only
    rw [Nat.add_mul, Nat.one_mul]
    omega

theorem slice_count {s : ℕ} (hs : 0 < s) (v A B : ℕ) : ∀ (c f : ℕ),
    ((List.range' f c s).map fun u => if u < v then A else if u = v then B else 0).sum =
      below ⟨f, s, c⟩ v * A + if (⟨f, s, c⟩ : Progression).contains v then B else 0
  | 0, f => by simp [below, Progression.contains]
  | c + 1, f => by
    rw [List.range'_succ, List.map_cons, List.sum_cons, slice_count hs v A B c (f + s)]
    rcases Nat.lt_trichotomy f v with hlt | rfl | hgt
    · rw [below_succ hs hlt, contains_succ hs (by omega)]
      simp only [hlt, ↓reduceIte, Nat.add_mul, Nat.one_mul]
      omega
    · have hc : (⟨f, s, c + 1⟩ : Progression).contains f = true := by
        have := contains_self (Q := ⟨f, s, c + 1⟩) (t := 0) hs (by simp only; omega)
        simpa using this
      rw [below_zero_of (Q := ⟨f, s, c + 1⟩) (Nat.le_refl f),
        below_zero_of (Q := ⟨f + s, s, c⟩) (by simp only; omega),
        contains_false_of (Q := ⟨f + s, s, c⟩) hs (by simp only; omega), hc]
      simp
    · rw [below_zero_of (Q := ⟨f, s, c + 1⟩) (by simp only; omega),
        below_zero_of (Q := ⟨f + s, s, c⟩) (by simp only; omega),
        contains_false_of (Q := ⟨f + s, s, c⟩) hs (by simp only; omega),
        contains_false_of (Q := ⟨f, s, c + 1⟩) hs (by simp only; omega)]
      simp only [show ¬ f < v by omega, show f ≠ v by omega, ↓reduceIte]
      simp

/-- `lexCount` counts the points of the box before the point, in lexicographic order. -/
theorem lexCount_count : ∀ (B : List Progression) (x : List ℕ), (∀ Q ∈ B, 0 < Q.step) →
    x.length = B.length → lexCount B x = ((points B).filter (lexLt · x)).length
  | [], [], _, _ => by simp [lexCount, points, lexLt]
  | [], _ :: _, _, h => by simp at h
  | _ :: _, [], _, h => by simp at h
  | ⟨f, s, c⟩ :: B, v :: x, hs, hlen => by
    have hsQ : 0 < s := hs ⟨f, s, c⟩ List.mem_cons_self
    have ih := lexCount_count B x (fun R hR => hs R (List.mem_cons_of_mem _ hR))
      (by simpa using hlen)
    rw [lexCount, points, List.filter_flatMap, List.length_flatMap]
    have hslice : ∀ u, (((points B).map (u :: ·)).filter (lexLt · (v :: x))).length =
        if u < v then (points B).length
        else if u = v then ((points B).filter (lexLt · x)).length else 0 := by
      intro u
      rw [List.filter_map, List.length_map]
      by_cases huv : u < v
      · simp [Function.comp_def, lexLt, huv]
      · by_cases he : u = v
        · subst he
          simp [Function.comp_def, lexLt]
        · simp [Function.comp_def, lexLt, huv, he]
    simp only [hslice]
    rw [slice_count hsQ, ← ih, length_points]

end Counting

section Refinement

theorem piece_pos {n L : ℕ} {brks : List ℕ} {Q : Progression} (hQ : Q ∈ cut n L brks) :
    0 < Q.count := by
  have hs : 0 < max L 1 := by omega
  unfold cut at hQ
  rw [mem_between_iff] at hQ
  obtain ⟨l, h, -, ρ, hρ, rfl⟩ := hQ
  exact (lt_ceil (i := 0) (m := h - l - ρ) hs).mpr (by omega)

/-- Index `z` on the same side of every break as index `y` of a piece of
`cut`, and agreeing with it modulo the period, lies in the same piece. -/
theorem cut_complete {n L : ℕ} {brks : List ℕ} {Q : Progression} (hQ : Q ∈ cut n L brks)
    {y z : ℕ} (hy : y ∈ List.range' Q.first Q.count Q.step) (hz : z < n)
    (hside : ∀ b ∈ brks, b ≤ y ↔ b ≤ z) (hmod : y % max L 1 = z % max L 1) :
    z ∈ List.range' Q.first Q.count Q.step := by
  have hs : 0 < max L 1 := by omega
  unfold cut at hQ
  rw [mem_between_iff] at hQ
  obtain ⟨l, h, hI, ρ, hρ, rfl⟩ := hQ
  simp only [List.mem_range'] at hy ⊢
  obtain ⟨i, hi, rfl⟩ := hy
  have hiy : max L 1 * i < h - l - ρ := by
    rw [Nat.mul_comm]
    exact (lt_ceil hs).mp hi
  have hbr : ∀ b ∈ (brks.filter (· < n)).mergeSort (· ≤ ·), b ∈ brks := fun b hb =>
    (List.mem_filter.mp (List.mem_mergeSort.mp hb)).1
  have hlz : l ≤ z := by
    rcases List.mem_cons.mp (List.of_mem_zip hI).1 with rfl | hl
    · omega
    · have := (hside l (hbr l hl)).mp (by omega)
      exact this
  have hzh : z < h := by
    rcases List.mem_append.mp (List.of_mem_zip hI).2 with hh | hh
    · have := (hside h (hbr h hh)).not.mp (by omega)
      omega
    · simp only [List.mem_singleton] at hh
      omega
  have hmz : (z - l) % max L 1 = ρ := by
    have h1 : l + (z - l) ≡ l + (ρ + max L 1 * i) [MOD max L 1] := by
      rw [Nat.add_sub_cancel' hlz, ← Nat.add_assoc]
      exact hmod.symm
    have h2 := Nat.ModEq.add_left_cancel' l h1
    rw [Nat.ModEq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (show ρ < max L 1 by omega)] at h2
    exact h2
  have hd := Nat.div_add_mod (z - l) (max L 1)
  rw [hmz] at hd
  refine ⟨(z - l) / max L 1, ?_, by omega⟩
  rw [lt_ceil hs]
  rw [Nat.mul_comm]
  omega

theorem cut_refines {n L₁ L₂ : ℕ} {brks₁ brks₂ : List ℕ} (hb : ∀ b ∈ brks₁, b ∈ brks₂)
    (hL : max L₁ 1 ∣ max L₂ 1) {Q₂ : Progression} (hQ₂ : Q₂ ∈ cut n L₂ brks₂) :
    ∃ Q₁ ∈ cut n L₁ brks₁, ∀ z ∈ List.range' Q₂.first Q₂.count Q₂.step,
      z ∈ List.range' Q₁.first Q₁.count Q₁.step := by
  have hy : Q₂.first ∈ List.range' Q₂.first Q₂.count Q₂.step :=
    List.mem_range'.mpr ⟨0, piece_pos hQ₂, by simp⟩
  have hyn := mem_of_cut hQ₂ hy
  have hmem := (cut_perm n L₁ brks₁).symm.subset (List.mem_range.mpr hyn)
  obtain ⟨Q₁, hQ₁, hy₁⟩ := List.mem_flatMap.mp hmem
  refine ⟨Q₁, hQ₁, fun z hz => ?_⟩
  obtain ⟨hside, hmod⟩ := cut_class hQ₂ hy hz
  refine cut_complete hQ₁ hy₁ (mem_of_cut hQ₂ hz) (fun b hb' => hside b (hb b hb')) ?_
  rw [← Nat.mod_mod_of_dvd Q₂.first hL, ← Nat.mod_mod_of_dvd z hL, hmod]

/-- Reads `r₁` and `r₂` alike but for their base and breakpoints. -/
def SameShape (r₁ r₂ : BoxRead) : Prop :=
  r₁.steps = r₂.steps ∧ r₁.period = r₂.period ∧ r₁.window = r₂.window ∧ r₁.differs = r₂.differs

/-- Reads alike but for base and breakpoints compare neighbors on the same residues. -/
theorem SameShape.compares {r₁ r₂ : BoxRead} (h : SameShape r₁ r₂) (n w : ℕ) :
    r₁.compares n w = r₂.compares n w := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  unfold BoxRead.compares
  rw [h1, h2, h3, h4]

/-- Reads alike but for base and breakpoints split a coordinate by one period. -/
theorem SameShape.pieceCycle {r₁ r₂ : BoxRead} (h : SameShape r₁ r₂) (n w : ℕ) :
    r₁.pieceCycle n w = r₂.pieceCycle n w := by
  unfold BoxRead.pieceCycle
  rw [h.compares, h.1, h.2.1]

/-- Reads alike but for base and breakpoints stay alike on their inner coordinates. -/
theorem SameShape.inner {r₁ r₂ : BoxRead} (h : SameShape r₁ r₂) (x₁ x₂ : ℕ) (k₁ k₂ : Bool) :
    SameShape (r₁.inner x₁ k₁) (r₂.inner x₂ k₂) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨by simp [BoxRead.inner, h1], by simp [BoxRead.inner, h2], by simp [BoxRead.inner, h3], ?_⟩
  simp only [BoxRead.inner, h1, h2, h4]

/-- Reads alike but for base and breakpoints stay alike at every coordinate. -/
theorem SameShape.at {r₁ r₂ : BoxRead} (h : SameShape r₁ r₂) : ∀ i, SameShape (r₁.at i) (r₂.at i)
  | 0 => h
  | i + 1 => SameShape.at (h.inner 0 0 true true) i

/-- Read that compares neighbors on its outer coordinate names residues there. -/
theorem differs_head {r : BoxRead} {n w : ℕ} {ds : List ℕ} (h : r.compares n w = some ds) :
    ¬ ∀ d ∈ r.differs, d = none := by
  intro hall
  have := (compares_some h).1
  cases hd : r.differs with
  | nil => simp [hd] at this
  | cons d ds' =>
    rw [hd] at this hall
    simp only [List.getD_cons_zero] at this
    rw [hall d List.mem_cons_self] at this
    cases this

/-- Breaks of a dominated read lie among those of the read dominating it. -/
theorem pieceBreaks_sub {r₁ r₂ : BoxRead} (hs : SameShape r₂ r₁)
    (hres : (∀ d ∈ r₁.differs, d = none) ∨ r₂.base % max r₁.period 1 = r₁.base % max r₁.period 1)
    (hbr : r₁.breaks = #[] ∨ (r₂.base = r₁.base ∧ ∀ b ∈ r₁.breaks, b ∈ r₂.breaks)) (n w : ℕ) :
    ∀ β ∈ r₁.pieceBreaks n w, β ∈ r₂.pieceBreaks n w := by
  intro β hβ
  obtain ⟨hst, hper, hwin, hdif⟩ := hs
  unfold BoxRead.pieceBreaks at hβ ⊢
  rw [(show SameShape r₂ r₁ from ⟨hst, hper, hwin, hdif⟩).compares n w]
  rcases List.mem_append.mp hβ with hβ | hβ
  · refine List.mem_append_left _ ?_
    by_cases hc0 : r₁.steps.headD 0 = 0
    · unfold reachBreaks at hβ
      simp only [hc0, ↓reduceIte, List.not_mem_nil] at hβ
    have hc : 0 < r₁.steps.headD 0 := Nat.pos_of_ne_zero hc0
    obtain ⟨b, hb, hbase, h1, h2⟩ := (mem_reachBreaks_iff hc).mp hβ
    rcases hbr with hnil | ⟨hbase', hsub⟩
    · simp [hnil] at hb
    refine (mem_reachBreaks_iff (by rw [hst]; exact hc)).mpr ⟨b, hsub b hb, ?_, ?_, ?_⟩
    · rw [hbase']
      exact hbase
    · rw [hst, hbase', hwin]
      exact h1
    · rw [hst, hbase']
      exact h2
  · refine List.mem_append_right _ ?_
    cases hcmp : r₁.compares n w with
    | none => simp [hcmp] at hβ
    | some ds =>
      simp only [hcmp, Option.map_some, Option.getD_some] at hβ ⊢
      have hc := Nat.pos_of_ne_zero (compares_some hcmp).2
      have hc₂ : 0 < r₂.steps.headD 0 := by rw [hst]; exact hc
      obtain ⟨j, rfl, hj, t, ht, e, he, hx⟩ := (mem_differBreaks_iff hc).mp hβ
      have hres' : r₂.base % max r₁.period 1 = r₁.base % max r₁.period 1 :=
        hres.resolve_left (differs_head hcmp)
      refine (mem_differBreaks_iff hc₂).mpr ⟨j, rfl, hj, t, by rw [hwin]; exact ht, e, he, ?_⟩
      rw [hst, hper, Nat.add_assoc, Nat.add_mod, hres', ← Nat.add_mod, ← Nat.add_assoc]
      exact hx

/-- Every read of `reads₁` has one in `reads₂` alike but for base and
breakpoints, agreeing with it modulo the period where it compares neighbors
and, where the first has breakpoints, with equal base and all of them. -/
def Dominates (reads₂ reads₁ : List BoxRead) : Prop :=
  ∀ r₁ ∈ reads₁, ∃ r₂ ∈ reads₂, SameShape r₂ r₁ ∧
    ((∀ d ∈ r₁.differs, d = none) ∨ r₂.base % max r₁.period 1 = r₁.base % max r₁.period 1) ∧
    (r₁.breaks = #[] ∨ (r₂.base = r₁.base ∧ ∀ b ∈ r₁.breaks, b ∈ r₂.breaks))

theorem width_append : ∀ (cs ns ms : List ℕ), cs.length ≤ ns.length →
    width cs (ns ++ ms) = width cs ns
  | [], _, _, _ => by simp [width]
  | _ :: _, [], _, h => by simp at h
  | c :: cs, n :: ns, ms, h => by
    simp only [width, List.cons_append, List.zipWith_cons_cons, List.sum_cons] at *
    have := width_append cs ns ms (by simp at h; omega)
    simp only [width] at this
    rw [this]

theorem foldl_lcm_dvd {β : Type} (f : β → ℕ) {M : ℕ} : ∀ (l : List β) (m : ℕ), m ∣ M →
    (∀ b ∈ l, f b ∣ M) → l.foldl (fun a b => Nat.lcm a (f b)) m ∣ M
  | [], _, hm, _ => hm
  | a :: l, m, hm, hl => by
    simp only [List.foldl_cons]
    exact foldl_lcm_dvd f l _ (Nat.lcm_dvd hm (hl a List.mem_cons_self))
      (fun b hb => hl b (List.mem_cons_of_mem a hb))

/-- Every index of progression `Q₂` is one of `Q₁`. -/
def Within (Q₂ Q₁ : Progression) : Prop :=
  ∀ z ∈ List.range' Q₂.first Q₂.count Q₂.step, z ∈ List.range' Q₁.first Q₁.count Q₁.step

/-- Each box of a `cutBox` whose reads dominate another's lies,
on the coordinates of the other, inside one of its boxes. -/
theorem cutBox_refines : ∀ (ns ms : List ℕ) (reads₁ reads₂ : List BoxRead),
    (∀ r ∈ reads₁, r.steps.length ≤ ns.length) → Dominates reads₂ reads₁ →
    ∀ B ∈ cutBox (ns ++ ms) reads₂, ∃ C ∈ cutBox ns reads₁,
      List.Forall₂ Within (B.take ns.length) C
  | [], _, _, _, _, _, _, _ => ⟨[], by simp [cutBox], by
      rw [List.length_nil, List.take_zero]
      exact .nil⟩
  | n :: ns, ms, reads₁, reads₂, hlen, hdom, B, hB => by
    simp only [List.cons_append, cutBox, List.mem_flatMap, List.mem_map] at hB
    obtain ⟨Q₂, hQ₂, B', hB', rfl⟩ := hB
    have hw : ∀ r₁ ∈ reads₁, ∀ r₂ : BoxRead, r₂.steps = r₁.steps →
        width r₂.steps.tail (ns ++ ms) = width r₁.steps.tail ns := by
      intro r₁ hr₁ r₂ hst
      rw [hst, width_append]
      have := hlen r₁ hr₁
      simp only [List.length_cons] at this
      rw [List.length_tail]
      omega
    have hbrk : ∀ b ∈ reads₁.flatMap (fun r => r.pieceBreaks n (width r.steps.tail ns)),
        b ∈ reads₂.flatMap (fun r => r.pieceBreaks n (width r.steps.tail (ns ++ ms))) := by
      intro b hb
      obtain ⟨r₁, hr₁, hb₁⟩ := List.mem_flatMap.mp hb
      obtain ⟨r₂, hr₂, hs, hres, hbr⟩ := hdom r₁ hr₁
      refine List.mem_flatMap.mpr ⟨r₂, hr₂, ?_⟩
      rw [hw r₁ hr₁ r₂ hs.1]
      exact pieceBreaks_sub hs hres hbr n _ b hb₁
    have hL : max (reads₁.foldl (fun m r =>
          Nat.lcm m (r.pieceCycle n (width r.steps.tail ns))) 1) 1 ∣
        max (reads₂.foldl (fun m r =>
          Nat.lcm m (r.pieceCycle n (width r.steps.tail (ns ++ ms)))) 1) 1 := by
      have hmax : ∀ (l : List BoxRead) (g : BoxRead → ℕ), (∀ r, 0 < g r) →
          max (l.foldl (fun m r => Nat.lcm m (g r)) 1) 1 = l.foldl (fun m r => Nat.lcm m (g r)) 1 :=
        fun l g hg => by
          have := foldl_lcm_pos g hg l 1 Nat.one_pos
          omega
      rw [hmax, hmax]
      · refine foldl_lcm_dvd _ reads₁ 1 (Nat.one_dvd _) fun r₁ hr₁ => ?_
        obtain ⟨r₂, hr₂, hs, -, -⟩ := hdom r₁ hr₁
        have := (dvd_foldl_lcm (fun r : BoxRead => r.pieceCycle n (width r.steps.tail (ns ++ ms)))
          reads₂ 1).2 r₂ hr₂
        rw [hw r₁ hr₁ r₂ hs.1, hs.pieceCycle] at this
        exact this
      all_goals exact fun r => pieceCycle_pos r _ _
    obtain ⟨Q₁, hQ₁, hsub⟩ := cut_refines hbrk hL hQ₂
    have hstep₁ : 0 < Q₁.step := by
      rw [step_between _ Q₁ hQ₁]
      omega
    have hdom' : Dominates
        (reads₂.map fun r => r.inner Q₂.first (Q₂.count == 1 || r.steps.headD 0 == 0))
        (reads₁.map fun r => r.inner Q₁.first (Q₁.count == 1 || r.steps.headD 0 == 0)) := by
      intro i₁ hi₁
      obtain ⟨r₁, hr₁, rfl⟩ := List.mem_map.mp hi₁
      obtain ⟨r₂, hr₂, hs, hres, hbr⟩ := hdom r₁ hr₁
      obtain ⟨hst, hper, hwin, hdif⟩ := hs
      refine ⟨r₂.inner Q₂.first (Q₂.count == 1 || r₂.steps.headD 0 == 0),
        List.mem_map_of_mem hr₂, SameShape.inner ⟨hst, hper, hwin, hdif⟩ _ _ _ _, ?_, ?_⟩
      · by_cases hal : r₁.steps.headD 0 % max r₁.period 1 = 0
        · rcases hres with hnone | hres
          · left
            intro d hd
            simp only [BoxRead.inner, hal, ↓reduceIte] at hd
            exact hnone d (List.mem_of_mem_tail hd)
          · right
            simp only [BoxRead.inner, hper, hst]
            obtain ⟨m, hm⟩ := Nat.dvd_of_mod_eq_zero hal
            rw [hm, Nat.mul_assoc, Nat.mul_assoc, Nat.add_mul_mod_self_left,
              Nat.add_mul_mod_self_left, hres]
        · left
          intro d hd
          simp only [BoxRead.inner, hal, ↓reduceIte, List.mem_map] at hd
          obtain ⟨_, -, rfl⟩ := hd
          rfl
      · by_cases hkeep : Q₁.count = 1 ∨ r₁.steps.headD 0 = 0
        · rcases hbr with hnil | ⟨hbase, hbsub⟩
          · left
            simp [BoxRead.inner, hnil]
          · right
            rcases hkeep with hone | hzero
            · have hq : Q₂.count = 1 ∧ Q₂.first = Q₁.first := by
                have h1 := hsub Q₂.first (List.mem_range'.mpr ⟨0, piece_pos hQ₂, by simp⟩)
                rw [List.mem_range'] at h1
                obtain ⟨u, hu, hu'⟩ := h1
                have hu0 : u = 0 := by omega
                subst hu0
                refine ⟨?_, by simpa using hu'⟩
                by_contra hne
                have hstep₂ : 0 < Q₂.step := by
                  rw [step_between _ Q₂ hQ₂]
                  omega
                have h2 := hsub (Q₂.first + Q₂.step)
                  (List.mem_range'.mpr ⟨1, by have := piece_pos hQ₂; omega, by simp⟩)
                rw [List.mem_range'] at h2
                obtain ⟨v, hv, hv'⟩ := h2
                have hv0 : v = 0 := by omega
                subst hv0
                simp at hu' hv'
                omega
              refine ⟨?_, ?_⟩
              · simp [BoxRead.inner, hbase, hq.2, hst]
              · simp only [BoxRead.inner, hone, hq.1, beq_self_eq_true, Bool.true_or, ↓reduceIte]
                exact hbsub
            · refine ⟨?_, ?_⟩
              · simp only [BoxRead.inner, hbase, hst, hzero, Nat.zero_mul, Nat.add_zero]
              · simp only [BoxRead.inner, hzero, hst, beq_self_eq_true, Bool.or_true, ↓reduceIte]
                exact hbsub
        · left
          simp only [BoxRead.inner]
          exact ite_eq_right (by simpa using hkeep)
    obtain ⟨C', hC', hpts⟩ := cutBox_refines ns ms _ _
      (fun i hi => by
        obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hi
        simp only [BoxRead.inner, List.length_tail]
        have := hlen r hr
        simp only [List.length_cons] at this
        omega) hdom' B' hB'
    refine ⟨Q₁ :: C', List.mem_flatMap.mpr ⟨Q₁, hQ₁, List.mem_map.mpr ⟨C', hC', rfl⟩⟩, ?_⟩
    rw [List.length_cons, List.take_succ_cons]
    exact .cons hsub hpts

end Refinement

section Forms

theorem mem_ipoints_cons {n : ℕ} {ns t : List ℕ} :
    t ∈ ipoints (n :: ns) ↔ ∃ s < n, ∃ t' ∈ ipoints ns, t = s :: t' := by
  simp only [ipoints, List.mem_flatMap, List.mem_range, List.mem_map]
  constructor
  · rintro ⟨s, hs, t', ht', rfl⟩
    exact ⟨s, hs, t', ht', rfl⟩
  · rintro ⟨s, hs, t', ht', rfl⟩
    exact ⟨s, hs, t', ht', rfl⟩

theorem sum_zipWith_cons (ms : List ℕ) (x : ℕ) (u : List ℕ) :
    (List.zipWith (· * ·) ms (x :: u)).sum =
      ms.headD 0 * x + (List.zipWith (· * ·) ms.tail u).sum := by
  cases ms <;> simp

theorem sum_zipWith_zeros {α : Type} : ∀ (ms : List ℕ) (l : List α),
    (List.zipWith (· * ·) ms (l.map fun _ => 0)).sum = 0
  | [], _ => by simp
  | _ :: _, [] => by simp
  | _ :: ms, _ :: l => by
    simp only [List.map_cons, List.zipWith_cons_cons, List.sum_cons, Nat.mul_zero, Nat.zero_add]
    exact sum_zipWith_zeros ms l

theorem zeros_mem : ∀ {ns t : List ℕ}, t ∈ ipoints ns → (ns.map fun _ => 0) ∈ ipoints ns
  | [], _, _ => by simp [ipoints]
  | _ :: _, _, ht => by
    obtain ⟨s, hs, t', ht', rfl⟩ := mem_ipoints_cons.mp ht
    exact mem_ipoints_cons.mpr ⟨0, by omega, _, zeros_mem ht', rfl⟩

theorem length_of_cutBox : ∀ {ns : List ℕ} {reads : List BoxRead} {B : List Progression},
    B ∈ cutBox ns reads → B.length = ns.length
  | [], _, B, hB => by
    simp only [cutBox, List.mem_singleton] at hB
    subst hB
    rfl
  | _ :: _, _, _, hB => by
    simp only [cutBox, List.mem_flatMap, List.mem_map] at hB
    obtain ⟨Q, -, B', hB', rfl⟩ := hB
    rw [List.length_cons, List.length_cons, length_of_cutBox hB']

theorem step_of_cutBox : ∀ {ns : List ℕ} {reads : List BoxRead} {B : List Progression},
    B ∈ cutBox ns reads → ∀ Q ∈ B, 0 < Q.step
  | [], _, B, hB, Q, hQ => by
    simp only [cutBox, List.mem_singleton] at hB
    subst hB
    cases hQ
  | _ :: _, _, _, hB, Q, hQ => by
    simp only [cutBox, List.mem_flatMap, List.mem_map] at hB
    obtain ⟨P, hP, B', hB', rfl⟩ := hB
    rcases List.mem_cons.mp hQ with rfl | hQ'
    · rw [step_between _ Q hP]
      omega
    · exact step_of_cutBox hB' Q hQ'

/-- Entry `i` of `cutSteps` is the common period, at least 1, by which
the reads split coordinate `i` as the cut meets them there. -/
theorem cutSteps_getD (reads : List BoxRead) (ns : List ℕ) {i : ℕ} (hi : i < ns.length) :
    (cutSteps reads ns).getD i 0 = max (reads.foldl (fun m r => Nat.lcm m ((r.at i).pieceCycle
      (ns.getD i 0) (width (r.at i).steps.tail (ns.drop (i + 1))))) 1) 1 := by
  unfold cutSteps
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi]
  rfl

/-- Step of coordinate `i` of a box of `cutBox` is the one `cutSteps` names. -/
theorem step_cutBox : ∀ {ns : List ℕ} {reads : List BoxRead} {B : List Progression},
    B ∈ cutBox ns reads → ∀ i (hi : i < B.length), B[i].step = (cutSteps reads ns).getD i 0
  | [], _, B, hB, i, hi => by
    simp only [cutBox, List.mem_singleton] at hB
    subst hB
    simp at hi
  | n :: ns, reads, _, hB, i, hi => by
    simp only [cutBox, List.mem_flatMap, List.mem_map] at hB
    obtain ⟨Q, hQ, B', hB', rfl⟩ := hB
    have hlen := length_of_cutBox hB'
    cases i with
    | zero =>
      simp only [List.getElem_cons_zero]
      rw [step_between _ Q hQ]
      simp [cutSteps, BoxRead.at]
    | succ i =>
      simp only [List.getElem_cons_succ]
      have hi' : i < B'.length := by simpa using hi
      rw [step_cutBox hB' i hi', cutSteps_getD _ _ (by omega), cutSteps_getD _ _ (by simp; omega),
        List.foldl_map]
      simp only [List.getD_cons_succ, List.drop_succ_cons]
      congr 1
      refine List.foldl_ext _ _ _ fun a r _ => congrArg (Nat.lcm a) ?_
      have hs : SameShape ((r.inner Q.first (Q.count == 1 || r.steps.headD 0 == 0)).at i)
          ((r.inner 0 true).at i) := (SameShape.inner ⟨rfl, rfl, rfl, rfl⟩ _ _ _ _).at i
      rw [hs.pieceCycle, hs.1]
      rfl

/-- Boxes `cutBoxWithin` builds are `cutBox`'s, at most its budget of them. -/
theorem cutBoxWithin_eq : ∀ (ns : List ℕ) (reads : List BoxRead) (budget : ℕ)
    {l : List (List Progression)}, cutBoxWithin budget ns reads = some l →
      l = cutBox ns reads ∧ l.length ≤ budget
  | [], reads, budget, l, h => by
    unfold cutBoxWithin at h
    split at h
    · cases h
      exact ⟨rfl, by simp; omega⟩
    · cases h
  | n :: ns, reads, budget, l, h => by
    unfold cutBoxWithin at h
    dsimp only at h
    split at h
    · cases h
    split at h
    · cases h
    have key : ∀ (Qs : List Progression) (l : List (List Progression)) (built : ℕ),
        Qs.foldr (init := some ([], 0)) (fun Q acc => acc.bind fun (rest, built) =>
          (cutBoxWithin (budget - built) ns (reads.map fun r =>
            r.inner Q.first (Q.count == 1 || r.steps.headD 0 == 0))).map
              fun inner => (inner.map (Q :: ·) ++ rest, inner.length + built)) =
            some (l, built) →
        l = Qs.flatMap (fun Q => (cutBox ns (reads.map fun r =>
          r.inner Q.first (Q.count == 1 || r.steps.headD 0 == 0))).map (Q :: ·)) ∧
          built = l.length ∧ l.length ≤ budget := by
      intro Qs
      induction Qs with
      | nil =>
        intro l built h
        cases h
        exact ⟨rfl, rfl, Nat.zero_le _⟩
      | cons Q Qs ih =>
        intro l built h
        simp only [List.foldr_cons] at h
        cases hacc : Qs.foldr (init := some ([], 0)) (fun Q acc => acc.bind fun (rest, built) =>
            (cutBoxWithin (budget - built) ns (reads.map fun r =>
              r.inner Q.first (Q.count == 1 || r.steps.headD 0 == 0))).map
                fun inner => (inner.map (Q :: ·) ++ rest, inner.length + built)) with
        | none =>
          rw [hacc] at h
          cases h
        | some acc =>
          obtain ⟨rest, built'⟩ := acc
          rw [hacc, Option.bind_some] at h
          dsimp only at h
          obtain ⟨inner, hin, hpair⟩ := Option.map_eq_some_iff.mp h
          simp only [Prod.mk.injEq] at hpair
          obtain ⟨rfl, rfl⟩ := hpair
          obtain ⟨h1, h2⟩ := cutBoxWithin_eq ns _ _ hin
          obtain ⟨h3, h4, h5⟩ := ih rest built' hacc
          refine ⟨by rw [List.flatMap_cons, h1, h3], ?_, ?_⟩
          · rw [List.length_append, List.length_map, h4]
          · rw [List.length_append, List.length_map]
            omega
    obtain ⟨⟨l', built⟩, h', rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨h1, -, h2⟩ := key _ l' built h'
    exact ⟨by rw [h1]; rfl, h2⟩

/-- Progression within another runs along it: its index `t` is the other's index `u + t * e`. -/
theorem within_index {Q₂ Q₁ : Progression} (h : Within Q₂ Q₁) (hs : 0 < Q₁.step) :
    ∃ u e, (∀ t < Q₂.count, u + t * e < Q₁.count ∧
      Q₂.first + t * Q₂.step = Q₁.first + (u + t * e) * Q₁.step) ∧
      (1 < Q₂.count → Q₂.step = Q₁.step * e) ∧ (Q₂.count ≤ 1 → e = 0) := by
  rcases Nat.eq_zero_or_pos Q₂.count with hc | hc
  · exact ⟨0, 0, fun t ht => absurd ht (by omega), fun h => absurd h (by omega), fun _ => rfl⟩
  obtain ⟨u, hu, hu'⟩ := List.mem_range'.mp (h Q₂.first (List.mem_range'.mpr ⟨0, hc, by simp⟩))
  rcases Nat.lt_or_ge 1 Q₂.count with hc2 | hc2
  · obtain ⟨v, -, hv'⟩ := List.mem_range'.mp
      (h (Q₂.first + Q₂.step * 1) (List.mem_range'.mpr ⟨1, hc2, rfl⟩))
    obtain ⟨e, rfl⟩ : ∃ e, v = u + e := ⟨v - u, by
      rcases Nat.lt_or_ge v u with hlt | hge
      · have := (Nat.mul_lt_mul_left hs).mpr hlt
        omega
      · omega⟩
    have hstep : Q₂.step = Q₁.step * e := by
      rw [Nat.mul_add] at hv'
      omega
    have heq : ∀ t, Q₂.first + t * Q₂.step = Q₁.first + (u + t * e) * Q₁.step := fun t => by
      rw [hu', hstep]
      ring
    refine ⟨u, e, fun t ht => ⟨?_, heq t⟩, fun _ => hstep, fun h => absurd h (by omega)⟩
    obtain ⟨w, hw, hw'⟩ := List.mem_range'.mp
      (h (Q₂.first + Q₂.step * t) (List.mem_range'.mpr ⟨t, ht, rfl⟩))
    rw [Nat.mul_comm Q₂.step t, heq t, Nat.mul_comm Q₁.step w] at hw'
    have := Nat.eq_of_mul_eq_mul_right hs (Nat.add_left_cancel hw')
    omega
  · refine ⟨u, 0, fun t ht => ?_, fun h => absurd h (by omega), fun _ => rfl⟩
    have ht0 : t = 0 := by omega
    subst ht0
    refine ⟨by simpa using hu, ?_⟩
    rw [hu']
    ring

/-- Function affine on the index tuples of box `C` is affine on those of box `B`, read on
the first coordinates of `B`, when each of them lies within the progression of `C`; its
coefficients are multiples of `m` where each step of `B` is a multiple of `m` times that of `C`. -/
theorem affine_within (m : ℕ) : ∀ (C B : List Progression),
    List.Forall₂ Within (B.take C.length) C → (∀ Q ∈ C, 0 < Q.step) →
    (∀ i (h₁ : i < C.length) (h₂ : i < B.length), C[i].step * m ∣ B[i].step) →
    ∀ ms : List ℕ, ∃ c ms', (∀ x ∈ ms', m ∣ x) ∧ ∀ (a : ℕ) (g : List ℕ → ℕ),
      (∀ u ∈ ipoints (C.map (·.count)), g (pointAt C u) = a + (List.zipWith (· * ·) ms u).sum) →
      ∀ t ∈ ipoints (B.map (·.count)),
        g ((pointAt B t).take C.length) = a + c + (List.zipWith (· * ·) ms' t).sum
  | [], _, _, _, _, ms => ⟨0, [], fun x hx => absurd hx List.not_mem_nil, fun a g hg t _ => by
      have := hg [] (by simp [ipoints])
      simpa [pointAt] using this⟩
  | _ :: _, [], hw, _, _, _ => by simp at hw
  | Q₁ :: C, Q₂ :: B, hw, hs, hdvd, ms => by
    rw [List.length_cons, List.take_succ_cons] at hw
    obtain ⟨hw₁, hw'⟩ := List.forall₂_cons.mp hw
    have hs₁ : 0 < Q₁.step := hs Q₁ List.mem_cons_self
    obtain ⟨u, e, hidx, hstep, hzero⟩ := within_index hw₁ hs₁
    have he : m ∣ e := by
      rcases Nat.lt_or_ge 1 Q₂.count with hc | hc
      · have h0 := hdvd 0 (by simp) (by simp)
        simp only [List.getElem_cons_zero] at h0
        rw [hstep hc] at h0
        exact Nat.dvd_of_mul_dvd_mul_left hs₁ h0
      · rw [hzero hc]
        exact Nat.dvd_zero m
    obtain ⟨c, ms', hms', hrest⟩ :=
      affine_within m C B hw' (fun Q hQ => hs Q (List.mem_cons_of_mem _ hQ))
        (fun i h₁ h₂ => by
          have := hdvd (i + 1) (by simp only [List.length_cons]; omega)
            (by simp only [List.length_cons]; omega)
          rwa [List.getElem_cons_succ, List.getElem_cons_succ] at this)
        ms.tail
    refine ⟨ms.headD 0 * u + c, ms.headD 0 * e :: ms', fun x hx => ?_, fun a g hg t ht => ?_⟩
    · rcases List.mem_cons.mp hx with rfl | hx
      · exact Dvd.dvd.mul_left he _
      · exact hms' x hx
    rw [List.map_cons] at ht
    obtain ⟨s, hs', t', ht', rfl⟩ := mem_ipoints_cons.mp ht
    obtain ⟨hlt, hpt⟩ := hidx s hs'
    have hg' : ∀ u' ∈ ipoints (C.map (·.count)),
        g ((Q₁.first + (u + s * e) * Q₁.step) :: pointAt C u') =
          a + ms.headD 0 * (u + s * e) + (List.zipWith (· * ·) ms.tail u').sum := by
      intro u' hu'
      have := hg ((u + s * e) :: u') (by
        rw [List.map_cons]
        exact mem_ipoints_cons.mpr ⟨_, hlt, u', hu', rfl⟩)
      rw [pointAt_cons, sum_zipWith_cons] at this
      rw [this, Nat.add_assoc]
    have := hrest _ (fun y => g ((Q₁.first + (u + s * e) * Q₁.step) :: y)) hg' t' ht'
    rw [pointAt_cons, List.length_cons, List.take_succ_cons, hpt, this, sum_zipWith_cons]
    simp only [List.headD_cons, List.tail_cons]
    ring

/-- Coefficients added place by place, the shorter list padded with zeros. -/
def addPad : List ℕ → List ℕ → List ℕ
  | [], l => l
  | a :: as, [] => a :: as
  | a :: as, b :: bs => (a + b) :: addPad as bs

theorem sum_addPad : ∀ (ms ms' t : List ℕ),
    (List.zipWith (· * ·) (addPad ms ms') t).sum =
      (List.zipWith (· * ·) ms t).sum + (List.zipWith (· * ·) ms' t).sum
  | [], _, _ => by simp [addPad]
  | _ :: _, [], _ => by simp [addPad]
  | _ :: _, _ :: _, [] => by simp [addPad]
  | m :: ms, m' :: ms', x :: t => by
    simp only [addPad, List.zipWith_cons_cons, List.sum_cons, sum_addPad ms ms' t]
    ring

theorem dvd_addPad {m : ℕ} : ∀ {ms ms' : List ℕ}, (∀ x ∈ ms, m ∣ x) → (∀ x ∈ ms', m ∣ x) →
    ∀ x ∈ addPad ms ms', m ∣ x
  | [], _, _, h', x, hx => h' x hx
  | _ :: _, [], h, _, x, hx => h x hx
  | a :: as, b :: bs, h, h', x, hx => by
    rcases List.mem_cons.mp hx with rfl | hx
    · exact Nat.dvd_add (h a List.mem_cons_self) (h' b List.mem_cons_self)
    · exact dvd_addPad (fun y hy => h y (List.mem_cons_of_mem _ hy))
        (fun y hy => h' y (List.mem_cons_of_mem _ hy)) x hx

/-- Sum of functions each affine on the index tuples of counts `ns` is
affine on them, its coefficients multiples of `m` where theirs are. -/
theorem affine_sum {β : Type} (m : ℕ) (ns : List ℕ) (F : β → List ℕ → ℕ) : ∀ L : List β,
    (∀ D ∈ L, ∃ a ms, (∀ x ∈ ms, m ∣ x) ∧
      ∀ t ∈ ipoints ns, F D t = a + (List.zipWith (· * ·) ms t).sum) →
    ∃ a ms, (∀ x ∈ ms, m ∣ x) ∧
      ∀ t ∈ ipoints ns, (L.map fun D => F D t).sum = a + (List.zipWith (· * ·) ms t).sum
  | [], _ => ⟨0, [], fun x hx => absurd hx List.not_mem_nil, fun t _ => by simp⟩
  | D :: L, h => by
    obtain ⟨a, ms, hms, hD⟩ := h D List.mem_cons_self
    obtain ⟨a', ms', hms', hL⟩ :=
      affine_sum m ns F L (fun D' hD' => h D' (List.mem_cons_of_mem _ hD'))
    refine ⟨a + a', addPad ms ms', dvd_addPad hms hms', fun t ht => ?_⟩
    rw [List.map_cons, List.sum_cons, hD t ht, hL t ht, sum_addPad]
    ring

/-- Count of the points of chosen boxes of one cut before a point, in lexicographic
order, is affine on each box of a cut whose reads dominate its reads, its coefficients
multiples of `m` where the box's steps are multiples of `m` times the cut's. -/
theorem run_affine {ns ms : List ℕ} {reads₁ reads₂ : List BoxRead}
    (hlen : ∀ r ∈ reads₁, r.steps.length ≤ ns.length) (hdom : Dominates reads₂ reads₁)
    (L : List (List Progression)) (hL : ∀ D ∈ L, D ∈ cutBox ns reads₁) {B : List Progression}
    (hB : B ∈ cutBox (ns ++ ms) reads₂) (m : ℕ)
    (hdvd : ∀ C ∈ cutBox ns reads₁, ∀ i (h₁ : i < C.length) (h₂ : i < B.length),
      C[i].step * m ∣ B[i].step) :
    ∃ a cs, (∀ c ∈ cs, m ∣ c) ∧ ∀ t ∈ ipoints (B.map (·.count)),
      (L.map fun D => lexCount D ((pointAt B t).take ns.length)).sum =
        a + (List.zipWith (· * ·) cs t).sum := by
  obtain ⟨C, hC, hw⟩ := cutBox_refines ns ms reads₁ reads₂ hlen hdom B hB
  have hCl := length_of_cutBox hC
  refine affine_sum m (B.map (·.count)) (fun D t => lexCount D ((pointAt B t).take ns.length))
    L fun D hD => ?_
  obtain ⟨a, ms', hlin⟩ := lexCount_affine ns reads₁ hC (hL D hD)
  obtain ⟨c, cs, hcs, hcomp⟩ :=
    affine_within m C B (by rw [hCl]; exact hw) (step_of_cutBox hC) (hdvd C hC) ms'
  refine ⟨a + c, cs, hcs, fun t ht => ?_⟩
  have := hcomp a (lexCount D) hlin t ht
  rw [hCl] at this
  exact this

/-- Every function affine on the index tuples of counts `ns`
is its value at the origin plus the multiples of `corners`. -/
theorem corners_eq : ∀ (ns : List ℕ) (f : List ℕ → ℕ) (a : ℕ) (ms : List ℕ),
    (∀ t ∈ ipoints ns, f t = a + (List.zipWith (· * ·) ms t).sum) →
    ∀ t ∈ ipoints ns, f t = f (ns.map fun _ => 0) + (List.zipWith (· * ·) (corners ns f) t).sum
  | [], f, a, ms, h, t, ht => by
    simp only [ipoints, List.mem_singleton] at ht
    subst ht
    simp
  | n :: ns, f, a, ms, h, t, ht => by
    obtain ⟨s, hs, t', ht', rfl⟩ := mem_ipoints_cons.mp ht
    have hz := zeros_mem ht'
    have hf : ∀ i < n, ∀ u ∈ ipoints ns,
        f (i :: u) = a + ms.headD 0 * i + (List.zipWith (· * ·) ms.tail u).sum := by
      intro i hi u hu
      rw [h (i :: u) (mem_ipoints_cons.mpr ⟨i, hi, u, hu, rfl⟩), sum_zipWith_cons, Nat.add_assoc]
    have hc : (if 1 < n then f (1 :: ns.map fun _ => 0) - f (0 :: ns.map fun _ => 0) else 0) *
        s = ms.headD 0 * s := by
      by_cases h1 : 1 < n
      · rw [ite_eq_left h1, hf 1 h1 _ hz, hf 0 (by omega) _ hz, sum_zipWith_zeros]
        simp
      · rw [ite_eq_right h1]
        have : s = 0 := by omega
        subst this
        simp
    have ih := corners_eq ns (fun u => f (0 :: u)) a ms.tail (fun u hu => by
      show f (0 :: u) = a + (List.zipWith (· * ·) ms.tail u).sum
      rw [hf 0 (by omega) u hu, Nat.mul_zero, Nat.add_zero]) t' ht'
    rw [hf 0 (by omega) t' ht', hf 0 (by omega) _ hz, sum_zipWith_zeros] at ih
    simp only [List.map_cons, corners, List.zipWith_cons_cons, List.sum_cons]
    rw [hc, hf s hs t' ht', hf 0 (by omega) _ hz, sum_zipWith_zeros]
    omega

end Forms

end Heka.Sound
