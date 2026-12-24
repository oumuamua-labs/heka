-- SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
-- SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
-- SPDX-License-Identifier: MIT OR Apache-2.0

module

public import Heka.Sound.Passes.Points

/-!
# Columns stable on a class

Checks made on one pass of a class hold for every pass of it when everything they read
takes one value on the class. A column of G read at the global index of a loop the pass
stands in takes one value on each class whose cut holds the reads `columnReads` gives
(`column_stable`). The column keeps one value between its breakpoints and repeats
with its period, and those reads put no breakpoint and no change of residue inside
a class. `marks_stable` builds on it for the selectors and guards G decides on a pass.
-/

@[expose] public section

namespace Heka.Sound

open Statement Hekate Heka.Check

variable {fixed : List FixedRead}
variable {cutBound : ℕ}

section Stability

/-- Global index of a point reads only its first coordinates, one per counter of the loop. -/
theorem global_take (K : LoopClasses) (hd : 0 < K.dims.length) (x : List ℕ) :
    K.global (x.take K.dims.length) = K.global x := by
  unfold LoopClasses.global
  rw [List.take_take, Nat.min_eq_left (Nat.sub_le _ _)]
  congr 1
  have hlt : K.dims.length - 1 < K.dims.length := by omega
  simp only [List.getD_eq_getElem?_getD, List.getElem?_take, hlt, ↓reduceIte]

/-- Weighted sum `cs · z` reads only the first `cs.length` coordinates of `z`. -/
theorem sum_zipWith_take : ∀ (cs z : List ℕ),
    (List.zipWith (· * ·) cs z).sum = (List.zipWith (· * ·) cs (z.take cs.length)).sum
  | [], _ => by simp
  | _ :: _, [] => by simp
  | c :: cs, x :: z => by simp [sum_zipWith_take cs z]

/-- Weighted sum with the unit weight at `i` picks coordinate `i`. -/
theorem sum_unit : ∀ (i : ℕ) (z : List ℕ),
    (List.zipWith (· * ·) (List.replicate i 0 ++ [1]) z).sum = z.getD i 0
  | 0, [] => by simp
  | 0, _ :: _ => by simp
  | _ + 1, [] => by simp
  | i + 1, _ :: z => by simp [List.replicate_succ, sum_unit i z]

/-- Period of each shape of G (`shapePeriod`) is positive. -/
theorem shapePeriod_pos (s : Graph.Shape) : 0 < shapePeriod s := by
  cases s <;> simp [shapePeriod]

/-- Column read one row further on each pass repeats with its row period, at least 1 (`cycle`). -/
theorem cycle_one (x : ℕ) : cycle 1 x = max x 1 := by
  simp [cycle]

/-- Read of period `P` on counter `i` alone, with no breakpoints and comparing no neighbors,
looks at coordinate `i` as the same read stepping one row a pass (`BoxRead.at`). -/
theorem at_unit (P base w : ℕ) : ∀ i,
    (⟨#[], .nil, P, base, List.replicate i 0 ++ [1], w, []⟩ : BoxRead).at i =
      ⟨#[], .nil, P, base, [1], w, []⟩
  | 0 => rfl
  | i + 1 => by
    have hin :
        (⟨#[], .nil, P, base, List.replicate (i + 1) 0 ++ [1], w, []⟩ : BoxRead).inner 0 true =
          ⟨#[], .nil, P, base, List.replicate i 0 ++ [1], w, []⟩ := by
      simp [BoxRead.inner, List.replicate_succ]
    rw [BoxRead.at, hin]
    exact at_unit P base w i

/-- Read stepping one row a pass, with no breakpoints and comparing no
neighbors, cuts its coordinate by its period, at least 1. -/
theorem pieceCycle_unit (P base w n w' : ℕ) :
    (⟨#[], .nil, P, base, [1], w, []⟩ : BoxRead).pieceCycle n w' = max P 1 := by
  simp [BoxRead.pieceCycle, BoxRead.compares, cycle_one]

/-- Every point of a box is the point at some index point of its counts (`pointAt`). -/
theorem points_pointAt : ∀ {B : List Progression} {x : List ℕ}, x ∈ points B →
    ∃ t ∈ ipoints (B.map (·.count)), x = pointAt B t
  | [], x, hx => by
    simp only [points, List.mem_singleton] at hx
    subst hx
    exact ⟨[], by simp [ipoints], rfl⟩
  | _ :: _, _, hx => by
    obtain ⟨v, hv, x', hx', rfl⟩ := mem_points_cons.mp hx
    obtain ⟨i, hi, rfl⟩ := List.mem_range'.mp hv
    obtain ⟨t', ht', rfl⟩ := points_pointAt hx'
    refine ⟨i :: t', by rw [List.map_cons]; exact mem_ipoints_cons.mpr ⟨i, hi, t', ht', rfl⟩, ?_⟩
    rw [pointAt_cons, Nat.mul_comm]

/-- Weighted sum with every weight a multiple of `m` is a multiple of `m`. -/
theorem dvd_sum_zipWith {m : ℕ} : ∀ {cs : List ℕ} (t : List ℕ), (∀ c ∈ cs, m ∣ c) →
    m ∣ (List.zipWith (· * ·) cs t).sum
  | [], _, _ => by simp
  | _ :: _, [], _ => by simp
  | c :: cs, x :: t, h => by
    simp only [List.zipWith_cons_cons, List.sum_cons]
    exact Nat.dvd_add (Dvd.dvd.mul_right (h c List.mem_cons_self) x)
      (dvd_sum_zipWith t fun c' hc' => h c' (List.mem_cons_of_mem _ hc'))

/-- Value read at the global index of a loop a pass stands in, stable between its
breakpoints and on its period, takes one value on each pass class of a loop whose
cut holds the reads that `columnReads` gives those breakpoints and that period. -/
theorem column_stable {cx : Context} {index : ℕ} {table : Graph.Table} {base : Base}
    {b : Certificate.Body} {lcs : Array LoopClasses}
    (h : passClasses cx index table base b fixed cutBound = .ok lcs)
    (hlen : b.loops.length = table.loops.length) {k : ℕ} (hk : k < lcs.size)
    {C : PassClass} (hC : C ∈ lcs[k].classes) (hm : C.member = true)
    {idx : ℕ} {o : LoopClasses} (ho : enclosing lcs idx table.loops.length (some k) = some o)
    {breaks : List ℕ} {period : ℕ} {rs : List BoxRead}
    (hrs : columnReads index o breaks period = .ok rs) (hP : 0 < period) {α : Type}
    {f : ℕ → α} (hf : Stable f breaks period) (hin : ∀ r ∈ rs, r ∈ lcs[k].reads)
    {z z' : List ℕ}
    (hz : z ∈ points C.box) (hz' : z' ∈ points C.box) :
    f (o.global z) = f (o.global z') := by
  have hsize := (passClasses_at h hlen).1
  obtain ⟨a, ha, hla, -⟩ := enclosing_spec lcs idx _ k o ho
  have hak : a < lcs.size := (Array.getElem?_eq_some_iff.mp hla).1
  have hoa : lcs[a] = o := Option.some.inj ((Array.getElem?_eq_getElem hak).symm.trans hla)
  obtain ⟨_, hwz⟩ := pass_prefix h hlen _ a k ha hk z ⟨C, hC, hm, hz⟩
  obtain ⟨_, hwz'⟩ := pass_prefix h hlen _ a k ha hk z' ⟨C, hC, hm, hz'⟩
  obtain ⟨-, -, -, -, -, -, htopO, hparO, hrunsO, -, ⟨_, _, hreadsO, -⟩, -⟩ :=
    loop_at h hlen (by omega) hak
  rw [hoa] at htopO hparO hrunsO hreadsO
  have hdpos : 0 < o.dims.length := hoa ▸ dims_pos h hlen hak
  have hB := classes_cut h hlen hk C hC
  have hval : ∀ r ∈ rs, (∀ b ∈ r.breaks, b ≤ r.eval z ↔ b ≤ r.eval z') ∧
      r.eval z % max r.period 1 = r.eval z' % max r.period 1 := fun r hr => by
    obtain ⟨-, hw, hd⟩ := (columnReads_ok hrs).2.2.2 r hr
    obtain ⟨hside, hmod⟩ := cutBox_value hB hz hz' (hin r hr) (by omega)
    exact ⟨hside, hmod (by simp [hd])⟩
  have hwz₀ : IsPass lcs[a] (z.take o.dims.length) := by rw [← hoa]; exact hwz
  have hwz₀' : IsPass lcs[a] (z'.take o.dims.length) := by rw [← hoa]; exact hwz'
  rw [← global_take o hdpos z, ← global_take o hdpos z']
  apply hf
  · intro bk hbk
    by_cases hbt : o.total ≤ bk
    · have h₁ := (global_mono h hlen hak hwz₀ hwz₀).2
      have h₂ := (global_mono h hlen hak hwz₀' hwz₀').2
      rw [hoa] at h₁ h₂
      constructor <;> intro _ <;> omega
    · obtain ⟨p, hp, ts, _, hrb, hts⟩ := (columnReads_ok hrs).1 bk hbk (by omega)
      obtain ⟨hpass, hgp⟩ := rank_pass h hlen hak (g := bk) (p := p) (by rw [hoa]; exact hp)
      rw [hoa] at hgp
      replace hpass : IsPass lcs[a] (p ++ [bk % (o.trip + 1)]) := by
        rw [hoa] at hpass ⊢
        exact hpass
      have hside := (hval _ hrb).1 _ hts
      simp only [BoxRead.eval, Nat.zero_add] at hside
      rw [sum_zipWith_take (radix o.dims) z, sum_zipWith_take (radix o.dims) z',
        length_radix] at hside
      have hpi : p ++ [bk % (o.trip + 1)] ∈ ipoints o.dims := by
        obtain ⟨C', hC', -, hpC⟩ := hpass
        have := mem_of_cutBox (classes_cut h hlen hak C' hC') hpC
        rwa [hoa] at this
      have key : ∀ w, IsPass lcs[a] w →
          (bk ≤ o.global w ↔ (List.zipWith (· * ·) (radix o.dims)
            (p ++ [bk % (o.trip + 1)])).sum ≤
              (List.zipWith (· * ·) (radix o.dims) w).sum) := by
        intro w hw
        have hwi : w ∈ ipoints o.dims := by
          obtain ⟨C', hC', -, hwC⟩ := hw
          have := mem_of_cutBox (classes_cut h hlen hak C' hC') hwC
          rwa [hoa] at this
        constructor
        · intro hle
          by_contra hlt
          have hlex := (mixed_lex hwi hpi).mp (Nat.lt_of_not_le hlt)
          have := (global_mono h hlen hak hw hpass).1 hlex
          rw [hoa, hgp] at this
          omega
        · intro hle
          by_cases heq : w = p ++ [bk % (o.trip + 1)]
          · rw [heq, hgp]
          · rcases lexLt_total ((length_of_ipoints hwi).trans (length_of_ipoints hpi).symm) heq
              with hwp | hpw
            · have := (mixed_lex hwi hpi).mpr hwp
              omega
            · have := (global_mono h hlen hak hpass hw).1 hpw
              rw [hoa, hgp] at this
              omega
      rw [key _ hwz₀, key _ hwz₀']
      exact hside
  · by_cases hP1 : period ≤ 1
    · rw [show period = 1 by omega, Nat.mod_one, Nat.mod_one]
    have hown := (columnReads_ok hrs).2.1 (by omega)
    have hodd := (hval _ hown).2
    simp only [BoxRead.eval, Nat.zero_add, sum_unit] at hodd
    rw [show max (period) 1 = period by omega] at hodd
    have hglob : ∀ x : List ℕ, o.global (x.take o.dims.length) =
        (o.runsIn.map fun D => lexCount D (x.take (o.dims.length - 1))).sum * (o.trip + 1) +
          x.getD (o.dims.length - 1) 0 := by
      intro x
      rw [global_take o hdpos, LoopClasses.global, ← hoa, runs_rank h hlen hak]
    rw [hglob z, hglob z']
    set runs := cycle (o.trip + 1) (period) with hruns
    have hR : (o.runsIn.map fun D => lexCount D (z.take (o.dims.length - 1))).sum % runs =
        (o.runsIn.map fun D => lexCount D (z'.take (o.dims.length - 1))).sum % runs := by
      by_cases hr1 : runs ≤ 1
      · rw [show runs = 1 from le_antisymm hr1 (cycle_pos _ _), Nat.mod_one, Nat.mod_one]
      cases hq : o.parent with
      | none =>
        rw [show o.dims.length - 1 = 0 by rw [(htopO hq).1]; rfl, List.take_zero, List.take_zero]
      | some q =>
        obtain ⟨hqk, hdims, houter⟩ := hparO q hq
        have hd : o.dims.length - 1 = lcs[q].dims.length := by
          rw [hdims]
          simp
        obtain ⟨_, ms, hdimsK, hreadsK⟩ := chain_prefix h hlen _ a k ha hk
        rw [hoa] at hdimsK hreadsK
        have hdom : Dominates lcs[k].reads lcs[q].reads := dominates_of_sub fun r hr => by
          apply hreadsK
          rw [hreadsO, houter]
          exact List.mem_append_left _ (List.mem_append_left _ hr)
        have hL : ∀ D ∈ o.runsIn, D ∈ cutBox lcs[q].dims lcs[q].reads := by
          intro D hD
          have hDf : D ∈ frameBoxes lcs (some q) := by
            rw [hrunsO] at hD
            have := (List.mem_filter.mp hD).1
            rwa [hq] at this
          obtain ⟨C', hC', -, rfl⟩ := frameBoxes_mem hqk D hDf
          exact classes_cut h hlen hqk C' hC'
        have hBk : C.box ∈ cutBox (lcs[q].dims ++ ([o.trip + 1] ++ ms)) lcs[k].reads := by
          rw [← List.append_assoc, ← hdims, ← hdimsK]
          exact hB
        obtain ⟨α, cs, hcs, hform⟩ :=
          run_affine (reads_steps h hlen q hqk) hdom o.runsIn hL hBk runs (by
          intro C₀ hC₀ i h₁ h₂
          rw [step_cutBox hC₀ i h₁, step_cutBox hB i h₂]
          have hi : i < o.dims.length - 1 := by
            rw [hd, ← length_of_cutBox hC₀]
            exact h₁
          have hor := (columnReads_ok hrs).2.2.1 (by omega) i hi
          have htake : o.dims.take (o.dims.length - 1) = lcs[q].dims := by
            rw [hdims]
            simp
          rw [houter, htake, ← hruns] at hor
          have hiq : i < lcs[q].dims.length := by
            rw [← length_of_cutBox hC₀]
            exact h₁
          have hik : i < lcs[k].dims.length := by
            rw [← length_of_cutBox hB]
            exact h₂
          have hspos : 0 < (cutSteps lcs[q].reads lcs[q].dims).getD i 0 := by
            rw [cutSteps_getD _ _ hiq]
            omega
          have hdvd := (dvd_foldl_lcm (fun r : BoxRead => (r.at i).pieceCycle
            (lcs[k].dims.getD i 0) (width (r.at i).steps.tail (lcs[k].dims.drop (i + 1))))
            lcs[k].reads 1).2 _ (hin _ hor)
          simp only [at_unit, pieceCycle_unit] at hdvd
          rw [max_eq_left (Nat.mul_pos hspos (cycle_pos _ _))] at hdvd
          rw [cutSteps_getD _ _ hik, max_eq_left (foldl_lcm_pos _ (fun r => pieceCycle_pos _ _ _)
            lcs[k].reads 1 Nat.one_pos)]
          exact hdvd)
        obtain ⟨t, ht, rfl⟩ := points_pointAt hz
        obtain ⟨t', ht', rfl⟩ := points_pointAt hz'
        rw [hd, hform t ht, hform t' ht']
        obtain ⟨X, hX⟩ := dvd_sum_zipWith t hcs
        obtain ⟨Y, hY⟩ := dvd_sum_zipWith t' hcs
        rw [hX, hY, Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left]
    have hPmax : max (period) 1 = period := by omega
    have hrunsP : runs = period / Nat.gcd (o.trip + 1) (period) := by
      rw [hruns]
      unfold cycle
      rw [hPmax]
    rw [hrunsP] at hR
    rw [Nat.add_comm _ (z.getD _ 0), Nat.add_comm _ (z'.getD _ 0), cycle_mod hR]
    exact Nat.ModEq.add_right _ hodd

end Stability

end Heka.Sound
