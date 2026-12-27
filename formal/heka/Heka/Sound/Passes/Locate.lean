-- SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
-- SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
-- SPDX-License-Identifier: MIT OR Apache-2.0

module

public import Heka.Sound.Frames

/-!
# Reads located on passes

The class sweep must find the frames G's run reads from for a read made on a box of passes,
without walking frames. `Frames.locate` walks out from the reader's frame to the scope
holding both reader and target, then in through the exit of each loop below that scope. On
points this keeps the counters of the scope holding both and appends the trip of each loop
it enters, the box `Env.readBox` gives (`locate_box`). The read reaches a frame exactly
where that point is a pass of the target's scope, the frame at the point's place among
the scope's passes. A class read thereby covers each read a frame makes on one of its passes.

Outward, a frame's parent frame is the frame of its pass's prefix (`at_parent`), which carries
`locate_up` from frames to points (`locate_out`). Inward from a scope on the target's chain,
`locate` folds the exits of the loops below it (`locate_within`), one loop at a time from the bottom
(`locate_into`), and each exit is the pass at its loop's trip (`exitAt_eq`, `locate_down_points`).
-/

@[expose] public section

namespace Heka.Sound

open Statement Hekate Heka.Check

variable {fixed : List FixedRead}
variable {cutBound : ℕ}

section Locate

/-- Where `passClasses` accepts, every loop's parent is an earlier loop. -/
theorem classes_earlier {cx : Context} {index : ℕ} {table : Graph.Table} {base : Base}
    {b : Certificate.Body} {lcs : Array LoopClasses}
    (h : passClasses cx index table base b fixed cutBound = .ok lcs)
    (hlen : b.loops.length = table.loops.length) : Earlier table base := by
  intro k p hp
  have hk := parentOf_lt hp
  have hsize := (passClasses_at h hlen).1
  obtain ⟨-, -, -, -, -, hlt, -⟩ := loop_at h hlen hk (by omega)
  unfold parentOf at hp
  rw [List.getElem?_eq_getElem hk] at hp
  simp only [Option.bind_some, Option.map_eq_some_iff] at hp
  obtain ⟨g, hg, rfl⟩ := hp
  exact (hlt g hg).2

/-- Parent `passClasses` records for loop `k` is its parent among the table's loops. -/
theorem parent_eq {cx : Context} {index : ℕ} {table : Graph.Table} {base : Base}
    {b : Certificate.Body} {lcs : Array LoopClasses}
    (h : passClasses cx index table base b fixed cutBound = .ok lcs)
    (hlen : b.loops.length = table.loops.length) {k : ℕ} (hk : k < lcs.size) :
    lcs[k].parent = parentOf table base k := by
  have hsize := (passClasses_at h hlen).1
  obtain ⟨-, -, -, -, hpar, -⟩ := loop_at h hlen (by omega) hk
  rw [hpar]
  unfold parentOf
  rw [List.getElem?_eq_getElem (by omega)]
  rfl

/-- Index of a pass among its loop's passes is its global index. -/
theorem getElem?_passList {cx : Context} {index : ℕ} {table : Graph.Table} {base : Base}
    {b : Certificate.Body} {lcs : Array LoopClasses}
    (h : passClasses cx index table base b fixed cutBound = .ok lcs)
    (hlen : b.loops.length = table.loops.length) {k : ℕ} (hk : k < lcs.size) {q : ℕ}
    {y : List ℕ} :
    (passList lcs table.loops.length (some k))[q]? = some y ↔
      y ∈ passList lcs table.loops.length (some k) ∧ lcs[k].global y = q := by
  obtain ⟨-, -, hidx⟩ := passList_spec h hlen k hk
  constructor
  · intro hq
    obtain ⟨hql, rfl⟩ := List.getElem?_eq_some_iff.mp hq
    exact ⟨List.getElem_mem hql, hidx q hql⟩
  · rintro ⟨hy, rfl⟩
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hy
    rw [hidx i hi, List.getElem?_eq_getElem hi]

/-- Parent frame of the frame of pass `x` of loop `e` is the frame of `x`'s prefix. -/
theorem at_parent {env : Env}
    (h : passClasses env.cx env.index env.table env.base env.body fixed cutBound = .ok env.lcs)
    (hlen : env.body.loops.length = env.table.loops.length) {e q : ℕ} {x : List ℕ}
    (he : e < env.lcs.size)
    (hx : (passList env.lcs env.table.loops.length (some e))[q]? = some x) :
    ∃ it, env.frames.at (some e) q = some it ∧
      (passList env.lcs env.table.loops.length (parentOf env.table env.base e))[
        it.parent.getD 0]? = some x.dropLast := by
  refine ⟨_, by rw [at_eq, hx]; rfl, ?_⟩
  have hmem := List.mem_of_getElem? hx
  rw [passList_eq h hlen he] at hmem
  obtain ⟨w, hw, hxw⟩ := List.mem_flatMap.mp hmem
  obtain ⟨hwp, -⟩ := List.mem_filter.mp hw
  obtain ⟨j, -, rfl⟩ := List.mem_map.mp hxw
  rw [List.dropLast_concat, ← parent_eq h hlen he]
  simp only [passFrame, Option.bind_some, Array.getElem?_eq_getElem he]
  cases hpar : env.lcs[e].parent with
  | none =>
    rw [hpar] at hwp
    simp only [passList, List.mem_singleton] at hwp
    subst hwp
    simp [passList]
  | some p =>
    rw [hpar] at hwp
    have hp : p < env.lcs.size := by
      have := passClasses_parents h hlen e he p hpar
      omega
    have hwlen : w.length = env.lcs[p].dims.length :=
      pass_length h hlen hp (((passList_spec h hlen p hp).1 w).mp hwp)
    have hd : 0 < env.lcs[p].dims.length := by
      obtain ⟨-, -, -, -, -, -, -, hpar', -⟩ := loop_at h hlen
        (by have := (passClasses_at h hlen).1; omega) hp
      cases hq : env.lcs[p].parent with
      | none =>
        obtain ⟨-, -, -, -, -, -, htop, -⟩ := loop_at h hlen
          (by have := (passClasses_at h hlen).1; omega) hp
        rw [(htop hq).1]
        simp
      | some r =>
        obtain ⟨_, hdims, -⟩ := hpar' r hq
        rw [hdims]
        simp
    have hglob : env.lcs[p].global (w ++ [j]) = env.lcs[p].global w := by
      rw [← global_take env.lcs[p] hd (w ++ [j]), List.take_append_of_le_length (by omega),
        List.take_of_length_le (by omega)]
    simp only [Array.getElem?_eq_getElem hp, Option.map_some, Option.bind_some, Option.getD_some,
      hglob]
    exact (getElem?_passList h hlen hp).mpr ⟨hwp, rfl⟩

/-- From a scope on the target's chain, `locate` folds the exits of the loops below it. -/
theorem locate_within (f : Frames) (table : Graph.Table) (base : Base) {s target : Option ℕ}
    (hs : s ∈ outward table base table.loops.length target) (q : ℕ) :
    f.locate table base s q target =
      ((outward table base table.loops.length target).takeWhile (· != s)).reverse.foldlM
        (init := q) fun pos s' => match s' with
          | some k => f.exitAt k pos
          | none => none := by
  unfold Frames.locate
  simp only
  obtain ⟨tl, htl⟩ := outward_head (table := table) (base := base) table.loops.length s
  rw [htl]
  simp [hs, List.forIn_cons]
  rfl

/-- From a scope above loop `t`, `locate` reaches `t` through
`t`'s exit in the frame it reaches in `t`'s parent. -/
theorem locate_into {table : Graph.Table} {base : Base} (hE : Earlier table base) (f : Frames)
    {s : Option ℕ} {t : ℕ}
    (ht : t < table.loops.length)
    (hs : s ∈ outward table base table.loops.length (parentOf table base t)) (q : ℕ) :
    f.locate table base s q (some t) =
      (f.locate table base s q (parentOf table base t)).bind (f.exitAt t) := by
  have hne : s ≠ some t := by
    rintro rfl
    cases hp : parentOf table base t with
    | none =>
      rw [hp] at hs
      simp [outward] at hs
    | some p =>
      rw [hp] at hs
      have hpt := hE t p hp
      have := le_of_mem_outward hE p (by omega) t hs
      omega
  have hs' : s ∈ outward table base table.loops.length (some t) := by
    rw [outward_some hE ht]
    exact List.mem_cons_of_mem _ hs
  rw [locate_within f table base hs', locate_within f table base hs, outward_some hE ht]
  have hb : (some t != s) = true := by simpa using hne.symm
  rw [List.takeWhile_cons_of_pos (p := fun x => x != s) hb, List.reverse_cons,
    List.foldlM_append]
  simp only [List.foldlM_cons, List.foldlM_nil, bind_pure, Option.bind_eq_bind]

/-- Loop past the classes has no passes. -/
theorem passList_past {lcs : Array LoopClasses} {l : ℕ} (hl : lcs.size ≤ l) (F : ℕ) :
    passList lcs F (some l) = [] := by
  cases F <;> simp [passList, Array.getElem?_eq_none_iff.mpr hl]

/-- Loop on the chain `outward` walks from loop `k`
encloses `k`, along the parents of the classes. -/
theorem encloses_of_outward {cx : Context} {index : ℕ} {table : Graph.Table} {base : Base}
    {b : Certificate.Body} {lcs : Array LoopClasses}
    (h : passClasses cx index table base b fixed cutBound = .ok lcs)
    (hlen : b.loops.length = table.loops.length) {l : ℕ} :
    ∀ F k, k < F → k < lcs.size → some l ∈ outward table base F (some k) → Encloses lcs l F k
  | 0, _, hkF, _, _ => absurd hkF (Nat.not_lt_zero _)
  | F + 1, k, hkF, hk, hmem => by
    simp only [outward, List.mem_cons, Option.some.injEq] at hmem
    rcases hmem with rfl | hmem
    · exact .inl rfl
    · cases hp : parentOf table base k with
      | none =>
        rw [hp] at hmem
        simp [outward] at hmem
      | some p =>
        rw [hp] at hmem
        have hpk := classes_earlier h hlen k p hp
        exact .inr ⟨lcs[k], p, Array.getElem?_eq_getElem hk, by rw [parent_eq h hlen hk, hp],
          encloses_of_outward h hlen F p (by omega) (by omega) hmem⟩

/-- Pass of a scope has one counter per counter of the scope's classes. -/
theorem passList_length {cx : Context} {index : ℕ} {table : Graph.Table} {base : Base}
    {b : Certificate.Body} {lcs : Array LoopClasses}
    (h : passClasses cx index table base b fixed cutBound = .ok lcs)
    (hlen : b.loops.length = table.loops.length) {s : Option ℕ} {q : ℕ} {z : List ℕ}
    (hz : (passList lcs table.loops.length s)[q]? = some z) :
    z.length = ((s.bind fun l => lcs[l]?).map (·.dims.length)).getD 0 := by
  have hzm := List.mem_of_getElem? hz
  cases s with
  | none =>
    simp only [passList, List.mem_singleton] at hzm
    simp [hzm]
  | some l =>
    by_cases hl : l < lcs.size
    · simp only [Option.bind_some, Array.getElem?_eq_getElem hl, Option.map_some,
        Option.getD_some]
      exact pass_length h hlen hl (((passList_spec h hlen l hl).1 z).mp hzm)
    · rw [passList_past (by omega)] at hzm
      exact absurd hzm List.not_mem_nil

/-- Passes of a scope are distinct. -/
theorem pass_ipoints {cx : Context} {index : ℕ} {table : Graph.Table} {base : Base}
    {b : Certificate.Body} {lcs : Array LoopClasses}
    (h : passClasses cx index table base b fixed cutBound = .ok lcs)
    (hlen : b.loops.length = table.loops.length) {s : Option ℕ} {q : ℕ} {z : List ℕ}
    (hz : (passList lcs table.loops.length s)[q]? = some z) :
    z ∈ ipoints (((s.bind fun l => lcs[l]?).map (·.dims)).getD []) := by
  have hzm := List.mem_of_getElem? hz
  cases s with
  | none =>
    simp only [passList, List.mem_singleton] at hzm
    subst hzm
    simp [ipoints]
  | some l =>
    by_cases hl : l < lcs.size
    · simp only [Option.bind_some, Array.getElem?_eq_getElem hl, Option.map_some,
        Option.getD_some]
      obtain ⟨C, hC, -, hzC⟩ := ((passList_spec h hlen l hl).1 z).mp hzm
      exact mem_of_cutBox (classes_cut h hlen hl C hC) hzC
    · rw [passList_past (by omega)] at hzm
      exact absurd hzm List.not_mem_nil

/-- Index point of a scope out from `target`, followed by the exit
of each loop between them, is an index point of `target`. -/
theorem ipoints_down {cx : Context} {index : ℕ} {table : Graph.Table} {base : Base}
    {b : Certificate.Body} {lcs : Array LoopClasses}
    (h : passClasses cx index table base b fixed cutBound = .ok lcs)
    (hlen : b.loops.length = table.loops.length) :
    ∀ {target : Option ℕ}, (∀ t, target = some t → t < table.loops.length) →
    ∀ {s : Option ℕ}, s ∈ outward table base table.loops.length target →
    ∀ {E : List ℕ}, ((outward table base table.loops.length target).takeWhile
      (· != s)).reverse.mapM id = some E →
    ∀ {z : List ℕ}, z ∈ ipoints (((s.bind fun l => lcs[l]?).map (·.dims)).getD []) →
    z ++ E.map (fun l => ((lcs[l]?).map (·.trip)).getD 0) ∈
      ipoints (((target.bind fun l => lcs[l]?).map (·.dims)).getD []) := by
  have hE := classes_earlier h hlen
  have hsize := (passClasses_at h hlen).1
  have hself : ∀ {s : Option ℕ} {E : List ℕ},
      ((outward table base table.loops.length s).takeWhile (· != s)).reverse.mapM id =
        some E → E = [] := by
    intro s E hEm
    obtain ⟨tl, htl⟩ := outward_head (table := table) (base := base) table.loops.length s
    rw [htl, List.takeWhile_cons_of_neg (p := fun x => x != s) (by simp)] at hEm
    simp only [List.reverse_nil, List.mapM_nil, Option.pure_def, Option.some.injEq] at hEm
    exact hEm.symm
  intro target hvalid
  cases target with
  | none =>
    intro s hs E hEm z hz
    simp only [outward, List.mem_singleton] at hs
    subst hs
    rw [hself hEm, List.map_nil, List.append_nil]
    exact hz
  | some t =>
    have ht := hvalid t rfl
    clear hvalid
    induction t using Nat.strong_induction_on with
    | _ t ih =>
      intro s hs E hEm z hz
      by_cases hst : s = some t
      · subst hst
        rw [hself hEm, List.map_nil, List.append_nil]
        exact hz
      have htl : t < lcs.size := by omega
      rw [outward_some hE ht] at hs hEm
      have hs' : s ∈ outward table base table.loops.length (parentOf table base t) := by
        rcases List.mem_cons.mp hs with h' | h'
        · exact absurd h' hst
        · exact h'
      have hb : (some t != s) = true := by simpa using Ne.symm hst
      rw [List.takeWhile_cons_of_pos (p := fun x => x != s) hb, List.reverse_cons,
        List.mapM_append] at hEm
      simp only [List.mapM_cons, List.mapM_nil, id, Option.pure_def, Option.bind_eq_bind,
        Option.bind_some, Option.bind_eq_some_iff, Option.some.injEq] at hEm
      obtain ⟨E', hE', rfl⟩ := hEm
      have hw : z ++ E'.map (fun l => ((lcs[l]?).map (·.trip)).getD 0) ∈
          ipoints ((((parentOf table base t).bind fun l => lcs[l]?).map (·.dims)).getD []) := by
        cases hp : parentOf table base t with
        | none =>
          rw [hp] at hs' hE'
          simp only [outward, List.mem_singleton] at hs'
          subst hs'
          rw [hself hE', List.map_nil, List.append_nil]
          exact hz
        | some p =>
          rw [hp] at hs' hE'
          exact ih p (hE t p hp) (by have := hE t p hp; omega) hs' hE' hz
      obtain ⟨-, -, -, -, -, -, htop, hpar, -⟩ := loop_at h hlen ht htl
      rw [List.map_append, List.map_singleton, ← List.append_assoc]
      simp only [Option.bind_some, Array.getElem?_eq_getElem htl, Option.map_some,
        Option.getD_some]
      have hdims : lcs[t].dims = ((((parentOf table base t).bind fun l => lcs[l]?).map
          (·.dims)).getD []) ++ [lcs[t].trip + 1] := by
        rw [← parent_eq h hlen htl]
        cases hq : lcs[t].parent with
        | none =>
          rw [(htop hq).1]
          rfl
        | some p =>
          obtain ⟨hp, hd, -⟩ := hpar p hq
          rw [hd]
          simp [Array.getElem?_eq_getElem hp]
      rw [hdims]
      exact mem_ipoints_snoc.mpr ⟨_, hw, lcs[t].trip, by omega, rfl⟩

/-- Passes `passList` lists for a scope are distinct. -/
theorem passList_nodup (lcs : Array LoopClasses) {cx : Context} {index : ℕ}
    {table : Graph.Table} {base : Base} {b : Certificate.Body}
    (h : passClasses cx index table base b fixed cutBound = .ok lcs)
    (hlen : b.loops.length = table.loops.length) :
    ∀ s : Option ℕ, (passList lcs table.loops.length s).Nodup
  | none => by simp [passList]
  | some k => by
    by_cases hk : k < lcs.size
    · exact nodup_of_sorted (passList_spec h hlen k hk).2.1
    · rw [passList_past (by omega)]
      exact List.nodup_nil

/-- Pass of loop `t` ending on counter `j` is a pass of
its parent `t` runs on, followed by `j` up to the trip. -/
theorem getElem?_snoc {cx : Context} {index : ℕ} {table : Graph.Table} {base : Base}
    {b : Certificate.Body} {lcs : Array LoopClasses}
    (h : passClasses cx index table base b fixed cutBound = .ok lcs)
    (hlen : b.loops.length = table.loops.length) {t : ℕ} (ht : t < lcs.size) {q j : ℕ}
    {w : List ℕ} :
    (passList lcs table.loops.length (some t))[q]? = some (w ++ [j]) ↔
      w ∈ passList lcs table.loops.length lcs[t].parent ∧ runsOn lcs[t] w = true ∧
        j < lcs[t].trip + 1 ∧ lcs[t].global (w ++ [j]) = q := by
  rw [getElem?_passList h hlen ht, passList_eq h hlen ht]
  simp only [List.mem_flatMap, List.mem_filter, runPasses, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨⟨w', ⟨hw', hr⟩, j', hj', heq⟩, hq⟩
    obtain ⟨rfl, hjj⟩ := List.append_inj' heq rfl
    simp only [List.cons.injEq, and_true] at hjj
    subst hjj
    exact ⟨hw', hr, hj', hq⟩
  · rintro ⟨hw, hr, hj, hq⟩
    exact ⟨⟨w, ⟨hw, hr⟩, j, hj, rfl⟩, hq⟩

/-- From a scope on the target's chain, a read at pass `z` reaches the frame
of `z` followed by the trip of each loop below it, where that is a pass. -/
theorem locate_down_points {env : Env}
    (h : passClasses env.cx env.index env.table env.base env.body fixed cutBound = .ok env.lcs)
    (hlen : env.body.loops.length = env.table.loops.length) :
    ∀ {target : Option ℕ}, (∀ t, target = some t → t < env.table.loops.length) →
    ∀ {s : Option ℕ}, s ∈ outward env.table env.base env.table.loops.length target →
    ∀ {E : List ℕ}, ((outward env.table env.base env.table.loops.length target).takeWhile
      (· != s)).reverse.mapM id = some E →
    ∀ {q : ℕ} {z : List ℕ}, (passList env.lcs env.table.loops.length s)[q]? = some z →
    ∀ q', env.frames.locate env.table env.base s q target = some q' ↔
      (passList env.lcs env.table.loops.length target)[q']? =
        some (z ++ E.map fun l => ((env.lcs[l]?).map (·.trip)).getD 0) := by
  have hE := classes_earlier h hlen
  have hsize := (passClasses_at h hlen).1
  have hself : ∀ {s : Option ℕ} {E : List ℕ} {q : ℕ} {z : List ℕ},
      ((outward env.table env.base env.table.loops.length s).takeWhile
        (· != s)).reverse.mapM id = some E →
      (passList env.lcs env.table.loops.length s)[q]? = some z → ∀ q',
      env.frames.locate env.table env.base s q s = some q' ↔
        (passList env.lcs env.table.loops.length s)[q']? =
          some (z ++ E.map fun l => ((env.lcs[l]?).map (·.trip)).getD 0) := by
    intro s E q z hEm hz q'
    obtain ⟨tl, htl⟩ := outward_head (table := env.table) (base := env.base)
      env.table.loops.length s
    rw [htl, List.takeWhile_cons_of_neg (p := fun x => x != s) (by simp)] at hEm
    simp only [List.reverse_nil, List.mapM_nil, Option.pure_def, Option.some.injEq] at hEm
    subst hEm
    rw [locate_self, List.map_nil, List.append_nil, Option.some.injEq]
    constructor
    · rintro rfl
      exact hz
    · intro hz'
      exact (List.Nodup.getElem?_inj (List.getElem?_eq_some_iff.mp hz).1
        (passList_nodup env.lcs h hlen s)).mp (hz.trans hz'.symm)
  have hnone : ∀ {s : Option ℕ}, s ∈ outward env.table env.base env.table.loops.length none →
      ∀ {E : List ℕ}, ((outward env.table env.base env.table.loops.length none).takeWhile
        (· != s)).reverse.mapM id = some E →
      ∀ {q : ℕ} {z : List ℕ}, (passList env.lcs env.table.loops.length s)[q]? = some z →
      ∀ q', env.frames.locate env.table env.base s q none = some q' ↔
        (passList env.lcs env.table.loops.length none)[q']? =
          some (z ++ E.map fun l => ((env.lcs[l]?).map (·.trip)).getD 0) := by
    intro s hs E hEm q z hz q'
    simp only [outward, List.mem_singleton] at hs
    subst hs
    exact hself hEm hz q'
  intro target hvalid
  cases target with
  | none => exact hnone
  | some t =>
    have ht := hvalid t rfl
    clear hvalid
    induction t using Nat.strong_induction_on with
    | _ t ih =>
      intro s hs E hEm q z hz q'
      by_cases hst : s = some t
      · subst hst
        exact hself hEm hz q'
      have htl : t < env.lcs.size := by omega
      rw [outward_some hE ht] at hs hEm
      have hs' : s ∈ outward env.table env.base env.table.loops.length (parentOf env.table
          env.base t) := by
        rcases List.mem_cons.mp hs with h' | h'
        · exact absurd h' hst
        · exact h'
      have hb : (some t != s) = true := by simpa using Ne.symm hst
      rw [List.takeWhile_cons_of_pos (p := fun x => x != s) hb, List.reverse_cons,
        List.mapM_append] at hEm
      simp only [List.mapM_cons, List.mapM_nil, id, Option.pure_def, Option.bind_eq_bind,
        Option.bind_some, Option.bind_eq_some_iff, Option.some.injEq] at hEm
      obtain ⟨E', hE', rfl⟩ := hEm
      have hpar : ∀ q1, env.frames.locate env.table env.base s q
          (parentOf env.table env.base t) = some q1 ↔
          (passList env.lcs env.table.loops.length (parentOf env.table env.base t))[q1]? =
            some (z ++ E'.map fun l => ((env.lcs[l]?).map (·.trip)).getD 0) := by
        cases hp : parentOf env.table env.base t with
        | none =>
          rw [hp] at hs' hE'
          exact hnone hs' hE' hz
        | some p =>
          rw [hp] at hs' hE'
          have hpt := hE t p hp
          exact ih p hpt (by omega) hs' hE' hz
      rw [locate_into hE env.frames ht hs', Option.bind_eq_some_iff, List.map_append,
        List.map_singleton, Array.getElem?_eq_getElem htl, Option.map_some, Option.getD_some,
        ← List.append_assoc, getElem?_snoc h hlen htl, parent_eq h hlen htl]
      simp only [hpar, exitAt_eq htl, parent_eq h hlen htl]
      constructor
      · rintro ⟨q1, hq1, hex⟩
        rw [hq1, Option.bind_some] at hex
        split_ifs at hex with hr
        exact ⟨List.mem_of_getElem? hq1, hr, by omega, Option.some.inj hex⟩
      · rintro ⟨hw, hr, -, hq⟩
        obtain ⟨i, hi, hiw⟩ := List.getElem_of_mem hw
        refine ⟨i, by rw [List.getElem?_eq_getElem hi, hiw], ?_⟩
        rw [List.getElem?_eq_getElem hi, hiw, Option.bind_some]
        simp only [hr, ↓reduceIte, hq]

/-- Out from the reader, `locate` reaches the scope holding both
reader and target, at the frame of a prefix of the reader's pass. -/
theorem locate_out {env : Env}
    (h : passClasses env.cx env.index env.table env.base env.body fixed cutBound = .ok env.lcs)
    (hlen : env.body.loops.length = env.table.loops.length) (target : Option ℕ) :
    ∀ (from_ : Option ℕ) {m : Option ℕ},
      (outward env.table env.base env.table.loops.length from_).find?
        (outward env.table env.base env.table.loops.length target).contains = some m →
      ∀ {q : ℕ} {x : List ℕ}, (passList env.lcs env.table.loops.length from_)[q]? = some x →
      ∃ qm z, (passList env.lcs env.table.loops.length m)[qm]? = some z ∧ z <+: x ∧
        env.frames.locate env.table env.base from_ q target =
          env.frames.locate env.table env.base m qm target := by
  have hE := classes_earlier h hlen
  have hsize := (passClasses_at h hlen).1
  have hhead : ∀ {from_ m : Option ℕ},
      (outward env.table env.base env.table.loops.length from_).find?
        (outward env.table env.base env.table.loops.length target).contains = some m →
      from_ ∈ outward env.table env.base env.table.loops.length target → m = from_ := by
    intro from_ m hm hin
    obtain ⟨tl, htl⟩ := outward_head (table := env.table) (base := env.base)
      env.table.loops.length from_
    have hc : (outward env.table env.base env.table.loops.length target).contains from_ =
        true := by simpa using hin
    rw [htl, List.find?_cons, hc, Option.some.injEq] at hm
    exact hm.symm
  have hnone : ∀ {m : Option ℕ},
      (outward env.table env.base env.table.loops.length none).find?
        (outward env.table env.base env.table.loops.length target).contains = some m →
      ∀ {q : ℕ} {x : List ℕ}, (passList env.lcs env.table.loops.length none)[q]? = some x →
      ∃ qm z, (passList env.lcs env.table.loops.length m)[qm]? = some z ∧ z <+: x ∧
        env.frames.locate env.table env.base none q target =
          env.frames.locate env.table env.base m qm target := by
    intro m hm q x hx
    have hfind := List.find?_some hm
    have hmem := List.mem_of_find?_eq_some hm
    simp only [outward, List.mem_singleton] at hmem
    subst hmem
    exact ⟨q, x, hx, List.prefix_refl x, rfl⟩
  intro from_
  cases from_ with
  | none => exact hnone
  | some e =>
    induction e using Nat.strong_induction_on with
    | _ e ih =>
      intro m hm q x hx
      by_cases he : e < env.lcs.size
      · by_cases hin : some e ∈ outward env.table env.base env.table.loops.length target
        · obtain rfl := hhead hm hin
          exact ⟨q, x, hx, List.prefix_refl x, rfl⟩
        · obtain ⟨it, hit, hpx⟩ := at_parent h hlen he hx
          rw [locate_up hE (by omega) hit hin]
          have hc : (outward env.table env.base env.table.loops.length target).contains
              (some e) = false := by simpa using hin
          rw [outward_some hE (by omega), List.find?_cons, hc] at hm
          have hstep : ∃ qm z, (passList env.lcs env.table.loops.length m)[qm]? = some z ∧
              z <+: x.dropLast ∧ env.frames.locate env.table env.base
                (parentOf env.table env.base e) (it.parent.getD 0) target =
                env.frames.locate env.table env.base m qm target := by
            cases hp : parentOf env.table env.base e with
            | none =>
              rw [hp] at hm hpx
              exact hnone hm hpx
            | some p =>
              rw [hp] at hm hpx
              exact ih p (hE e p hp) hm hpx
          obtain ⟨qm, z, hz, hpre, hloc⟩ := hstep
          exact ⟨qm, z, hz, hpre.trans (List.dropLast_prefix x), hloc⟩
      · rw [passList_past (by omega)] at hx
        simp at hx

/-- Read made at pass `x` of its box reaches the frame of a point of the box
`Env.readBox` gives, where that point is a pass of the target's scope. The box
keeps the read's box on the counters of the scope where reader and target meet
and adds the exit of each loop entered below it, and the point keeps `x` alike. -/
theorem locate_box {env : Env}
    (h : passClasses env.cx env.index env.table env.base env.body fixed cutBound = .ok env.lcs)
    (hlen : env.body.loops.length = env.table.loops.length) {scope target : Option ℕ}
    {B : List Progression} (hvalid : ∀ t, target = some t → t < env.table.loops.length)
    {box : List Progression} (hb : env.readBox scope B target = some box) {q : ℕ} {x : List ℕ}
    (hq : (passList env.lcs env.table.loops.length scope)[q]? = some x) (hx : x ∈ points B) :
    ∃ m T, env.meet scope target = some m ∧
      box = B.take (((m.bind fun l => env.lcs[l]?).map (·.dims.length)).getD 0) ++
        T.map (fun v => ⟨v, 1, 1⟩) ∧
      ∃ y ∈ points box, y = x.take (((m.bind fun l => env.lcs[l]?).map (·.dims.length)).getD 0) ++
        T ∧ y ∈ ipoints (((target.bind fun l => env.lcs[l]?).map (·.dims)).getD []) ∧
      ∀ q', env.frames.locate env.table env.base scope q target = some q' ↔
        (passList env.lcs env.table.loops.length target)[q']? = some y := by
  unfold Env.readBox at hb
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq] at hb
  obtain ⟨m, hm, E, hEm, rfl⟩ := hb
  rw [outwardIn_eq env.parents_eq] at hEm
  have hfind := hm
  rw [Env.meet_eq] at hfind
  obtain ⟨qm, z, hz, hpre, hloc⟩ := locate_out h hlen target scope hfind hq
  have hmem : m ∈ outward env.table env.base env.table.loops.length target := by
    simpa using List.find?_some hfind
  have hkept := passList_length h hlen hz
  have hsingles : E.map (fun l => (⟨((env.lcs[l]?).map (·.trip)).getD 0, 1, 1⟩ :
      Progression)) = (E.map fun l => ((env.lcs[l]?).map (·.trip)).getD 0).map
        fun v => (⟨v, 1, 1⟩ : Progression) := by
    rw [List.map_map]
    rfl
  refine ⟨m, E.map fun l => ((env.lcs[l]?).map (·.trip)).getD 0, hm, by rw [hsingles],
    z ++ E.map fun l => ((env.lcs[l]?).map (·.trip)).getD 0, ?_,
    by rw [← hkept, ← List.prefix_iff_eq_take.mp hpre],
    ipoints_down h hlen hvalid hmem hEm (pass_ipoints h hlen hz), fun q' => ?_⟩
  · rw [← hkept, hsingles]
    refine append_mem_points ?_ (singles_mem_points _)
    have htake := take_points z.length hx
    rwa [← List.prefix_iff_eq_take.mp hpre] at htake
  · rw [hloc]
    exact locate_down_points h hlen hvalid hmem hEm hz q'

end Locate

end Heka.Sound
