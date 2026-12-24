-- SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
-- SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
-- SPDX-License-Identifier: MIT OR Apache-2.0

module

public import Heka.Check.Index
public import Heka.Sound.Passes.Points

/-!
# Classes by index, proved

The checks find the classes a box meets through each loop's index (`Heka.Check.Index`), and
the proofs about them read the classes `frameBoxes` lists. The two agree. On the classes
`passClasses` builds, the boxes of each loop's cut and pairwise distinct, the index gives
each class by its index (`classBox_eq`), the classes meeting a box with their indices
(`mem_meeting`), which the search of the cut's tree finds (`mem_meeting_cutTree`), and
no class the loop does not run on that meets the box (`meetsOutside_false`). Ranks read
off the same tree count the passes of a scope's classes before a point (`ranksOf_rank`).
Each check made through the index therefore reads the classes the proofs read.
-/

@[expose] public section

namespace Heka.Sound

open Statement Hekate Heka.Check

variable {fixed : List FixedRead}
variable {cutBound : ℕ}

section Lookup

/-- Map from each entry of a list of distinct entries to its place gives exactly those places. -/
theorem ofList_zipIdx {β : Type} [BEq β] [Hashable β] [LawfulBEq β] {xs : List β}
    (hnd : xs.Nodup) {x : β} {c : ℕ} :
    (Std.HashMap.ofList xs.zipIdx)[x]? = some c ↔ xs[c]? = some x := by
  have hdist : xs.zipIdx.Pairwise fun a b => (a.1 == b.1) = false := by
    have hfst : (xs.zipIdx.map Prod.fst).Nodup := by rw [List.zipIdx_map_fst]; exact hnd
    exact (List.pairwise_map.mp hfst).imp fun hne => beq_eq_false_iff_ne.mpr hne
  constructor
  · intro hx
    by_cases hmem : x ∈ xs
    · obtain ⟨c', hc'⟩ := List.mem_iff_getElem?.mp hmem
      rw [Std.HashMap.getElem?_ofList_of_mem (beq_self_eq_true x) hdist
        (List.mem_zipIdx_iff_getElem?.mpr hc')] at hx
      cases hx
      exact hc'
    · rw [Std.HashMap.getElem?_ofList_of_contains_eq_false (by simpa [List.zipIdx_map_fst])] at hx
      cases hx
  · intro hc
    exact Std.HashMap.getElem?_ofList_of_mem (beq_self_eq_true x) hdist
      (List.mem_zipIdx_iff_getElem?.mpr hc)

variable {env : Env} (hix : env.classIndex = env.lcs.map ClassIndex.of)

include hix in
/-- Box `classBox` gives class `c` of scope `sc` is the one `frameBoxes` lists there. -/
theorem classBox_eq (sc : Option ℕ) (c : ℕ) :
    env.classBox sc c = (frameBoxes env.lcs sc)[c]? := by
  cases sc with
  | none =>
    simp only [Env.classBox, frameBoxes]
    cases c <;> simp
  | some l =>
    simp only [Env.classBox, frameBoxes, hix, Array.getElem?_map]
    cases env.lcs[l]? <;> simp [ClassIndex.of]

include hix in
/-- Classes `meeting` gives scope `sc` for box `B` are those
`frameBoxes` lists that meet the box, each with its index there. -/
theorem mem_meeting
    (h : passClasses env.cx env.index env.table env.base env.body fixed cutBound = .ok env.lcs)
    (hlen : env.body.loops.length = env.table.loops.length) {sc : Option ℕ}
    {B C : List Progression} {c : ℕ} :
    (C, c) ∈ env.meeting sc B ↔ (frameBoxes env.lcs sc)[c]? = some C ∧ (boxInter C B).isSome := by
  cases sc with
  | none =>
    simp only [Env.meeting, frameBoxes]
    cases B with
    | nil =>
      cases c <;> cases C <;> simp [boxInter]
    | cons R B =>
      cases c <;> simp
      rintro rfl
      rfl
  | some l =>
    simp only [Env.meeting, hix, Array.getElem?_map]
    by_cases hl : l < env.lcs.size
    · rw [Array.getElem?_eq_getElem hl, Option.map_some]
      dsimp only
      simp only [frameBoxes, Array.getElem?_eq_getElem hl, Option.map_some, Option.getD_some,
        ClassIndex.of, LoopClasses.tree_eq]
      have hboxes := classes_boxes h hlen hl
      have hnd : ((env.lcs[l].classes.filter PassClass.member).map PassClass.box).Nodup := by
        refine List.Sublist.nodup (List.filter_sublist.map _) ?_
        rw [hboxes]
        exact cutBox_nodup _ _
      rw [List.mem_filterMap]
      constructor
      · rintro ⟨C', hC', hrank⟩
        obtain ⟨c', hc', heq⟩ := Option.map_eq_some_iff.mp hrank
        simp only [Prod.mk.injEq] at heq
        obtain ⟨rfl, rfl⟩ := heq
        exact ⟨(ofList_zipIdx hnd).mp hc', ((mem_meeting_cutTree _ _ B C').mp hC').2⟩
      · rintro ⟨hc, hB⟩
        have hcut : C ∈ cutBox env.lcs[l].dims env.lcs[l].reads := by
          rw [← hboxes]
          exact (List.filter_sublist.map _).subset (List.mem_of_getElem? hc)
        exact ⟨C, (mem_meeting_cutTree _ _ B C).mpr ⟨hcut, hB⟩, by
          rw [(ofList_zipIdx hnd).mpr hc, Option.map_some]⟩
    · rw [Array.getElem?_eq_none (by omega)]
      simp [frameBoxes, Array.getElem?_eq_none (show env.lcs.size ≤ l by omega)]

include hix in
/-- Box `meetsOutside` accepts meets no class of its loop on whose passes the loop does not run. -/
theorem meetsOutside_false
    (h : passClasses env.cx env.index env.table env.base env.body fixed cutBound = .ok env.lcs)
    (hlen : env.body.loops.length = env.table.loops.length) {l : ℕ} (hl : l < env.lcs.size)
    {B : List Progression} (hout : env.meetsOutside l B = false) {C : PassClass}
    (hC : C ∈ env.lcs[l].classes) (hm : C.member = false) : boxInter C.box B = none := by
  by_contra hne
  have hsome : (boxInter C.box B).isSome := Option.isSome_iff_ne_none.mpr hne
  simp only [Env.meetsOutside, hix, Array.getElem?_map, Array.getElem?_eq_getElem hl,
    Option.map_some, ClassIndex.of, LoopClasses.tree_eq, List.any_eq_false] at hout
  have hin := hout C.box ((mem_meeting_cutTree _ _ B C.box).mpr
    ⟨classes_cut h hlen hl C hC, hsome⟩)
  simp only [Bool.not_eq_true', Bool.not_eq_false, Std.HashMap.contains_ofList,
    List.zipIdx_map_fst, List.contains_iff_mem, List.mem_map, List.mem_filter] at hin
  obtain ⟨C₂, ⟨hC₂, hm₂⟩, heq⟩ := hin
  have hnd : (env.lcs[l].classes.map PassClass.box).Nodup := by
    rw [classes_boxes h hlen hl]
    exact cutBox_nodup _ _
  obtain rfl := List.inj_on_of_nodup_map hnd hC₂ hC heq
  rw [hm₂] at hm
  cases hm

include hix in
/-- `ranksOf` ranks a point by the passes of boxes `Ds` of scope `owner` before it. -/
theorem ranksOf_rank
    (h : passClasses env.cx env.index env.table env.base env.body fixed cutBound = .ok env.lcs)
    (hlen : env.body.loops.length = env.table.loops.length) {owner : Option ℕ}
    {Ds : List (List Progression)} (hsub : Ds.Sublist (frameBoxes env.lcs owner)) (x : List ℕ) :
    (env.ranksOf owner Ds).rank x = (Ds.map fun D => lexCount D x).sum := by
  cases owner with
  | none =>
    have hsub' : Ds.Sublist (cutBox [] []) := by simpa [frameBoxes, cutBox] using hsub
    exact RankIndex.rank_of (hsub'.nodup (cutBox_nodup _ _)) (fun D hD => hsub'.subset hD)
      (cutBox_nodup _ _) x
  | some l =>
    simp only [Env.ranksOf, hix, Option.bind_some, Array.getElem?_map]
    by_cases hl : l < env.lcs.size
    · rw [Array.getElem?_eq_getElem hl, Option.map_some]
      have hsub' : Ds.Sublist (cutBox env.lcs[l].dims env.lcs[l].reads) := by
        rw [← classes_boxes h hlen hl]
        simp only [frameBoxes, Array.getElem?_eq_getElem hl, Option.map_some,
          Option.getD_some] at hsub
        exact hsub.trans (List.filter_sublist.map _)
      show (RankIndex.of env.lcs[l].dims.length env.lcs[l].tree Ds).rank x = _
      rw [env.lcs[l].tree_eq]
      exact RankIndex.rank_of (hsub'.nodup (cutBox_nodup _ _)) (fun D hD => hsub'.subset hD)
        (cutBox_nodup _ _) x
    · simp only [frameBoxes, Array.getElem?_eq_none (show env.lcs.size ≤ l by omega),
        Option.map_none, Option.getD_none, List.sublist_nil] at hsub
      subst hsub
      rw [Array.getElem?_eq_none (by omega)]
      rfl

end Lookup

end Heka.Sound
