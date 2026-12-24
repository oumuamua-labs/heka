-- SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
-- SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
-- SPDX-License-Identifier: MIT OR Apache-2.0

module

public import Heka.Check.Passes
public import Heka.Sound.Classes

/-!
# Trees of a cut, proved

The checks read a cut through its trees (`Heka.Check.Tree`), and the proofs read it through
the boxes `cutBox` lists. The two agree. Halving over entries ordered by a key ends on the last
entry whose key is at most the value sought (`lastBy_go`), which for a tree's intervals is
the interval holding the value (`lastBy_intervals`). The search of `cutTree` returns exactly
the boxes of `cutBox` that meet a box (`mem_meeting_cutTree`), as the residues of the first
`cycle` values of a progression in an interval are all the residues its values take there
(`mem_hitPieces_go`). The rank tree `RankTree.of` lays over `cutTree` counts the chosen points
of the boxes of the cut (`weight_of`), finds whether a chosen box holds a point (`has_of`), and
counts the chosen points before a point (`rank_of`), each as the sum over the chosen boxes of
`cutBox` gives it. A rank index of distinct boxes of a cut therefore answers what the sums over
those boxes answer (`RankIndex.size_of`, `RankIndex.has_of`, `RankIndex.rank_of`), and a point
its search returns lies in one of them at the rank asked (`RankIndex.select_of`).

The chosen tree `ChosenTree.of` lays over `cutTree` holds a chosen box exactly where `chosen`
takes a box of the cut (`any_of`), and lists under a point the pieces at the next coordinate of
the chosen boxes that hold the point before it (`under_of`). A chosen index answers the same for
the boxes it is built from (`ChosenIndex.any_of`, `ChosenIndex.under_of`).
-/

@[expose] public section

namespace Heka.Sound

open Statement Hekate Heka.Check

section Pieces

/-- Indices of the piece of residue `ρ` modulo `P` in the interval `[l, h)`
are those of the interval that lie `ρ` past its start modulo `P`. -/
theorem mem_piece {P l h ρ x : ℕ} (hP : 0 < P) (hρ : ρ < P) :
    x ∈ List.range' (piece P l h ρ).first (piece P l h ρ).count (piece P l h ρ).step ↔
      l ≤ x ∧ x < h ∧ (x - l) % P = ρ := by
  simp only [piece, List.mem_range']
  constructor
  · rintro ⟨k, hk, rfl⟩
    rw [lt_ceil hP] at hk
    have hkP : P * k = k * P := Nat.mul_comm P k
    refine ⟨by omega, by omega, ?_⟩
    rw [show l + ρ + P * k - l = ρ + P * k by omega, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt hρ]
  · rintro ⟨hl, hh, hm⟩
    have hd := Nat.mod_add_div (x - l) P
    refine ⟨(x - l) / P, ?_, by omega⟩
    rw [lt_ceil hP]
    have : (x - l) / P * P = P * ((x - l) / P) := Nat.mul_comm _ _
    omega

/-- `between` lists the pieces of each interval in turn, one per residue. -/
theorem between_eq (s : ℕ) : ∀ (bs : List ℕ) (lo hi : ℕ),
    between s lo bs hi = ((lo :: bs).zip (bs ++ [hi])).flatMap fun (l, h) =>
      (List.range (min s (h - l))).map (piece s l h)
  | [], lo, hi => by simp [between, residues, piece]
  | b :: bs, lo, hi => by
    rw [between, between_eq s bs b hi]
    simp [residues, piece]

/-- Progression `inter` gives holds at least one index. -/
theorem inter_count_pos {Q R I : Progression} (h : Q.inter R = some I) : 0 < I.count := by
  unfold Progression.inter at h
  split_ifs at h <;> simp_all
  all_goals first
    | (subst h; simp)
    | (obtain ⟨-, rfl⟩ := h; simp)

/-- Progressions meet, as `inter` gives one, exactly where they share an index. -/
theorem inter_isSome_iff {Q R : Progression} :
    (Q.inter R).isSome ↔ ∃ v, v ∈ List.range' Q.first Q.count Q.step ∧
      v ∈ List.range' R.first R.count R.step := by
  constructor
  · intro h
    obtain ⟨I, hI⟩ := Option.isSome_iff_exists.mp h
    exact ⟨I.first, mem_inter.mp ⟨I, hI, List.mem_range'.mpr ⟨0, inter_count_pos hI, by simp⟩⟩⟩
  · rintro ⟨v, hv⟩
    obtain ⟨I, hI, -⟩ := mem_inter.mpr hv
    simp [hI]

/-- Two intervals of `cut` holding one index are one interval. -/
theorem interval_unique {bs : List ℕ} {lo hi : ℕ} (hsort : List.Pairwise (· ≤ ·) (lo :: bs))
    (hbound : ∀ b ∈ bs, b ≤ hi) {l h l' h' x : ℕ} (hI : (l, h) ∈ (lo :: bs).zip (bs ++ [hi]))
    (hI' : (l', h') ∈ (lo :: bs).zip (bs ++ [hi])) (hx : l ≤ x ∧ x < h) (hx' : l' ≤ x ∧ x < h') :
    l = l' ∧ h = h' := by
  rcases pairwise_trichotomy (intervals_ordered bs hsort hbound) hI hI' with heq | hle | hle
  · simp only [Prod.mk.injEq] at heq
    exact heq
  · simp only at hle
    omega
  · simp only at hle
    omega

end Pieces

section Halving

/-- Key of the entry at position `j` of `xs`, 0 past their end. -/
def keyAt {α : Type} (key : α → ℕ) (xs : Array α) (j : ℕ) : ℕ := ((xs[j]?).map key).getD 0

/-- Halving search over `[lo, hi)` of entries ascending by key, started at a key at most `v`
with none from `hi` on at most `v`, ends at a key at most `v` with none past it at most `v`. -/
theorem lastBy_go {α : Type} (key : α → ℕ) (xs : Array α) (v : ℕ)
    (hsort : ∀ i j, i ≤ j → j < xs.size → keyAt key xs i ≤ keyAt key xs j) :
    ∀ d lo hi, hi - lo ≤ d + 1 → lo < hi → hi ≤ xs.size → keyAt key xs lo ≤ v →
      (∀ j, hi ≤ j → j < xs.size → v < keyAt key xs j) →
      lastBy.go key xs v lo hi < xs.size ∧ keyAt key xs (lastBy.go key xs v lo hi) ≤ v ∧
        ∀ j, lastBy.go key xs v lo hi < j → j < xs.size → v < keyAt key xs j := by
  intro d
  induction d with
  | zero =>
    intro lo hi hd hlt hhi hlo hpast
    rw [lastBy.go]
    split
    · omega
    · exact ⟨by omega, hlo, fun j hj hjs => hpast j (by omega) hjs⟩
  | succ d ih =>
    intro lo hi hd hlt hhi hlo hpast
    rw [lastBy.go]
    split
    · rename_i hgap
      have hmid : lo < (lo + hi) / 2 ∧ (lo + hi) / 2 < hi := by omega
      split
      · rename_i hkey
        exact ih _ hi (by omega) hmid.2 hhi hkey hpast
      · rename_i hkey
        refine ih lo _ (by omega) hmid.1 (by omega) hlo fun j hj hjs => ?_
        have := hsort _ j hj hjs
        simp only [keyAt] at hkey this ⊢
        omega
    · exact ⟨by omega, hlo, fun j hj hjs => hpast j (by omega) hjs⟩

theorem pair_getElem? {bs : List ℕ} {n j : ℕ} (hj : j < bs.length + 1) :
    ((0 :: bs).zip (bs ++ [n]))[j]? =
      some ((0 :: bs)[j]'(by simpa using hj), (bs ++ [n])[j]'(by simpa using hj)) := by
  rw [List.getElem?_eq_getElem (by simpa using hj), List.getElem_zip]

/-- `lastBy` over entries keyed by the first indices of the intervals of `cut` between bounds `bs`
finds the position of the interval holding `v`, or for `v` past them that of the last. -/
theorem lastBy_intervals {α : Type} {key : α → ℕ} {xs : Array α} {bs : List ℕ} {n : ℕ}
    (hsort : List.Pairwise (· ≤ ·) (0 :: bs)) (hbound : ∀ b ∈ bs, b ≤ n)
    (hsize : xs.size = bs.length + 1)
    (hkey : ∀ j (hj : j < bs.length + 1), keyAt key xs j = (0 :: bs)[j]'(by simpa using hj))
    (v : ℕ) :
    ∃ l h, ((0 :: bs).zip (bs ++ [n]))[lastBy key xs v]? = some (l, h) ∧ l ≤ v ∧
      (v < n → v < h) ∧ h ≤ n := by
  have hsorted : ∀ i j, i ≤ j → j < xs.size → keyAt key xs i ≤ keyAt key xs j := by
    intro i j hij hj
    rw [hsize] at hj
    rw [hkey i (by omega), hkey j hj]
    rcases Nat.lt_or_eq_of_le hij with hlt | rfl
    · exact List.pairwise_iff_getElem.mp hsort i j _ _ hlt
    · exact le_refl _
  obtain ⟨hr, hrv, hpast⟩ := lastBy_go key xs v hsorted (xs.size - 1) 0 _ (by omega) (by omega)
    le_rfl (by rw [hkey 0 (by omega)]; simp) (fun j hj hjs => by omega)
  have hls : lastBy key xs v = lastBy.go key xs v 0 xs.size := rfl
  generalize lastBy.go key xs v 0 xs.size = r at hr hrv hpast hls
  rw [hls]
  rw [hsize] at hr
  refine ⟨_, _, pair_getElem? hr, by rw [← hkey _ hr]; exact hrv, fun hv => ?_, ?_⟩
  · by_cases hrb : r < bs.length
    · have h1 := hpast _ (Nat.lt_succ_self _) (by rw [hsize]; omega)
      rw [hkey _ (by omega)] at h1
      rw [List.getElem_append_left hrb]
      simpa using h1
    · obtain rfl : r = bs.length := by omega
      simp only [List.getElem_append_right (Nat.le_refl _), Nat.sub_self,
        List.getElem_singleton]
      exact hv
  · by_cases hrb : r < bs.length
    · rw [List.getElem_append_left hrb]
      exact hbound _ (List.getElem_mem _)
    · obtain rfl : r = bs.length := by omega
      simp

end Halving

section Hits

variable {α : Type} {P n : ℕ} {bs : List ℕ} {f : ℕ → ℕ → ℕ → α}

/-- Intervals of `cut` between the bounds `bs`, each with what
`f` gives each residue, laid out as `cutTree` lays them out. -/
abbrev spansOf (P n : ℕ) (bs : List ℕ) (f : ℕ → ℕ → ℕ → α) : Array (ℕ × ℕ × Array α) :=
  (((0 :: bs).zip (bs ++ [n])).map fun (l, h) =>
    (l, h, ((List.range (min P (h - l))).map (f l h)).toArray)).toArray

theorem spansOf_getElem? (j : ℕ) :
    (spansOf P n bs f)[j]? = (((0 :: bs).zip (bs ++ [n]))[j]?).map fun (l, h) =>
      (l, h, ((List.range (min P (h - l))).map (f l h)).toArray) := by
  simp [spansOf]

theorem spansOf_size : (spansOf P n bs f).size = bs.length + 1 := by
  simp [spansOf]

/-- Interval of `cut` holding index `v` below `n` is the one `lastBy` finds. -/
theorem lastBy_spansOf (hsort : List.Pairwise (· ≤ ·) (0 :: bs)) (hbound : ∀ b ∈ bs, b ≤ n)
    {v : ℕ} (hv : v < n) :
    ∃ l h, (l, h) ∈ (0 :: bs).zip (bs ++ [n]) ∧ l ≤ v ∧ v < h ∧
      (spansOf P n bs f)[lastBy (·.1) (spansOf P n bs f) v]? =
        some (l, h, ((List.range (min P (h - l))).map (f l h)).toArray) := by
  obtain ⟨l, h, hlh, hl, hh, -⟩ := lastBy_intervals (key := (·.1)) (xs := spansOf P n bs f)
    hsort hbound spansOf_size (fun j hj => by
      simp only [keyAt, spansOf_getElem?, pair_getElem? hj, Option.map_some, Option.getD_some])
    v
  refine ⟨l, h, List.mem_of_getElem? hlh, hl, hh hv, ?_⟩
  rw [spansOf_getElem?, hlh, Option.map_some]

/-- Residue of a value `i` steps past index `a` modulo `P` repeats every `cycle` steps. -/
theorem cycle_residue {s P a i j : ℕ} (hP : 0 < P) (h : i % cycle s P = j % cycle s P) :
    (a + i * s) % P = (a + j * s) % P := by
  unfold cycle at h
  rw [Nat.max_eq_left hP] at h
  exact cycle_mod h

/-- Pieces `hitPieces` finds from the `t`-th value of `R` on are the pieces of the intervals
between bounds `bs` that hold a value of `R` from the `t`-th on, each with what `f` gives it. -/
theorem mem_hitPieces_go (hP : 0 < P) (hsort : List.Pairwise (· ≤ ·) (0 :: bs))
    (hbound : ∀ b ∈ bs, b ≤ n) (R : Progression) :
    ∀ d t, R.count - t ≤ d → ∀ {l h ρ : ℕ} {u : α},
      (l, h, ρ, u) ∈ hitPieces.go P (spansOf P n bs f) R t ↔
        (l, h) ∈ (0 :: bs).zip (bs ++ [n]) ∧ ρ < min P (h - l) ∧ u = f l h ρ ∧
          ∃ t', t ≤ t' ∧ t' < R.count ∧ l ≤ R.first + t' * R.step ∧
            R.first + t' * R.step < h ∧ (R.first + t' * R.step - l) % P = ρ := by
  have hhigh : ∀ l h, (l, h) ∈ (0 :: bs).zip (bs ++ [n]) → h ≤ n := by
    intro l h hI
    rcases List.mem_append.mp (List.of_mem_zip hI).2 with hb | hb
    · exact hbound h hb
    · simp only [List.mem_singleton] at hb
      omega
  have hmono : ∀ t t', t ≤ t' → R.first + t * R.step ≤ R.first + t' * R.step :=
    fun t t' h => Nat.add_le_add_left (Nat.mul_le_mul_right _ h) _
  have hnone : ∀ t, n ≤ R.first + t * R.step → ∀ {l h ρ : ℕ} {u : α},
      ¬((l, h) ∈ (0 :: bs).zip (bs ++ [n]) ∧ ρ < min P (h - l) ∧ u = f l h ρ ∧
        ∃ t', t ≤ t' ∧ t' < R.count ∧ l ≤ R.first + t' * R.step ∧
          R.first + t' * R.step < h ∧ (R.first + t' * R.step - l) % P = ρ) := by
    rintro t hvn l h ρ u ⟨hI, -, -, t', ht', -, -, hh', -⟩
    have := hhigh l h hI
    have := hmono t t' ht'
    omega
  intro d
  induction d with
  | zero =>
    intro t ht l h ρ u
    rw [hitPieces.go]
    split
    · omega
    · simp only [List.not_mem_nil, false_iff, not_and, not_exists]
      intro _ _ _ t' ht' ht'c
      omega
  | succ d ih =>
    intro t ht l h ρ u
    rw [hitPieces.go]
    split
    · rename_i htc
      by_cases hvn : R.first + t * R.step < n
      · obtain ⟨l₀, h₀, hI₀, hl₀, hh₀, hspan⟩ :=
          lastBy_spansOf (P := P) (f := f) hsort hbound hvn
        rw [hspan]
        dsimp only
        split
        · generalize hstop : (if R.step = 0 then R.count
            else min R.count ((h₀ - R.first + R.step - 1) / R.step)) = stop
          have hS : t < stop ∧ stop ≤ R.count ∧
              ∀ t', t ≤ t' → t' < stop → R.first + t' * R.step < h₀ := by
            subst hstop
            split
            · rename_i h0
              refine ⟨htc, le_rfl, fun t' _ _ => ?_⟩
              simp only [h0, Nat.mul_zero] at hh₀ ⊢
              exact hh₀
            · rename_i h0
              have hpos : 0 < R.step := Nat.pos_of_ne_zero h0
              refine ⟨?_, Nat.min_le_left _ _, fun t' _ ht' => ?_⟩
              · have := (lt_ceil hpos).mpr (show t * R.step < h₀ - R.first by omega)
                omega
              · have := (lt_ceil hpos).mp (show t' < (h₀ - R.first + R.step - 1) / R.step by omega)
                omega
          obtain ⟨hts, hsc, hlt⟩ := hS
          rw [List.mem_append, ih stop (by omega)]
          simp only [List.mem_filterMap, List.mem_mergeSort, List.mem_map, List.mem_range,
            List.getElem?_toArray, List.getElem?_map, Option.map_map]
          constructor
          · rintro (⟨ρ', ⟨i, hi, rfl⟩, hg⟩ | ⟨hI, hρ, hu, t', ht', ht'c, hl', hh', hm'⟩)
            · obtain ⟨y, hy, hgy⟩ := Option.map_eq_some_iff.mp hg
              obtain ⟨hy', hyv⟩ := List.getElem?_eq_some_iff.mp hy
              rw [List.getElem_range] at hyv
              rw [List.length_range] at hy'
              subst hyv
              simp only [Function.comp_apply, Prod.mk.injEq] at hgy
              obtain ⟨rfl, rfl, rfl, rfl⟩ := hgy
              exact ⟨hI₀, hy', rfl, t + i, by omega, by omega,
                le_trans hl₀ (hmono t (t + i) (by omega)), hlt (t + i) (by omega) (by omega),
                rfl⟩
            · exact ⟨hI, hρ, hu, t', by omega, ht'c, hl', hh', hm'⟩
          · rintro ⟨hI, hρ, hu, t', ht', ht'c, hl', hh', hm'⟩
            by_cases hts' : t' < stop
            · left
              obtain ⟨rfl, rfl⟩ := interval_unique hsort hbound hI hI₀ ⟨hl', hh'⟩
                ⟨le_trans hl₀ (hmono t t' ht'), hlt t' ht' hts'⟩
              have hcyc := cycle_pos R.step P
              refine ⟨ρ, ⟨(t' - t) % cycle R.step P, ?_, ?_⟩, ?_⟩
              · have := Nat.mod_lt (t' - t) hcyc
                have := Nat.mod_le (t' - t) (cycle R.step P)
                omega
              · rw [← hm']
                have e1 : R.first + (t + (t' - t) % cycle R.step P) * R.step - l =
                    (R.first + t * R.step - l) + (t' - t) % cycle R.step P * R.step := by
                  rw [Nat.add_mul]
                  omega
                have e2 : R.first + t' * R.step - l =
                    (R.first + t * R.step - l) + (t' - t) * R.step := by
                  have : t' * R.step = t * R.step + (t' - t) * R.step := by
                    rw [← Nat.add_mul, Nat.add_sub_cancel' ht']
                  omega
                rw [e1, e2]
                exact cycle_residue hP (Nat.mod_mod _ _)
              · rw [List.getElem?_range hρ]
                simp [hu]
            · right
              exact ⟨hI, hρ, hu, t', by omega, ht'c, hl', hh', hm'⟩
        · rename_i hcond
          exact absurd ⟨hl₀, hh₀⟩ hcond
      · have hvn' : n ≤ R.first + t * R.step := by omega
        split
        · rename_i l' h' kids heq
          split
          · rename_i hcond
            rw [spansOf_getElem?] at heq
            obtain ⟨⟨l'', h''⟩, hp, hpe⟩ := Option.map_eq_some_iff.mp heq
            simp only [Prod.mk.injEq] at hpe
            obtain ⟨rfl, rfl, -⟩ := hpe
            have := hhigh _ _ (List.mem_of_getElem? hp)
            omega
          · simp only [List.not_mem_nil, false_iff]
            exact hnone t hvn'
        · simp only [List.not_mem_nil, false_iff]
          exact hnone t hvn'
    · simp only [List.not_mem_nil, false_iff, not_and, not_exists]
      intro _ _ _ t' ht' ht'c
      omega

end Hits

section Meeting

theorem boxInter_cons_isSome {Q R : Progression} {C B : List Progression} :
    (boxInter (Q :: C) (R :: B)).isSome ↔ (Q.inter R).isSome ∧ (boxInter C B).isSome := by
  simp only [boxInter]
  cases Q.inter R <;> cases boxInter C B <;> simp

/-- `cutTree` on a coordinate, its intervals laid out as `spansOf` lays them out. -/
theorem cutTree_cons (n : ℕ) (ns : List ℕ) (reads : List BoxRead) :
    cutTree (n :: ns) reads =
      let P := max (reads.foldl (fun m r => Nat.lcm m (r.pieceCycle n (width r.steps.tail ns))) 1) 1
      let bs := ((reads.flatMap fun r => r.pieceBreaks n (width r.steps.tail ns)).filter
        (· < n)).mergeSort (· ≤ ·)
      (P, spansOf P n bs fun l h ρ => cutTree ns (reads.map fun r =>
        r.inner (piece P l h ρ).first ((piece P l h ρ).count == 1 || r.steps.headD 0 == 0))) :=
  rfl

/-- Search of `cutTree ns reads` for box `B` finds the boxes of `cutBox ns reads` that meet `B`. -/
theorem mem_meeting_cutTree : ∀ (ns : List ℕ) (reads : List BoxRead) (B C : List Progression),
    C ∈ CutTree.meeting ns.length (cutTree ns reads) B ↔
      C ∈ cutBox ns reads ∧ (boxInter C B).isSome
  | [], _, [], C => by
    simp only [List.length_nil, CutTree.meeting, cutBox, List.mem_singleton]
    constructor
    · rintro rfl
      exact ⟨rfl, rfl⟩
    · exact fun h => h.1
  | [], _, _ :: _, C => by
    simp only [List.length_nil, CutTree.meeting, cutBox, List.not_mem_nil, List.mem_singleton,
      false_iff, not_and]
    rintro rfl
    simp [boxInter]
  | n :: ns, reads, [], C => by
    simp only [List.length_cons, CutTree.meeting, List.not_mem_nil, false_iff, not_and]
    intro hC
    simp only [cutBox, List.mem_flatMap, List.mem_map] at hC
    obtain ⟨Q, -, C', -, rfl⟩ := hC
    simp [boxInter]
  | n :: ns, reads, R :: B, C => by
    have hsort := cut_sorted n (reads.flatMap fun r => r.pieceBreaks n (width r.steps.tail ns))
    have hbound := cut_bound n (reads.flatMap fun r => r.pieceBreaks n (width r.steps.tail ns))
    have hP : 0 < max (reads.foldl
        (fun m r => Nat.lcm m (r.pieceCycle n (width r.steps.tail ns))) 1) 1 := by omega
    rw [cutTree_cons]
    simp only [List.length_cons, CutTree.meeting, cutBox, cut]
    rw [between_eq]
    generalize max (reads.foldl
      (fun m r => Nat.lcm m (r.pieceCycle n (width r.steps.tail ns))) 1) 1 = P at hP ⊢
    generalize ((reads.flatMap fun r => r.pieceBreaks n (width r.steps.tail ns)).filter
      (· < n)).mergeSort (· ≤ ·) = bs at hsort hbound ⊢
    constructor
    · intro hC
      obtain ⟨⟨l, h, ρ, u⟩, hx, hC⟩ := List.mem_flatMap.mp hC
      obtain ⟨hI, hρ, rfl, t', -, ht'c, hl', hh', hm'⟩ :=
        (mem_hitPieces_go hP hsort hbound R R.count 0 (by omega)).mp hx
      dsimp only at hC
      obtain ⟨C', hC', rfl⟩ := List.mem_map.mp hC
      obtain ⟨hC'cut, hC'B⟩ := (mem_meeting_cutTree ns _ B C').mp hC'
      refine ⟨List.mem_flatMap.mpr ⟨piece P l h ρ, List.mem_flatMap.mpr ⟨(l, h), hI,
        List.mem_map.mpr ⟨ρ, List.mem_range.mpr hρ, rfl⟩⟩, List.mem_map.mpr ⟨C', hC'cut, rfl⟩⟩,
        boxInter_cons_isSome.mpr ⟨inter_isSome_iff.mpr ⟨_, (mem_piece hP (by omega)).mpr
          ⟨hl', hh', hm'⟩, List.mem_range'.mpr ⟨t', ht'c, by ring⟩⟩, hC'B⟩⟩
    · rintro ⟨hC, hB⟩
      obtain ⟨Q, hQ, hC⟩ := List.mem_flatMap.mp hC
      obtain ⟨⟨l, h⟩, hI, hQ⟩ := List.mem_flatMap.mp hQ
      obtain ⟨ρ, hρ, rfl⟩ := List.mem_map.mp hQ
      rw [List.mem_range] at hρ
      obtain ⟨C', hC', rfl⟩ := List.mem_map.mp hC
      obtain ⟨hQR, hC'B⟩ := boxInter_cons_isSome.mp hB
      obtain ⟨x, hxQ, hxR⟩ := inter_isSome_iff.mp hQR
      obtain ⟨hl', hh', hm'⟩ := (mem_piece hP (by omega)).mp hxQ
      obtain ⟨t', ht'c, rfl⟩ := List.mem_range'.mp hxR
      rw [Nat.mul_comm R.step t'] at hl' hh' hm'
      exact List.mem_flatMap.mpr ⟨(l, h, ρ, _), (mem_hitPieces_go hP hsort hbound R R.count 0
        (by omega)).mpr ⟨hI, hρ, rfl, t', Nat.zero_le _, ht'c, hl', hh', hm'⟩,
        List.mem_map.mpr ⟨C', (mem_meeting_cutTree ns _ B C').mpr ⟨hC', hC'B⟩, rfl⟩⟩

end Meeting

section Counts

/-- `mapIdx` over a list built from `List.range` hands each entry its own index. -/
theorem mapIdx_range {β γ : Type} (m : ℕ) (g : ℕ → β) (F : ℕ → β → γ) :
    ((List.range m).map g).mapIdx F = (List.range m).map fun ρ => F ρ (g ρ) := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp

/-- Sum of a `flatMap` is the sum of the sums of its parts. -/
theorem sum_flatMap {α : Type} (l : List α) (f : α → List ℕ) :
    (l.flatMap f).sum = (l.map fun a => (f a).sum).sum := by
  rw [List.flatMap_def, List.sum_flatten, List.map_map]
  rfl

/-- Running sums of no entries are their start alone. -/
theorem prefixSums_nil (a : ℕ) : prefixSums a [] = [a] := List.scanl_nil

/-- Running sums from `a` are `a`, then those from `a` plus the first entry over the rest. -/
theorem prefixSums_cons (a x : ℕ) (xs : List ℕ) :
    prefixSums a (x :: xs) = a :: prefixSums (a + x) xs := List.scanl_cons

theorem prefixSums_length (a : ℕ) (xs : List ℕ) : (prefixSums a xs).length = xs.length + 1 :=
  List.length_scanl

/-- Running sums from `a` give at position `j` the sum of the entries before it. -/
theorem prefixSums_getElem? : ∀ (a : ℕ) (xs : List ℕ) (j : ℕ), j ≤ xs.length →
    (prefixSums a xs)[j]? = some (a + (xs.take j).sum)
  | a, [], 0, _ => by simp [prefixSums_nil]
  | _, [], _ + 1, h => by simp at h
  | a, x :: xs, 0, _ => by simp [prefixSums_cons]
  | a, x :: xs, j + 1, h => by
    simp only [prefixSums_cons, List.getElem?_cons_succ, List.take_succ_cons, List.sum_cons]
    rw [prefixSums_getElem? (a + x) xs j (by simpa using h)]
    simp [Nat.add_assoc]

/-- Box `Q :: C` holds point `v :: x` where `Q` holds `v` and `C` holds `x`. -/
theorem holds_cons {Q : Progression} {C : List Progression} {v : ℕ} {x : List ℕ} :
    holds (Q :: C) (v :: x) = (Q.contains v && holds C x) := by
  simp only [holds, List.length_cons, List.zip_cons_cons, List.all_cons]
  cases Q.contains v <;> simp

/-- Piece of residue `ρ` of interval `[l, h)` holds the indices there `ρ` past `l` modulo `P`. -/
theorem piece_contains {P l h ρ v : ℕ} (hP : 0 < P) (hρ : ρ < P) :
    (piece P l h ρ).contains v = true ↔ l ≤ v ∧ v < h ∧ (v - l) % P = ρ :=
  contains_iff_mem.trans (mem_piece hP hρ)

/-- Piece of an interval has, below a value there, one index per whole cycle before
the value's own, and one more where the piece's residue comes before the value's. -/
theorem below_piece {P l h ρ v : ℕ} (hP : 0 < P) (hρ : ρ < min P (h - l)) (hl : l ≤ v)
    (hv : v < h) : below (piece P l h ρ) v = (v - l) / P + if ρ < (v - l) % P then 1 else 0 := by
  have hdm := Nat.div_add_mod (v - l) P
  have hr := Nat.mod_lt (v - l) hP
  generalize (v - l) / P = q at hdm
  generalize (v - l) % P = r at hdm hr
  have hqP : P * q = q * P := Nat.mul_comm P q
  split_ifs with hρr
  · refine below_eq_of (Q := piece P l h ρ) hP ?_ (fun u hu => ?_) (fun _ => ?_)
    · simp only [piece]
      rw [Nat.le_div_iff_mul_le hP, Nat.add_mul, Nat.one_mul]
      omega
    · simp only [piece]
      have := Nat.mul_le_mul_right P (show u ≤ q by omega)
      omega
    · simp only [piece]
      rw [Nat.add_mul, Nat.one_mul]
      omega
  · refine below_eq_of (Q := piece P l h ρ) hP ?_ (fun u hu => ?_) (fun _ => ?_)
    · simp only [piece, Nat.add_zero]
      rw [Nat.le_div_iff_mul_le hP]
      omega
    · simp only [piece]
      have := Nat.mul_le_mul_right P (show u + 1 ≤ q by omega)
      rw [Nat.add_mul, Nat.one_mul] at this
      omega
    · simp only [piece, Nat.add_zero]
      omega

/-- Progression whose every index lies before `v` has all its indices `below` it. -/
theorem below_past {Q : Progression} {v : ℕ} (hs : 0 < Q.step)
    (h : ∀ u < Q.count, Q.first + u * Q.step < v) : below Q v = Q.count :=
  below_eq_of hs le_rfl h fun hlt => absurd hlt (Nat.lt_irrefl _)

/-- Sum over the residues below `m` of a term kept at residue `k` alone is that term. -/
theorem sum_range_ite (f : ℕ → ℕ) {k : ℕ} : ∀ {m : ℕ}, k < m →
    ((List.range m).map fun ρ => if ρ = k then f ρ else 0).sum = f k
  | 0, h => absurd h (Nat.not_lt_zero _)
  | m + 1, h => by
    rw [List.range_succ, List.map_append, List.sum_append]
    by_cases hk : k = m
    · subst hk
      have : ((List.range k).map fun ρ => if ρ = k then f ρ else 0).sum = 0 := by
        rw [List.sum_eq_zero]
        intro a ha
        obtain ⟨ρ, hρ, rfl⟩ := List.mem_map.mp ha
        rw [List.mem_range] at hρ
        simp [Nat.ne_of_lt hρ]
      simp [this]
    · rw [sum_range_ite f (by omega)]
      simp [Ne.symm hk]

/-- Weights `W` of the residues below `m`, each taken `q` times and once more below `r`. -/
theorem sum_range_step (W : ℕ → ℕ) (q r : ℕ) : ∀ {m : ℕ}, r ≤ m →
    ((List.range m).map fun ρ => ((q + if ρ < r then 1 else 0) * W ρ)).sum =
      q * ((List.range m).map W).sum + ((List.range r).map W).sum
  | 0, h => by
    obtain rfl : r = 0 := by omega
    simp
  | m + 1, h => by
    rcases Nat.lt_or_eq_of_le h with hlt | rfl
    · simp only [List.range_succ, List.map_append, List.sum_append, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil]
      rw [sum_range_step W q r (by omega)]
      simp only [show ¬ m < r by omega, ↓reduceIte, Nat.add_zero]
      ring
    · simp only [List.range_succ, List.map_append, List.sum_append, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil]
      have hall : ((List.range m).map fun ρ => ((q + if ρ < m + 1 then 1 else 0) * W ρ)) =
          (List.range m).map fun ρ => (q + 1) * W ρ := by
        refine List.map_congr_left fun ρ hρ => ?_
        rw [List.mem_range] at hρ
        simp [show ρ < m + 1 by omega]
      rw [hall, List.sum_map_mul_left]
      simp only [show m < m + 1 by omega, ↓reduceIte]
      ring

/-- Points of boxes `Q :: C` before point `v :: x` are those with first index
below `v`, and where `Q` holds `v`, those whose rest lies before `x`. -/
theorem sum_lexCount_cons (Q : Progression) (Cs : List (List Progression)) (v : ℕ)
    (x : List ℕ) : (Cs.map fun C => lexCount (Q :: C) (v :: x)).sum =
      below Q v * (Cs.map fun C => (C.map (·.count)).prod).sum +
        if Q.contains v then (Cs.map fun C => lexCount C x).sum else 0 := by
  simp only [lexCount]
  rw [List.sum_map_add, List.sum_map_mul_left]
  split <;> simp

end Counts

section Ranks

/-- Rank tree `RankTree.of` lays under the piece of residue `ρ` of interval `[l, h)` of a node of
period `P` and cut trees `f`, choosing the boxes after the piece that `chosen` chooses with it. -/
abbrev kidOf {d : ℕ} (P : ℕ) (f : ℕ → ℕ → ℕ → CutTree d) (chosen : List Progression → Bool)
    (l h ρ : ℕ) : RankTree d :=
  RankTree.of d (f l h ρ) fun rest => chosen (piece P l h ρ :: rest)

/-- Count of the chosen points under interval `lh` of a node, as `RankTree.of` counts it. -/
abbrev spanCount {d : ℕ} (P : ℕ) (f : ℕ → ℕ → ℕ → CutTree d) (chosen : List Progression → Bool)
    (lh : ℕ × ℕ) : ℕ :=
  ((List.range (min P (lh.2 - lh.1))).map fun ρ =>
    (piece P lh.1 lh.2 ρ).count * RankTree.weight d (kidOf P f chosen lh.1 lh.2 ρ)).sum

/-- Count `RankTree.of` gives a node is the sum of the counts of its intervals. -/
theorem rankOf_weight {d : ℕ} (P n : ℕ) (bs : List ℕ) (f : ℕ → ℕ → ℕ → CutTree d)
    (chosen : List Progression → Bool) :
    (RankTree.of (d + 1) ((P, spansOf P n bs f) : CutTree (d + 1)) chosen).1 =
      (((0 :: bs).zip (bs ++ [n])).map (spanCount P f chosen)).sum := by
  simp only [RankTree.of, List.map_map, Function.comp_def, mapIdx_range]

/-- Period `RankTree.of` keeps for a node is the cut's own. -/
theorem rankOf_period {d : ℕ} (P n : ℕ) (bs : List ℕ) (f : ℕ → ℕ → ℕ → CutTree d)
    (chosen : List Progression → Bool) :
    (RankTree.of (d + 1) ((P, spansOf P n bs f) : CutTree (d + 1)) chosen).2.1 = P := by
  simp only [RankTree.of]

/-- Intervals `RankTree.of` lays out for a node, each with the count of the intervals before it,
the running counts of its residues and the rank tree of each residue's piece. -/
theorem rankOf_spans {d : ℕ} (P n : ℕ) (bs : List ℕ) (f : ℕ → ℕ → ℕ → CutTree d)
    (chosen : List Progression → Bool) :
    (RankTree.of (d + 1) ((P, spansOf P n bs f) : CutTree (d + 1)) chosen).2.2 =
      ((((0 :: bs).zip (bs ++ [n])).zip
          (prefixSums 0 (((0 :: bs).zip (bs ++ [n])).map (spanCount P f chosen)))).map fun x =>
        (x.1.1, x.1.2, x.2, (prefixSums 0 ((List.range (min P (x.1.2 - x.1.1))).map fun ρ =>
          RankTree.weight d (kidOf P f chosen x.1.1 x.1.2 ρ))).toArray,
          ((List.range (min P (x.1.2 - x.1.1))).map
            (kidOf P f chosen x.1.1 x.1.2)).toArray)).toArray := by
  simp only [RankTree.of, List.map_map, Function.comp_def, mapIdx_range, List.zip_map_left,
    Prod.map_fst, Prod.map_snd, id_eq]

/-- Entry of a rank node for the interval at position `j`. -/
theorem rankOf_getElem? {d : ℕ} (P n : ℕ) (bs : List ℕ) (f : ℕ → ℕ → ℕ → CutTree d)
    (chosen : List Progression → Bool) {j l h : ℕ}
    (hj : ((0 :: bs).zip (bs ++ [n]))[j]? = some (l, h)) :
    (RankTree.of (d + 1) ((P, spansOf P n bs f) : CutTree (d + 1)) chosen).2.2[j]? =
      some (l, h, ((((0 :: bs).zip (bs ++ [n])).map (spanCount P f chosen)).take j).sum,
        (prefixSums 0 ((List.range (min P (h - l))).map fun ρ =>
          RankTree.weight d (kidOf P f chosen l h ρ))).toArray,
        ((List.range (min P (h - l))).map (kidOf P f chosen l h)).toArray) := by
  have hlen : j ≤ (((0 :: bs).zip (bs ++ [n])).map (spanCount P f chosen)).length := by
    have := (List.getElem?_eq_some_iff.mp hj).1
    rw [List.length_map]
    omega
  rw [rankOf_spans, List.getElem?_toArray, List.getElem?_map]
  have hz : (((0 :: bs).zip (bs ++ [n])).zip
      (prefixSums 0 (((0 :: bs).zip (bs ++ [n])).map (spanCount P f chosen))))[j]? =
      some ((l, h), ((((0 :: bs).zip (bs ++ [n])).map (spanCount P f chosen)).take j).sum) := by
    rw [List.getElem?_zip_eq_some]
    refine ⟨hj, ?_⟩
    rw [prefixSums_getElem? _ _ _ hlen]
    simp
  rw [hz, Option.map_some]

theorem rankOf_size {d : ℕ} (P n : ℕ) (bs : List ℕ) (f : ℕ → ℕ → ℕ → CutTree d)
    (chosen : List Progression → Bool) :
    (RankTree.of (d + 1) ((P, spansOf P n bs f) : CutTree (d + 1)) chosen).2.2.size =
      bs.length + 1 := by
  rw [rankOf_spans]
  simp [prefixSums_length]

/-- `RankTree.of` over the cut of `ns` by `reads` counts the points of the boxes `chosen` takes. -/
theorem weight_of : ∀ (ns : List ℕ) (reads : List BoxRead) (chosen : List Progression → Bool),
    RankTree.weight ns.length (RankTree.of ns.length (cutTree ns reads) chosen) =
      (((cutBox ns reads).filter chosen).map fun C => (C.map (·.count)).prod).sum
  | [], reads, chosen => by
    simp only [List.length_nil, RankTree.weight, RankTree.of, cutBox]
    cases hc : chosen [] <;> simp [List.filter, hc]
  | n :: ns, reads, chosen => by
    change (RankTree.of (ns.length + 1) (cutTree (n :: ns) reads) chosen).1 = _
    rw [cutTree_cons]
    dsimp only
    rw [rankOf_weight]
    simp only [cutBox, cut]
    rw [between_eq]
    generalize max (reads.foldl
      (fun m r => Nat.lcm m (r.pieceCycle n (width r.steps.tail ns))) 1) 1 = P
    generalize ((reads.flatMap fun r => r.pieceBreaks n (width r.steps.tail ns)).filter
      (· < n)).mergeSort (· ≤ ·) = bs
    simp only [List.flatMap_assoc, List.filter_flatMap, List.map_flatMap, List.flatMap_map,
      List.filter_map, List.map_map, Function.comp_def, sum_flatMap]
    congr 1
    refine List.map_congr_left fun lh _ => ?_
    unfold spanCount
    congr 1
    refine List.map_congr_left fun ρ _ => ?_
    simp only [List.map_cons, List.prod_cons, List.sum_map_mul_left]
    rw [weight_of ns]

/-- `RankTree.has` finds a point exactly where a box of the cut that `chosen` takes holds it. -/
theorem has_of : ∀ (ns : List ℕ) (reads : List BoxRead) (chosen : List Progression → Bool)
    (x : List ℕ), RankTree.has ns.length (RankTree.of ns.length (cutTree ns reads) chosen) x =
      true ↔ ∃ C ∈ cutBox ns reads, chosen C = true ∧ holds C x = true
  | [], reads, chosen, [] => by
    simp only [List.length_nil, RankTree.has, RankTree.weight, RankTree.of, cutBox,
      List.mem_singleton, exists_eq_left]
    cases hc : chosen [] <;> simp [holds]
  | [], reads, chosen, v :: x => by
    simp [RankTree.has, cutBox, holds]
  | n :: ns, reads, chosen, [] => by
    simp only [List.length_cons, RankTree.has, Bool.false_eq_true, false_iff, not_exists, not_and]
    intro C hC _
    simp only [cutBox, List.mem_flatMap, List.mem_map] at hC
    obtain ⟨Q, -, C', -, rfl⟩ := hC
    simp [holds]
  | n :: ns, reads, chosen, v :: x => by
    have hsort := cut_sorted n (reads.flatMap fun r => r.pieceBreaks n (width r.steps.tail ns))
    have hbound := cut_bound n (reads.flatMap fun r => r.pieceBreaks n (width r.steps.tail ns))
    have hP : 0 < max (reads.foldl
        (fun m r => Nat.lcm m (r.pieceCycle n (width r.steps.tail ns))) 1) 1 := by omega
    change RankTree.has (ns.length + 1) (RankTree.of (ns.length + 1) (cutTree (n :: ns) reads)
      chosen) (v :: x) = true ↔ _
    rw [cutTree_cons]
    dsimp only
    simp only [RankTree.has, rankOf_period]
    simp only [cutBox, cut]
    rw [between_eq]
    generalize max (reads.foldl
      (fun m r => Nat.lcm m (r.pieceCycle n (width r.steps.tail ns))) 1) 1 = P at hP ⊢
    generalize ((reads.flatMap fun r => r.pieceBreaks n (width r.steps.tail ns)).filter
      (· < n)).mergeSort (· ≤ ·) = bs at hsort hbound ⊢
    generalize hf : (fun l h ρ => cutTree ns (reads.map fun r =>
      r.inner (piece P l h ρ).first ((piece P l h ρ).count == 1 || r.steps.headD 0 == 0))) = f
    obtain ⟨l, h, hlh, hl, hvh, hhn⟩ := lastBy_intervals (key := (·.1))
      (xs := (RankTree.of (ns.length + 1) ((P, spansOf P n bs f) : CutTree (ns.length + 1))
        chosen).2.2) hsort hbound (rankOf_size P n bs f chosen) (fun j hj => by
          rw [keyAt, rankOf_getElem? P n bs f chosen (pair_getElem? hj)]
          rfl) v
    rw [rankOf_getElem? P n bs f chosen hlh]
    have hI : (l, h) ∈ (0 :: bs).zip (bs ++ [n]) := List.mem_of_getElem? hlh
    simp only [List.mem_flatMap, List.mem_map, List.mem_range]
    by_cases hvn : v < n
    · have hv := hvh hvn
      have hm : (v - l) % P < min P (h - l) := by
        have := Nat.mod_lt (v - l) hP
        have := Nat.mod_le (v - l) P
        omega
      simp only [List.getElem?_toArray, List.getElem?_map, List.getElem?_range hm,
        Option.map_some, Option.getD_some, hl, hv, decide_true, Bool.true_and]
      subst hf
      rw [has_of ns]
      constructor
      · rintro ⟨C', hC', hch, hho⟩
        refine ⟨_, ⟨piece P l h ((v - l) % P), ⟨(l, h), hI, (v - l) % P, hm, rfl⟩, C', hC', rfl⟩,
          hch, ?_⟩
        rw [holds_cons, Bool.and_eq_true, contains_iff_mem]
        exact ⟨(mem_piece hP (by omega)).mpr ⟨hl, hv, rfl⟩, hho⟩
      · rintro ⟨C, ⟨Q, ⟨⟨l', h'⟩, hI', ρ', hρ', rfl⟩, C', hC', rfl⟩, hch, hho⟩
        rw [holds_cons, Bool.and_eq_true, contains_iff_mem] at hho
        obtain ⟨hl', hh', hm'⟩ := (mem_piece hP (by omega)).mp hho.1
        obtain ⟨rfl, rfl⟩ := interval_unique hsort hbound hI' hI ⟨hl', hh'⟩ ⟨hl, hv⟩
        subst hm'
        exact ⟨C', hC', hch, hho.2⟩
    · simp only [show ¬ v < h by omega, decide_false, Bool.and_false, Bool.false_and,
        Bool.false_eq_true, false_iff]
      rintro ⟨C, ⟨Q, ⟨⟨l', h'⟩, hI', ρ', hρ', rfl⟩, C', -, rfl⟩, -, hho⟩
      rw [holds_cons, Bool.and_eq_true, contains_iff_mem] at hho
      obtain ⟨-, hh', -⟩ := (mem_piece hP (by omega)).mp hho.1
      rcases List.mem_append.mp (List.of_mem_zip hI').2 with hb | hb
      · have := hbound h' hb
        omega
      · simp only [List.mem_singleton] at hb
        omega

/-- Interval of `cut` wholly before `v` counts every index of each of its pieces. -/
theorem interval_before {P l h v : ℕ} (hP : 0 < P) (hhv : h ≤ v) (W R : ℕ → ℕ) :
    ((List.range (min P (h - l))).map fun ρ => below (piece P l h ρ) v * W ρ +
      if (piece P l h ρ).contains v = true then R ρ else 0).sum =
    ((List.range (min P (h - l))).map fun ρ => (piece P l h ρ).count * W ρ).sum := by
  refine congrArg List.sum (List.map_congr_left fun ρ hρ => ?_)
  rw [List.mem_range] at hρ
  have hρP : ρ < P := by omega
  have hc : (piece P l h ρ).contains v = false := by
    rw [Bool.eq_false_iff]
    intro hc
    have := ((piece_contains hP hρP).mp hc).2.1
    omega
  rw [below_past (Q := piece P l h ρ) hP fun u hu => ?_]
  · simp [hc]
  · have hx : (piece P l h ρ).first + u * (piece P l h ρ).step ∈ List.range'
        (piece P l h ρ).first (piece P l h ρ).count (piece P l h ρ).step :=
      List.mem_range'.mpr ⟨u, hu, by ring⟩
    have := ((mem_piece hP hρP).mp hx).2.1
    omega

/-- Interval of `cut` wholly past `v` counts no index of any of its pieces. -/
theorem interval_past {P l h v : ℕ} (hP : 0 < P) (hvl : v < l) (W R : ℕ → ℕ) :
    ((List.range (min P (h - l))).map fun ρ => below (piece P l h ρ) v * W ρ +
      if (piece P l h ρ).contains v = true then R ρ else 0).sum = 0 := by
  refine List.sum_eq_zero fun a ha => ?_
  obtain ⟨ρ, hρ, rfl⟩ := List.mem_map.mp ha
  rw [List.mem_range] at hρ
  have hc : (piece P l h ρ).contains v = false := by
    rw [Bool.eq_false_iff]
    intro hc
    have := ((piece_contains hP (by omega)).mp hc).1
    omega
  rw [below_zero_of (by simp only [piece]; omega)]
  simp [hc]

/-- Interval of `cut` holding `v` counts each residue once per whole cycle before
`v`'s own, the residues before `v`'s once more, and the piece holding `v` beyond. -/
theorem interval_at {P l h v : ℕ} (hP : 0 < P) (hl : l ≤ v) (hv : v < h) (W R : ℕ → ℕ) :
    ((List.range (min P (h - l))).map fun ρ => below (piece P l h ρ) v * W ρ +
      if (piece P l h ρ).contains v = true then R ρ else 0).sum =
    (v - l) / P * ((List.range (min P (h - l))).map W).sum +
      ((List.range ((v - l) % P)).map W).sum + R ((v - l) % P) := by
  have hm : (v - l) % P < min P (h - l) := by
    have := Nat.mod_lt (v - l) hP
    have := Nat.mod_le (v - l) P
    omega
  have hsplit : ((List.range (min P (h - l))).map fun ρ => below (piece P l h ρ) v * W ρ +
      if (piece P l h ρ).contains v = true then R ρ else 0) =
      (List.range (min P (h - l))).map fun ρ =>
        ((v - l) / P + if ρ < (v - l) % P then 1 else 0) * W ρ +
          if ρ = (v - l) % P then R ρ else 0 := by
    refine List.map_congr_left fun ρ hρ => ?_
    rw [List.mem_range] at hρ
    rw [below_piece hP hρ hl hv]
    congr 1
    have hiff : (piece P l h ρ).contains v = true ↔ ρ = (v - l) % P := by
      rw [piece_contains hP (by omega)]
      constructor
      · exact fun h' => h'.2.2.symm
      · exact fun h' => ⟨hl, hv, h'.symm⟩
    simp only [hiff]
  rw [hsplit, List.sum_map_add, sum_range_step W _ _ (Nat.le_of_lt hm),
    sum_range_ite R hm]

/-- `RankTree.rank` counts the points of the boxes of the cut `chosen` takes before point `x`. -/
theorem rank_of : ∀ (ns : List ℕ) (reads : List BoxRead) (chosen : List Progression → Bool)
    (x : List ℕ), RankTree.rank ns.length (RankTree.of ns.length (cutTree ns reads) chosen) x =
      (((cutBox ns reads).filter chosen).map fun C => lexCount C x).sum
  | [], reads, chosen, x => by
    simp only [List.length_nil, RankTree.rank, cutBox]
    cases hc : chosen [] <;> simp [List.filter, hc, lexCount]
  | n :: ns, reads, chosen, [] => by
    simp only [List.length_cons, RankTree.rank]
    symm
    refine List.sum_eq_zero fun a ha => ?_
    obtain ⟨C, hC, rfl⟩ := List.mem_map.mp ha
    simp only [cutBox, List.mem_filter, List.mem_flatMap, List.mem_map] at hC
    obtain ⟨⟨Q, -, C', -, rfl⟩, -⟩ := hC
    rfl
  | n :: ns, reads, chosen, v :: x => by
    have hsort := cut_sorted n (reads.flatMap fun r => r.pieceBreaks n (width r.steps.tail ns))
    have hbound := cut_bound n (reads.flatMap fun r => r.pieceBreaks n (width r.steps.tail ns))
    have hP : 0 < max (reads.foldl
        (fun m r => Nat.lcm m (r.pieceCycle n (width r.steps.tail ns))) 1) 1 := by omega
    change RankTree.rank (ns.length + 1) (RankTree.of (ns.length + 1) (cutTree (n :: ns) reads)
      chosen) (v :: x) = _
    rw [cutTree_cons]
    dsimp only
    simp only [RankTree.rank, rankOf_period]
    simp only [cutBox, cut]
    rw [between_eq]
    generalize max (reads.foldl
      (fun m r => Nat.lcm m (r.pieceCycle n (width r.steps.tail ns))) 1) 1 = P at hP ⊢
    generalize ((reads.flatMap fun r => r.pieceBreaks n (width r.steps.tail ns)).filter
      (· < n)).mergeSort (· ≤ ·) = bs at hsort hbound ⊢
    generalize hf : (fun l h ρ => cutTree ns (reads.map fun r =>
      r.inner (piece P l h ρ).first ((piece P l h ρ).count == 1 || r.steps.headD 0 == 0))) = f
    obtain ⟨l, h, hlh, hl, hvh, hhn⟩ := lastBy_intervals (key := (·.1))
      (xs := (RankTree.of (ns.length + 1) ((P, spansOf P n bs f) : CutTree (ns.length + 1))
        chosen).2.2) hsort hbound (rankOf_size P n bs f chosen) (fun j hj => by
          rw [keyAt, rankOf_getElem? P n bs f chosen (pair_getElem? hj)]
          rfl) v
    generalize lastBy (·.1) (RankTree.of (ns.length + 1)
      ((P, spansOf P n bs f) : CutTree (ns.length + 1)) chosen).2.2 v = r at hlh ⊢
    rw [rankOf_getElem? P n bs f chosen hlh]
    dsimp only
    simp only [List.flatMap_assoc, List.filter_flatMap, List.map_flatMap, List.flatMap_map,
      List.filter_map, List.map_map, Function.comp_def, sum_flatMap, sum_lexCount_cons]
    subst hf
    simp only [← weight_of ns, ← rank_of ns, kidOf]
    have hhigh : ∀ a ∈ (0 :: bs).zip (bs ++ [n]), a.2 ≤ n := by
      intro a ha
      rcases List.mem_append.mp (List.of_mem_zip ha).2 with hb | hb
      · exact hbound _ hb
      · simp only [List.mem_singleton] at hb
        omega
    by_cases hvn : v < n
    · have hv := hvh hvn
      have hm : (v - l) % P < min P (h - l) := by
        have := Nat.mod_lt (v - l) hP
        have := Nat.mod_le (v - l) P
        omega
      simp only [hl, hv, and_self, ↓reduceIte]
      have hr : r < ((0 :: bs).zip (bs ++ [n])).length := (List.getElem?_eq_some_iff.mp hlh).1
      have hIr : ((0 :: bs).zip (bs ++ [n]))[r] = (l, h) := (List.getElem?_eq_some_iff.mp hlh).2
      have hpw := intervals_ordered bs hsort hbound
      generalize (0 :: bs).zip (bs ++ [n]) = I at hr hIr hhigh hpw ⊢
      have hdec : I = I.take r ++ (l, h) :: I.drop (r + 1) := by
        conv_lhs => rw [← List.take_append_drop r I]
        rw [List.drop_eq_getElem_cons hr, hIr]
      rw [hdec] at hpw
      obtain ⟨-, hcons, hcross⟩ := List.pairwise_append.mp hpw
      have hbefore : ∀ a ∈ I.take r, a.2 ≤ l :=
        fun a ha => hcross a ha (l, h) List.mem_cons_self
      have hafter : ∀ a ∈ I.drop (r + 1), h ≤ a.1 :=
        fun a ha => (List.pairwise_cons.mp hcons).1 a ha
      simp only [List.size_toArray, List.length_map, List.length_range,
        Array.getD_eq_getD_getElem?, List.getElem?_toArray, List.getElem?_map,
        List.getElem?_range hm, Option.map_some, Option.getD_some]
      rw [prefixSums_getElem? 0 _ _ (by simp), prefixSums_getElem? 0 _ _ (by simp; omega)]
      simp only [Option.getD_some, Nat.zero_add, kidOf]
      rw [List.take_of_length_le (i := min P (h - l)) (by simp),
        ← List.map_take (i := (v - l) % P), List.take_range,
        Nat.min_eq_left (show (v - l) % P ≤ min P (h - l) by omega), ← List.map_take (i := r)]
      conv_rhs => rw [hdec]
      rw [List.map_append, List.sum_append, List.map_cons, List.sum_cons]
      dsimp only
      rw [interval_at hP hl hv]
      have h1 : ∀ a ∈ I.take r, ((List.range (min P (a.2 - a.1))).map fun ρ =>
          below (piece P a.1 a.2 ρ) v * RankTree.weight ns.length (RankTree.of ns.length
            (cutTree ns (reads.map fun r => r.inner (piece P a.1 a.2 ρ).first
              ((piece P a.1 a.2 ρ).count == 1 || r.steps.headD 0 == 0)))
            fun x => chosen (piece P a.1 a.2 ρ :: x)) +
          if (piece P a.1 a.2 ρ).contains v = true then RankTree.rank ns.length
            (RankTree.of ns.length (cutTree ns (reads.map fun r =>
              r.inner (piece P a.1 a.2 ρ).first
                ((piece P a.1 a.2 ρ).count == 1 || r.steps.headD 0 == 0)))
              fun x => chosen (piece P a.1 a.2 ρ :: x)) x
          else 0).sum = spanCount P (fun l h ρ => cutTree ns (reads.map fun r =>
            r.inner (piece P l h ρ).first ((piece P l h ρ).count == 1 || r.steps.headD 0 == 0)))
              chosen a :=
        fun a ha => interval_before hP (le_trans (hbefore a ha) hl) _ _
      have h2 : ∀ a ∈ I.drop (r + 1), ((List.range (min P (a.2 - a.1))).map fun ρ =>
          below (piece P a.1 a.2 ρ) v * RankTree.weight ns.length (RankTree.of ns.length
            (cutTree ns (reads.map fun r => r.inner (piece P a.1 a.2 ρ).first
              ((piece P a.1 a.2 ρ).count == 1 || r.steps.headD 0 == 0)))
            fun x => chosen (piece P a.1 a.2 ρ :: x)) +
          if (piece P a.1 a.2 ρ).contains v = true then RankTree.rank ns.length
            (RankTree.of ns.length (cutTree ns (reads.map fun r =>
              r.inner (piece P a.1 a.2 ρ).first
                ((piece P a.1 a.2 ρ).count == 1 || r.steps.headD 0 == 0)))
              fun x => chosen (piece P a.1 a.2 ρ :: x)) x
          else 0).sum = 0 :=
        fun a ha => interval_past hP (lt_of_lt_of_le hv (hafter a ha)) _ _
      rw [List.map_congr_left h1, List.map_congr_left h2]
      simp only [List.map_const', List.sum_replicate, smul_eq_mul, Nat.mul_zero, Nat.add_zero]
      ring
    · simp only [show ¬(l ≤ v ∧ v < h) by omega, ↓reduceIte]
      rw [rankOf_weight]
      congr 1
      refine List.map_congr_left fun a ha => ?_
      rw [interval_before hP (by have := hhigh a ha; omega)]

/-- Rank index of boxes `Ds` chooses a box exactly where it is one of `Ds`. -/
theorem chosen_iff {Ds : List (List Progression)} {C : List Progression} :
    (Std.HashSet.ofList Ds).contains C = true ↔ C ∈ Ds := by
  rw [Std.HashSet.contains_ofList, List.contains_iff_mem]

/-- Boxes of a cut that a rank index of distinct boxes `Ds` of it chooses are `Ds` reordered. -/
theorem chosen_perm {ns : List ℕ} {reads : List BoxRead} {Ds : List (List Progression)}
    (hnd : Ds.Nodup) (hsub : ∀ D ∈ Ds, D ∈ cutBox ns reads) (hcut : (cutBox ns reads).Nodup) :
    ((cutBox ns reads).filter (Std.HashSet.ofList Ds).contains).Perm Ds := by
  rw [List.perm_ext_iff_of_nodup (hcut.filter _) hnd]
  intro C
  rw [List.mem_filter, chosen_iff]
  exact ⟨fun h => h.2, fun h => ⟨hsub C h, h⟩⟩

/-- Rank index of distinct boxes `Ds` of a cut counts their points. -/
theorem RankIndex.size_of {ns : List ℕ} {reads : List BoxRead} {Ds : List (List Progression)}
    (hnd : Ds.Nodup) (hsub : ∀ D ∈ Ds, D ∈ cutBox ns reads) (hcut : (cutBox ns reads).Nodup) :
    (RankIndex.of ns.length (cutTree ns reads) Ds).size =
      (Ds.map fun D => (D.map (·.count)).prod).sum := by
  rw [RankIndex.size, RankIndex.of]
  dsimp only
  rw [weight_of]
  exact ((chosen_perm hnd hsub hcut).map _).sum_eq

/-- Rank index of boxes `Ds` of a cut finds a point exactly where one of `Ds` holds it. -/
theorem RankIndex.has_of {ns : List ℕ} {reads : List BoxRead} {Ds : List (List Progression)}
    (hsub : ∀ D ∈ Ds, D ∈ cutBox ns reads) (x : List ℕ) :
    (RankIndex.of ns.length (cutTree ns reads) Ds).has x = Ds.any (holds · x) := by
  rw [RankIndex.has, RankIndex.of]
  dsimp only
  rw [Bool.eq_iff_iff, Heka.Sound.has_of, List.any_eq_true]
  constructor
  · rintro ⟨C, -, hC, hx⟩
    exact ⟨C, chosen_iff.mp hC, hx⟩
  · rintro ⟨C, hC, hx⟩
    exact ⟨C, hsub C hC, chosen_iff.mpr hC, hx⟩

/-- Rank index of distinct boxes `Ds` of a cut counts their points before point `x`. -/
theorem RankIndex.rank_of {ns : List ℕ} {reads : List BoxRead} {Ds : List (List Progression)}
    (hnd : Ds.Nodup) (hsub : ∀ D ∈ Ds, D ∈ cutBox ns reads) (hcut : (cutBox ns reads).Nodup)
    (x : List ℕ) :
    (RankIndex.of ns.length (cutTree ns reads) Ds).rank x = (Ds.map fun D => lexCount D x).sum := by
  rw [RankIndex.rank, RankIndex.of]
  dsimp only
  rw [Heka.Sound.rank_of]
  exact ((chosen_perm hnd hsub hcut).map _).sum_eq

/-- Point `RankIndex.select` gives lies in a chosen box at the rank asked. -/
theorem RankIndex.select_of {ri : RankIndex} {r : ℕ} {p : List ℕ} (h : ri.select r = some p) :
    ri.has p = true ∧ ri.rank p = r := by
  unfold RankIndex.select at h
  split at h
  · split at h
    · rename_i hc
      obtain rfl := Option.some.inj h
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      exact hc
    · cases h
  · cases h

end Ranks

section Chosen

/-- Chosen tree `ChosenTree.of` lays under the piece of residue `ρ` of interval `[l, h)`
of a node of period `P` and cut trees `f`, choosing what `chosen` chooses after the piece. -/
abbrev chosenKid {d : ℕ} (P : ℕ) (f : ℕ → ℕ → ℕ → CutTree d) (chosen : List Progression → Bool)
    (l h ρ : ℕ) : ChosenTree d :=
  ChosenTree.of d (f l h ρ) fun rest => chosen (piece P l h ρ :: rest)

/-- Period `ChosenTree.of` keeps for a node is the cut's own. -/
theorem chosenOf_period {d : ℕ} (P n : ℕ) (bs : List ℕ) (f : ℕ → ℕ → ℕ → CutTree d)
    (chosen : List Progression → Bool) :
    (ChosenTree.of (d + 1) ((P, spansOf P n bs f) : CutTree (d + 1)) chosen).1 = P := by
  simp only [ChosenTree.of]

/-- Intervals `ChosenTree.of` lays out for a node are the cut's, with each piece's tree. -/
theorem chosenOf_spans {d : ℕ} (P n : ℕ) (bs : List ℕ) (f : ℕ → ℕ → ℕ → CutTree d)
    (chosen : List Progression → Bool) :
    (ChosenTree.of (d + 1) ((P, spansOf P n bs f) : CutTree (d + 1)) chosen).2.1 =
      spansOf P n bs (chosenKid P f chosen) := by
  simp only [ChosenTree.of, List.map_map, Function.comp_def, mapIdx_range]

/-- Pieces `ChosenTree.of` keeps at a node are those whose chosen trees hold a chosen box. -/
theorem mem_chosenOf_pieces {d : ℕ} (P n : ℕ) (bs : List ℕ) (f : ℕ → ℕ → ℕ → CutTree d)
    (chosen : List Progression → Bool) (Q : Progression) :
    Q ∈ (ChosenTree.of (d + 1) ((P, spansOf P n bs f) : CutTree (d + 1)) chosen).2.2 ↔
      ∃ l h, (l, h) ∈ (0 :: bs).zip (bs ++ [n]) ∧ ∃ ρ < min P (h - l),
        ChosenTree.any d (chosenKid P f chosen l h ρ) = true ∧ piece P l h ρ = Q := by
  have hnz : (ChosenTree.of (d + 1) ((P, spansOf P n bs f) : CutTree (d + 1)) chosen).2.2 =
      ((0 :: bs).zip (bs ++ [n])).flatMap fun lh =>
        ((List.range (min P (lh.2 - lh.1))).map fun ρ => (piece P lh.1 lh.2 ρ,
          ChosenTree.any d (chosenKid P f chosen lh.1 lh.2 ρ))).filterMap fun p =>
            if p.2 then some p.1 else none := by
    simp only [ChosenTree.of, List.map_map, List.flatMap_map, Function.comp_def, mapIdx_range]
  rw [hnz]
  simp only [List.mem_flatMap, List.mem_filterMap, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨⟨l, h⟩, hI, _, ⟨ρ, hρ, rfl⟩, hb⟩
    dsimp only at hb
    split at hb
    · exact ⟨l, h, hI, ρ, hρ, by assumption, Option.some.inj hb⟩
    · cases hb
  · rintro ⟨l, h, hI, ρ, hρ, hany, rfl⟩
    exact ⟨(l, h), hI, _, ⟨ρ, hρ, rfl⟩, by simp only [hany, ↓reduceIte]⟩

/-- `ChosenTree.any` holds exactly where the cut has a box that `chosen` takes. -/
theorem any_of : ∀ (ns : List ℕ) (reads : List BoxRead) (chosen : List Progression → Bool),
    ChosenTree.any ns.length (ChosenTree.of ns.length (cutTree ns reads) chosen) = true ↔
      ∃ C ∈ cutBox ns reads, chosen C = true
  | [], reads, chosen => by
    simp [ChosenTree.any, ChosenTree.of, cutBox]
  | n :: ns, reads, chosen => by
    change ChosenTree.any (ns.length + 1)
      (ChosenTree.of (ns.length + 1) (cutTree (n :: ns) reads) chosen) = true ↔ _
    rw [cutTree_cons]
    dsimp only
    simp only [cutBox, cut]
    rw [between_eq]
    generalize max (reads.foldl
      (fun m r => Nat.lcm m (r.pieceCycle n (width r.steps.tail ns))) 1) 1 = P
    generalize ((reads.flatMap fun r => r.pieceBreaks n (width r.steps.tail ns)).filter
      (· < n)).mergeSort (· ≤ ·) = bs
    generalize hf : (fun l h ρ => cutTree ns (reads.map fun r =>
      r.inner (piece P l h ρ).first ((piece P l h ρ).count == 1 || r.steps.headD 0 == 0))) = f
    have hany : ChosenTree.any (ns.length + 1)
        (ChosenTree.of (ns.length + 1) ((P, spansOf P n bs f) : CutTree (ns.length + 1))
          chosen) = true ↔ ∃ Q, Q ∈ (ChosenTree.of (ns.length + 1)
            ((P, spansOf P n bs f) : CutTree (ns.length + 1)) chosen).2.2 := by
      simp only [ChosenTree.any, Bool.not_eq_eq_eq_not, Bool.not_true]
      generalize (ChosenTree.of (ns.length + 1)
        ((P, spansOf P n bs f) : CutTree (ns.length + 1)) chosen).2.2 = nz
      cases nz <;> simp
    rw [hany]
    simp only [mem_chosenOf_pieces, List.mem_flatMap, List.mem_map, List.mem_range]
    subst hf
    constructor
    · rintro ⟨-, l, h, hI, ρ, hρ, hk, -⟩
      obtain ⟨C', hC', hch⟩ := (any_of ns _ _).mp hk
      exact ⟨_, ⟨piece P l h ρ, ⟨(l, h), hI, ρ, hρ, rfl⟩, C', hC', rfl⟩, hch⟩
    · rintro ⟨C, ⟨Q, ⟨⟨l, h⟩, hI, ρ, hρ, rfl⟩, C', hC', rfl⟩, hch⟩
      exact ⟨_, l, h, hI, ρ, hρ, (any_of ns _ _).mpr ⟨C', hC', hch⟩, rfl⟩

/-- Pieces `ChosenTree.under` lists for point `x` are the pieces at coordinate `x.length` of
the boxes of the cut that `chosen` takes and that hold `x` on the coordinates before it. -/
theorem under_of : ∀ (ns : List ℕ) (reads : List BoxRead) (chosen : List Progression → Bool)
    (x : List ℕ), x.length < ns.length → ∀ Q,
      (Q ∈ ChosenTree.under ns.length (ChosenTree.of ns.length (cutTree ns reads) chosen) x ↔
        ∃ C ∈ cutBox ns reads, chosen C = true ∧ holds (C.take x.length) x = true ∧
          C[x.length]? = some Q)
  | [], _, _, _, hx, _ => absurd hx (by simp)
  | n :: ns, reads, chosen, [], _, Q => by
    change Q ∈ ChosenTree.under (ns.length + 1)
      (ChosenTree.of (ns.length + 1) (cutTree (n :: ns) reads) chosen) [] ↔ _
    rw [cutTree_cons]
    dsimp only
    simp only [ChosenTree.under]
    simp only [cutBox, cut]
    rw [between_eq]
    generalize max (reads.foldl
      (fun m r => Nat.lcm m (r.pieceCycle n (width r.steps.tail ns))) 1) 1 = P
    generalize ((reads.flatMap fun r => r.pieceBreaks n (width r.steps.tail ns)).filter
      (· < n)).mergeSort (· ≤ ·) = bs
    generalize hf : (fun l h ρ => cutTree ns (reads.map fun r =>
      r.inner (piece P l h ρ).first ((piece P l h ρ).count == 1 || r.steps.headD 0 == 0))) = f
    rw [mem_chosenOf_pieces]
    simp only [List.mem_flatMap, List.mem_map, List.mem_range, List.length_nil, List.take_zero]
    subst hf
    constructor
    · rintro ⟨l, h, hI, ρ, hρ, hk, rfl⟩
      obtain ⟨C', hC', hch⟩ := (any_of ns _ _).mp hk
      exact ⟨_, ⟨piece P l h ρ, ⟨(l, h), hI, ρ, hρ, rfl⟩, C', hC', rfl⟩, hch, by simp [holds],
        rfl⟩
    · rintro ⟨C, ⟨Q', ⟨⟨l, h⟩, hI, ρ, hρ, rfl⟩, C', hC', rfl⟩, hch, -, hq⟩
      obtain rfl := Option.some.inj hq
      exact ⟨l, h, hI, ρ, hρ, (any_of ns _ _).mpr ⟨C', hC', hch⟩, rfl⟩
  | n :: ns, reads, chosen, v :: x, hx, Q => by
    have hsort := cut_sorted n (reads.flatMap fun r => r.pieceBreaks n (width r.steps.tail ns))
    have hbound := cut_bound n (reads.flatMap fun r => r.pieceBreaks n (width r.steps.tail ns))
    have hP : 0 < max (reads.foldl
        (fun m r => Nat.lcm m (r.pieceCycle n (width r.steps.tail ns))) 1) 1 := by omega
    have hx' : x.length < ns.length := by simpa using hx
    change Q ∈ ChosenTree.under (ns.length + 1)
      (ChosenTree.of (ns.length + 1) (cutTree (n :: ns) reads) chosen) (v :: x) ↔ _
    rw [cutTree_cons]
    dsimp only
    simp only [ChosenTree.under]
    simp only [cutBox, cut]
    rw [between_eq]
    generalize max (reads.foldl
      (fun m r => Nat.lcm m (r.pieceCycle n (width r.steps.tail ns))) 1) 1 = P at hP ⊢
    generalize ((reads.flatMap fun r => r.pieceBreaks n (width r.steps.tail ns)).filter
      (· < n)).mergeSort (· ≤ ·) = bs at hsort hbound ⊢
    generalize hf : (fun l h ρ => cutTree ns (reads.map fun r =>
      r.inner (piece P l h ρ).first ((piece P l h ρ).count == 1 || r.steps.headD 0 == 0))) = f
    rw [chosenOf_spans, chosenOf_period]
    obtain ⟨l, h, hlh, hl, hvh, hhn⟩ := lastBy_intervals (key := (·.1))
      (xs := spansOf P n bs (chosenKid P f chosen)) hsort hbound spansOf_size (fun j hj => by
        rw [keyAt, spansOf_getElem?, pair_getElem? hj]
        rfl) v
    rw [spansOf_getElem?, hlh, Option.map_some]
    have hI : (l, h) ∈ (0 :: bs).zip (bs ++ [n]) := List.mem_of_getElem? hlh
    simp only [List.length_cons, List.mem_flatMap, List.mem_map, List.mem_range]
    by_cases hvn : v < n
    · have hv := hvh hvn
      have hm : (v - l) % P < min P (h - l) := by
        have := Nat.mod_lt (v - l) hP
        have := Nat.mod_le (v - l) P
        omega
      simp only [hl, hv, and_self, ↓reduceIte, List.getElem?_toArray, List.getElem?_map,
        List.getElem?_range hm, Option.map_some, Option.getD_some]
      subst hf
      rw [under_of ns _ _ x hx' Q]
      constructor
      · rintro ⟨C', hC', hch, hho, hq⟩
        refine ⟨_, ⟨piece P l h ((v - l) % P), ⟨(l, h), hI, (v - l) % P, hm, rfl⟩, C', hC', rfl⟩,
          hch, ?_, ?_⟩
        · rw [List.take_succ_cons, holds_cons, Bool.and_eq_true, contains_iff_mem]
          exact ⟨(mem_piece hP (by omega)).mpr ⟨hl, hv, rfl⟩, hho⟩
        · rwa [List.getElem?_cons_succ]
      · rintro ⟨C, ⟨Q', ⟨⟨l', h'⟩, hI', ρ', hρ', rfl⟩, C', hC', rfl⟩, hch, hho, hq⟩
        rw [List.take_succ_cons, holds_cons, Bool.and_eq_true, contains_iff_mem] at hho
        rw [List.getElem?_cons_succ] at hq
        obtain ⟨hl', hh', hm'⟩ := (mem_piece hP (by omega)).mp hho.1
        obtain ⟨rfl, rfl⟩ := interval_unique hsort hbound hI' hI ⟨hl', hh'⟩ ⟨hl, hv⟩
        subst hm'
        exact ⟨C', hC', hch, hho.2, hq⟩
    · simp only [show ¬ (l ≤ v ∧ v < h) by omega, ↓reduceIte, List.not_mem_nil, false_iff]
      rintro ⟨C, ⟨Q', ⟨⟨l', h'⟩, hI', ρ', hρ', rfl⟩, C', -, rfl⟩, -, hho, -⟩
      rw [List.take_succ_cons, holds_cons, Bool.and_eq_true, contains_iff_mem] at hho
      obtain ⟨-, hh', -⟩ := (mem_piece hP (by omega)).mp hho.1
      rcases List.mem_append.mp (List.of_mem_zip hI').2 with hb | hb
      · have := hbound h' hb
        omega
      · simp only [List.mem_singleton] at hb
        omega

/-- Chosen index of boxes `Ds` of a cut chooses a box exactly where `Ds` holds one. -/
theorem ChosenIndex.any_of {ns : List ℕ} {reads : List BoxRead} {Ds : List (List Progression)}
    (hsub : ∀ D ∈ Ds, D ∈ cutBox ns reads) :
    (ChosenIndex.of ns.length (cutTree ns reads) Ds).any = true ↔ ∃ D, D ∈ Ds := by
  simp only [ChosenIndex.any, ChosenIndex.of]
  rw [Heka.Sound.any_of]
  simp only [chosen_iff]
  constructor
  · rintro ⟨C, -, hC⟩
    exact ⟨C, hC⟩
  · rintro ⟨D, hD⟩
    exact ⟨D, hsub D hD, hD⟩

/-- Pieces a chosen index of boxes `Ds` of a cut lists under point `x` are the pieces at
coordinate `x.length` of those of `Ds` that hold `x` on the coordinates before it. -/
theorem ChosenIndex.under_of {ns : List ℕ} {reads : List BoxRead} {Ds : List (List Progression)}
    (hsub : ∀ D ∈ Ds, D ∈ cutBox ns reads) {x : List ℕ} (hx : x.length < ns.length)
    (Q : Progression) :
    Q ∈ (ChosenIndex.of ns.length (cutTree ns reads) Ds).under x ↔
      ∃ D ∈ Ds, holds (D.take x.length) x = true ∧ D[x.length]? = some Q := by
  simp only [ChosenIndex.under, ChosenIndex.of]
  rw [Heka.Sound.under_of ns reads _ x hx Q]
  simp only [chosen_iff]
  constructor
  · rintro ⟨C, -, hC, hh, hq⟩
    exact ⟨C, hC, hh, hq⟩
  · rintro ⟨D, hD, hh, hq⟩
    exact ⟨D, hsub D hD, hD, hh, hq⟩

end Chosen

end Heka.Sound
