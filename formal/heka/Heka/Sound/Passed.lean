-- SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
-- SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
-- SPDX-License-Identifier: MIT OR Apache-2.0

module

public import Heka.Sound.Lanes
public import Heka.Sound.Readers
public import Heka.Sound.Seat

/-!
# Runs of a stream passed by tape

A stream the circuit's body passes by tape has its cell in the table called, in one
block for each pass its call runs on, and a bind of that cell names those blocks by
rank. The proof that the bind emits on the rows of the cell needs the rank of a pass to
be the place of its frame among the frames the call runs on, which this module proves.

`passedStreams` reads the runs of a call off the boxes of its loop's passes and joins
each to the next where the two make one (`joinRuns`). Joining keeps the passes and
the ranks the runs hold (`joinRun_ok`, `joinRuns_ok`), the ranks read off the boxes
are those of the rank index (`classed_ranked`), and `runRank` reads them back
(`runRank_spec`). G alone fixes the frames `Env.runsOn` gives a call (`runsOn_eq`),
and `PassedAt.runs` ties each pass to its frame. The passes of the runs are the passes
the call runs on, each once, and the rank of a pass is the place of its frame.

`bindEmits` checks the ranks of a bind only at the two ends of each stretch of passes the bind
shares with a run, and `bind_ranks` carries them to every emit, a run's ranks being affine along
the stretch (`ranked_affine`). A loop at table top has one frame for each pass (`passList_top`),
on the row its index gives (`at_row_top`), which places the stream's own cell and the call on
each pass. The proof of the tape bus reads the rows and slots of a bind's emits off these facts.
-/

@[expose] public section

namespace Heka.Sound

open Statement Hekate Heka.Check

variable {fixed : List FixedRead} {cutBound : ℕ}

/-- Passes of run `r` of a call, in order. -/
def passesOf (r : Progression × ℕ × ℕ) : List ℕ := List.range' r.1.first r.1.count r.1.step

/-- Function `ρ` ranks the passes of run `r` as the run holds them, its
first pass by the run's rank and each pass after it one rise higher. -/
def Ranked (ρ : ℕ → ℕ) (r : Progression × ℕ × ℕ) : Prop :=
  (0 < r.1.step ∨ r.1.count ≤ 1) ∧
    ∀ a < r.1.count, ρ (r.1.first + r.1.step * a) = r.2.1 + a * r.2.2

/-- Run that `joinRun` makes of two runs holds the passes of both in
order, and it holds the ranks `ρ` gives them where both runs do. -/
theorem joinRun_ok {r q both : Progression × ℕ × ℕ} (h : joinRun r q = some both) :
    passesOf both = passesOf r ++ passesOf q ∧
      ∀ ρ, Ranked ρ r → Ranked ρ q → Ranked ρ both := by
  obtain ⟨P, a, d⟩ := r
  obtain ⟨Q, b, e⟩ := q
  unfold joinRun at h
  dsimp -zeta only at h
  extract_lets step rise at h
  split at h
  · rename_i hc
    obtain ⟨hstep, hP, hQ, hPs, hQf, hb⟩ := hc
    obtain rfl := Option.some.inj h
    have hQs : Q.count = 1 ∨ Q.step = step ∧ e = rise := by
      by_cases hq : 1 < Q.count
      · exact .inr ⟨by simp only [step, hq, ↓reduceIte], by simp only [rise, hq, ↓reduceIte]⟩
      · exact .inl (by omega)
    have hPr : List.range' P.first P.count P.step = List.range' P.first P.count step := by
      rcases hPs with h1 | ⟨h1, -⟩
      · rw [h1]
        rfl
      · rw [h1]
    have hQr : List.range' Q.first Q.count Q.step = List.range' Q.first Q.count step := by
      rcases hQs with h1 | ⟨h1, -⟩
      · rw [h1]
        rfl
      · rw [h1]
    refine ⟨?_, fun ρ hrP hrQ => ?_⟩
    · show List.range' P.first (P.count + Q.count) step =
        List.range' P.first P.count P.step ++ List.range' Q.first Q.count Q.step
      rw [hPr, hQr, hQf, Nat.mul_comm P.count step, List.range'_append]
    · obtain ⟨-, hrP⟩ := hrP
      obtain ⟨-, hrQ⟩ := hrQ
      dsimp only at hrP hrQ
      refine ⟨.inl hstep, fun i hi => ?_⟩
      have hi' : i < P.count + Q.count := hi
      show ρ (P.first + step * i) = a + i * rise
      by_cases hiP : i < P.count
      · rcases hPs with h1 | ⟨h1, h2⟩
        · obtain rfl : i = 0 := by omega
          have := hrP 0 (by omega)
          simpa using this
        · have := hrP i hiP
          rw [h1, h2] at this
          exact this
      · obtain ⟨u, rfl⟩ : ∃ u, i = P.count + u := ⟨i - P.count, by omega⟩
        have hu : u < Q.count := by omega
        have hpt : P.first + step * (P.count + u) = Q.first + step * u := by
          rw [hQf]
          ring
        rw [hpt]
        rcases hQs with h1 | ⟨h1, h2⟩
        · obtain rfl : u = 0 := by omega
          have := hrQ 0 (by omega)
          simp only [Nat.mul_zero, Nat.add_zero, Nat.zero_mul] at this ⊢
          rw [this, hb]
        · have := hrQ u hu
          rw [h1, h2] at this
          rw [this, hb]
          ring
  · cases h

theorem joinRuns_nil {r : Progression × ℕ × ℕ} {runs : List (Progression × ℕ × ℕ)}
    (h : joinRuns runs = []) : joinRuns (r :: runs) = [r] := by
  unfold joinRuns at h ⊢
  rw [List.foldr_cons, h]

theorem joinRuns_some {r q both : Progression × ℕ × ℕ}
    {runs rest : List (Progression × ℕ × ℕ)} (h : joinRuns runs = q :: rest)
    (hj : joinRun r q = some both) : joinRuns (r :: runs) = both :: rest := by
  unfold joinRuns at h ⊢
  rw [List.foldr_cons, h]
  simp only [hj]

theorem joinRuns_none {r q : Progression × ℕ × ℕ} {runs rest : List (Progression × ℕ × ℕ)}
    (h : joinRuns runs = q :: rest) (hj : joinRun r q = none) :
    joinRuns (r :: runs) = r :: q :: rest := by
  unfold joinRuns at h ⊢
  rw [List.foldr_cons, h]
  simp only [hj]

/-- Runs that `joinRuns` gives hold the passes of the runs it is given, in
order, and the ranks `ρ` gives them where each of the runs given does. -/
theorem joinRuns_ok (ρ : ℕ → ℕ) : ∀ runs : List (Progression × ℕ × ℕ),
    (joinRuns runs).flatMap passesOf = runs.flatMap passesOf ∧
      ((∀ r ∈ runs, Ranked ρ r) → ∀ r ∈ joinRuns runs, Ranked ρ r)
  | [] => ⟨rfl, fun _ r hr => by simp [joinRuns] at hr⟩
  | r :: runs => by
    obtain ⟨ih1, ih2⟩ := joinRuns_ok ρ runs
    cases hJ : joinRuns runs with
    | nil =>
      rw [joinRuns_nil hJ]
      rw [hJ] at ih1
      refine ⟨?_, fun h x hx => ?_⟩
      · rw [List.flatMap_cons, ih1, List.flatMap_cons]
      · rw [List.mem_singleton] at hx
        subst hx
        exact h _ List.mem_cons_self
    | cons q rest =>
      rw [hJ] at ih1 ih2
      cases hj : joinRun r q with
      | some both =>
        rw [joinRuns_some hJ hj]
        obtain ⟨hp, hr⟩ := joinRun_ok hj
        refine ⟨?_, fun h x hx => ?_⟩
        · rw [List.flatMap_cons, hp, List.flatMap_cons, ← ih1, List.flatMap_cons,
            List.append_assoc]
        · rcases List.mem_cons.mp hx with rfl | hx
          · exact hr ρ (h _ List.mem_cons_self)
              (ih2 (fun y hy => h y (List.mem_cons_of_mem _ hy)) q List.mem_cons_self)
          · exact ih2 (fun y hy => h y (List.mem_cons_of_mem _ hy)) x
              (List.mem_cons_of_mem _ hx)
      | none =>
        rw [joinRuns_none hJ hj]
        refine ⟨?_, fun h x hx => ?_⟩
        · rw [List.flatMap_cons, ih1, List.flatMap_cons]
        · rcases List.mem_cons.mp hx with rfl | hx
          · exact h _ List.mem_cons_self
          · exact ih2 (fun y hy => h y (List.mem_cons_of_mem _ hy)) x hx

/-- Pass that `runRank` ranks is a pass of one of the runs. -/
theorem runRank_mem {runs : List (Progression × ℕ × ℕ)} {p r : ℕ}
    (h : runRank runs p = some r) : p ∈ runs.flatMap passesOf := by
  unfold runRank at h
  obtain ⟨x, hx, hf⟩ := List.exists_of_findSome?_eq_some h
  split at hf
  · rename_i hc
    exact List.mem_flatMap.mpr ⟨x, hx, contains_iff_mem.mp hc⟩
  · cases hf

/-- On runs that hold the ranks of `ρ`, `runRank` gives each of their passes its rank under `ρ`. -/
theorem runRank_spec {ρ : ℕ → ℕ} : ∀ {runs : List (Progression × ℕ × ℕ)},
    (∀ r ∈ runs, Ranked ρ r) → ∀ p ∈ runs.flatMap passesOf, runRank runs p = some (ρ p)
  | [], _, p, hp => by simp at hp
  | r :: runs, h, p, hp => by
    have ih := runRank_spec (fun y hy => h y (List.mem_cons_of_mem _ hy)) p
    have hr := h r List.mem_cons_self
    unfold runRank at ih ⊢
    rw [List.findSome?_cons]
    by_cases hc : r.1.contains p = true
    · simp only [hc, ↓reduceIte]
      obtain ⟨a, ha, rfl⟩ := List.mem_range'.mp (contains_iff_mem.mp hc)
      have hdiv : r.1.step * a / r.1.step = a := by
        rcases hr.1 with hs | hc1
        · exact Nat.mul_div_cancel_left a hs
        · obtain rfl : a = 0 := by omega
          simp
      rw [hr.2 a ha, Nat.add_sub_cancel_left, hdiv]
    · have hc' : r.1.contains p = false := by simpa using hc
      simp only [hc', Bool.false_eq_true, ↓reduceIte]
      rw [List.flatMap_cons, List.mem_append] at hp
      have hnot : p ∉ passesOf r := fun hm => hc (contains_iff_mem.mpr hm)
      exact ih (hp.resolve_left hnot)

theorem flatMap_pure {α β : Type} (g : α → β) :
    ∀ l : List α, (l.flatMap fun i => [g i]) = l.map g
  | [] => rfl
  | a :: l => by
    rw [List.flatMap_cons, flatMap_pure g l]
    rfl

/-- Runs read off boxes of one progression each, with the rank `ρ` gives the first
pass of a box and the rise `ρ` takes over its first step, hold the ranks of `ρ` where
`ρ` is affine on each box, and their passes are the points of the boxes, in order. -/
theorem classed_ranked {ρ : List ℕ → ℕ} : ∀ {boxes : List (List Progression)}
    {classed : List (Progression × ℕ × ℕ)},
    List.Forall₂ (fun D r => ∃ P, D = [P] ∧ r = (P, ρ [P.first],
      (corners [P.count] fun t => ρ (pointAt [P] t)).headD 0)) boxes classed →
    (∀ D ∈ boxes, ∀ Q ∈ D, 0 < Q.step) →
    (∀ D ∈ boxes, ∃ a ms, ∀ t ∈ ipoints (D.map (·.count)),
      ρ (pointAt D t) = a + (List.zipWith (· * ·) ms t).sum) →
    (∀ r ∈ classed, Ranked (fun p => ρ [p]) r) ∧
      boxes.flatMap points = (classed.flatMap passesOf).map fun p => [p]
  | [], [], .nil, _, _ => ⟨fun r hr => (by cases hr), rfl⟩
  | D :: boxes, r :: classed, .cons ⟨P, hD, hr⟩ hcl, hstep, haff => by
    obtain ⟨ih1, ih2⟩ := classed_ranked hcl
      (fun D' hD' => hstep D' (List.mem_cons_of_mem _ hD'))
      (fun D' hD' => haff D' (List.mem_cons_of_mem _ hD'))
    subst hD hr
    have hs : 0 < P.step := hstep [P] List.mem_cons_self P (List.mem_singleton_self P)
    obtain ⟨a, ms, hms⟩ := haff [P] List.mem_cons_self
    have hat : ∀ i < P.count, ρ [P.first + i * P.step] = a + ms.headD 0 * i := by
      intro i hi
      have := hms [i] (mem_ipoints_cons.mpr ⟨i, hi, [], by simp [ipoints], rfl⟩)
      have hpt : pointAt [P] [i] = [P.first + i * P.step] := rfl
      rw [hpt] at this
      rw [this]
      cases ms <;> simp
    refine ⟨fun x hx => ?_, ?_⟩
    · rcases List.mem_cons.mp hx with rfl | hx
      · refine ⟨.inl hs, fun i hi => ?_⟩
        have hi' : i < P.count := hi
        show ρ [P.first + P.step * i] =
          ρ [P.first] + i * (corners [P.count] fun t => ρ (pointAt [P] t)).headD 0
        have e0 : ρ [P.first] = a := by simpa using hat 0 (by omega)
        rw [Nat.mul_comm P.step i, hat i hi', e0]
        by_cases h1 : 1 < P.count
        · have e1 : ρ [P.first + P.step] = a + ms.headD 0 := by simpa using hat 1 h1
          have hc : (corners [P.count] fun t => ρ (pointAt [P] t)).headD 0 =
              ρ [P.first + P.step] - ρ [P.first] := by
            simp [corners, h1, pointAt]
          rw [hc, e1, e0, Nat.add_sub_cancel_left, Nat.mul_comm]
        · obtain rfl : i = 0 := by omega
          simp
      · exact ih1 x hx
    · rw [List.flatMap_cons, List.flatMap_cons, List.map_append, ih2]
      congr 1
      show points [P] = (List.range' P.first P.count P.step).map fun p => [p]
      simp only [points, List.map_cons, List.map_nil]
      exact flatMap_pure _ _

/-- Frames that `Env.runsOn` gives are the frames of the scope
that G's `marks` marks, whatever the refusal would name. -/
theorem runsOn_eq {env : Env} {owner : Option ℕ} {rows : Graph.Rows} {what : String}
    {qs : List ℕ} (h : env.runsOn owner rows what = .ok qs) :
    qs = (List.range (env.frames.size owner)).filter fun q =>
      ((env.frames.at owner q).bind fun it => Graph.marks env.cx.graph it.inside rows) ==
        some true := by
  unfold Env.runsOn at h
  refine (filterMapM_test _ (fun q => (env.frames.at owner q).bind fun it =>
    Graph.marks env.cx.graph it.inside rows) (fun q hq y hb => ?_) (fun q hq => ?_)
    (fun q hq => ?_) h).1
  · cases hat : env.frames.at owner q with
    | none => simp [hat, throw, throwThe, MonadExceptOf.throw] at hb
    | some it =>
      rw [hat, Option.bind_some] at hq
      simp [hat, hq, throw, throwThe, MonadExceptOf.throw] at hb
  · cases hat : env.frames.at owner q with
    | none => simp [hat] at hq
    | some it =>
      rw [hat, Option.bind_some] at hq
      simp [hq, pure, Except.pure]
  · cases hat : env.frames.at owner q with
    | none => simp [hat] at hq
    | some it =>
      rw [hat, Option.bind_some] at hq
      simp [hq, pure, Except.pure]

/-- Runs of a stream passed by tape hold the passes its call runs on, each once. The rank
`runRank` gives a pass is the place of its frame among the frames G's `marks` marks for
the call, the ones `Env.runsOn` gives it. Each of those frames is the frame of one pass. -/
theorem PassedAt.runs {env : Env} {b : Certificate.Body} {i j : ℕ} {H : PassedStream}
    (hP : PassedAt env b i j H) (hcx : env.cx = Context.of env.cx.graph)
    (hcl : passClasses env.cx env.index env.table env.base env.body fixed cutBound = .ok env.lcs)
    (hlen : env.body.loops.length = env.table.loops.length)
    (hix : env.classIndex = env.lcs.map ClassIndex.of)
    (hord : ordered env.index env.table env.base = .ok ()) :
    ∃ c frames, env.table.calls[i]? = some c ∧ c.args[j]? = some (.node H.stream) ∧
      env.cx.passes c.table j = true ∧ H.callee = c.table ∧
      frames = ((List.range (env.frames.size (c.owner.map (· - env.base.loops)))).filter
        fun q => ((env.frames.at (c.owner.map (· - env.base.loops)) q).bind fun it =>
          Graph.marks env.cx.graph it.inside c.selector) == some true) ∧
      (H.runs.flatMap passesOf).Nodup ∧
      (∃ ρ, ∀ r ∈ H.runs, Ranked ρ r) ∧
      (∀ p ∈ H.runs.flatMap passesOf, ∃ jq, ∃ hjq : jq < frames.length,
        (passList env.lcs env.table.loops.length (c.owner.map (· - env.base.loops)))[
          frames[jq]]? = some [p] ∧ runRank H.runs p = some jq) ∧
      ∀ jq (hjq : jq < frames.length), ∃ p ∈ H.runs.flatMap passesOf,
        (passList env.lcs env.table.loops.length (c.owner.map (· - env.base.loops)))[
          frames[jq]]? = some [p] ∧ runRank H.runs p = some jq := by
  obtain ⟨c, boxes, classed, record, x, callee, hc, harg, hpass, hboxes, hcls, hruns, -, -,
    -, -, hcallee, -, -, -⟩ := hP
  have hown : ∀ l, c.owner = some l → env.base.loops ≤ l :=
    fun l hl => ((ordered_call hord hc).1 l hl).1
  have hsel : ∀ p, c.owner.map (· - env.base.loops) = some p → p < env.lcs.size →
      c.selector ∈ marksOn env.cx env.table env.base p := by
    intro p hp _
    obtain ⟨p', hp', rfl⟩ := Option.map_eq_some_iff.mp hp
    refine call_marksOn env.cx (List.mem_of_getElem? hc) ?_
    rw [hp']
    have := hown p' hp'
    congr 1
    omega
  obtain ⟨hsub, frames, hfr, -, hrank, hcover⟩ := runsOn_marked hcx hcl hlen hsel hboxes
  obtain ⟨-, -, hnd, ns, reads, hcut⟩ :=
    scope_boxes hcl hlen (c.owner.map (· - env.base.loops))
  have hsubB : ∀ D ∈ boxes, D ∈ frameBoxes env.lcs (c.owner.map (· - env.base.loops)) :=
    fun D hD => hsub.subset hD
  have haff := scope_affine hcl hlen hsubB
  have hrho : ∀ x, (env.ranksOf (c.owner.map (· - env.base.loops)) boxes).rank x =
      (boxes.map fun D' => lexCount D' x).sum := ranksOf_rank hix hcl hlen hsub
  obtain ⟨hrk, hpts⟩ := classed_ranked hcls
    (fun D hD => step_of_cutBox (hcut D (hsubB D hD)))
    (fun D hD => by
      obtain ⟨⟨a, ms, h⟩, -⟩ := haff D hD
      exact ⟨a, ms, fun t ht => by rw [hrho]; exact h t ht⟩)
  obtain ⟨hj1, hj2⟩ := joinRuns_ok
    (fun p => (env.ranksOf (c.owner.map (· - env.base.loops)) boxes).rank [p]) classed
  rw [← hruns] at hj1 hj2
  have hR := hj2 hrk
  have hin : ∀ p, p ∈ H.runs.flatMap passesOf ↔ [p] ∈ boxes.flatMap points := by
    intro p
    rw [hj1, hpts]
    constructor
    · exact fun hp => List.mem_map.mpr ⟨p, hp, rfl⟩
    · intro hp
      obtain ⟨p', hp', he⟩ := List.mem_map.mp hp
      rw [List.cons.injEq] at he
      rw [← he.1]
      exact hp'
  refine ⟨c, frames, hc, harg, hpass, hcallee, runsOn_eq hfr, ?_, ⟨_, hR⟩,
    fun p hp => ?_, fun jq hjq => ?_⟩
  · have hb : (boxes.flatMap points).Nodup := (hsub.flatMap points).nodup hnd
    rw [hpts] at hb
    rw [hj1]
    exact hb.of_map _
  · obtain ⟨D, hD, hx⟩ := List.mem_flatMap.mp ((hin p).mp hp)
    obtain ⟨jq, hjq, hat⟩ := hcover D hD _ hx
    obtain ⟨D', hD', t, ht, hr, -, hpl⟩ := hrank jq hjq
    rw [hat, Option.some.injEq] at hpl
    refine ⟨jq, hjq, hat, ?_⟩
    rw [runRank_spec hR p hp]
    show some ((env.ranksOf (c.owner.map (· - env.base.loops)) boxes).rank [p]) = some jq
    rw [hrho, hpl, hr]
  · obtain ⟨D, hD, t, ht, hr, -, hpl⟩ := hrank jq hjq
    have hmem : pointAt D t ∈ boxes.flatMap points :=
      List.mem_flatMap.mpr ⟨D, hD, pointAt_mem ht⟩
    rw [hpts] at hmem
    obtain ⟨p, hp, he⟩ := List.mem_map.mp hmem
    have hp' : p ∈ H.runs.flatMap passesOf := by rw [hj1]; exact hp
    refine ⟨p, hp', by rw [hpl, he], ?_⟩
    rw [runRank_spec hR p hp']
    show some ((env.ranksOf (c.owner.map (· - env.base.loops)) boxes).rank [p]) = some jq
    rw [hrho, he, hr]

/-- Function whose ranks a run holds rises by one amount from each pass to
the next, along a progression of the run's passes whose step is above zero. -/
theorem ranked_affine {ρ : ℕ → ℕ} {r : Progression × ℕ × ℕ} (hr : Ranked ρ r) {x l N : ℕ}
    (hl : 0 < l) (hmem : ∀ k ≤ N, x + l * k ∈ passesOf r) :
    ∃ φ, ∀ k ≤ N, ρ (x + l * k) = ρ x + k * φ := by
  obtain ⟨-, hrk⟩ := hr
  obtain ⟨a₀, ha₀, hx⟩ := List.mem_range'.mp (hmem 0 (Nat.zero_le _))
  rw [Nat.mul_zero, Nat.add_zero] at hx
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · refine ⟨0, fun k hk => ?_⟩
    obtain rfl : k = 0 := by omega
    simp
  · obtain ⟨a₁, ha₁, hx1⟩ := List.mem_range'.mp (hmem 1 hN)
    rw [Nat.mul_one] at hx1
    have hs : 0 < r.1.step := by
      rcases Nat.eq_zero_or_pos r.1.step with h0 | h
      · rw [h0] at hx hx1
        simp only [Nat.zero_mul, Nat.add_zero] at hx hx1
        omega
      · exact h
    have hlt : a₀ < a₁ := by
      by_contra hge
      have : r.1.step * a₁ ≤ r.1.step * a₀ := Nat.mul_le_mul_left _ (by omega)
      omega
    obtain ⟨κ, rfl⟩ : ∃ κ, a₁ = a₀ + κ := ⟨a₁ - a₀, by omega⟩
    have hlκ : l = r.1.step * κ := by
      rw [Nat.mul_add] at hx1
      omega
    refine ⟨κ * r.2.2, fun k hk => ?_⟩
    obtain ⟨a, ha, hxa⟩ := List.mem_range'.mp (hmem k hk)
    have hak : a = a₀ + κ * k := by
      have : r.1.step * a = r.1.step * (a₀ + κ * k) := by
        rw [Nat.mul_add, ← Nat.mul_assoc, ← hlκ]
        omega
      exact Nat.eq_of_mul_eq_mul_left hs this
    rw [hxa, hrk a ha, hx, hrk a₀ ha₀, hak]
    ring

/-- Where the runs of a stream cover the passes of a bind, and at both ends of each stretch a run
shares with the bind the rank is the bind's first rank and one rise for each pass on, every pass
of the bind is a pass of the runs with the first rank and one rise for each pass before it. -/
theorem bind_ranks {runs : List (Progression × ℕ × ℕ)} {ρ : ℕ → ℕ}
    (hR : ∀ r ∈ runs, Ranked ρ r) (hnd : (runs.flatMap passesOf).Nodup)
    {first step count rank rise : ℕ} (hstep : count = 1 ∨ 0 < step)
    (hcov : ((runs.filterMap fun r => r.1.inter ⟨first, step, count⟩).map (·.count)).sum =
      count)
    (hends : ∀ I ∈ runs.filterMap fun r => r.1.inter ⟨first, step, count⟩,
      ∀ p ∈ [I.first, I.first + (I.count - 1) * I.step],
        runRank runs p = some (rank + (p - first) / step * rise)) :
    ∀ u < count, first + step * u ∈ runs.flatMap passesOf ∧
      runRank runs (first + step * u) = some (rank + u * rise) := by
  have hG : Ranked (fun p => rank + (p - first) / step * rise)
      ((⟨first, step, count⟩ : Progression), rank, rise) := by
    refine ⟨hstep.elim (fun h => .inr (Nat.le_of_eq h)) .inl, fun a ha => ?_⟩
    have ha' : a < count := ha
    show rank + (first + step * a - first) / step * rise = rank + a * rise
    rw [Nat.add_sub_cancel_left]
    rcases hstep with h | h
    · obtain rfl : a = 0 := by omega
      simp
    · rw [Nat.mul_div_cancel_left a h]
  have hInd : ((runs.filterMap fun r => r.1.inter ⟨first, step, count⟩).flatMap
      fun I => List.range' I.first I.count I.step).Nodup := by
    rw [List.nodup_flatMap]
    refine ⟨fun I hI => ?_, ?_⟩
    · obtain ⟨r, -, hr⟩ := List.mem_filterMap.mp hI
      exact List.nodup_range' (step := I.step) (inter_step_pos hr)
    · refine List.Pairwise.filterMap _ (fun r r' hrr I hI I' hI' => ?_)
        (List.nodup_flatMap.mp hnd).2
      intro v hv hv'
      exact hrr (mem_inter.mp ⟨I, hI, hv⟩).1 (mem_inter.mp ⟨I', hI', hv'⟩).1
  have hsub : ((runs.filterMap fun r => r.1.inter ⟨first, step, count⟩).flatMap
      fun I => List.range' I.first I.count I.step) ⊆ List.range' first count step := by
    intro v hv
    obtain ⟨I, hI, hvI⟩ := List.mem_flatMap.mp hv
    obtain ⟨r, -, hr⟩ := List.mem_filterMap.mp hI
    exact (mem_inter.mp ⟨I, hr, hvI⟩).2
  have hlen : ((runs.filterMap fun r => r.1.inter ⟨first, step, count⟩).flatMap
      fun I => List.range' I.first I.count I.step).length = count := by
    rw [List.length_flatMap]
    simp only [List.length_range']
    exact hcov
  have hperm := (List.subperm_of_subset hInd hsub).perm_of_length_le
    (by rw [hlen, List.length_range'])
  intro u hu
  have hp : first + step * u ∈ List.range' first count step :=
    List.mem_range'.mpr ⟨u, hu, rfl⟩
  obtain ⟨I, hI, hpI⟩ := List.mem_flatMap.mp (hperm.mem_iff.mpr hp)
  obtain ⟨r, hr, hrI⟩ := List.mem_filterMap.mp hI
  obtain ⟨i, hi, hpi⟩ := List.mem_range'.mp hpI
  have hIs : 0 < I.step := inter_step_pos hrI
  have hin : ∀ k ≤ I.count - 1, I.first + I.step * k ∈ passesOf r ∧
      I.first + I.step * k ∈ List.range' first count step := fun k hk =>
    mem_inter.mp ⟨I, hrI, List.mem_range'.mpr ⟨k, by omega, rfl⟩⟩
  have hrun : ∀ k ≤ I.count - 1,
      runRank runs (I.first + I.step * k) = some (ρ (I.first + I.step * k)) := fun k hk =>
    runRank_spec hR _ (List.mem_flatMap.mpr ⟨r, hr, (hin k hk).1⟩)
  obtain ⟨φ, hφ⟩ := ranked_affine (hR r hr) hIs fun k hk => (hin k hk).1
  obtain ⟨γ, hγ⟩ := ranked_affine hG hIs fun k hk => (hin k hk).2
  have h0 : ρ I.first = rank + (I.first - first) / step * rise := by
    have := hends I hI I.first List.mem_cons_self
    have h' := hrun 0 (Nat.zero_le _)
    rw [Nat.mul_zero, Nat.add_zero] at h'
    exact Option.some.inj (h'.symm.trans this)
  have hN : ρ (I.first + I.step * (I.count - 1)) =
      rank + (I.first + I.step * (I.count - 1) - first) / step * rise := by
    have := hends I hI (I.first + (I.count - 1) * I.step) (by simp)
    rw [Nat.mul_comm (I.count - 1) I.step] at this
    exact Option.some.inj ((hrun _ (Nat.le_refl _)).symm.trans this)
  have hall : ∀ k ≤ I.count - 1, ρ (I.first + I.step * k) =
      rank + (I.first + I.step * k - first) / step * rise := by
    intro k hk
    have e1 := hφ k hk
    have e2 := hγ k hk
    have e3 := hφ _ (Nat.le_refl (I.count - 1))
    have e4 := hγ _ (Nat.le_refl (I.count - 1))
    rcases Nat.eq_zero_or_pos (I.count - 1) with hz | hpos
    · obtain rfl : k = 0 := by omega
      simpa using h0
    · have hmul : (I.count - 1) * φ = (I.count - 1) * γ := by omega
      rw [e1, e2, h0, Nat.eq_of_mul_eq_mul_left hpos hmul]
  refine ⟨List.mem_flatMap.mpr ⟨r, hr, by rw [hpi]; exact (hin i (by omega)).1⟩, ?_⟩
  rw [hpi, hrun i (by omega), hall i (by omega), ← hpi]
  exact congrArg some (hG.2 u hu)

/-- Frames of a loop at table top are its passes, each frame the pass of its index. -/
theorem passList_top {cx : Context} {index : ℕ} {table : Graph.Table} {base : Base}
    {b : Certificate.Body} {lcs : Array LoopClasses}
    (h : passClasses cx index table base b fixed cutBound = .ok lcs)
    (hlen : b.loops.length = table.loops.length) {k : ℕ} (hk : k < lcs.size)
    (hpar : lcs[k].parent = none) {q : ℕ} {y : List ℕ}
    (hy : (passList lcs table.loops.length (some k))[q]? = some y) : y = [q] := by
  rw [passList_eq h hlen hk, hpar] at hy
  have h0 : passList lcs table.loops.length none = [[]] := by
    cases table.loops.length <;> rfl
  rw [h0] at hy
  by_cases hr : runsOn lcs[k] [] = true
  · simp only [List.filter_cons, hr, ↓reduceIte, List.filter_nil, List.flatMap_cons,
      List.flatMap_nil, List.append_nil, runPasses, List.nil_append] at hy
    rw [List.getElem?_map] at hy
    obtain ⟨j, hj, rfl⟩ := Option.map_eq_some_iff.mp hy
    obtain ⟨hlt, hjq⟩ := List.getElem?_eq_some_iff.mp hj
    rw [List.getElem_range] at hjq
    rw [hjq]
  · simp [hr] at hy

/-- Frame of a loop at table top sits as many of
the loop's blocks past the loop's start as its index. -/
theorem at_row_top {env : Env}
    (h : passClasses env.cx env.index env.table env.base env.body fixed cutBound = .ok env.lcs)
    (hlen : env.body.loops.length = env.table.loops.length) {k : ℕ} (hk : k < env.lcs.size)
    (hpar : env.lcs[k].parent = none) {q : ℕ} {it : Iteration}
    (hit : env.frames.at (some k) q = some it) :
    it.row = env.lcs[k].start + q * env.lcs[k].block := by
  rw [at_eq (some k) q] at hit
  obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.mp hit
  obtain rfl := passList_top h hlen hk hpar hy
  have hsize := (passClasses_at h hlen).1
  obtain ⟨-, -, -, -, -, -, hdims, -⟩ := loop_at h hlen (by omega) hk
  obtain ⟨N, hN⟩ : ∃ N, env.table.loops.length = N + 1 :=
    ⟨env.table.loops.length - 1, by omega⟩
  have hp0 : passRow env.lcs [q] N none = 0 := by cases N <;> rfl
  simp only [passFrame, hN, passRow, Array.getElem?_eq_getElem hk, hpar, hp0, (hdims hpar).1,
    List.length_cons, List.length_nil, Nat.zero_add, Nat.sub_self, List.getD_cons_zero,
    Nat.add_zero]

end Heka.Sound
