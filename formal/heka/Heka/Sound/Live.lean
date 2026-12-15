-- SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
-- SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
-- SPDX-License-Identifier: MIT OR Apache-2.0

module

public import Heka.Sound.Program

/-!
# Liveness accepted

The proof must know which nodes the trace holds values for, and liveness tells it. `liveness` holds
its search to what it found, and the proof reads that closure (`liveness_closed`). Every node found
live runs in its frame. Every read of an observable event, and every read a live node makes, names
a node found live in the frame where G's run reads it, wherever it names a node at all, and is
recorded with the row its constraint reads it on.

G's run refuses a selector or a guard it cannot decide, and the checker refuses one first. A row
set `runsOn` accepts is decided on every frame of its scope (`runsOn_spec`), and every node's
guard on every frame of its own scope once `Env.guarded` accepts (`guarded_spec`).
-/

@[expose] public section

namespace Heka.Sound

open Statement Hekate Heka.Check

/-- Liveness accepted: every node found live runs where it is, and every read of an event and of a
live node names, where it names a node, one found live there and recorded with its row. -/
theorem liveness_closed {env : Env} {lv : Liveness} (h : liveness env = .ok lv) :
    ∃ seeds, env.seeds = .ok seeds ∧
      (∀ k p, isLive lv.live k p = true → env.runs k p = true) ∧
      (∀ r ∈ seeds, ∃ t, env.target r = .ok t ∧ ∀ k q, t = some (k, q) →
        isLive lv.live k q = true ∧ (k, q, r.row) ∈ lv.reads.toList) ∧
      (∀ k p, isLive lv.live k p = true → ∃ rs, env.stepReads k p = .ok rs ∧
        ∀ r ∈ rs, ∃ t, env.target r = .ok t ∧ ∀ k' q', t = some (k', q') →
          isLive lv.live k' q' = true ∧ (k', q', r.row) ∈ lv.reads.toList) := by
  unfold liveness at h
  simp only at h
  obtain ⟨seeds, hseeds, h⟩ := bind_ok.mp h
  obtain ⟨s1, -, h⟩ := bind_ok.mp h
  obtain ⟨s2, -, h⟩ := bind_ok.mp h
  obtain ⟨⟨⟩, hruns, h⟩ := bind_ok.mp h
  obtain ⟨followed, hfol, h⟩ := bind_ok.mp h
  obtain ⟨reads1, hloop, h⟩ := bind_ok.mp h
  have hfinal : lv.live = s2.live ∧ ∀ x ∈ reads1.toList, x ∈ lv.reads.toList := by
    have grown : ∀ {l : List ℕ} {f : ℕ → Array (ℕ × ℕ × ℕ) →
        Except Refusal (ForInStep (Array (ℕ × ℕ × ℕ)))} {res : Array (ℕ × ℕ × ℕ)},
        (∀ a s s', f a s = .ok s' → ∃ t, s' = .yield t ∧ ∀ x ∈ s.toList, x ∈ t.toList) →
        forIn l reads1 f = .ok res → ∀ x ∈ reads1.toList, x ∈ res.toList := by
      intro l f res hf hl x hx
      obtain ⟨ss, hlen, h0, hN, hstep⟩ := forIn_states (fun a s s' heq => by
        obtain ⟨t, ht, -⟩ := hf a s _ heq
        cases ht) hl
      refine states_grow (mem := fun x (s : Array (ℕ × ℕ × ℕ)) => x ∈ s.toList)
        (fun i s s' hs hs' x hx => ?_) 0 _ _ _ (Nat.zero_le _) h0 hN x hx
      have hi : i < l.length := by
        have := (List.getElem?_eq_some_iff.mp hs').1
        omega
      obtain ⟨t, t', ht, ht', hft⟩ := hstep i hi
      rw [hs] at ht
      cases ht
      rw [hs'] at ht'
      cases ht'
      obtain ⟨u, hu, hsub⟩ := hf _ _ _ hft
      cases hu
      exact hsub x hx
    split at h <;> split at h <;> first
      | (simp only [pure, Except.pure, Except.ok.injEq] at h
         subst h
         exact ⟨rfl, fun x hx => hx⟩)
      | (obtain ⟨reads2, hloop2, h⟩ := bind_ok.mp h
         simp only [pure, Except.pure, Except.ok.injEq] at h
         subst h
         refine ⟨rfl, grown (fun a s s' hf => ?_) hloop2⟩
         split at hf
         · simp only [pure, Except.pure, Except.ok.injEq] at hf
           subst hf
           exact ⟨_, rfl, fun x hx => by simp [hx]⟩
         · simp only [pure, Except.pure, Except.ok.injEq] at hf
           subst hf
           exact ⟨_, rfl, fun x hx => hx⟩)
  obtain ⟨hlive, hsub⟩ := hfinal
  have recorded : ∀ r ∈ seeds ++ followed, ∃ t, env.target r = .ok t ∧ ∀ k q, t = some (k, q) →
      isLive s2.live k q = true ∧ (k, q, r.row) ∈ reads1.toList := by
    intro r hr
    obtain ⟨ss, hlen, h0, hN, hstep⟩ := forIn_states (by yields) hloop
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hr
    obtain ⟨t0, t1, ht0, ht1, hf⟩ := hstep i hi
    obtain ⟨t, htarget, hf⟩ := bind_ok.mp hf
    refine ⟨t, htarget, fun k q hkq => ?_⟩
    subst hkq
    simp only at hf
    obtain ⟨⟨⟩, hreq, hf⟩ := bind_ok.mp hf
    rw [require_ok] at hreq
    simp only [pure, Except.pure, Except.ok.injEq, ForInStep.yield.injEq] at hf
    refine ⟨hreq, ?_⟩
    have hin : (k, q, (seeds ++ followed)[i].row) ∈ t1.toList := by
      rw [← hf]
      simp
    exact states_grow (mem := fun x (s : Array (ℕ × ℕ × ℕ)) => x ∈ s.toList)
      (fun j s s' hs hs' x hx => by
        have hj : j < (seeds ++ followed).length := by
          have := (List.getElem?_eq_some_iff.mp hs').1
          omega
        obtain ⟨u0, u1, hu0, hu1, hfu⟩ := hstep j hj
        rw [hs] at hu0
        cases hu0
        rw [hs'] at hu1
        cases hu1
        obtain ⟨tu, -, hfu⟩ := bind_ok.mp hfu
        split at hfu
        · obtain ⟨⟨⟩, -, hfu⟩ := bind_ok.mp hfu
          simp only [pure, Except.pure, Except.ok.injEq, ForInStep.yield.injEq] at hfu
          rw [← hfu]
          simp [hx]
        · simp only [pure, Except.pure, Except.ok.injEq, ForInStep.yield.injEq] at hfu
          rw [← hfu]
          exact hx)
      (i + 1) _ _ _ (by omega) ht1 hN _ hin
  have hpairs : ∀ k p, isLive s2.live k p = true →
      (k, p) ∈ (List.range s2.live.size).flatMap fun k =>
        ((List.range ((s2.live[k]?.map Array.size).getD 0)).filter
          (isLive s2.live k)).map (k, ·) := by
    intro k p hkp
    unfold isLive at hkp
    cases hk : s2.live[k]? with
    | none => simp [hk] at hkp
    | some row =>
      rw [hk] at hkp
      cases hp : row[p]? with
      | none => simp [hp] at hkp
      | some b =>
        obtain ⟨hk', -⟩ := Array.getElem?_eq_some_iff.mp hk
        obtain ⟨hp', -⟩ := Array.getElem?_eq_some_iff.mp hp
        simp only [List.mem_flatMap, List.mem_range, List.mem_map, List.mem_filter,
          Prod.mk.injEq]
        refine ⟨k, hk', p, ⟨by simp [hk, hp'], ?_⟩, rfl, rfl⟩
        unfold isLive
        rw [hk]
        simpa [hp] using hkp
  refine ⟨seeds, hseeds, fun k p hkp => ?_, fun r hr => ?_, fun k p hkp => ?_⟩
  · rw [hlive] at hkp
    have := forIn_each (by yields) hruns _ (hpairs k p hkp)
    obtain ⟨⟨⟩, hreq, -⟩ := bind_ok.mp this
    exact require_ok.mp hreq
  · obtain ⟨t, ht, hall⟩ := recorded r (List.mem_append_left _ hr)
    exact ⟨t, ht, fun k q hkq => let ⟨h1, h2⟩ := hall k q hkq; ⟨hlive ▸ h1, hsub _ h2⟩⟩
  · rw [hlive] at hkp
    obtain ⟨rs, hrs, hsubr⟩ := flatMapM_ok_mem hfol _ (hpairs k p hkp)
    refine ⟨rs, hrs, fun r hr => ?_⟩
    obtain ⟨t, ht, hall⟩ := recorded r (List.mem_append_right _ (hsubr r hr))
    exact ⟨t, ht, fun k' q' hkq => let ⟨h1, h2⟩ := hall k' q' hkq; ⟨hlive ▸ h1, hsub _ h2⟩⟩

/-- `Env.runsOn` accepted: G's `marks` decides every frame of
the scope, and each frame it marks is among those given. -/
theorem runsOn_spec {env : Env} {owner : Option ℕ} {rows : Graph.Rows} {what : String}
    {qs : List ℕ} (h : env.runsOn owner rows what = .ok qs) {q : ℕ}
    (hq : q < env.frames.size owner) :
    ∃ it b, env.frames.at owner q = some it ∧ Graph.marks env.cx.graph it.inside rows = some b ∧
      (b = true → q ∈ qs) := by
  unfold Env.runsOn at h
  obtain ⟨o, ho, hin⟩ := filterMapM_ok h q (List.mem_range.mpr hq)
  split at ho
  · rename_i m hm
    simp only [pure, Except.pure, Except.ok.injEq] at ho
    obtain ⟨it, hit, hmk⟩ := Option.map_eq_some_iff.mp hm
    refine ⟨it, m, hit, hmk, fun hb => hin q ?_⟩
    rw [← ho, hb]
    rfl
  · cases ho

/-- `Env.guarded` accepted: G's `marks` decides each node's
guard in every frame of the scope the node runs in. -/
theorem guarded_spec {env : Env} (h : env.guarded = .ok ()) {k : ℕ}
    (hk : k < env.table.nodes.length) {q : ℕ}
    (hq : q < env.frames.size ((env.scopes[k]?).getD none)) :
    ∃ it b, env.frames.at ((env.scopes[k]?).getD none) q = some it ∧
      Graph.marks env.cx.graph it.inside ((env.guards[k]?).getD .every) = some b := by
  unfold Env.guarded at h
  obtain ⟨⟨⟩, hfor, -⟩ := bind_ok.mp h
  have hstep := forIn_each (by yields) hfor k (List.mem_range.mpr hk)
  obtain ⟨qs, hqs, -⟩ := bind_ok.mp hstep
  obtain ⟨it, b, hit, hmk, -⟩ := runsOn_spec hqs hq
  exact ⟨it, b, hit, hmk⟩

end Heka.Sound
