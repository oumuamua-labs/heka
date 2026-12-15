-- SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
-- SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
-- SPDX-License-Identifier: MIT OR Apache-2.0

module

public import Heka.Sound.Frames
public import Heka.Sound.Live
public import Heka.Sound.Schedule

/-!
# Where a live node is read

The callee of a `:pair` call must hold each argument in the input G's run reads it from. C may
keep that input in its own cells and tie it by a seed root to the state the input starts, and the
root holds only on the opening row of the state's loop. We therefore show that such an input is
read on the opening row and nowhere else. The liveness sweep gives this, because it marks a node
live only when something reads it.

The sweep keeps one invariant through both of its loops (`liveness_sourced`). Every node it marks
is the target of a seed read, or of a read that a node it marked makes (`Sourced`). Each mark adds
only the node the read asks for (`mark_new`, `mark_work`). The sweep knows three kinds of read. A
seed reads an operand of an effect or a call, a node the checker refuses, a result, or an input of
a table function that answers by `args` (`seeds_arg`). A node's step reads its operands. A loop
state reads its start on its run's opening row, and in each later iteration the value its loop's
path passes (`stepReads_arg`).

`readers` counts the operands of all these reads, and a node it counts once has exactly one reader
(`readers_one`). A loop at the table's top runs once, and its frame 0 is its first iteration
(`top_loop_frames`, `top_loop_exit`, `at_index`). Together these give `pair_input_read`: a live
input of a `:pair` table function that only its state's start reads is live in frame 0 alone. It
is read there on the opening row, where the state is live, which is the row the seed root holds on.
-/

@[expose] public section

namespace Heka.Sound

open Statement Hekate Heka.Check

theorem isLive_modify {live : Array (Array Bool)} {k p k' q' : ℕ} :
    isLive (live.modify k (·.setIfInBounds p true)) k' q' =
      if k' = k ∧ q' = p ∧ (∃ row, live[k]? = some row ∧ p < row.size) then true
      else isLive live k' q' := by
  unfold isLive
  rw [Array.getElem?_modify]
  by_cases hk : k = k'
  · subst hk
    simp only [↓reduceIte, true_and]
    cases hrow : live[k]? with
    | none => simp
    | some row =>
      simp only [Option.map_some, Option.bind_some, Option.some.injEq, exists_eq_left']
      rw [Array.getElem?_setIfInBounds]
      by_cases hq : p = q'
      · subst hq
        by_cases hp : p < row.size <;> simp [hp]
      · simp [hq, Ne.symm hq]
  · simp [hk, Ne.symm hk]

theorem mark_mono {s : Sweep} {k p k' q' : ℕ} (h : isLive s.live k' q' = true) :
    isLive (s.mark k p).live k' q' = true := by
  unfold Sweep.mark
  split
  · simp only
    rw [isLive_modify]
    split
    · rfl
    · exact h
  · exact h

theorem mark_new {s : Sweep} {k p k' q' : ℕ} (h : isLive (s.mark k p).live k' q' = true) :
    isLive s.live k' q' = true ∨ (k' = k ∧ q' = p) := by
  unfold Sweep.mark at h
  split at h
  · simp only at h
    rw [isLive_modify] at h
    split at h
    · rename_i hc
      exact .inr ⟨hc.1, hc.2.1⟩
    · exact .inl h
  · exact .inl h

theorem mark_work {s : Sweep} {k p : ℕ} :
    ∀ x ∈ (s.mark k p).work, x ∈ s.work ∨
      (x = (k, p) ∧ isLive (s.mark k p).live k p = true) := by
  intro x hx
  unfold Sweep.mark at hx ⊢
  split at hx
  · rename_i hkp
    rcases List.mem_cons.mp hx with rfl | hx
    · refine .inr ⟨rfl, ?_⟩
      simp only
      rw [isLive_modify]
      split
      · rfl
      · rename_i hc
        exfalso
        apply hc
        cases hrow : s.live[k]? with
        | none =>
          rw [hrow] at hkp
          cases hkp
        | some row =>
          rw [hrow, Option.bind_some] at hkp
          exact ⟨rfl, rfl, row, rfl, (Array.getElem?_eq_some_iff.mp hkp).1⟩
    · exact .inl hx
  · exact .inl hx

/-- The liveness sweep's invariant. Each node it marks is the target of a seed read, or of a read
that a node it marked makes, and each entry of its work list is marked. -/
def Sourced (env : Env) (seeds : List Read) (s : Sweep) : Prop :=
  (∀ k q, isLive s.live k q = true → (∃ r ∈ seeds, env.target r = .ok (some (k, q))) ∨
    ∃ k' p' rs, isLive s.live k' p' = true ∧ env.stepReads k' p' = .ok rs ∧
      ∃ r ∈ rs, env.target r = .ok (some (k, q))) ∧
  ∀ x ∈ s.work, isLive s.live x.1 x.2 = true

theorem read_cases {env : Env} {s s' : Sweep} {r : Read} (h : s.read env r = .ok s') :
    (env.target r = .ok none ∧ s' = s) ∨
      ∃ k q, env.target r = .ok (some (k, q)) ∧ s' = s.mark k q := by
  unfold Sweep.read at h
  obtain ⟨t, ht, h⟩ := bind_ok.mp h
  cases t with
  | none =>
    simp only [pure, Except.pure, Except.ok.injEq] at h
    exact .inl ⟨ht, h.symm⟩
  | some kq =>
    obtain ⟨k, q⟩ := kq
    simp only [pure, Except.pure, Except.ok.injEq] at h
    exact .inr ⟨k, q, ht, h.symm⟩

theorem sourced_read {env : Env} {seeds : List Read} {s s' : Sweep} {r : Read}
    (hs : Sourced env seeds s)
    (hr : r ∈ seeds ∨ ∃ k' p' rs, isLive s.live k' p' = true ∧ env.stepReads k' p' = .ok rs ∧
      r ∈ rs)
    (h : s.read env r = .ok s') : Sourced env seeds s' := by
  rcases read_cases h with ⟨-, rfl⟩ | ⟨k, q, ht, rfl⟩
  · exact hs
  · refine ⟨fun k1 q1 hl => ?_, fun x hx => ?_⟩
    · rcases mark_new hl with hl | ⟨rfl, rfl⟩
      · rcases hs.1 k1 q1 hl with hseed | ⟨k', p', rs, hl', hrs, r', hr', ht'⟩
        · exact .inl hseed
        · exact .inr ⟨k', p', rs, mark_mono hl', hrs, r', hr', ht'⟩
      · rcases hr with hr | ⟨k', p', rs, hl', hrs, hr⟩
        · exact .inl ⟨r, hr, ht⟩
        · exact .inr ⟨k', p', rs, mark_mono hl', hrs, r, hr, ht⟩
    · rcases mark_work x hx with hx | ⟨rfl, hl⟩
      · exact mark_mono (hs.2 x hx)
      · exact hl

/-- A loop whose every step keeps an invariant, stopping or not, keeps it. -/
theorem forIn_inv {α σ ε : Type} {f : α → σ → Except ε (ForInStep σ)} (P : σ → Prop) :
    ∀ (l : List α) (init res : σ), P init →
      (∀ a ∈ l, ∀ s r, P s → f a s = .ok r → P r.value) → forIn l init f = .ok res → P res
  | [], init, res, h, _, hr => by
    simp only [List.forIn_nil, pure, Except.pure, Except.ok.injEq] at hr
    subst hr
    exact h
  | a :: l, init, res, h, hf, hr => by
    rw [List.forIn_cons] at hr
    obtain ⟨r, hr1, hr2⟩ := bind_ok.mp hr
    have hP := hf a List.mem_cons_self init r h hr1
    cases r with
    | done b =>
      simp only [pure, Except.pure, Except.ok.injEq] at hr2
      subst hr2
      exact hP
    | yield b =>
      exact forIn_inv P l b res hP (fun a' ha' => hf a' (List.mem_cons_of_mem _ ha')) hr2

/-- Every node `liveness` finds live is the target of a seed read or of a read a node it finds
live makes. -/
theorem liveness_sourced {env : Env} {lv : Liveness} (h : liveness env = .ok lv) {k q : ℕ}
    (hl : isLive lv.live k q = true) :
    ∃ seeds, env.seeds = .ok seeds ∧ ((∃ r ∈ seeds, env.target r = .ok (some (k, q))) ∨
      ∃ k' p' rs, isLive lv.live k' p' = true ∧ env.stepReads k' p' = .ok rs ∧
        ∃ r ∈ rs, env.target r = .ok (some (k, q))) := by
  unfold liveness at h
  simp only at h
  obtain ⟨seeds, hseeds, h⟩ := bind_ok.mp h
  obtain ⟨s1, h1, h⟩ := bind_ok.mp h
  obtain ⟨s2, h2, h⟩ := bind_ok.mp h
  have hinit : Sourced env seeds
      ⟨env.scopes.map fun sc => Array.replicate (env.frames.size sc) false, []⟩ := by
    refine ⟨fun k1 q1 hl1 => ?_, fun x hx => by cases hx⟩
    exfalso
    unfold isLive at hl1
    simp only [Array.getElem?_map] at hl1
    cases hsc : env.scopes[k1]? with
    | none => simp [hsc] at hl1
    | some sc =>
      simp only [hsc, Option.map_some, Option.bind_some, Array.getElem?_replicate] at hl1
      split at hl1 <;> simp at hl1
  have hs1 : Sourced env seeds s1 :=
    forIn_inv (Sourced env seeds) seeds _ s1 hinit (fun r hr s x hs hx => by
      obtain ⟨s', hs', hx⟩ := bind_ok.mp hx
      simp only [pure, Except.pure, Except.ok.injEq] at hx
      subst hx
      exact sourced_read hs (.inl hr) hs') h1
  have hs2 : Sourced env seeds s2 := by
    rw [Std.Legacy.Range.forIn_eq_forIn_range'] at h2
    refine forIn_inv (Sourced env seeds) _ s1 s2 hs1 (fun _ _ s x hs hx => ?_) h2
    split at hx
    · simp only [pure, Except.pure, Except.ok.injEq] at hx
      subst hx
      exact hs
    · rename_i kk pp rest hwork
      obtain ⟨rs, hrs, hx⟩ := bind_ok.mp hx
      obtain ⟨s', hs', hx⟩ := bind_ok.mp hx
      simp only [pure, Except.pure, Except.ok.injEq] at hx
      subst hx
      have hlive : isLive s.live kk pp = true := hs.2 (kk, pp) (by rw [hwork]; simp)
      have hpop : Sourced env seeds ⟨s.live, rest⟩ ∧ isLive s.live kk pp = true :=
        ⟨⟨hs.1, fun y hy => hs.2 y (by rw [hwork]; exact List.mem_cons_of_mem _ hy)⟩, hlive⟩
      refine (forIn_inv (fun t : Sweep => Sourced env seeds t ∧ isLive t.live kk pp = true) rs
        _ s' hpop (fun r hr t y ht hy => ?_) hs').1
      obtain ⟨t', ht', hy⟩ := bind_ok.mp hy
      simp only [pure, Except.pure, Except.ok.injEq] at hy
      subst hy
      refine ⟨sourced_read ht.1 (.inr ⟨kk, pp, rs, ht.2, hrs, hr⟩) ht', ?_⟩
      rcases read_cases ht' with ⟨-, rfl⟩ | ⟨k2, q2, -, rfl⟩
      · exact ht.2
      · exact mark_mono ht.2
  have hlv : lv.live = s2.live := by
    obtain ⟨⟨⟩, -, h⟩ := bind_ok.mp h
    obtain ⟨followed, -, h⟩ := bind_ok.mp h
    obtain ⟨reads1, -, h⟩ := bind_ok.mp h
    split at h <;> split at h <;> first
      | (simp only [pure, Except.pure, Except.ok.injEq] at h
         subst h
         rfl)
      | (obtain ⟨reads2, -, h⟩ := bind_ok.mp h
         simp only [pure, Except.pure, Except.ok.injEq] at h
         subst h
         rfl)
  rw [hlv] at hl ⊢
  exact ⟨seeds, hseeds, hs2.1 k q hl⟩

/-- Where a seed read comes from: an operand of an effect or of a call, a node the checker
refuses, a result, or an input of a table function that answers by `args`. -/
theorem seeds_arg {env : Env} {seeds : List Read} (h : env.seeds = .ok seeds) {r : Read}
    (hr : r ∈ seeds) :
    (∃ e ∈ env.table.effects, r.arg ∈ e.args) ∨ (∃ c ∈ env.table.calls, r.arg ∈ c.args) ∨
      (∃ k node, env.table.nodes[k]? = some node ∧ refuses node = true ∧
        r.arg = .node (env.base.nodes + k)) ∨
      r.arg ∈ env.table.results ∨
      (env.table.protocol = .args ∧ ∃ m ∈ inputsBySlot env.table env.base.nodes,
        r.arg = .node m) := by
  have hzip : ∀ {α : Type} {l : List α} {x : α × ℕ}, x ∈ l.zipIdx → x.1 ∈ l := fun hx =>
    List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp hx)
  let Prov : Read → Prop := fun r =>
    (∃ e ∈ env.table.effects, r.arg ∈ e.args) ∨ (∃ c ∈ env.table.calls, r.arg ∈ c.args) ∨
      (∃ k node, env.table.nodes[k]? = some node ∧ refuses node = true ∧
        r.arg = .node (env.base.nodes + k)) ∨
      r.arg ∈ env.table.results ∨
      (env.table.protocol = .args ∧ ∃ m ∈ inputsBySlot env.table env.base.nodes,
        r.arg = .node m)
  have happ : ∀ (s xs : List Read), (∀ r ∈ s, Prov r) → (∀ r ∈ xs, Prov r) →
      ∀ r ∈ s ++ xs, Prov r := fun s xs hs hxs r hr => by
    rcases List.mem_append.mp hr with hr | hr
    · exact hs r hr
    · exact hxs r hr
  unfold Env.seeds at h
  simp only at h
  obtain ⟨s1, h1, h⟩ := bind_ok.mp h
  obtain ⟨s2, h2, h⟩ := bind_ok.mp h
  obtain ⟨s3, h3, h⟩ := bind_ok.mp h
  have hP1 : ∀ r ∈ s1, Prov r := by
    refine forIn_inv (fun s : List Read => ∀ r ∈ s, Prov r) _ [] s1 (fun r hr => by cases hr)
      (fun x hx s y hs hy => ?_) h1
    obtain ⟨frs, -, hy⟩ := bind_ok.mp hy
    obtain ⟨s', hs', hy⟩ := bind_ok.mp hy
    simp only [pure, Except.pure, Except.ok.injEq] at hy
    subst hy
    refine forIn_inv (fun s : List Read => ∀ r ∈ s, Prov r) frs s s' hs
      (fun q _ t z ht hz => ?_) hs'
    obtain ⟨t', ht', hz⟩ := bind_ok.mp hz
    simp only [pure, Except.pure, Except.ok.injEq] at hz
    subst hz
    refine forIn_inv (fun s : List Read => ∀ r ∈ s, Prov r) x.1.args t t' ht
      (fun a ha u w hu hw => ?_) ht'
    split at hw
    · simp only [pure, Except.pure, Except.ok.injEq] at hw
      subst hw
      exact hu
    · split at hw
      · simp only [pure, Except.pure, Except.ok.injEq] at hw
        subst hw
        refine happ _ _ hu fun r hr => ?_
        rw [List.mem_singleton] at hr
        subst hr
        exact .inl ⟨x.1, hzip hx, ha⟩
      · obtain ⟨⟨⟩, hw, -⟩ := bind_ok.mp hw
        cases hw
  have hP2 : ∀ r ∈ s2, Prov r := by
    refine forIn_inv (fun s : List Read => ∀ r ∈ s, Prov r) _ s1 s2 hP1
      (fun x hx s y hs hy => ?_) h2
    obtain ⟨frs, -, hy⟩ := bind_ok.mp hy
    obtain ⟨s', hs', hy⟩ := bind_ok.mp hy
    simp only [pure, Except.pure, Except.ok.injEq] at hy
    subst hy
    refine forIn_inv (fun s : List Read => ∀ r ∈ s, Prov r) frs s s' hs
      (fun q _ t z ht hz => ?_) hs'
    simp only [pure, Except.pure, Except.ok.injEq] at hz
    subst hz
    refine happ _ _ ht fun r hr => ?_
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hr
    exact .inr (.inl ⟨x.1, hzip hx, ha⟩)
  have hP3 : ∀ r ∈ s3, Prov r := by
    refine forIn_inv (fun s : List Read => ∀ r ∈ s, Prov r) _ s2 s3 hP2
      (fun x hx s y hs hy => ?_) h3
    split at hy
    · rename_i href
      obtain ⟨s', hs', hy⟩ := bind_ok.mp hy
      simp only [pure, Except.pure, Except.ok.injEq] at hy
      subst hy
      refine forIn_inv (fun s : List Read => ∀ r ∈ s, Prov r) _ s s' hs
        (fun q _ t z ht hz => ?_) hs'
      split at hz
      · simp only [pure, Except.pure, Except.ok.injEq] at hz
        subst hz
        refine happ _ _ ht fun r hr => ?_
        rw [List.mem_singleton] at hr
        subst hr
        exact .inr (.inr (.inl ⟨x.2, x.1, List.mem_zipIdx_iff_getElem?.mp hx, href, rfl⟩))
      · simp only [pure, Except.pure, Except.ok.injEq] at hz
        subst hz
        exact ht
    · simp only [pure, Except.pure, Except.ok.injEq] at hy
      subst hy
      exact hs
  split at h
  · split at h
    · rename_i hargs
      simp only [↓reduceIte, pure, Except.pure, Except.ok.injEq] at h
      subst h
      simp only [List.mem_append, List.mem_map] at hr
      rcases hr with (hr | ⟨a, ha, rfl⟩) | ⟨m, hm, rfl⟩
      · exact hP3 r hr
      · exact .inr (.inr (.inr (.inl ha)))
      · exact .inr (.inr (.inr (.inr ⟨hargs, m, hm, rfl⟩)))
    · simp only [Bool.false_eq_true, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at h
      subst h
      simp only [List.mem_append, List.mem_map] at hr
      rcases hr with hr | ⟨a, ha, rfl⟩
      · exact hP3 r hr
      · exact .inr (.inr (.inr (.inl ha)))
  · simp only [pure, Except.pure, Except.ok.injEq] at h
    subst h
    exact hP3 r hr

/-- A read that a node's step makes is of one of its operands. A state also reads its start on its
run's opening row, from its loop's parent scope, and a value one of its loop's paths passes. -/
theorem stepReads_arg {env : Env} {k p : ℕ} {rs : List Read} (h : env.stepReads k p = .ok rs)
    {r : Read} (hr : r ∈ rs) :
    ∃ node, env.table.nodes[k]? = some node ∧
      (r.arg ∈ node.args ∨ (node.op = .state ∧ ∃ l L si,
        (env.scopes[k]?).getD none = some l ∧ env.table.loops[l]? = some L ∧
        ∃ hsi : si < L.states.length, L.states[si].node = env.base.nodes + k ∧
        ((∃ it, env.frames.at (some l) p = some it ∧ it.counter L = 0 ∧
            r = ⟨parentOf env.table env.base l, it.parent.getD 0, it.row, L.states[si].start⟩) ∨
          ∃ path ∈ L.paths, r.arg ∈ path.next))) := by
  unfold Env.stepReads at h
  simp only at h
  cases hn : env.table.nodes[k]? with
  | none =>
    simp only [hn, pure, Except.pure, Except.ok.injEq] at h
    subst h
    cases hr
  | some node =>
    refine ⟨node, rfl, ?_⟩
    simp only [hn] at h
    cases hit : env.frames.at ((env.scopes[k]?).getD none) p with
    | none =>
      simp only [hit, pure, Except.pure, Except.ok.injEq] at h
      subst h
      cases hr
    | some it =>
      simp only [hit] at h
      have hargs : ∀ xs : List Graph.Arg, (∀ a ∈ xs, a ∈ node.args) →
          (pure (xs.map fun a =>
            (⟨(env.scopes[k]?).getD none, p, it.row + env.row k, a⟩ : Read)) :
            Except Refusal (List Read)) = .ok rs → r.arg ∈ node.args := by
        intro xs hxs hx
        simp only [pure, Except.pure, Except.ok.injEq] at hx
        subst hx
        obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hr
        exact hxs a ha
      cases hop : node.op
      case prim name => exact .inl (hargs node.args (fun a ha => ha) (by simpa [hop] using h))
      case select => exact .inl (hargs node.args (fun a ha => ha) (by simpa [hop] using h))
      case gather => exact .inl (hargs node.args (fun a ha => ha) (by simpa [hop] using h))
      case commit => exact .inl (hargs node.args (fun a ha => ha) (by simpa [hop] using h))
      case stream =>
        simp only [hop] at h
        obtain ⟨⟨⟩, -, h⟩ := bind_ok.mp h
        split at h
        · obtain ⟨⟨⟩, -, h⟩ := bind_ok.mp h
          simp only [pure, Except.pure, Except.ok.injEq] at h
          subst h
          cases hr
        · split at h
          · rename_i a ha
            simp only [pure, Except.pure, Except.ok.injEq] at h
            subst h
            rw [List.mem_singleton] at hr
            subst hr
            exact .inl (List.mem_of_getElem? ha)
          · cases h
      case state =>
        refine .inr ⟨rfl, ?_⟩
        simp only [hop] at h
        cases hsc : (env.scopes[k]?).getD none with
        | none =>
          simp only [hsc] at h
          cases h
        | some l =>
          simp only [hsc] at h
          cases hL : env.table.loops[l]? with
          | none =>
            simp only [hL] at h
            cases h
          | some L =>
            simp only [hL] at h
            cases hfi : L.states.findIdx? (·.node == env.base.nodes + k) with
            | none =>
              simp only [hfi] at h
              cases h
            | some si =>
              simp only [hfi] at h
              obtain ⟨hsi, hsin, -⟩ := List.findIdx?_eq_some_iff_getElem.mp hfi
              simp only [beq_iff_eq] at hsin
              refine ⟨l, L, si, rfl, hL, hsi, hsin, ?_⟩
              split at h
              · rename_i hc
                simp only [List.getElem?_eq_getElem hsi, pure, Except.pure,
                  Except.ok.injEq] at h
                subst h
                rw [List.mem_singleton] at hr
                subst hr
                exact .inl ⟨it, by rw [← hsc]; exact hit, by simpa using hc, rfl⟩
              · split at h
                · rename_i prev hprev
                  split at h
                  · rename_i qq hqq
                    split at h
                    · rename_i a ha
                      simp only [pure, Except.pure, Except.ok.injEq] at h
                      subst h
                      rw [List.mem_singleton] at hr
                      subst hr
                      cases hpq : L.paths[qq]? with
                      | none =>
                        rw [hpq] at ha
                        cases ha
                      | some path =>
                        rw [hpq, Option.bind_some] at ha
                        exact .inr ⟨path, List.mem_of_getElem? hpq, List.mem_of_getElem? ha⟩
                    · cases h
                  · cases h
                · simp only [pure, Except.pure, Except.ok.injEq] at h
                  subst h
                  cases hr
      case column c =>
        simp only [hop] at h
        split at h
        · obtain ⟨⟨⟩, -, h⟩ := bind_ok.mp h
          simp only [pure, Except.pure, Except.ok.injEq] at h
          subst h
          cases hr
        · cases h
      all_goals
        simp only [hop, pure, Except.pure, Except.ok.injEq, throw, throwThe,
          MonadExceptOf.throw] at h
        first
          | (subst h
             cases hr)
          | cases h

/-- Frame `p` of a loop is its iteration `p` as G's run counts them. -/
theorem at_index {cx : Context} {index : ℕ} {table : Graph.Table} {base : Base}
    {b : Certificate.Body} {frames : Frames} (hi : iterations cx index table base b = .ok frames)
    (hlen : b.loops.length = table.loops.length) {e p : ℕ} {it : Iteration}
    (hit : frames.at (some e) p = some it) : it.index = p := by
  obtain ⟨hits, -, hall⟩ := iterations_frames hi hlen
  have he : e < table.loops.length := by
    rw [← hits]
    simp only [Frames.at] at hit
    cases hfe : frames.its[e]? with
    | none => rw [hfe] at hit; cases hit
    | some _ => exact (Array.getElem?_eq_some_iff.mp hfe).1
  obtain ⟨parents, is, es, -, -, hun, his, -⟩ := hall e he
  have hat : frames.at (some e) p = is[p]? := by
    simp only [Frames.at]
    rw [Array.getElem?_eq_getElem (by omega), Option.bind_some,
      ← getElem!_pos frames.its e (by omega), his, List.getElem?_toArray]
  rw [hat] at hit
  obtain ⟨hhead, -⟩ := unroll_next hun p it hit
  simp only [Iteration.index, hhead, Option.map_some, Option.getD_some, Nat.zero_mul,
    Nat.zero_add]

/-- A loop at the table's top runs at most once. Each of its frames is an iteration of that run,
at most its trip and with no parent frame, and the run's exit is the trip. -/
theorem top_loop_frames {cx : Context} {index : ℕ} {table : Graph.Table} {base : Base}
    {b : Certificate.Body} {frames : Frames} (hi : iterations cx index table base b = .ok frames)
    (hlen : b.loops.length = table.loops.length) {e : ℕ} {L : Graph.Loop}
    (hL : table.loops[e]? = some L) (hpar : L.parent = none) {p : ℕ} {it : Iteration}
    (hit : frames.at (some e) p = some it) :
    p ≤ L.trip ∧ it.parent = none ∧ ((frames.exits[e]?).bind (·[0]?)).join = some L.trip := by
  obtain ⟨hits, hexs, hall⟩ := iterations_frames hi hlen
  obtain ⟨he, rfl⟩ := List.getElem?_eq_some_iff.mp hL
  obtain ⟨parents, is, es, hnone, -, hun, his, hes⟩ := hall e he
  rw [hnone hpar] at hun
  have hat : frames.at (some e) p = is[p]? := by
    simp only [Frames.at]
    rw [Array.getElem?_eq_getElem (by omega), Option.bind_some,
      ← getElem!_pos frames.its e (by omega), his, List.getElem?_toArray]
  have hex : (frames.exits[e]?).bind (·[0]?) = es[0]? := by
    rw [Array.getElem?_eq_getElem (by omega), Option.bind_some,
      ← getElem!_pos frames.exits e (by omega), hes, List.getElem?_toArray]
  rw [hat] at hit
  rw [hex]
  simp only [unrollList] at hun
  cases hm : Graph.marks cx.graph Iteration.top.inside table.loops[e].rows with
  | none =>
    rw [hm] at hun
    cases hun
  | some m =>
    cases m with
    | false =>
      simp only [hm, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hun
      obtain ⟨rfl, -⟩ := hun
      cases hit
    | true =>
      simp only [hm, Option.map_some, Option.some.injEq, Prod.mk.injEq, List.append_nil] at hun
      obtain ⟨rfl, rfl⟩ := hun
      have hp : p < (runFrames table.loops[e] (b.loops[e]'(hlen ▸ he)) 0 none
          Iteration.top).length :=
        (List.getElem?_eq_some_iff.mp hit).1
      rw [runFrames_length] at hp
      refine ⟨by omega, ?_, by simp⟩
      simp only [runFrames, List.getElem?_map, List.getElem?_range hp, Option.map_some,
        Option.some.injEq] at hit
      rw [← hit]

/-- A loop at table top whose run has an exit runs once: the exit is its trip, and the run's first
iteration is a frame. -/
theorem top_loop_exit {cx : Context} {index : ℕ} {table : Graph.Table} {base : Base}
    {b : Certificate.Body} {frames : Frames} (hi : iterations cx index table base b = .ok frames)
    (hlen : b.loops.length = table.loops.length) {e : ℕ} {L : Graph.Loop}
    (hL : table.loops[e]? = some L) (hpar : L.parent = none) {exit : ℕ}
    (hexit : ((frames.exits[e]?).bind (·[0]?)).join = some exit) :
    exit = L.trip ∧ ∃ it, frames.at (some e) 0 = some it := by
  obtain ⟨hits, hexs, hall⟩ := iterations_frames hi hlen
  obtain ⟨he, rfl⟩ := List.getElem?_eq_some_iff.mp hL
  obtain ⟨parents, is, es, hnone, -, hun, his, hes⟩ := hall e he
  rw [hnone hpar] at hun
  have hat : frames.at (some e) 0 = is[0]? := by
    simp only [Frames.at]
    rw [Array.getElem?_eq_getElem (by omega), Option.bind_some,
      ← getElem!_pos frames.its e (by omega), his, List.getElem?_toArray]
  have hex : (frames.exits[e]?).bind (·[0]?) = es[0]? := by
    rw [Array.getElem?_eq_getElem (by omega), Option.bind_some,
      ← getElem!_pos frames.exits e (by omega), hes, List.getElem?_toArray]
  rw [hex] at hexit
  rw [hat]
  simp only [unrollList] at hun
  cases hm : Graph.marks cx.graph Iteration.top.inside table.loops[e].rows with
  | none =>
    rw [hm] at hun
    cases hun
  | some m =>
    cases m with
    | false =>
      simp only [hm, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hun
      obtain ⟨-, rfl⟩ := hun
      simp at hexit
    | true =>
      simp only [hm, Option.map_some, Option.some.injEq, Prod.mk.injEq, List.append_nil] at hun
      obtain ⟨rfl, rfl⟩ := hun
      refine ⟨by simpa using hexit.symm, ?_⟩
      simp [runFrames]

theorem count_pos {a : ℕ} {as : List Graph.Arg} (h : Graph.Arg.node a ∈ as) :
    1 ≤ (as.filter (isNode a)).length :=
  List.length_pos_of_mem (List.mem_filter.mpr ⟨h, by simp [isNode]⟩)

theorem count_two {a : ℕ} : ∀ {as : List Graph.Arg} {i j : ℕ}, i ≠ j →
    as[i]? = some (.node a) → as[j]? = some (.node a) → 2 ≤ (as.filter (isNode a)).length
  | [], _, _, _, hi, _ => by simp at hi
  | x :: as, 0, 0, hij, _, _ => absurd rfl hij
  | x :: as, 0, j + 1, _, hi, hj => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
    subst hi
    simp only [List.getElem?_cons_succ] at hj
    have := count_pos (List.mem_of_getElem? hj)
    simp only [List.filter_cons, isNode, beq_self_eq_true, ↓reduceIte, List.length_cons]
    omega
  | x :: as, i + 1, 0, _, hi, hj => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hj
    subst hj
    simp only [List.getElem?_cons_succ] at hi
    have := count_pos (List.mem_of_getElem? hi)
    simp only [List.filter_cons, isNode, beq_self_eq_true, ↓reduceIte, List.length_cons]
    omega
  | x :: as, i + 1, j + 1, hij, hi, hj => by
    have := count_two (as := as) (by omega) hi hj
    simp only [List.filter_cons]
    split <;> (try simp only [List.length_cons]) <;> omega

theorem sum_one {xs : List ℕ} {i : ℕ} (hi : i < xs.length) : xs[i] ≤ xs.sum :=
  List.le_sum_of_mem (List.getElem_mem hi)

theorem sum_two : ∀ {xs : List ℕ} {i j : ℕ}, i ≠ j → (hi : i < xs.length) →
    (hj : j < xs.length) → xs[i] + xs[j] ≤ xs.sum
  | [], _, _, _, hi, _ => absurd hi (Nat.not_lt_zero _)
  | x :: xs, 0, 0, hij, _, _ => absurd rfl hij
  | x :: xs, 0, j + 1, _, _, hj => by
    simp only [List.getElem_cons_zero, List.getElem_cons_succ, List.sum_cons]
    have := sum_one (xs := xs) (i := j) (by simpa using hj)
    omega
  | x :: xs, i + 1, 0, _, hi, _ => by
    simp only [List.getElem_cons_zero, List.getElem_cons_succ, List.sum_cons]
    have := sum_one (xs := xs) (i := i) (by simpa using hi)
    omega
  | x :: xs, i + 1, j + 1, hij, hi, hj => by
    simp only [List.getElem_cons_succ, List.sum_cons]
    have := sum_two (xs := xs) (i := i) (j := j) (by omega) (by simpa using hi)
      (by simpa using hj)
    omega

/-- A node that `readers` counts once and that the start of state `si` of loop `l` reads has no
other reader. No operand, effect, call, path or result reads it, and no other state starts at it. -/
theorem readers_one {table : Graph.Table} {a : ℕ} (h1 : readers table a = 1) {l : ℕ}
    {L : Graph.Loop} (hL : table.loops[l]? = some L) {si : ℕ} (hsi : si < L.states.length)
    (hstart : L.states[si].start = .node a) :
    (∀ n ∈ table.nodes, Graph.Arg.node a ∉ n.args) ∧
    (∀ e ∈ table.effects, Graph.Arg.node a ∉ e.args) ∧
    (∀ c ∈ table.calls, Graph.Arg.node a ∉ c.args) ∧
    Graph.Arg.node a ∉ table.results ∧
    (∀ L' ∈ table.loops, ∀ path ∈ L'.paths, Graph.Arg.node a ∉ path.next) ∧
    (∀ l' L' si', table.loops[l']? = some L' → (hsi' : si' < L'.states.length) →
      L'.states[si'].start = .node a → l' = l ∧ si' = si) := by
  unfold readers at h1
  simp only at h1
  obtain ⟨hl, rfl⟩ := List.getElem?_eq_some_iff.mp hL
  let term (L : Graph.Loop) : ℕ := ((L.states.map (·.start)).filter (isNode a)).length +
    (L.paths.map fun p => (p.next.filter (isNode a)).length).sum
  have hD : ((table.loops.map term).sum) ≥ term table.loops[l] := by
    have := sum_one (xs := table.loops.map term) (i := l) (by simpa using hl)
    simpa using this
  have hs : 1 ≤ ((table.loops[l].states.map (·.start)).filter (isNode a)).length :=
    count_pos (List.mem_map.mpr ⟨_, List.getElem_mem hsi, hstart⟩)
  have hterm : 1 ≤ term table.loops[l] := by
    show 1 ≤ _ + _
    omega
  have hDsum : (table.loops.map fun L => ((L.states.map (·.start)).filter (isNode a)).length +
      (L.paths.map fun p => (p.next.filter (isNode a)).length).sum).sum =
      (table.loops.map term).sum := rfl
  rw [hDsum] at h1
  refine ⟨fun n hn ha => ?_, fun e he ha => ?_, fun c hc ha => ?_, fun ha => ?_,
    fun L' hL' path hpath ha => ?_, fun l' L' si' hL' hsi' hst' => ?_⟩
  · have := List.le_sum_of_mem (List.mem_map.mpr ⟨n, hn, rfl⟩ :
      (n.args.filter (isNode a)).length ∈
        table.nodes.map fun n => (n.args.filter (isNode a)).length)
    have := count_pos ha
    omega
  · have := List.le_sum_of_mem (List.mem_map.mpr ⟨e, he, rfl⟩ :
      (e.args.filter (isNode a)).length ∈
        table.effects.map fun e => (e.args.filter (isNode a)).length)
    have := count_pos ha
    omega
  · have := List.le_sum_of_mem (List.mem_map.mpr ⟨c, hc, rfl⟩ :
      (c.args.filter (isNode a)).length ∈
        table.calls.map fun c => (c.args.filter (isNode a)).length)
    have := count_pos ha
    omega
  · have := count_pos ha
    omega
  · obtain ⟨l', hl', rfl⟩ := List.getElem_of_mem hL'
    have hp : 1 ≤ (table.loops[l'].paths.map fun p => (p.next.filter (isNode a)).length).sum :=
      le_trans (count_pos ha) (List.le_sum_of_mem (List.mem_map.mpr ⟨path, hpath, rfl⟩))
    by_cases hll : l' = l
    · subst hll
      have : 2 ≤ term table.loops[l'] := by
        show 2 ≤ _ + _
        omega
      omega
    · have h2 := sum_two (xs := table.loops.map term) (i := l) (j := l') (Ne.symm hll)
        (by simpa using hl) (by simpa using hl')
      have : 1 ≤ term table.loops[l'] := by
        show 1 ≤ _ + _
        omega
      simp only [List.getElem_map] at h2
      omega
  · obtain ⟨hl', rfl⟩ := List.getElem?_eq_some_iff.mp hL'
    by_cases hll : l' = l
    · subst hll
      refine ⟨rfl, ?_⟩
      by_contra hne
      have h2 := count_two (as := table.loops[l'].states.map (·.start)) (i := si) (j := si')
        (Ne.symm hne)
        (by rw [List.getElem?_map, List.getElem?_eq_getElem hsi, Option.map_some, hstart])
        (by rw [List.getElem?_map, List.getElem?_eq_getElem hsi', Option.map_some, hst'])
      have : 2 ≤ term table.loops[l'] := by
        show 2 ≤ _ + _
        omega
      omega
    · exfalso
      have h2 := sum_two (xs := table.loops.map term) (i := l) (j := l') (Ne.symm hll)
        (by simpa using hl) (by simpa using hl')
      have hs' : 1 ≤ ((table.loops[l'].states.map (·.start)).filter (isNode a)).length :=
        count_pos (List.mem_map.mpr ⟨_, List.getElem_mem hsi', hst'⟩)
      have : 1 ≤ term table.loops[l'] := by
        show 1 ≤ _ + _
        omega
      simp only [List.getElem_map] at h2
      omega

/-- Take an input at the top of a table function that answers by `:pair`, read only by the start of
a state of a loop at the top. Where the input is live, it is live in frame 0 alone, and it is read
there on the row of the loop's first iteration, where the state is live. -/
theorem pair_input_read {env : Env} {lv : Liveness} (hlv : liveness env = .ok lv)
    (hp : env.table.protocol = .pair)
    (hiter : iterations env.cx env.index env.table env.base env.body = .ok env.frames)
    (hlen : env.body.loops.length = env.table.loops.length)
    {l : ℕ} {L : Graph.Loop} (hL : env.table.loops[l]? = some L) (hpar : L.parent = none)
    {si : ℕ} (hsi : si < L.states.length) {ka : ℕ}
    (hstart : L.states[si].start = .node (env.base.nodes + ka))
    (h1 : readers env.table (env.base.nodes + ka) = 1)
    (hka : ka < env.table.nodes.length) {slot : ℕ} (hop : env.table.nodes[ka].op = .input slot)
    (hsc : (env.scopes[ka]?).getD none = none) {q : ℕ} (hlive : isLive lv.live ka q = true) :
    q = 0 ∧ ∃ it, env.frames.at (some l) 0 = some it ∧ it.counter L = 0 ∧
      (ka, 0, it.row) ∈ lv.reads.toList ∧
      isLive lv.live (L.states[si].node - env.base.nodes) 0 = true := by
  obtain ⟨hR1, hR2, hR3, hR4, hR5, hR6⟩ := readers_one h1 hL hsi hstart
  obtain ⟨_, -, hruns, -, hreadsOf⟩ := liveness_closed hlv
  have hq : q = 0 := by
    have hr := hruns ka q hlive
    unfold Env.runs at hr
    rw [hsc] at hr
    cases hat0 : env.frames.at none q with
    | none =>
      rw [hat0] at hr
      cases hr
    | some it => exact (at_top hat0).1
  subst hq
  refine ⟨rfl, ?_⟩
  obtain ⟨seeds, hseeds, hcase⟩ := liveness_sourced hlv hlive
  have harg : ∀ r : Read, env.target r = .ok (some (ka, 0)) →
      r.arg = .node (env.base.nodes + ka) := by
    intro r ht
    obtain ⟨m, hm, hkm, hle, -⟩ := target_spec ht
    rw [hm]
    congr 1
    omega
  rcases hcase with ⟨r, hr, ht⟩ | ⟨k', p', rs, hl', hrs, r, hr, ht⟩
  · exfalso
    have hra := harg r ht
    rcases seeds_arg hseeds hr with ⟨e, he, hea⟩ | ⟨c, hc, hca⟩ | ⟨k, node, hnode, href, hrk⟩ |
      hres | ⟨hargs, -⟩
    · exact hR2 e he (hra ▸ hea)
    · exact hR3 c hc (hra ▸ hca)
    · rw [hra, Graph.Arg.node.injEq] at hrk
      have hkk : k = ka := by omega
      subst hkk
      rw [List.getElem?_eq_getElem hka, Option.some.injEq] at hnode
      subst hnode
      simp [refuses, hop] at href
    · exact hR4 (hra ▸ hres)
    · rw [hp] at hargs
      cases hargs
  · obtain ⟨node, hnode, hcases⟩ := stepReads_arg hrs hr
    have hra := harg r ht
    rcases hcases with hin | ⟨-, l', L', si', -, hL', hsi', hnk',
      (⟨it, hit, hc, rfl⟩ | ⟨path, hpath, hpn⟩)⟩
    · exact absurd (hra ▸ hin) (hR1 node (List.mem_of_getElem? hnode))
    · simp only at hra
      obtain ⟨rfl, rfl⟩ := hR6 l' L' si' hL' hsi' hra
      rw [hL, Option.some.injEq] at hL'
      subst hL'
      obtain ⟨hp', -, -⟩ := top_loop_frames hiter hlen hL hpar hit
      have hidx := at_index hiter hlen hit
      have hp0 : p' = 0 := by
        unfold Iteration.counter at hc
        rw [hidx, Nat.mod_eq_of_lt (by omega)] at hc
        exact hc
      subst hp0
      refine ⟨it, hit, hc, ?_, by rw [hnk', Nat.add_sub_cancel_left]; exact hl'⟩
      obtain ⟨rs', hrs', hall⟩ := hreadsOf k' 0 hl'
      rw [hrs, Except.ok.injEq] at hrs'
      subst hrs'
      obtain ⟨t, ht2, hrec⟩ := hall _ hr
      rw [ht, Except.ok.injEq] at ht2
      subst ht2
      exact (hrec ka 0 rfl).2
    · exact absurd (hra ▸ hpn) (hR5 L' (List.mem_of_getElem? hL') path hpath)

end Heka.Sound
