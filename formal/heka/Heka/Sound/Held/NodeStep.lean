-- SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
-- SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
-- SPDX-License-Identifier: MIT OR Apache-2.0

module

public import Heka.Sound.Held.Gathers
public import Heka.Sound.Held.Streams

/-!
# The node step of a held seat

`node_step` reduces a node's step to three facts, and on a held seat, with a tape the trace holds,
all three hold (`nodeStep`). First, each node `compute` evaluates, live where the run agrees before
it, gets a good value (`computes`), and a placeholder and a recurrence's mark are live nowhere
(`stepReads_valueless`). Second, each hint has a good value to take (`hints`). Third, a node its
guard reaches where liveness finds it dead is never refused, since every value it gets fits
(`total`, `compute_fits`). Only a builtin refuses, and a builtin that can refuse is live wherever
it runs (`refusing_live`), by the seed `Env.seeds` gives it (`seeds_refusing`).
-/

@[expose] public section

namespace Heka.Sound

open Statement Hekate Heka.Check

/-- A placeholder or a recurrence's mark is live nowhere liveness accepts. -/
theorem stepReads_valueless {env : Env} {k p : ℕ} (hk : k < env.table.nodes.length)
    (hop : env.table.nodes[k].op = .placeholder ∨ env.table.nodes[k].op = .recurred)
    {it : Iteration} (hit : env.frames.at ((env.scopes[k]?).getD none) p = some it)
    {rs : List Read} (h : env.stepReads k p = .ok rs) : False := by
  unfold Env.stepReads at h
  rcases hop with hop | hop <;>
    simp [List.getElem?_eq_getElem hk, hit, hop, throw, throwThe, MonadExceptOf.throw] at h

/-- `Env.seeds` accepted: a builtin that can refuse reads itself on its own row in every frame it
runs in. -/
theorem seeds_refusing {env : Env} {seeds : List Read} (h : env.seeds = .ok seeds) {k : ℕ}
    (hk : k < env.table.nodes.length) (href : refuses env.table.nodes[k] = true) {q : ℕ}
    (hq : q < env.frames.size ((env.scopes[k]?).getD none)) (hrun : env.runs k q = true) :
    (⟨(env.scopes[k]?).getD none, q, env.frameRow ((env.scopes[k]?).getD none) q + env.row k,
      .node (env.base.nodes + k)⟩ : Read) ∈ seeds := by
  unfold Env.seeds at h
  simp only at h
  obtain ⟨r1, -, h⟩ := bind_ok.mp h
  obtain ⟨r2, -, h⟩ := bind_ok.mp h
  obtain ⟨r3, h3, h⟩ := bind_ok.mp h
  have hfin : ∀ x ∈ r3, x ∈ seeds := by
    intro x hx
    split at h
    · split at h
      · simp only [↓reduceIte, pure, Except.pure, Except.ok.injEq] at h
        rw [← h]
        exact List.mem_append_left _ (List.mem_append_left _ hx)
      · simp only [Bool.false_eq_true, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at h
        rw [← h]
        exact List.mem_append_left _ hx
    · simp only [pure, Except.pure, Except.ok.injEq] at h
      rw [← h]
      exact hx
  apply hfin
  have hinner : ∀ (k' : ℕ) (s r : List Read),
      forIn (List.range (env.frames.size ((env.scopes[k']?).getD none))) s
        (fun q (s : List Read) =>
          if env.runs k' q = true then
            (pure (ForInStep.yield (s ++
              [{ scope := (env.scopes[k']?).getD none, frame := q,
                  row := env.frameRow ((env.scopes[k']?).getD none) q + env.row k',
                  arg := Graph.Arg.node (env.base.nodes + k') }])) :
              Except Refusal (ForInStep (List Read)))
          else pure (ForInStep.yield s)) = .ok r → ∀ x ∈ s, x ∈ r :=
    fun k' => forIn_keeps (fun q s r hr => by
      split at hr
      · simp only [pure, Except.pure, Except.ok.injEq] at hr
        exact ⟨_, hr.symm, fun x hx => List.mem_append_left _ hx⟩
      · simp only [pure, Except.pure, Except.ok.injEq] at hr
        exact ⟨_, hr.symm, fun x hx => hx⟩) _
  refine forIn_adds (fun a s r hr => ?_) (a := (env.table.nodes[k], k)) (fun s r hr => ?_) _ r2
    r3 (List.mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem hk)) h3
  · split at hr
    · obtain ⟨inner, hin, hr⟩ := bind_ok.mp hr
      simp only [pure, Except.pure, Except.ok.injEq] at hr
      exact ⟨_, hr.symm, hinner a.2 s inner hin⟩
    · simp only [pure, Except.pure, Except.ok.injEq] at hr
      exact ⟨_, hr.symm, fun x hx => hx⟩
  · simp only [href, ↓reduceIte] at hr
    obtain ⟨inner, hin, hr⟩ := bind_ok.mp hr
    simp only [pure, Except.pure, Except.ok.injEq] at hr
    refine ⟨_, hr.symm, ?_⟩
    refine forIn_adds (fun q s r hr' => ?_) (a := q) (fun s r hr' => ?_) _ s inner
      (List.mem_range.mpr hq) hin
    · split at hr'
      · simp only [pure, Except.pure, Except.ok.injEq] at hr'
        exact ⟨_, hr'.symm, fun x hx => List.mem_append_left _ hx⟩
      · simp only [pure, Except.pure, Except.ok.injEq] at hr'
        exact ⟨_, hr'.symm, fun x hx => hx⟩
    · simp only [hrun, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at hr'
      exact ⟨_, hr'.symm, by simp⟩

/-- A builtin that can refuse, running in a frame: liveness finds it live there. -/
theorem refusing_live {env : Env} {lv : Liveness} (hlv : liveness env = .ok lv) {k : ℕ}
    (hk : k < env.table.nodes.length) (href : refuses env.table.nodes[k] = true) {q : ℕ}
    (hq : q < env.frames.size ((env.scopes[k]?).getD none)) (hrun : env.runs k q = true) :
    isLive lv.live k q = true := by
  obtain ⟨seeds, hseeds, -, hseed, -⟩ := liveness_closed hlv
  obtain ⟨t, ht, hall⟩ := hseed _ (seeds_refusing hseeds hk href hq hrun)
  obtain ⟨k', q', rfl⟩ := target_some rfl ht
  obtain ⟨m, hm, hkk, -, -, hloc, -⟩ := target_spec ht
  cases hm
  rw [Nat.add_sub_cancel_left] at hkk
  subst hkk
  rw [locate_self, Option.some.injEq] at hloc
  subst hloc
  exact (hall _ _ rfl).1

/-- Every value G's computation gives a node of an arithmetic type fits it, where every value the
run and the tape hold fits, a builtin's operands fit, and a fixed column is of an arithmetic
type. -/
theorem compute_fits {s : Graph.Scope} {inside : List (ℕ × ℕ)} {r : Graph.Run} {n : ℕ}
    {node : Graph.Node} {v : Graph.Value} (h : Graph.compute s inside r n node = .value v)
    (hty : arithmetic node.ty = true) (hrun : ∀ m u, r.value s.table m = some u → Fits u)
    (htape : ∀ (slot : ℕ) u, (s.tape[slot]?).join = some u → Fits u)
    (hos : ∀ name os, node.op = .prim name →
      node.args.mapM (Graph.operand s.graph.consts s.table r) = some os →
      ∀ u, Graph.Operand.value u ∈ os → Fits u)
    (hcol : ∀ c col, node.op = .column c → s.graph.columns[c]? = some col →
      arithmetic col.ty = true) :
    Fits v := by
  have harg : ∀ a u, Graph.argOf s.graph.consts s.table r node.ty a = some u → Fits u :=
    fun a u hu => argOf_fits hty (fun m u _ hu' => hrun m u hu') hu
  unfold Graph.compute at h
  cases hop : node.op <;> simp only [hop] at h
  case prim name =>
    split at h
    · cases h
    · rename_i os hos'
      split at h
      · rename_i out hout
        cases h
        exact prim_fits hty (hos name os hop hos') hout
      · cases h
  case input slot =>
    split at h
    · rename_i u hu
      cases h
      exact htape slot _ hu
    · cases h
  case column c =>
    split at h
    · rename_i u hu
      cases h
      obtain ⟨col, hcolg, _, _, -, -, hof⟩ := column_some hu
      exact ofNumber_fit hof (hcol c col hop hcolg)
    · cases h
  case select =>
    split at h
    · rename_i u hu
      cases h
      split at hu
      · simp only [bind, Option.bind_eq_some_iff] at hu
        obtain ⟨c', -, hu⟩ := hu
        split at hu
        · exact harg _ _ hu
        · cases hu
      · cases hu
    · cases h
  case commit =>
    split at h
    · rename_i u hu
      cases h
      split at hu
      · exact harg _ _ hu
      · cases hu
    · cases h
  case gather =>
    split at h
    · rename_i u hu
      cases h
      split at hu
      · simp only [bind, Option.bind_eq_some_iff] at hu
        obtain ⟨o, -, hu⟩ := hu
        split at hu <;>
        · simp only [Option.bind_eq_some_iff, Option.some.injEq, exists_eq_left'] at hu
          obtain ⟨a, -, hu⟩ := hu
          exact harg _ _ hu
      · cases hu
    · cases h
  case stream =>
    split at h
    · rename_i u hu
      cases h
      simp only [bind, Option.bind_eq_some_iff] at hu
      obtain ⟨⟨l, idx⟩, -, hu⟩ := hu
      split at hu
      · split at hu
        · exact htape _ _ hu
        · cases hu
      · simp only [Option.bind_eq_some_iff] at hu
        obtain ⟨a, -, hu⟩ := hu
        exact harg _ _ hu
    · cases h
  all_goals cases h

namespace Held

variable {H : Held}

/-- Each node `compute` evaluates, live in a frame where the run agrees before it, gets a good
value of its type in the held seat, on a tape the trace holds. -/
theorem computes (hf : H.Facts) {g : Graph} {pl : Graph.Placed}
    {tape : List (Option Graph.Value)} (wf : (H.sim g pl tape).WF) (htape : H.TapeHeld tape) :
    (H.sim g pl tape).Computes := by
  intro k node q it r hnode hh hst hret hit ha ht hs hl
  have hnode' : H.env.table.nodes[k]? = some node := hnode
  have hk : k < H.env.table.nodes.length := (List.getElem?_eq_some_iff.mp hnode').1
  have hnk : H.env.table.nodes[k] = node := (List.getElem?_eq_some_iff.mp hnode').2
  cases hop : node.op with
  | prim name => exact computes_prim hf wf hnode' hop it.inside ha ht hl
  | select => exact computes_select hf wf hnode' hop it.inside ha ht hl
  | commit => exact computes_commit hf wf hnode' hop it.inside ha ht hl
  | column c => exact computes_column hf wf hnode' hop hit r hl
  | gather => exact computes_gather hf wf hnode' hop hit ha ht hl
  | stream => exact computes_stream hf wf htape hnode' hop hit ha ht hl
  | input slot => exact computes_input htape hnode' hop it.inside r hl
  | hint => exact absurd hop hh
  | state => exact absurd hop hst
  | returned i => exact absurd hop (hret i)
  | placeholder =>
    obtain ⟨_, -, -, -, hreadsOf⟩ := liveness_closed hf.liveOk
    obtain ⟨rs, hrs, -⟩ := hreadsOf k q hl
    exact (stepReads_valueless hk (.inl (by rw [hnk, hop])) hit hrs).elim
  | recurred =>
    obtain ⟨_, -, -, -, hreadsOf⟩ := liveness_closed hf.liveOk
    obtain ⟨rs, hrs, -⟩ := hreadsOf k q hl
    exact (stepReads_valueless hk (.inr (by rw [hnk, hop])) hit hrs).elim

/-- No node `compute` evaluates is refused where its guard reaches it and it is dead, and every
value it gets fits, on a tape the trace holds. -/
theorem total (hf : H.Facts) {g : Graph} {pl : Graph.Placed} {tape : List (Option Graph.Value)}
    (wf : (H.sim g pl tape).WF) (htape : H.TapeHeld tape) : (H.sim g pl tape).Total := by
  intro k node q it r hnode hit hreach ht hdead
  have hnode' : H.env.table.nodes[k]? = some node := hnode
  have hk : k < H.env.table.nodes.length := (List.getElem?_eq_some_iff.mp hnode').1
  have hnk : H.env.table.nodes[k] = node := (List.getElem?_eq_some_iff.mp hnode').2
  have hgr : H.env.cx.graph = g := wf.graph
  have hc : H.env.cx.consts = g.consts.toArray := by rw [consts_of hf, hgr]
  have harith : arithmetic node.ty = true := hf.arith _ (List.mem_of_getElem? hnode')
  have hrun : ∀ m u, r.value pl m = some u → Fits u := fun m u hu => Sim.run_fits wf ht hu
  refine ⟨fun hc' => ?_, fun v hv hsc => ?_⟩
  · obtain ⟨name, os, hop, hos, hnone⟩ := compute_refused hc'
    have hop' : H.env.table.nodes[k].op = .prim name := by rw [hnk]; exact hop
    by_cases href : refuses node = true
    · have hrun' := Sim.runs_of_reached wf hk
        (fun i h => by
          have h' : H.env.table.nodes[k].op = .returned i := h
          rw [hop'] at h'
          cases h') hit hreach
      have := refusing_live hf.liveOk hk (by rw [hnk]; exact href) (at_size hit) hrun'
      have hdead' : isLive H.lv.live k q = false := hdead
      rw [hdead'] at this
      cases this
    · obtain ⟨inputs, hinputs, hentry⟩ := types_entry hf.typesOk hf.tableAt hk (.inl ⟨name, hop'⟩)
      rw [← hf.context, hnk] at hinputs
      obtain ⟨e, he⟩ := Option.isSome_iff_exists.mp hentry
      rw [hnk, hop] at he
      obtain ⟨-, -, -, -, hall, -⟩ := entryOf_prim he
      have hfits := operands_fit hc hinputs hall (fun m _ v hv => hrun m v hv) hos
      obtain ⟨out, hprim⟩ := prim_total he
        (matches_of_run hc (typed_context hf wf ht) hinputs hos) hfits hop rfl
        (by simpa using href)
      rw [hprim] at hnone
      cases hnone
  · refine compute_fits hv harith hrun htape.2.2.2.2 (fun name os hop hos' => ?_)
      (fun c col hop hcolg => ?_)
    · have hop' : H.env.table.nodes[k].op = .prim name := by rw [hnk]; exact hop
      obtain ⟨inputs, hinputs, hentry⟩ :=
        types_entry hf.typesOk hf.tableAt hk (.inl ⟨name, hop'⟩)
      rw [← hf.context, hnk] at hinputs
      obtain ⟨e, he⟩ := Option.isSome_iff_exists.mp hentry
      rw [hnk, hop] at he
      obtain ⟨-, -, -, -, hall, -⟩ := entryOf_prim he
      exact operands_fit hc hinputs hall (fun m _ u hu => hrun m u hu) hos'
    · have hop' : H.env.table.nodes[k].op = .column c := by rw [hnk]; exact hop
      obtain ⟨col', hcolg', hty⟩ := types_column hf.typesOk hf.tableAt hk hop'
      have hg : (H.sim g pl tape).scope.graph = H.env.cx.graph := hgr.symm
      rw [hg, hcolg', Option.some.injEq] at hcolg
      subst hcolg
      rw [hty, hnk]
      exact harith

/-- G's step of every node of the held seat, on a tape the trace holds. -/
theorem nodeStep (hf : H.Facts) {g : Graph} {pl : Graph.Placed}
    {tape : List (Option Graph.Value)} (wf : (H.sim g pl tape).WF) (htape : H.TapeHeld tape) :
    (H.sim g pl tape).NodeStep :=
  Sim.node_step wf hf.liveOk hf.guardedOk (computes hf wf htape) (total hf wf htape)
    (hints hf g pl tape)

end Held

end Heka.Sound
