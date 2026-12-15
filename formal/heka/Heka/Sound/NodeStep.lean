-- SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
-- SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
-- SPDX-License-Identifier: MIT OR Apache-2.0

module

public import Heka.Sound.Block
public import Heka.Sound.Live

/-!
# A node's step

`block_sim` takes each node's step as `NodeStep`, and the step reduces here to facts about single
nodes. G's `nodeStep` decides it by the node's kind, and three facts about the nodes of a seat give
every case (`node_step`):

- each node `compute` evaluates, live where the run agrees before it, gets a value of its type,
  good there (`Sim.Computes`);
- none is refused where it is dead (`Sim.Total`);
- each hint has a value of its type to take, good where it is live (`Sim.Hints`).

The checker decides every guard on every frame (`guarded_spec`). A node its guard leaves off the
frame is written nothing, and liveness finds it dead there (`reached_of_live`). A node the guard
reaches runs there, unless it is a call's result
(`runs_of_reached`). A state and a call's result keep the value their loop and call wrote, good by
the block's invariant. `Held/NodeStep` proves the three facts on a held seat.
-/

@[expose] public section

namespace Heka.Sound

open Statement Hekate Heka.Check

theorem write_hints (r : Graph.Run) (p : Graph.Placed) (n : ℕ) (w : Option Graph.Value)
    (H : List Graph.Value) :
    ({ r with hints := H } : Graph.Run).write p n w = { r.write p n w with hints := H } := by
  unfold Graph.Run.write
  split <;> rfl

theorem compute_hints (s : Graph.Scope) (inside : List (ℕ × ℕ)) (r : Graph.Run) (n : ℕ)
    (node : Graph.Node) (H : List Graph.Value) :
    Graph.compute s inside { r with hints := H } n node = Graph.compute s inside r n node := rfl

namespace Sim

variable (sim : Sim)

/-- Each node `compute` evaluates, live in a frame where the run agrees before it: G's run computes
it a value of its type that fits it, good there. -/
def Computes : Prop :=
  ∀ k node q it r, sim.env.table.nodes[k]? = some node → node.op ≠ .hint → node.op ≠ .state →
    (∀ i, node.op ≠ .returned i) → sim.env.frames.at (sim.scopeOf k) q = some it →
    sim.Agrees r (sim.scopeOf k) q k → sim.Typed r → sim.Sized r →
    isLive sim.lv.live k q = true →
    ∃ v, Graph.compute sim.scope it.inside r (sim.env.base.nodes + k) node = .value v ∧
      v.scalar = node.ty ∧ Fits v ∧ sim.good k q v

/-- No node `compute` evaluates is refused where its guard reaches it and it is dead, and each
value of its type it gets fits. -/
def Total : Prop :=
  ∀ k node q it r, sim.env.table.nodes[k]? = some node →
    sim.env.frames.at (sim.scopeOf k) q = some it →
    Heka.Sound.Reached sim.scope it.inside (sim.env.base.nodes + k) → sim.Typed r →
    isLive sim.lv.live k q = false →
    Graph.compute sim.scope it.inside r (sim.env.base.nodes + k) node ≠ .refused ∧
      ∀ v, Graph.compute sim.scope it.inside r (sim.env.base.nodes + k) node = .value v →
        v.scalar = node.ty → Fits v

/-- Each hint has a value of its type that fits it to take, good where the hint is live. -/
def Hints : Prop :=
  ∀ k node q, sim.env.table.nodes[k]? = some node → node.op = .hint →
    ∃ v : Graph.Value, v.scalar = node.ty ∧ Fits v ∧
      (isLive sim.lv.live k q = true → sim.good k q v)

variable {sim : Sim}

theorem scopeOf_eq (sim : Sim) (k : ℕ) : sim.scopeOf k = (sim.env.scopes[k]?).getD none := rfl

theorem ty_of {k : ℕ} {node : Graph.Node} (hnode : sim.env.table.nodes[k]? = some node) :
    sim.ty k = node.ty := by
  simp [ty, hnode]

/-- The guard G's `nodeStep` reads for node `k` is the one the checker's environment holds. -/
theorem guard_find (wf : sim.WF) {k : ℕ} (hk : k < sim.env.table.nodes.length)
    {gd : ℕ × Graph.Rows}
    (hg : sim.pl.table.guards.find? (·.1 = sim.env.base.nodes + k) = some gd) :
    (sim.env.guards[k]?).getD .every = gd.2 := by
  rw [wf.envOf]
  simp only [Env.of, Array.getElem?_map, List.getElem?_toArray, List.getElem?_range hk,
    Option.map_some, Option.getD_some]
  rw [wf.table] at hg
  have : sim.env.table.guards.find? (·.1 == sim.env.base.nodes + k) = some gd := by
    rw [← hg]
    congr 1
  rw [this]
  rfl

/-- A node live in a frame is reached there: its guard marks the frame. -/
theorem reached_of_live (wf : sim.WF) (hlv : liveness sim.env = .ok sim.lv) {k : ℕ}
    (hk : k < sim.env.table.nodes.length) {q : ℕ} {it : Iteration}
    (hit : sim.env.frames.at (sim.scopeOf k) q = some it)
    (hlive : isLive sim.lv.live k q = true) :
    Heka.Sound.Reached sim.scope it.inside (sim.env.base.nodes + k) := by
  obtain ⟨_, -, hruns, -, -⟩ := liveness_closed hlv
  have hr := hruns k q hlive
  unfold Env.runs at hr
  rw [← scopeOf_eq, hit] at hr
  simp only [Bool.and_eq_true, beq_iff_eq] at hr
  intro gd hg
  have hg' : sim.pl.table.guards.find? (·.1 = sim.env.base.nodes + k) = some gd := by
    rw [show sim.scope.table = sim.pl from rfl] at hg
    exact hg
  rw [guard_find wf hk hg', wf.graph] at hr
  exact hr.1

/-- Where G's table holds no guard of node `k`, the checker's environment marks it on every
row. -/
theorem guard_none (wf : sim.WF) {k : ℕ} (hk : k < sim.env.table.nodes.length)
    (hg : sim.pl.table.guards.find? (·.1 = sim.env.base.nodes + k) = none) :
    (sim.env.guards[k]?).getD .every = .every := by
  rw [wf.envOf]
  simp only [Env.of, Array.getElem?_map, List.getElem?_toArray, List.getElem?_range hk,
    Option.map_some, Option.getD_some]
  rw [wf.table] at hg
  have : sim.env.table.guards.find? (·.1 == sim.env.base.nodes + k) = none := by
    rw [← hg]
    congr 1
  rw [this]
  rfl

/-- A node its guard reaches in a frame, other than a call's result, runs there. -/
theorem runs_of_reached (wf : sim.WF) {k : ℕ} (hk : k < sim.env.table.nodes.length)
    (hret : ∀ i, sim.env.table.nodes[k].op ≠ .returned i) {q : ℕ} {it : Iteration}
    (hit : sim.env.frames.at (sim.scopeOf k) q = some it)
    (hreach : Heka.Sound.Reached sim.scope it.inside (sim.env.base.nodes + k)) :
    sim.env.runs k q = true := by
  unfold Env.runs
  rw [← scopeOf_eq, hit]
  simp only [Bool.and_eq_true, beq_iff_eq]
  refine ⟨?_, ?_⟩
  · cases hg : sim.pl.table.guards.find? (·.1 = sim.env.base.nodes + k) with
    | none =>
      rw [guard_none wf hk hg]
      rfl
    | some gd =>
      rw [guard_find wf hk hg, wf.graph]
      exact hreach gd hg
  · simp only [List.getElem?_eq_getElem hk, Option.map_some]
    split
    · rename_i i hi
      exact absurd (Option.some.inj hi) (hret i)
    · rfl

/-- G's step of every node, from the facts of the nodes
`compute` evaluates, of the hints and of the guards. -/
theorem node_step (wf : sim.WF) (hlv : liveness sim.env = .ok sim.lv)
    (hguard : sim.env.guarded = .ok ()) (hcomp : sim.Computes) (htotal : sim.Total)
    (hhint : sim.Hints) : sim.NodeStep := by
  intro k sc q it r hk hsc hit ha ht hs hkept
  subst hsc
  have hnode : sim.env.table.nodes[k]? = some sim.env.table.nodes[k] :=
    List.getElem?_eq_getElem hk
  generalize sim.env.table.nodes[k] = node at hnode
  have hn : sim.scope.table.table.nodes[sim.env.base.nodes + k - sim.scope.table.node]? =
      some node := by
    show sim.pl.table.nodes[sim.env.base.nodes + k - sim.pl.node]? = some node
    rw [wf.table, wf.node, Nat.add_sub_cancel_left]
    exact hnode
  have hty := ty_of (sim := sim) hnode
  by_cases hreach : Heka.Sound.Reached sim.scope it.inside (sim.env.base.nodes + k)
  · by_cases hh : node.op = .hint
    · obtain ⟨v, hvs, hvf, hvg⟩ := hhint k node q hnode hh
      refine ⟨some v, [v], fun rest => ?_, fun v' hv' => ?_, fun hl => ⟨v, rfl, hvg hl⟩⟩
      · rw [nodeStep_hint (r := { r with hints := [v] ++ rest }) (rest := rest) hn hreach hh rfl
          hvs hvf.fits, write_hints]
        rfl
      · cases hv'
        exact ⟨by rw [hvs, hty], hvf⟩
    · by_cases hkp : node.op = .state ∨ ∃ i, node.op = .returned i
      · refine ⟨(r.value sim.pl (sim.env.base.nodes + k)).filter (·.scalar == node.ty), [],
          fun rest => ?_, fun v hv => ?_, fun hl => ?_⟩
        · rw [List.nil_append, nodeStep_kept hn hreach hkp, write_hints]
          rfl
        · rw [Option.filter_eq_some_iff] at hv
          exact ht k v hv.1
        · obtain ⟨v, hv, hg⟩ := hkept ⟨node, hnode, hkp⟩ (by simpa using hl)
          refine ⟨v, ?_, by simpa using hg⟩
          rw [hv]
          have := (ht k v (by simpa using hv)).1
          simp [this, hty]
      · have hst : node.op ≠ .state := fun h => hkp (.inl h)
        have hret : ∀ i, node.op ≠ .returned i := fun i h => hkp (.inr ⟨i, h⟩)
        by_cases hl : isLive sim.lv.live k q = true
        · obtain ⟨v, hc, hvs, hvf, hg⟩ := hcomp k node q it r hnode hh hst hret hit ha ht hs hl
          refine ⟨some v, [], fun rest => ?_, fun v' hv' => ?_, fun _ => ⟨v, rfl, hg⟩⟩
          · rw [List.nil_append, nodeStep_value hn hreach hh hst hret
              (by rw [compute_hints]; exact hc) hvs, write_hints]
            rfl
          · cases hv'
            exact ⟨by rw [hvs, hty], hvf⟩
        · have hdead : isLive sim.lv.live k q = false := by simpa using hl
          obtain ⟨hnr, hfits⟩ := htotal k node q it r hnode hit hreach ht hdead
          cases hc : Graph.compute sim.scope it.inside r (sim.env.base.nodes + k) node with
          | value v =>
            refine ⟨(some v).filter (·.scalar == node.ty), [], fun rest => ?_, fun v' hv' => ?_,
              fun h => by rw [hdead] at h; cases h⟩
            · rw [List.nil_append, nodeStep_computed hn hreach hh hst hret, compute_hints, hc]
              simp only [write_hints]
              rfl
            · rw [Option.filter_eq_some_iff] at hv'
              obtain ⟨hv1, hv2⟩ := hv'
              cases hv1
              have hs' : v.scalar = node.ty := by simpa using hv2
              exact ⟨by rw [hs', hty], hfits v hc hs'⟩
          | missing =>
            refine ⟨none, [], fun rest => ?_, (fun v' hv' => by cases hv'),
              fun h => by rw [hdead] at h; cases h⟩
            rw [List.nil_append, nodeStep_missing hn hreach hh hst hret
              (by rw [compute_hints]; exact hc), write_hints]
            rfl
          | refused => exact absurd hc hnr
  · have hdead : isLive sim.lv.live k q = false := by
      by_contra h
      exact hreach (reached_of_live wf hlv hk hit (by simpa using h))
    unfold Heka.Sound.Reached at hreach
    simp only [not_forall] at hreach
    obtain ⟨gd, hg, hoff⟩ := hreach
    have hgd : gd.1 = sim.env.base.nodes + k := by
      have := List.find?_some hg
      simpa using this
    obtain ⟨a, rows⟩ := gd
    simp only at hgd
    subst hgd
    obtain ⟨it', b, hit', hmk⟩ := guarded_spec hguard hk (at_size hit)
    obtain rfl : it = it' := Option.some.inj (hit.symm.trans hit')
    rw [guard_find wf hk hg, wf.graph] at hmk
    have hoff' : Graph.marks sim.scope.graph it.inside rows = some false := by
      cases b with
      | false => exact hmk
      | true => exact absurd hmk hoff
    refine ⟨none, [], fun rest => ?_, (fun v hv => by cases hv),
      fun h => by rw [hdead] at h; cases h⟩
    rw [List.nil_append, nodeStep_off hn hg hoff', write_hints]
    rfl

end Sim

end Heka.Sound
