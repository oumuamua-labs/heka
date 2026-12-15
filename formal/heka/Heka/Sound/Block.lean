-- SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
-- SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
-- SPDX-License-Identifier: MIT OR Apache-2.0

module

public import Heka.Sound.Counters
public import Heka.Sound.Steps

/-!
# The block simulation

The end theorems need G's run to agree with the trace, and G runs a table one block at a time.
G's `block` walks a scope's nodes in one frame. It runs each call and effect where it falls due,
each loop where it starts, and every other node in order. The run simulation follows it frame by
frame, and shows that the block runs and agrees with the trace once each of its steps does
(`block_sim`).

The simulation is stated over two parameters that later layers supply. One is what a live value
must satisfy (`Sim.good`), which on a held seat is its faces holding it on its row. The other is
the steps: a node's (`NodeStep`), an effect's (`EffectStep`), a call's (`CallStep`) and a child
loop's run (`LoopStep`), each taken from a run that agrees with the trace before the node where
the block reaches it.

Agreement is the invariant. The run agrees with the trace in a frame before a node (`Sim.Agrees`)
when every earlier node, live in the frame where G's run reads it, holds a good value of its type.
A node of the block's own scope extends the agreement past it (`Agrees.step`), and a write of a
later node keeps it (`Agrees.write`). Hints ride along as a fixed list of choices per step, taken
before any others (`foldlM_chosen`). After each node, the fold's place (`Sim.Folded`) records what
is pending, what is kept for a later node, the counters and every value outside the block.
`Loop.lean` and `Table.lean` build on `block_sim` to run loops and whole tables.
-/

@[expose] public section

namespace Heka.Sound

open Statement Hekate Heka.Check

/-- An `Option` fold whose every step, from a state an invariant holds of, takes a list of choices
before any others and succeeds into a state the invariant holds of next, the others left: the fold
takes the steps' choices in turn and succeeds, the invariant holding at the end. -/
theorem foldlM_chosen {α σ γ : Type} {f : σ → α → Option σ} (set : σ → List γ → σ)
    (I : ℕ → σ → Prop) :
    ∀ (l : List α) (i₀ : ℕ),
      (∀ i (hi : i < l.length) s, I (i₀ + i) s → ∃ cs s', ∀ rest,
        f (set s (cs ++ rest)) l[i] = some (set s' rest) ∧ I (i₀ + i + 1) s') →
      ∀ s, I i₀ s → ∃ cs s', ∀ rest,
        l.foldlM f (set s (cs ++ rest)) = some (set s' rest) ∧ I (i₀ + l.length) s'
  | [], i₀, _, s, hs => ⟨[], s, fun rest => by
      refine ⟨?_, by simpa using hs⟩
      simp⟩
  | a :: l, i₀, hstep, s, hs => by
    obtain ⟨c1, s1, h1⟩ := hstep 0 (by simp) s (by simpa using hs)
    obtain ⟨c2, s2, h2⟩ := foldlM_chosen set I l (i₀ + 1)
      (fun i hi t ht => by
        obtain ⟨c, t', ht'⟩ := hstep (i + 1) (by simpa using hi) t
          (by rw [show i₀ + (i + 1) = i₀ + 1 + i by omega]; exact ht)
        refine ⟨c, t', fun rest => ⟨(ht' rest).1, ?_⟩⟩
        have := (ht' rest).2
        rwa [show i₀ + (i + 1) + 1 = i₀ + 1 + i + 1 by omega] at this)
      s1 (by have := (h1 []).2; simpa using this)
    refine ⟨c1 ++ c2, s2, fun rest => ⟨?_, ?_⟩⟩
    · rw [List.append_assoc, List.foldlM_cons]
      simp only [List.getElem_cons_zero] at h1
      rw [(h1 (c2 ++ rest)).1]
      exact (h2 rest).1
    · have := (h2 rest).2
      simp only [List.length_cons]
      rwa [show i₀ + (l.length + 1) = i₀ + 1 + l.length by omega]

/-- Partitioning what is pending at node `lo + i` by what is due there leaves what is pending
past it. -/
theorem partition_pending {α : Type} (l : List α) (key : α → ℕ) (lo i : ℕ) :
    (l.filter fun x => i = 0 ∨ lo + i ≤ key x).partition (fun x => key x ≤ lo + i) =
      ((l.filter fun x => i = 0 ∨ lo + i ≤ key x).filter (fun x => key x ≤ lo + i),
        l.filter fun x => (i + 1) = 0 ∨ lo + (i + 1) ≤ key x) := by
  rw [List.partition_eq_filter_filter]
  congr 1
  rw [List.filter_filter]
  apply List.filter_congr
  intro x _
  simp only [Function.comp_apply]
  by_cases h1 : key x ≤ lo + i
  · have h2 : ¬ (lo + (i + 1) ≤ key x) := by omega
    simp [h1, h2]
  · have h2 : lo + (i + 1) ≤ key x := by omega
    have h3 : lo + i ≤ key x := by omega
    simp [h1, h2, h3]

/-- A `for` loop over a list whose body always yields is the fold of its step. -/
theorem forIn_yield_foldlM {m : Type → Type} [Monad m] [LawfulMonad m] {α β : Type}
    (l : List α) (init : β) (f : α → β → m (ForInStep β)) (g : β → α → m β)
    (h : ∀ a b, f a b = ForInStep.yield <$> g b a) :
    forIn l init f = l.foldlM g init := by
  have hf : f = fun a b => (fun c => ForInStep.yield c) <$> g b a :=
    funext fun a => funext fun b => h a b
  subst hf
  rw [List.forIn_yield_eq_foldlM]
  simp

/-- A publish `walk` lists: the effect, the scope its block runs in and the frame. -/
abbrev Walk := Graph.Effect × Option ℕ × ℕ

/-- Whether `walk` lists effect `e` of scope `owner`'s block in frame `q`: a publish its selector
marks there. -/
def walkRuns (env : Env) (owner : Option ℕ) (q : ℕ) (e : Graph.Effect) : Except Refusal Bool :=
  match e.kind, Graph.marks env.cx.graph (((env.frames.at owner q).map (·.inside)).getD [])
      e.selector with
  | .assert, _ => pure false
  | .publish, some m => pure m
  | .publish, none => throw (.record env.index "a publish runs on a column of no loop it is in")

/-- `walk`'s list grown by effects `es` of scope `owner`'s block in frame `q`, each it lists. -/
def walkDue (env : Env) (owner : Option ℕ) (q : ℕ) (es : List Graph.Effect) (out : List Walk) :
    Except Refusal (List Walk) :=
  es.foldlM (fun out e => do
    if ← walkRuns env owner q e then pure (out ++ [(e, owner, q)]) else pure out) out

/-- `walk`'s list of loop `l`'s run in frame `q` of its parent, the loop starting at node `n`:
each iteration's in turn, none where the loop does not run there. -/
def loopWalk (env : Env) (fuel q l : ℕ) (L : Graph.Loop) (n : ℕ) : Except Refusal (List Walk) :=
  match ((env.frames.exits[l]?).bind (·[q]?)).join with
  | some exit => (List.range' (exit - L.trip) (exit + 1 - (exit - L.trip))).foldlM
      (fun out p => (out ++ ·) <$> walk env fuel (some l) p n (n + L.nodes.2)) []
  | none => pure []

/-- `walk`'s step at node `n` of scope `owner`'s block in frame `q`, as `blockStep` steps
`block`. -/
def walkStep (env : Env) (fuel : ℕ) (owner : Option ℕ) (q : ℕ)
    (x : List Graph.Effect × List Walk × ℕ) (n : ℕ) :
    Except Refusal (List Graph.Effect × List Walk × ℕ) := do
  let out ← walkDue env owner q (x.1.partition (·.after ≤ n)).1 x.2.1
  if n < x.2.2 then return ((x.1.partition (·.after ≤ n)).2, out, x.2.2)
  let here := env.table.loops.zipIdx.filter fun y =>
    y.1.parent == owner.map (· + env.base.loops) && y.1.nodes.1 == n
  let out ← here.foldlM (fun out y => (out ++ ·) <$> loopWalk env fuel q y.2 y.1 n) out
  pure ((x.1.partition (·.after ≤ n)).2, out,
    here.foldl (fun next y => max next (n + y.1.nodes.2)) n)

theorem foldlM_append {α : Type} (g : α → Except Refusal (List Walk)) :
    ∀ (ps : List α) (out : List Walk),
      ps.foldlM (fun acc p => (acc ++ ·) <$> g p) out =
        (out ++ ·) <$> ps.foldlM (fun acc p => (acc ++ ·) <$> g p) []
  | [], out => by simp
  | p :: ps, out => by
    have ih := foldlM_append g ps
    simp only [List.foldlM_cons]
    cases hg : g p with
    | error e => rfl
    | ok w =>
      show ps.foldlM _ (out ++ w) = (out ++ ·) <$> ps.foldlM _ ([] ++ w)
      rw [ih (out ++ w), List.nil_append, ih w, Functor.map_map]
      congr 1
      funext x
      simp

/-- The checker's `walk` is its fold of `walkStep` over the block's nodes, then the effects
left. -/
theorem walk_eq (env : Env) (fuel : ℕ) (owner : Option ℕ) (q lo hi : ℕ) :
    walk env (fuel + 1) owner q lo hi = (do
      let x ← (List.range' lo (hi - lo)).foldlM (walkStep env fuel owner q)
        (env.table.effects.filter (·.owner == owner.map (· + env.base.loops)), [], lo)
      walkDue env owner q x.1 x.2.1) := by
  rw [walk]
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size]
  rw [show (hi - lo + 1 - 1) / 1 = hi - lo by omega]
  rw [forIn_yield_foldlM _ _ _ (walkStep env fuel owner q) (fun n s => ?_)]
  · congr 1
    funext x
    rw [forIn_yield_foldlM _ _ _ (fun out e => do
      if ← walkRuns env owner q e then pure (out ++ [(e, owner, q)]) else pure out)
      (fun e s => ?_)]
    · simp only [bind_pure]
      rfl
    · simp only [map_bind]
      congr 1
      funext b
      split <;> simp
  · rw [forIn_yield_foldlM _ _ _ (fun out e => do
      if ← walkRuns env owner q e then pure (out ++ [(e, owner, q)]) else pure out)
      (fun e s => ?_)]
    · unfold walkStep walkDue
      simp only [map_bind]
      congr 1
      funext out
      split
      · simp
      · rw [forIn_yield_foldlM _ _ _
          (fun out (y : Graph.Loop × ℕ) => (out ++ ·) <$> loopWalk env fuel q y.2 y.1 n)
          (fun y s => ?_)]
        · simp only [map_bind, map_pure]
        · unfold loopWalk
          split
          · rename_i exit heq
            rw [forIn_yield_foldlM _ _ _
              (fun acc p => (acc ++ ·) <$> walk env fuel (some y.2) p n (n + y.1.nodes.2))
              (fun p s => ?_)]
            · rw [foldlM_append, show (exit + 1 - (exit - y.1.trip) + 1 - 1) / 1 =
                exit + 1 - (exit - y.1.trip) by omega]
              simp only [heq, bind_pure_comp, Functor.map_map]
            · simp only [bind_pure_comp, Functor.map_map]
          · rename_i heq
            simp [heq]
    · simp only [map_bind]
      congr 1
      funext b
      split <;> simp

/-- What a publish of scope `sc`'s block may append to the publics run in frame `q`. -/
abbrev PublishSpec := Option ℕ → ℕ → Graph.Effect → Array Graph.Value → Prop

/-- The publishes `walk` lists, each with values `spec` holds of what it appends, `X` those values
in turn. -/
inductive Listed (spec : PublishSpec) : List Walk → Array Graph.Value → Prop
  | nil : Listed spec [] #[]
  | cons {w : Walk} {ws : List Walk} {X Y : Array Graph.Value} :
      spec w.2.1 w.2.2 w.1 X → Listed spec ws Y → Listed spec (w :: ws) (X ++ Y)

theorem Listed.append {spec : PublishSpec} :
    ∀ {ws₁ ws₂ : List Walk} {X₁ X₂ : Array Graph.Value},
      Listed spec ws₁ X₁ → Listed spec ws₂ X₂ → Listed spec (ws₁ ++ ws₂) (X₁ ++ X₂)
  | _, _, _, _, .nil, h₂ => by simpa using h₂
  | _, _, _, _, .cons hx h₁, h₂ => by
    rw [List.cons_append, Array.append_assoc]
    exact .cons hx (Listed.append h₁ h₂)

/-- What the run simulation of one table reads: G, the checker's environment of the table, the
frames found live, the placed table and its tape, and what a value found live in a frame must
satisfy there. -/
structure Sim where
  g : Graph
  env : Env
  lv : Liveness
  pl : Graph.Placed
  tape : List (Option Graph.Value)
  good : ℕ → ℕ → Graph.Value → Prop

namespace Sim

variable (sim : Sim)

def scope : Graph.Scope := ⟨sim.g, sim.g.placed, sim.pl, sim.tape⟩

def ty (k : ℕ) : Graph.Scalar := ((sim.env.table.nodes[k]?).map (·.ty)).getD (.int 0)

def scopeOf (k : ℕ) : Option ℕ := (sim.env.scopes[k]?).getD none

def locate (sc : Option ℕ) (q k : ℕ) : Option ℕ :=
  sim.env.frames.locate sim.env.table sim.env.base sc q (sim.scopeOf k)

/-- G's run agrees with the trace in frame `q` of scope `sc` before node `n`: every node before
`n` live in the frame G's run reads it in holds a good value of its type. -/
def Agrees (r : Graph.Run) (sc : Option ℕ) (q n : ℕ) : Prop :=
  ∀ k, k < n → ∀ p, sim.locate sc q k = some p → isLive sim.lv.live k p = true →
    ∃ v, r.value sim.pl (sim.env.base.nodes + k) = some v ∧ v.scalar = sim.ty k ∧ sim.good k p v

/-- Every value the run holds is of its node's type and fits it. -/
def Typed (r : Graph.Run) : Prop :=
  ∀ k v, r.value sim.pl (sim.env.base.nodes + k) = some v → v.scalar = sim.ty k ∧ Fits v

/-- The run holds a cell for each node of the table. -/
def Sized (r : Graph.Run) : Prop := r.values.size = sim.env.table.nodes.length

/-- The loops of the table, the scopes a block runs in. -/
def loops : List Graph.Loop := sim.env.table.loops

/-- The global index of the loop a block of scope `sc` runs in, `none` at table top. -/
def owner (sc : Option ℕ) : Option ℕ := sc.map (· + sim.env.base.loops)

/-- The first node of scope `sc`'s block, G's numbering. -/
def lo : Option ℕ → ℕ
  | none => sim.env.base.nodes
  | some e => ((sim.loops[e]?).map (·.nodes.1)).getD 0

/-- The end of scope `sc`'s block, G's numbering. -/
def hi : Option ℕ → ℕ
  | none => sim.env.base.nodes + sim.env.table.nodes.length
  | some e => ((sim.loops[e]?).map fun L => L.nodes.1 + L.nodes.2).getD 0

/-- Loop `d` starts before its parent's block ends: G's block reaches it. -/
def Reached (d : ℕ) : Prop :=
  ∃ L, sim.loops[d]? = some L ∧ L.nodes.1 < sim.hi (parentOf sim.env.table sim.env.base d)

/-- Loop `d` is a loop below scope `sc`. -/
def Below (sc : Option ℕ) (d : ℕ) : Prop :=
  d < sim.loops.length ∧ sc ∈ outward sim.env.table sim.env.base sim.loops.length (some d) ∧
    sc ≠ some d

/-- Node `k` keeps a value its loop or its call wrote: a state or a call's result. -/
def Kept (k : ℕ) : Prop :=
  ∃ node, sim.env.table.nodes[k]? = some node ∧
    (node.op = .state ∨ ∃ i, node.op = .returned i)

/-- The effects of scope `sc`'s block, in G's order. -/
def effectsOf (sc : Option ℕ) : List Graph.Effect :=
  sim.pl.table.effects.filter (·.owner == sim.owner sc)

/-- The calls of scope `sc`'s block, in G's order. -/
def callsOf (sc : Option ℕ) : List Graph.Call :=
  sim.pl.table.calls.filter (·.owner == sim.owner sc)

/-- The effects of a block still pending after its first `i` nodes. -/
def pendingEffects (sc : Option ℕ) (i : ℕ) : List Graph.Effect :=
  (sim.effectsOf sc).filter fun e => i = 0 ∨ sim.lo sc + i ≤ e.after

/-- The calls of a block still pending after its first `i` nodes. -/
def pendingCalls (sc : Option ℕ) (i : ℕ) : List Graph.Call :=
  (sim.callsOf sc).filter fun c => i = 0 ∨ sim.lo sc + i ≤ c.results.1

/-- The states scope `sc`'s loop carries, none at table top. -/
def statesOf : Option ℕ → List Graph.State
  | none => []
  | some e => ((sim.loops[e]?).map (·.states)).getD []

/-- The run's value of node `m`, G's numbering, good in frame `q` where node `m` is live. -/
def GoodAt (r : Graph.Run) (q m : ℕ) : Prop :=
  isLive sim.lv.live (m - sim.env.base.nodes) q = true →
    ∃ v, r.value sim.pl m = some v ∧ sim.good (m - sim.env.base.nodes) q v

/-- G's node step: at node `k` of scope `sc`, in frame `q`, where the run agrees before `k` and a
kept value is good where live, `nodeStep` takes a fixed list of choices and writes a value of the
node's type that fits it, good where it is live. -/
def NodeStep : Prop :=
  ∀ k sc q it r, k < sim.env.table.nodes.length → sim.scopeOf k = sc →
    sim.env.frames.at sc q = some it → sim.Agrees r sc q k → sim.Typed r → sim.Sized r →
    (sim.Kept k → sim.GoodAt r q (sim.env.base.nodes + k)) →
    ∃ w cs, (∀ rest, Graph.nodeStep sim.scope it.inside { r with hints := cs ++ rest }
        (sim.env.base.nodes + k) =
        some { r.write sim.pl (sim.env.base.nodes + k) w with hints := rest }) ∧
      (∀ v, w = some v → v.scalar = sim.ty k ∧ Fits v) ∧
      (isLive sim.lv.live k q = true → ∃ v, w = some v ∧ sim.good k q v)

/-- What effect `e` of scope `sc`'s block run in frame `q` appends to the publics: where it is a
publish its selector marks, values `spec` holds of; otherwise nothing. -/
def Published (spec : PublishSpec) (sc : Option ℕ) (q : ℕ) (it : Iteration) (e : Graph.Effect)
    (X : Array Graph.Value) : Prop :=
  (e.kind = .publish ∧ Graph.marks sim.g it.inside e.selector = some true ∧ spec sc q e X) ∨
    (¬ (e.kind = .publish ∧ Graph.marks sim.g it.inside e.selector = some true) ∧ X = #[])

/-- G's effect step: an effect of scope `sc`'s block run in frame `q`, where the run agrees on
every node before the node the block reaches it at, succeeds and appends to the publics alone,
what `Published` names. -/
def EffectStep (spec : PublishSpec) (sc : Option ℕ) (q : ℕ) (it : Iteration) : Prop :=
  ∀ e ∈ sim.effectsOf sc, ∀ r n, min e.after (sim.hi sc) ≤ sim.env.base.nodes + n →
    sim.Agrees r sc q n → sim.Typed r →
    ∃ X, Graph.runEffect sim.scope it.inside r e = some { r with publics := r.publics ++ X } ∧
      sim.Published spec sc q it e X

/-- G's call step at fuel `f`: a call of scope `sc`'s block run in frame `q`, where the run
agrees on every node before the node the block reaches it at, takes a fixed list of choices,
writes its results good where they are live, and keeps every other value, the counters and the
publics. -/
def CallStep (f : ℕ) (sc : Option ℕ) (q : ℕ) (it : Iteration) : Prop :=
  ∀ c ∈ sim.callsOf sc, ∀ r n, min c.results.1 (sim.hi sc) ≤ sim.env.base.nodes + n →
    sim.Agrees r sc q n → sim.Typed r → sim.Sized r →
    ∃ cs r', (∀ rest, Graph.runCall sim.scope it.inside c
        (Graph.callWith sim.g.placed c.table · (Graph.runTable f sim.g sim.g.placed) ·)
        { r with hints := cs ++ rest } = some { r' with hints := rest }) ∧
      r'.runs = r.runs ∧ r'.publics = r.publics ∧ sim.Typed r' ∧ sim.Sized r' ∧
      (∀ m, (m < c.results.1 ∨ c.results.1 + c.results.2 ≤ m) →
        r'.value sim.pl m = r.value sim.pl m) ∧
      (∀ m, c.results.1 ≤ m → m < c.results.1 + c.results.2 → sim.GoodAt r' q m)

/-- G's run of loop `e`, a child of scope `sc` its block reaches, in frame `q`: where the run
agrees before the loop and counts the loops at and below it as frame `q` gives them, it takes a
fixed list of choices and agrees past the loop, its counters at frame `q + 1`, every value
outside the loop and every other counter kept, the publics grown by its publishes as `loopWalk`
lists them. -/
def LoopStep (spec : PublishSpec) (f : ℕ) (sc : Option ℕ) (q : ℕ) (it : Iteration) : Prop :=
  ∀ (e : ℕ) (L : Graph.Loop), sim.loops[e]? = some L →
    parentOf sim.env.table sim.env.base e = sc → sim.Reached e →
    ∀ r, sim.Agrees r sc q (L.nodes.1 - sim.env.base.nodes) → sim.Typed r → sim.Sized r →
      (∀ d, (d = e ∨ sim.Below (some e) d) → sim.Reached d →
        (r.runs[sim.env.base.loops + d]?).getD 0 = runsAt sim.env d (firstFrames sim.env sc q d)) →
      sim.env.base.loops + sim.loops.length ≤ r.runs.size →
      ∃ cs r', (∀ rest, (do
          let m ← Graph.marks sim.g it.inside L.rows
          if m = true then
            Graph.runLoop sim.scope it.inside (sim.env.base.loops + e) L
              (fun inside => Graph.block f sim.scope inside (some (sim.env.base.loops + e))
                L.nodes.1 (L.nodes.1 + L.nodes.2)) { r with hints := cs ++ rest }
          else pure ({ r with hints := cs ++ rest }.clear sim.pl L.nodes.1 L.nodes.2)) =
            some { r' with hints := rest }) ∧
        sim.Agrees r' sc q (L.nodes.1 + L.nodes.2 - sim.env.base.nodes) ∧ sim.Typed r' ∧
        sim.Sized r' ∧
        (∀ d, (d = e ∨ sim.Below (some e) d) → sim.Reached d →
          (r'.runs[sim.env.base.loops + d]?).getD 0 =
            runsAt sim.env d (firstFrames sim.env sc (q + 1) d)) ∧
        (∀ l, (∀ d, l = sim.env.base.loops + d → ¬ (d = e ∨ sim.Below (some e) d)) →
          r'.runs[l]? = r.runs[l]?) ∧ r'.runs.size = r.runs.size ∧
        (∀ m, (m < L.nodes.1 ∨ L.nodes.1 + L.nodes.2 ≤ m) →
          r'.value sim.pl m = r.value sim.pl m) ∧
        ∃ X ws, r'.publics = r.publics ++ X ∧ loopWalk sim.env f q e L L.nodes.1 = .ok ws ∧
          Listed spec ws X

/-- G's block of scope `sc` in frame `q` at fuel `f`: where the run agrees before the block, every
state the scope's loop carries is good, and the counters below `sc` stand as frame `q` gives them,
it takes a fixed list of choices and agrees past the block, its counters at frame `q + 1`, every
value outside the block and every other counter kept, the publics grown by its publishes as
`walk` lists them. -/
def BlockSpec (spec : PublishSpec) (f : ℕ) (sc : Option ℕ) (q : ℕ) (it : Iteration) : Prop :=
  ∀ r, sim.Agrees r sc q (sim.lo sc - sim.env.base.nodes) → sim.Typed r → sim.Sized r →
    (∀ x ∈ sim.statesOf sc, sim.lo sc ≤ x.node → sim.GoodAt r q x.node) →
    (∀ e L, sim.loops[e]? = some L → parentOf sim.env.table sim.env.base e = sc →
      ∀ d, (d = e ∨ sim.Below (some e) d) → sim.Reached d →
        (r.runs[sim.env.base.loops + d]?).getD 0 =
          runsAt sim.env d (firstFrames sim.env sc q d)) →
    sim.env.base.loops + sim.loops.length ≤ r.runs.size →
    ∃ cs r', (∀ rest, Graph.block f sim.scope it.inside (sim.owner sc) (sim.lo sc)
        (sim.hi sc) { r with hints := cs ++ rest } = some { r' with hints := rest }) ∧
      sim.Agrees r' sc q (sim.hi sc - sim.env.base.nodes) ∧ sim.Typed r' ∧ sim.Sized r' ∧
      (∀ e L, sim.loops[e]? = some L → parentOf sim.env.table sim.env.base e = sc →
        ∀ d, (d = e ∨ sim.Below (some e) d) → sim.Reached d →
          (r'.runs[sim.env.base.loops + d]?).getD 0 =
            runsAt sim.env d (firstFrames sim.env sc (q + 1) d)) ∧
      (∀ l, (∀ d, l = sim.env.base.loops + d → ¬ sim.Below sc d) →
        r'.runs[l]? = r.runs[l]?) ∧
      r'.runs.size = r.runs.size ∧
      (∀ m, (m < sim.lo sc ∨ sim.hi sc ≤ m) → r'.value sim.pl m = r.value sim.pl m) ∧
      ∃ X ws, r'.publics = r.publics ++ X ∧
        walk sim.env f sc q (sim.lo sc) (sim.hi sc) = .ok ws ∧ Listed spec ws X

/-- Node `m`, G's numbering, keeps a value written before the fold of scope `sc`'s block reached
its first `i` nodes: a state of the scope's loop, or a result of a call already due. -/
def KeptBy (sc : Option ℕ) (i m : ℕ) : Prop :=
  (∃ x ∈ sim.statesOf sc, x.node = m) ∨
    ∃ (j : ℕ) (c : Graph.Call), sim.pl.table.calls[j]? = some c ∧ c.owner = sim.owner sc ∧
      0 < i ∧ c.results.1 < sim.lo sc + i ∧ c.results.1 ≤ m ∧ m < c.results.1 + c.results.2

/-- Where the fold of scope `sc`'s block in frame `q`, from run `r₀`, stands after its first `i`
nodes, in state `(r, effects, calls, next)`, `walk`'s fold at fuel `f` beside it: the same
effects pending, a next node that skips the same nodes, and the publishes it lists the publics
appended since `r₀`. -/
structure Folded (spec : PublishSpec) (f : ℕ) (sc : Option ℕ) (q : ℕ) (r₀ : Graph.Run) (i : ℕ)
    (st : Graph.Run × List Graph.Effect × List Graph.Call × ℕ) : Prop where
  ge : sim.lo sc + i ≤ st.2.2.2
  le : st.2.2.2 ≤ sim.hi sc
  jump : sim.lo sc + i < st.2.2.2 → ∃ (e : ℕ) (L : Graph.Loop), sim.loops[e]? = some L ∧
    parentOf sim.env.table sim.env.base e = sc ∧ L.nodes.1 < sim.lo sc + i ∧
    st.2.2.2 = L.nodes.1 + L.nodes.2
  effects : st.2.1 = sim.pendingEffects sc i
  calls : st.2.2.1 = sim.pendingCalls sc i
  agrees : sim.Agrees st.1 sc q (st.2.2.2 - sim.env.base.nodes)
  typed : sim.Typed st.1
  sized : sim.Sized st.1
  runsSize : st.1.runs.size = r₀.runs.size
  kept : ∀ m, st.2.2.2 ≤ m → sim.KeptBy sc i m → sim.GoodAt st.1 q m
  children : ∀ (e : ℕ) (L : Graph.Loop), sim.loops[e]? = some L →
    parentOf sim.env.table sim.env.base e = sc →
    L.nodes.1 < sim.lo sc + i → L.nodes.1 + L.nodes.2 ≤ st.2.2.2
  counted : ∀ (e : ℕ) (L : Graph.Loop), sim.loops[e]? = some L →
    parentOf sim.env.table sim.env.base e = sc → ∀ d, (d = e ∨ sim.Below (some e) d) →
      sim.Reached d → (st.1.runs[sim.env.base.loops + d]?).getD 0 = runsAt sim.env d
        (firstFrames sim.env sc (if L.nodes.1 < sim.lo sc + i then q + 1 else q) d)
  runsOther : ∀ l, (∀ d, l = sim.env.base.loops + d → ¬ sim.Below sc d) →
    st.1.runs[l]? = r₀.runs[l]?
  outside : ∀ m, (m < sim.lo sc ∨ sim.hi sc ≤ m) → st.1.value sim.pl m = r₀.value sim.pl m
  walked : ∃ (ws : List Walk) (nx : ℕ) (X : Array Graph.Value),
    (List.range' (sim.lo sc) i).foldlM (walkStep sim.env f sc q)
      (sim.effectsOf sc, [], sim.lo sc) = .ok (st.2.1, ws, nx) ∧
    nx ≤ st.2.2.2 ∧ (sim.lo sc + i < st.2.2.2 → nx = st.2.2.2) ∧
    Listed spec ws X ∧ st.1.publics = r₀.publics ++ X

variable {sim}

theorem Agrees.mono {r : Graph.Run} {sc : Option ℕ} {q n m : ℕ} (h : sim.Agrees r sc q n)
    (hm : m ≤ n) : sim.Agrees r sc q m :=
  fun k hk => h k (by omega)

/-- A run holding the same values before node `n` agrees where the other does. -/
theorem Agrees.congr {r r' : Graph.Run} {sc : Option ℕ} {q n : ℕ} (h : sim.Agrees r sc q n)
    (he : ∀ k, k < n → r'.value sim.pl (sim.env.base.nodes + k) =
      r.value sim.pl (sim.env.base.nodes + k)) : sim.Agrees r' sc q n := by
  intro k hk p hp hl
  rw [he k hk]
  exact h k hk p hp hl

/-- Writing node `n` or a later one keeps what the run agrees on before `n`. -/
theorem Agrees.write {r : Graph.Run} {sc : Option ℕ} {q n m : ℕ}
    (hnode : sim.pl.node = sim.env.base.nodes) (h : sim.Agrees r sc q n) (hm : n ≤ m)
    (w : Option Graph.Value) :
    sim.Agrees (r.write sim.pl (sim.env.base.nodes + m) w) sc q n := by
  intro k hk p hp hl
  obtain ⟨v, hv, hs, hg⟩ := h k hk p hp hl
  refine ⟨v, ?_, hs, hg⟩
  unfold Graph.Run.write
  rw [hnode]
  simp only [Nat.le_add_right, ↓reduceIte, Nat.add_sub_cancel_left]
  unfold Graph.Run.value at hv ⊢
  rw [hnode] at hv ⊢
  simp only [Nat.le_add_right, ↓reduceIte, Nat.add_sub_cancel_left] at hv ⊢
  rw [Array.getElem?_setIfInBounds]
  split
  · omega
  · exact hv

/-- Writing a node of the block's own scope a value good where it is live extends what the run
agrees on past it. -/
theorem Agrees.step {r : Graph.Run} {sc : Option ℕ} {q n : ℕ}
    (hnode : sim.pl.node = sim.env.base.nodes) (hsize : n < r.values.size)
    (hsc : sim.scopeOf n = sc) (h : sim.Agrees r sc q n) {w : Option Graph.Value}
    (hw : isLive sim.lv.live n q = true →
      ∃ v, w = some v ∧ v.scalar = sim.ty n ∧ sim.good n q v) :
    sim.Agrees (r.write sim.pl (sim.env.base.nodes + n) w) sc q (n + 1) := by
  intro k hk p hp hl
  rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hk) with hk | rfl
  · exact Agrees.write hnode h le_rfl w k hk p hp hl
  · have hq : p = q := by
      unfold locate at hp
      rw [hsc, locate_self] at hp
      exact (Option.some.inj hp).symm
    subst hq
    obtain ⟨v, rfl, hs, hg⟩ := hw hl
    refine ⟨v, ?_, hs, hg⟩
    rw [value_write (by rw [hnode]; omega) (by rw [hnode]; omega)]
    simp

end Sim

section Phases

namespace Sim

/-- What the checker holds of the table that the block simulation reads. -/
structure WF (sim : Sim) : Prop where
  forest : Forest sim.env.table sim.env.base
  node : sim.pl.node = sim.env.base.nodes
  loop : sim.pl.loop = sim.env.base.loops
  table : sim.pl.table = sim.env.table
  scopes : ∀ k, k < sim.env.table.nodes.length →
    sim.scopeOf k = Check.scope sim.env.table (sim.env.base.nodes + k)
  results : ∀ c ∈ sim.env.table.calls, 0 < c.results.2 → ∀ m, c.results.1 ≤ m →
    m < c.results.1 + c.results.2 →
      Check.scope sim.env.table m = c.owner.map (· - sim.env.base.loops)
  callsIn : ∀ c ∈ sim.env.table.calls, sim.env.base.nodes ≤ c.results.1 ∧
    c.results.1 + c.results.2 ≤ sim.env.base.nodes + sim.env.table.nodes.length
  owners : ∀ c ∈ sim.env.table.calls, ∀ l, c.owner = some l →
    sim.env.base.loops ≤ l ∧ l < sim.env.base.loops + sim.env.table.loops.length
  parents : ∀ (e : ℕ) (L : Graph.Loop), sim.env.table.loops[e]? = some L → ∀ p,
    L.parent = some p → sim.env.base.loops ≤ p
  returnedIn : ∀ (k : ℕ) (node : Graph.Node), sim.env.table.nodes[k]? = some node →
    (∃ j, node.op = .returned j) → ∃ c ∈ sim.env.table.calls,
      c.results.1 ≤ sim.env.base.nodes + k ∧ sim.env.base.nodes + k < c.results.1 + c.results.2
  statesIn : ∀ (k : ℕ) (node : Graph.Node), sim.env.table.nodes[k]? = some node →
    node.op = .state → ∃ e L, sim.env.table.loops[e]? = some L ∧
      (∃ x ∈ L.states, x.node = sim.env.base.nodes + k) ∧
      Check.scope sim.env.table (sim.env.base.nodes + k) = some e
  envOf : sim.env = Env.of sim.env.cx sim.env.index sim.env.table sim.env.base sim.env.body
    sim.env.frames
  graph : sim.env.cx.graph = sim.g
  iters : iterations sim.env.cx sim.env.index sim.env.table sim.env.base sim.env.body =
    .ok sim.env.frames
  loopsLen : sim.env.body.loops.length = sim.env.table.loops.length
  loopIndex : ∀ (e : ℕ) (h : e < sim.env.body.loops.length),
    (sim.env.body.loops[e]'h).index = sim.env.base.loops + e
  paths : sim.env.paths = .ok ()
  pathLen : ∀ (e : ℕ) (L : Graph.Loop), sim.env.table.loops[e]? = some L → ∀ p ∈ L.paths,
    p.next.length = L.states.length
  statesNodup : ∀ (e : ℕ) (L : Graph.Loop), sim.env.table.loops[e]? = some L →
    (L.states.map (·.node)).Nodup
  statesRange : ∀ (e : ℕ) (L : Graph.Loop), sim.env.table.loops[e]? = some L →
    ∀ st ∈ L.states, L.nodes.1 ≤ st.node ∧ st.node < L.nodes.1 + L.nodes.2
  loopsIn : ∀ (e : ℕ) (L : Graph.Loop), sim.env.table.loops[e]? = some L →
    sim.env.base.nodes ≤ L.nodes.1 ∧
    L.nodes.1 + L.nodes.2 ≤ sim.env.base.nodes + sim.env.table.nodes.length
  arith : ∀ node ∈ sim.env.table.nodes, arithmetic node.ty = true

variable {sim : Sim}

/-- A node a child loop of scope `sc` runs has a scope other than `sc`. -/
theorem scope_child_ne (wf : sim.WF) {sc : Option ℕ} {e : ℕ} {L : Graph.Loop}
    (hL : sim.loops[e]? = some L) (hpe : parentOf sim.env.table sim.env.base e = sc) {m : ℕ}
    (hm : Runs L m) : Check.scope sim.env.table m ≠ sc := by
  obtain ⟨s, hs, hes⟩ := scope_under wf.forest hL hm
  rw [hs]
  intro h
  subst h
  have hse := wf.forest.earlier e s hpe
  have hsl : s < sim.env.table.loops.length := by
    obtain ⟨S, hS, -, -⟩ := scope_some hs
    exact (List.getElem?_eq_some_iff.mp hS).1
  have := le_of_mem_outward wf.forest.earlier s hsl e hes
  omega

theorem owner_map (sim : Sim) (sc : Option ℕ) :
    (sim.owner sc).map (· - sim.env.base.loops) = sc := by
  cases sc <;> simp [owner]

theorem mem_callsOf {sc : Option ℕ} {c : Graph.Call} (wf : sim.WF) (hc : c ∈ sim.callsOf sc) :
    c ∈ sim.env.table.calls ∧ c.owner = sim.owner sc := by
  unfold callsOf at hc
  rw [List.mem_filter, wf.table] at hc
  exact ⟨hc.1, by simpa using hc.2⟩

/-- A call of scope `sc`'s block returns into nodes of that block. -/
theorem results_within (wf : sim.WF) {sc : Option ℕ} {c : Graph.Call}
    (hc : c ∈ sim.callsOf sc) (hn : 0 < c.results.2) {m : ℕ} (hm1 : c.results.1 ≤ m)
    (hm2 : m < c.results.1 + c.results.2) :
    sim.lo sc ≤ m ∧ m < sim.hi sc ∧ Check.scope sim.env.table m = sc := by
  obtain ⟨hct, hown⟩ := mem_callsOf wf hc
  have hs := wf.results c hct hn m hm1 hm2
  rw [hown, owner_map] at hs
  cases sc with
  | none =>
    have := wf.callsIn c hct
    exact ⟨by simp only [lo]; omega, by simp only [hi]; omega, hs⟩
  | some e =>
    obtain ⟨L, hL, hrun, -⟩ := scope_some hs
    refine ⟨?_, ?_, hs⟩
    · simp only [lo, loops, hL, Option.map_some, Option.getD_some]
      exact hrun.1
    · simp only [hi, loops, hL, Option.map_some, Option.getD_some]
      exact hrun.2

/-- A call of scope `sc`'s block due at node `lo + i` of the fold returns from the fold's next
node on. -/
theorem due_results (wf : sim.WF) {spec : PublishSpec} {f : ℕ} {sc : Option ℕ} {q : ℕ}
    {r₀ : Graph.Run} {i : ℕ} {st : Graph.Run × List Graph.Effect × List Graph.Call × ℕ}
    (hF : sim.Folded spec f sc q r₀ i st)
    {c : Graph.Call} (hc : c ∈ sim.pendingCalls sc i) (hdue : c.results.1 ≤ sim.lo sc + i)
    (hn : 0 < c.results.2) : st.2.2.2 ≤ c.results.1 := by
  unfold pendingCalls at hc
  rw [List.mem_filter] at hc
  obtain ⟨hco, hpend⟩ := hc
  simp only [decide_eq_true_eq] at hpend
  obtain ⟨hlo, -, hsc⟩ := results_within wf hco hn le_rfl (by omega)
  have hfirst : c.results.1 = sim.lo sc + i := by omega
  by_contra hlt
  obtain ⟨e, L, hL, hpe, hstart, hend⟩ := hF.jump (by have := hF.ge; omega)
  exact scope_child_ne wf hL hpe ⟨by omega, by omega⟩ hsc

theorem GoodAt.congr {r r' : Graph.Run} {q m : ℕ} (h : sim.GoodAt r q m)
    (he : r'.value sim.pl m = r.value sim.pl m) : sim.GoodAt r' q m := by
  intro hl
  rw [he]
  exact h hl

/-- What is kept past node `lo + i` comes from a value kept before or a result of a call due at
`lo + i`. -/
theorem keptBy_succ {sc : Option ℕ} {i m : ℕ} (h : sim.KeptBy sc (i + 1) m) :
    sim.KeptBy sc i m ∨ ∃ c ∈ (sim.pendingCalls sc i).filter
      (fun c => decide (c.results.1 ≤ sim.lo sc + i)),
      c.results.1 ≤ m ∧ m < c.results.1 + c.results.2 := by
  rcases h with hst | ⟨j, c, hc, hown, -, hlt, hm1, hm2⟩
  · exact .inl (.inl hst)
  · by_cases hold : 0 < i ∧ c.results.1 < sim.lo sc + i
    · exact .inl (.inr ⟨j, c, hc, hown, hold.1, hold.2, hm1, hm2⟩)
    · refine .inr ⟨c, ?_, hm1, hm2⟩
      rw [List.mem_filter]
      refine ⟨?_, by simp only [decide_eq_true_eq]; omega⟩
      unfold pendingCalls callsOf
      rw [List.mem_filter, List.mem_filter]
      refine ⟨⟨List.mem_of_getElem? hc, by simp [hown]⟩, ?_⟩
      simp only [decide_eq_true_eq]
      omega

/-- The calls due at node `lo + i` of the fold run in turn: they take a fixed list of choices, keep
what the run agrees on, the counters and every value outside the block, and leave every value
kept past node `lo + i` good. -/
theorem calls_due (wf : sim.WF) {spec : PublishSpec} {f : ℕ} {sc : Option ℕ} {q : ℕ}
    {it : Iteration} (hcall : sim.CallStep f sc q it) (hbase : sim.env.base.nodes ≤ sim.lo sc)
    {r₀ : Graph.Run} {i : ℕ} {st : Graph.Run × List Graph.Effect × List Graph.Call × ℕ}
    (hF : sim.Folded spec f sc q r₀ i st) :
    ∃ cs r', (∀ rest, ((sim.pendingCalls sc i).filter
        (fun c => decide (c.results.1 ≤ sim.lo sc + i))).foldlM
        (fun r c => Graph.runCall sim.scope it.inside c
          (fun x1 x2 => Graph.callWith sim.g.placed c.table x1
            (Graph.runTable f sim.g sim.g.placed) x2) r)
        { st.1 with hints := cs ++ rest } = some { r' with hints := rest }) ∧
      sim.Agrees r' sc q (st.2.2.2 - sim.env.base.nodes) ∧ sim.Typed r' ∧ sim.Sized r' ∧
      r'.runs = st.1.runs ∧
      (∀ m, (m < sim.lo sc ∨ sim.hi sc ≤ m) → r'.value sim.pl m = st.1.value sim.pl m) ∧
      r'.publics = st.1.publics ∧
      (∀ m, st.2.2.2 ≤ m → sim.KeptBy sc (i + 1) m → sim.GoodAt r' q m) := by
  set due := (sim.pendingCalls sc i).filter (fun c => decide (c.results.1 ≤ sim.lo sc + i))
  set next := st.2.2.2
  have hlo : sim.env.base.nodes ≤ next := by
    have := hF.ge
    omega
  let I : ℕ → Graph.Run → Prop := fun j r =>
    sim.Agrees r sc q (next - sim.env.base.nodes) ∧ sim.Typed r ∧ sim.Sized r ∧
      r.runs = st.1.runs ∧
      (∀ m, (m < sim.lo sc ∨ sim.hi sc ≤ m) → r.value sim.pl m = st.1.value sim.pl m) ∧
      r.publics = st.1.publics ∧
      (∀ m, next ≤ m → (sim.KeptBy sc i m ∨ ∃ c ∈ due.take j,
        c.results.1 ≤ m ∧ m < c.results.1 + c.results.2) → sim.GoodAt r q m)
  have hI0 : I 0 st.1 := by
    refine ⟨hF.agrees, hF.typed, hF.sized, rfl, fun _ _ => rfl, rfl, ?_⟩
    intro m hm hk
    rcases hk with hk | ⟨c, hc, -⟩
    · exact hF.kept m hm hk
    · simp at hc
  obtain ⟨cs, r', h⟩ := foldlM_chosen
    (f := fun r c => Graph.runCall sim.scope it.inside c
      (fun x1 x2 => Graph.callWith sim.g.placed c.table x1
        (Graph.runTable f sim.g sim.g.placed) x2) r)
    (fun (r : Graph.Run) hs => { r with hints := hs }) I due 0
    (fun j hj r hr => by
      obtain ⟨ha, ht, hs, hr', ho, hp, hk⟩ := hr
      have hcd : due[j] ∈ due := List.getElem_mem hj
      have hcd' := hcd
      rw [List.mem_filter] at hcd'
      obtain ⟨hpend, hdue⟩ := hcd'
      simp only [decide_eq_true_eq] at hdue
      have hco : due[j] ∈ sim.callsOf sc := by
        unfold pendingCalls at hpend
        exact (List.mem_filter.mp hpend).1
      have hmin : min due[j].results.1 (sim.hi sc) ≤
          sim.env.base.nodes + (next - sim.env.base.nodes) := by
        have := hF.ge
        omega
      obtain ⟨cs, r', hrun, hruns, hpub, htyped, hsized, hother, hgood⟩ :=
        hcall due[j] hco r (next - sim.env.base.nodes) hmin ha ht hs
      refine ⟨cs, r', fun rest => ⟨hrun rest, ?_⟩⟩
      have hbelow : ∀ m, m < next → r'.value sim.pl m = r.value sim.pl m := by
        intro m hm
        apply hother
        by_cases hn : 0 < due[j].results.2
        · left
          have := due_results wf hF hpend hdue hn
          omega
        · omega
      refine ⟨Agrees.congr ha (fun k hk => hbelow _ (by omega)), htyped, hsized,
        hruns.trans hr', ?_, ?_, ?_⟩
      · intro m hm
        rw [← ho m hm]
        apply hother
        by_cases hn : 0 < due[j].results.2
        · obtain ⟨h1, -, -⟩ := results_within wf hco hn (m := due[j].results.1) le_rfl
            (by omega)
          obtain ⟨-, h2, -⟩ := results_within wf hco hn
            (m := due[j].results.1 + due[j].results.2 - 1) (by omega) (by omega)
          omega
        · omega
      · exact hpub.trans hp
      · intro m hm hkm
        by_cases hin : due[j].results.1 ≤ m ∧ m < due[j].results.1 + due[j].results.2
        · exact hgood m hin.1 hin.2
        · refine GoodAt.congr (hk m hm ?_) (hother m (by omega))
          rcases hkm with hkm | ⟨c, hc, hc1, hc2⟩
          · exact .inl hkm
          · right
            rw [Nat.zero_add, List.take_add_one, List.getElem?_eq_getElem hj,
              Option.toList_some, List.mem_append, List.mem_singleton] at hc
            rcases hc with hc | rfl
            · exact ⟨c, by rw [Nat.zero_add]; exact hc, hc1, hc2⟩
            · exact absurd ⟨hc1, hc2⟩ hin) st.1 hI0
  refine ⟨cs, r', fun rest => (h rest).1, ?_⟩
  obtain ⟨ha, ht, hs, hr, ho, hp, hk⟩ := (h []).2
  refine ⟨ha, ht, hs, hr, ho, hp, fun m hm hkb => hk m hm ?_⟩
  rw [Nat.zero_add, List.take_length]
  exact keptBy_succ hkb

/-- Effects of scope `sc`'s block, each reached where the run agrees on its operands, run in
turn and append to the publics alone. -/
theorem runEffect_marks {s : Graph.Scope} {inside : List (ℕ × ℕ)} {r r' : Graph.Run}
    {e : Graph.Effect} (h : Graph.runEffect s inside r e = some r') :
    ∃ b, Graph.marks s.graph inside e.selector = some b := by
  unfold Graph.runEffect at h
  cases hm : Graph.marks s.graph inside e.selector with
  | none =>
    rw [hm] at h
    cases h
  | some b => exact ⟨b, rfl⟩

theorem effects_due {spec : PublishSpec} {sc : Option ℕ} {q : ℕ} {it : Iteration}
    (heff : sim.EffectStep spec sc q it) (hit : sim.env.frames.at sc q = some it)
    (hg : sim.env.cx.graph = sim.g) {n : ℕ} :
    ∀ (es : List Graph.Effect) (r : Graph.Run) (ws : List Walk),
      (∀ e ∈ es, e ∈ sim.effectsOf sc ∧ min e.after (sim.hi sc) ≤ sim.env.base.nodes + n) →
      sim.Agrees r sc q n → sim.Typed r →
      ∃ X ws', es.foldlM (Graph.runEffect sim.scope it.inside) r =
          some { r with publics := r.publics ++ X } ∧
        walkDue sim.env sc q es ws = .ok (ws ++ ws') ∧ Listed spec ws' X
  | [], r, ws, _, _, _ => ⟨#[], [], by simp, by simp [walkDue, pure, Except.pure], .nil⟩
  | e :: es, r, ws, hes, ha, ht => by
    obtain ⟨he, hmin⟩ := hes e (by simp)
    obtain ⟨X, hX, hpub⟩ := heff e he r n hmin ha ht
    have hes' : ∀ e' ∈ es, e' ∈ sim.effectsOf sc ∧
        min e'.after (sim.hi sc) ≤ sim.env.base.nodes + n := fun e' h' => hes e' (by simp [h'])
    obtain ⟨b, hb⟩ := runEffect_marks hX
    rw [show sim.scope.graph = sim.g from rfl] at hb
    have hinside : ((sim.env.frames.at sc q).map (·.inside)).getD [] = it.inside := by
      rw [hit]
      rfl
    have hstep : ∀ c : Bool, walkRuns sim.env sc q e = .ok c →
        walkDue sim.env sc q (e :: es) ws =
          walkDue sim.env sc q es (if c then ws ++ [(e, sc, q)] else ws) := by
      intro c hc
      unfold walkDue
      rw [List.foldlM_cons, hc]
      cases c <;> rfl
    rcases hpub with ⟨hk, hm, hspec⟩ | ⟨hnot, rfl⟩
    · have hruns : walkRuns sim.env sc q e = .ok true := by
        unfold walkRuns
        rw [hinside, hg, hk, hm]
        rfl
      obtain ⟨Y, ws', hY, hw, hl⟩ := effects_due heff hit hg es
        { r with publics := r.publics ++ X } (ws ++ [(e, sc, q)]) hes' ha ht
      refine ⟨X ++ Y, (e, sc, q) :: ws', ?_, ?_, .cons hspec hl⟩
      · rw [List.foldlM_cons, hX]
        simp only [Option.bind_eq_bind, Option.bind_some]
        rw [hY, Array.append_assoc]
      · rw [hstep true hruns]
        simp only [↓reduceIte]
        rw [hw]
        simp
    · have hruns : walkRuns sim.env sc q e = .ok false := by
        unfold walkRuns
        rw [hinside, hg]
        cases hk : e.kind with
        | assert => rfl
        | publish =>
          rw [hb]
          cases b with
          | true => exact absurd ⟨hk, hb⟩ hnot
          | false => rfl
      obtain ⟨Y, ws', hY, hw, hl⟩ := effects_due heff hit hg es
        { r with publics := r.publics ++ #[] } ws hes' ha ht
      refine ⟨Y, ws', ?_, ?_, hl⟩
      · rw [List.foldlM_cons, hX]
        simp only [Option.bind_eq_bind, Option.bind_some]
        rw [hY]
        simp
      · rw [hstep false hruns]
        exact hw

end Sim

end Phases

section Loops

theorem foldl_max_ge {α : Type} (h : α → ℕ) :
    ∀ (l : List α) (init : ℕ), init ≤ l.foldl (fun m x => max m (h x)) init
  | [], _ => le_rfl
  | x :: l, init => (le_max_left init (h x)).trans (foldl_max_ge h l _)

theorem foldl_max_le {α : Type} (h : α → ℕ) {b : ℕ} :
    ∀ (l : List α) (init : ℕ), init ≤ b → (∀ x ∈ l, h x ≤ b) →
      l.foldl (fun m x => max m (h x)) init ≤ b
  | [], _, hi, _ => hi
  | x :: l, init, hi, hl => foldl_max_le h l _ (max_le hi (hl x (by simp)))
      (fun y hy => hl y (by simp [hy]))

theorem le_foldl_max {α : Type} (h : α → ℕ) :
    ∀ (l : List α) (init : ℕ) (x : α), x ∈ l → h x ≤ l.foldl (fun m x => max m (h x)) init
  | [], _, _, hx => by simp at hx
  | y :: l, init, x, hx => by
    rcases List.mem_cons.mp hx with rfl | hx
    · exact (le_max_right init (h x)).trans (foldl_max_ge h l _)
    · exact le_foldl_max h l _ x hx

theorem foldl_max_cases {α : Type} (h : α → ℕ) :
    ∀ (l : List α) (init : ℕ), l.foldl (fun m x => max m (h x)) init = init ∨
      ∃ x ∈ l, l.foldl (fun m x => max m (h x)) init = h x
  | [], _ => .inl rfl
  | y :: l, init => by
    rcases foldl_max_cases h l (max init (h y)) with heq | ⟨x, hx, heq⟩
    · simp only [List.foldl_cons]
      rw [heq]
      rcases le_total init (h y) with hle | hle
      · exact .inr ⟨y, by simp, max_eq_right hle⟩
      · exact .inl (max_eq_left hle)
    · exact .inr ⟨x, by simp [hx], heq⟩

/-- G's `block`'s step over node `n`, as its fold runs it. -/
def blockStep (s : Graph.Scope) (inside : List (ℕ × ℕ)) (owner : Option ℕ) (fuel : ℕ)
    (x : Graph.Run × List Graph.Effect × List Graph.Call × ℕ) (n : ℕ) :
    Option (Graph.Run × List Graph.Effect × List Graph.Call × ℕ) :=
  match x with
  | (r, effects, calls, next) => do
    let call := fun (c : Graph.Call) =>
      Graph.runCall s inside c
        (Graph.callWith s.tables c.table · (Graph.runTable fuel s.graph s.tables) ·)
    let loops := (s.table.table.loops.zipIdx s.table.loop).filter (·.1.parent == owner)
    let (due, calls) := calls.partition (·.results.1 ≤ n)
    let r ← due.foldlM (fun r c => call c r) r
    let (due, effects) := effects.partition (·.after ≤ n)
    let r ← due.foldlM (Graph.runEffect s inside) r
    if n < next then return (r, effects, calls, next)
    let here := loops.filter (·.1.nodes.1 = n)
    let r ← here.foldlM (init := r) fun r (L, l) => do
      if ← Graph.marks s.graph inside L.rows then
        Graph.runLoop s inside l L
          (fun inside => Graph.block fuel s inside (some l) n (n + L.nodes.2)) r
      else pure (r.clear s.table n L.nodes.2)
    let next := here.foldl (fun next (L, _) => max next (n + L.nodes.2)) n
    if next = n then pure ((← Graph.nodeStep s inside r n), effects, calls, n + 1)
    else pure (r, effects, calls, next)

/-- G's `block` is its fold of `blockStep` over its nodes, then the calls and effects left. -/
theorem block_eq (fuel : ℕ) (s : Graph.Scope) (inside : List (ℕ × ℕ)) (owner : Option ℕ)
    (lo hi : ℕ) (r : Graph.Run) :
    Graph.block (fuel + 1) s inside owner lo hi r = (do
      let (r, effects, calls, _) ← (List.range' lo (hi - lo)).foldlM
        (blockStep s inside owner fuel)
        (r, s.table.table.effects.filter (·.owner == owner),
          s.table.table.calls.filter (·.owner == owner), lo)
      let r ← calls.foldlM (fun r c =>
        Graph.runCall s inside c
          (Graph.callWith s.tables c.table · (Graph.runTable fuel s.graph s.tables) ·) r) r
      effects.foldlM (Graph.runEffect s inside) r) := by
  rw [Graph.block]
  rfl

namespace Sim

variable {sim : Sim}

theorem not_mem_parent_chain (hE : Earlier sim.env.table sim.env.base) (e : ℕ) :
    some e ∉ outward sim.env.table sim.env.base sim.env.table.loops.length
      (parentOf sim.env.table sim.env.base e) := by
  cases hp : parentOf sim.env.table sim.env.base e with
  | none => simp [outward]
  | some p =>
    intro h
    have hpe := hE e p hp
    have hpl : p < sim.env.table.loops.length := hpe.trans (parentOf_lt hp)
    have := le_of_mem_outward hE p hpl e h
    omega

theorem mem_of_atOrBelow {e d : ℕ} (h : d = e ∨ sim.Below (some e) d) :
    some e ∈ outward sim.env.table sim.env.base sim.env.table.loops.length (some d) := by
  rcases h with rfl | ⟨-, h, -⟩
  · obtain ⟨tl, htl⟩ := outward_head (table := sim.env.table) (base := sim.env.base)
      sim.env.table.loops.length (some d)
    rw [htl]
    exact List.mem_cons_self
  · exact h

/-- One child of a scope lies on a loop's chain. -/
theorem below_unique (wf : sim.WF) {e₁ e₂ d : ℕ} (hd : d < sim.loops.length)
    (hpar : parentOf sim.env.table sim.env.base e₁ = parentOf sim.env.table sim.env.base e₂)
    (h₁ : d = e₁ ∨ sim.Below (some e₁) d) (h₂ : d = e₂ ∨ sim.Below (some e₂) d) :
    e₁ = e₂ := by
  have hE := wf.forest.earlier
  have m₁ := mem_of_atOrBelow h₁
  have m₂ := mem_of_atOrBelow h₂
  by_contra hne
  have side : ∀ {a b : ℕ}, parentOf sim.env.table sim.env.base a =
      parentOf sim.env.table sim.env.base b → a ≠ b →
      some a ∈ outward sim.env.table sim.env.base sim.env.table.loops.length (some d) →
      some b ∈ outward sim.env.table sim.env.base sim.env.table.loops.length (some d) →
        b < a := by
    intro a b hab hne' ma mb
    obtain ⟨pre, hD, hpre⟩ := mem_outward (F := sim.env.table.loops.length) hE d hd mb
    have hbl : b < sim.env.table.loops.length := by
      have := le_of_mem_outward (F := sim.env.table.loops.length) hE d hd b mb
      have hd' : d < sim.env.table.loops.length := hd
      omega
    rw [hD, outward_some hE hbl, hab.symm, List.mem_append, List.mem_cons] at ma
    rcases ma with ma | ma | ma
    · obtain ⟨j, hj, hbj⟩ := hpre _ ma
      simp only [Option.some.injEq] at hj
      omega
    · exact absurd (Option.some.inj ma) hne'
    · exact absurd ma (not_mem_parent_chain hE a)
  have := side hpar hne m₁ m₂
  have := side hpar.symm (Ne.symm hne) m₂ m₁
  omega

/-- The loops G's block runs at node `n` of scope `sc`: its children starting there, in
order. -/
def here (sim : Sim) (sc : Option ℕ) (n : ℕ) : List (Graph.Loop × ℕ) :=
  ((sim.pl.table.loops.zipIdx sim.pl.loop).filter (·.1.parent == sim.owner sc)).filter
    (·.1.nodes.1 = n)

theorem mem_here (wf : sim.WF) {sc : Option ℕ} {n : ℕ} {x : Graph.Loop × ℕ}
    (hx : x ∈ sim.here sc n) :
    ∃ e, x.2 = sim.env.base.loops + e ∧ sim.loops[e]? = some x.1 ∧
      parentOf sim.env.table sim.env.base e = sc ∧ x.1.nodes.1 = n := by
  unfold here at hx
  rw [List.mem_filter, List.mem_filter] at hx
  obtain ⟨⟨hz, hpar⟩, hstart⟩ := hx
  obtain ⟨L, i⟩ := x
  obtain ⟨h1, h2, h3⟩ := List.mem_zipIdx hz
  have h4 : sim.pl.table.loops[i - sim.pl.loop]? = some L := by
    rw [h3]
    exact List.getElem?_eq_getElem _
  simp only [wf.loop, wf.table] at h1 h2 h4
  refine ⟨i - sim.env.base.loops, by simp only; omega, h4, ?_, by simpa using hstart⟩
  simp only at hpar
  unfold parentOf
  rw [h4, Option.bind_some]
  simp only [beq_iff_eq] at hpar
  rw [hpar, owner_map]

theorem here_nodup (sim : Sim) (sc : Option ℕ) (n : ℕ) :
    ((sim.here sc n).map (·.2)).Nodup := by
  unfold here
  refine List.Sublist.nodup ((List.filter_sublist.trans List.filter_sublist).map _) ?_
  rw [List.zipIdx_map_snd]
  exact List.nodup_range'

/-- A child of scope `sc` is among the loops `here` gives at its first node. -/
theorem mem_here_of (wf : sim.WF) {sc : Option ℕ} {e : ℕ} {L : Graph.Loop}
    (hL : sim.loops[e]? = some L) (hpe : parentOf sim.env.table sim.env.base e = sc) :
    (L, sim.env.base.loops + e) ∈ sim.here sc L.nodes.1 := by
  unfold here
  rw [List.mem_filter, List.mem_filter]
  refine ⟨⟨?_, ?_⟩, by simp⟩
  · rw [wf.loop, wf.table, List.mem_iff_getElem?]
    refine ⟨e, ?_⟩
    rw [List.getElem?_zipIdx]
    have : sim.env.table.loops[e]? = some L := hL
    simp [this]
  · unfold parentOf at hpe
    have : sim.env.table.loops[e]? = some L := hL
    rw [this, Option.bind_some] at hpe
    simp only [beq_iff_eq]
    rw [← hpe]
    cases hp : L.parent with
    | none => rfl
    | some p =>
      have := wf.parents e L this p hp
      simp only [owner, Option.map_some, Option.some.injEq]
      omega

/-- A node of scope `sc`'s block that no child of `sc` runs sits in `sc` itself. -/
theorem scope_own (wf : sim.WF) {sc : Option ℕ} {m : ℕ} (hlo : sim.lo sc ≤ m)
    (hhi : m < sim.hi sc)
    (hno : ∀ e L, sim.loops[e]? = some L → parentOf sim.env.table sim.env.base e = sc →
      ¬ Runs L m) : Check.scope sim.env.table m = sc := by
  have hE := wf.forest.earlier
  cases hs : Check.scope sim.env.table m with
  | none =>
    cases sc with
    | none => rfl
    | some e =>
      exfalso
      cases hL : sim.loops[e]? with
      | none => simp [lo, hi, hL] at hlo hhi
      | some L =>
        simp only [lo, hi, hL, Option.map_some, Option.getD_some] at hlo hhi
        exact scope_none hs e L hL ⟨hlo, hhi⟩
  | some s =>
    obtain ⟨S, hS, hSm, hmax⟩ := scope_some hs
    have hsl : s < sim.env.table.loops.length := (List.getElem?_eq_some_iff.mp hS).1
    cases sc with
    | none =>
      exfalso
      obtain ⟨c, hc, hcx⟩ := child_on_chain wf.forest s hsl none
        (none_mem_outward hE s hsl) (by simp)
      obtain ⟨C, hC, hCm⟩ := runs_chain wf.forest s hsl S hS m hSm c hc
      exact hno c C hC hcx hCm
    | some e =>
      cases hL : sim.loops[e]? with
      | none => simp [lo, hi, hL] at hlo hhi
      | some L =>
        simp only [lo, hi, hL, Option.map_some, Option.getD_some] at hlo hhi
        have hes := hmax e L hL ⟨hlo, hhi⟩
        rcases Nat.lt_or_eq_of_le hes with hlt | rfl
        · exfalso
          have hmem := runs_comparable wf.forest le_rfl s hsl e hlt L S hL hS ⟨hlo, hhi⟩ hSm
          obtain ⟨c, hc, hcx⟩ := child_on_chain wf.forest s hsl (some e) hmem
            (by simp; omega)
          obtain ⟨C, hC, hCm⟩ := runs_chain wf.forest s hsl S hS m hSm c hc
          exact hno c C hC hcx hCm
        · rfl

/-- No child of a scope starts strictly inside another's nodes. -/
theorem start_not_inside (wf : sim.WF) {e₁ e₂ : ℕ} {L₁ L₂ : Graph.Loop}
    (h₁ : sim.loops[e₁]? = some L₁) (h₂ : sim.loops[e₂]? = some L₂)
    (hpar : parentOf sim.env.table sim.env.base e₁ = parentOf sim.env.table sim.env.base e₂)
    (hlt : L₂.nodes.1 < L₁.nodes.1) (hin : L₁.nodes.1 < L₂.nodes.1 + L₂.nodes.2) : False := by
  rcases Nat.lt_trichotomy e₁ e₂ with h | rfl | h
  · rcases wf.forest.apart e₁ e₂ h hpar L₁ L₂ h₁ h₂ with h' | h' <;> omega
  · rw [h₁] at h₂
    cases h₂
    omega
  · rcases wf.forest.apart e₂ e₁ h hpar.symm L₂ L₁ h₂ h₁ with h' | h' <;> omega

/-- G's block's step over a loop starting at node `n` of a block, in frame `it`, at fuel
`f`. -/
def hereStep (sim : Sim) (f : ℕ) (it : Iteration) (n : ℕ) (r : Graph.Run) :
    Graph.Loop × ℕ → Option Graph.Run
  | (L, l) => do
    let m ← Graph.marks sim.g it.inside L.rows
    if m = true then
      Graph.runLoop sim.scope it.inside l L
        (fun inside => Graph.block f sim.scope inside (some l) n (n + L.nodes.2)) r
    else pure (r.clear sim.pl n L.nodes.2)

/-- The loops starting at node `n` of scope `sc`'s block run in turn: they take a fixed list of
choices and agree past every one of them, each at frame `q + 1` of its counters, every other
counter and every value outside them kept, the publics grown by each loop's publishes in turn. -/
theorem loops_here (wf : sim.WF) {spec : PublishSpec} {f : ℕ} {sc : Option ℕ} {q : ℕ}
    {it : Iteration} (hloop : sim.LoopStep spec f sc q it) {n : ℕ} (hn : n < sim.hi sc)
    (hbase : sim.env.base.nodes ≤ n) :
    ∀ (hs : List (Graph.Loop × ℕ)) (nx : ℕ) (r : Graph.Run),
      (∀ x ∈ hs, ∃ e, x.2 = sim.env.base.loops + e ∧ sim.loops[e]? = some x.1 ∧
        parentOf sim.env.table sim.env.base e = sc ∧ x.1.nodes.1 = n) →
      (hs.map (·.2)).Nodup → n ≤ nx →
      sim.Agrees r sc q (nx - sim.env.base.nodes) → sim.Typed r → sim.Sized r →
      (∀ x ∈ hs, ∀ e, x.2 = sim.env.base.loops + e → ∀ d, (d = e ∨ sim.Below (some e) d) →
        sim.Reached d → (r.runs[sim.env.base.loops + d]?).getD 0 =
          runsAt sim.env d (firstFrames sim.env sc q d)) →
      sim.env.base.loops + sim.loops.length ≤ r.runs.size →
      ∃ cs r', (∀ rest, hs.foldlM (sim.hereStep f it n) { r with hints := cs ++ rest } =
          some { r' with hints := rest }) ∧
        sim.Agrees r' sc q
          (hs.foldl (fun m x => max m (n + x.1.nodes.2)) nx - sim.env.base.nodes) ∧
        sim.Typed r' ∧ sim.Sized r' ∧
        (∀ x ∈ hs, ∀ e, x.2 = sim.env.base.loops + e → ∀ d, (d = e ∨ sim.Below (some e) d) →
          sim.Reached d → (r'.runs[sim.env.base.loops + d]?).getD 0 =
            runsAt sim.env d (firstFrames sim.env sc (q + 1) d)) ∧
        (∀ l, (∀ x ∈ hs, ∀ e, x.2 = sim.env.base.loops + e → ∀ d,
          l = sim.env.base.loops + d → ¬ (d = e ∨ sim.Below (some e) d)) →
          r'.runs[l]? = r.runs[l]?) ∧
        r'.runs.size = r.runs.size ∧
        (∀ m, (m < n ∨ hs.foldl (fun m x => max m (n + x.1.nodes.2)) nx ≤ m) →
          r'.value sim.pl m = r.value sim.pl m) ∧
        ∃ X ws, r'.publics = r.publics ++ X ∧
          (hs.map fun y => (y.1, y.2 - sim.env.base.loops)).foldlM
            (fun out y => (out ++ ·) <$> loopWalk sim.env f q y.2 y.1 n) [] = .ok ws ∧
          Listed spec ws X
  | [], nx, r, _, _, _, ha, ht, hs, _, _ => ⟨[], r, fun rest => by simp, ha, ht, hs,
      fun _ h => by simp at h, fun _ _ => rfl, rfl, fun _ _ => rfl,
      ⟨#[], [], by simp, by simp [pure, Except.pure], .nil⟩⟩
  | x :: tl, nx, r, hxs, hnd, hnx, ha, ht, hs, hc, hbig => by
    obtain ⟨e, hxe, hL, hpe, hstart⟩ := hxs x (by simp)
    obtain ⟨L, l⟩ := x
    simp only at hxe hL hstart
    subst hxe
    have hreach : sim.Reached e := ⟨L, hL, by rw [hpe]; omega⟩
    obtain ⟨cs1, r1, hrun1, ha1, ht1, hs1, hc1, hro1, hrs1, hv1, hp1⟩ :=
      hloop e L hL hpe hreach r (ha.mono (by omega)) ht hs
        (hc (L, sim.env.base.loops + e) (by simp) e rfl) hbig
    have hdisj : ∀ y ∈ tl, ∀ e', y.2 = sim.env.base.loops + e' → ∀ d,
        (d = e' ∨ sim.Below (some e') d) → ¬ (d = e ∨ sim.Below (some e) d) := by
      intro y hy e' hye' d hd' hd
      obtain ⟨e'', hye'', hL'', hpe'', -⟩ := hxs y (by simp [hy])
      have he'e'' : e' = e'' := by omega
      subst he'e''
      have hdl : d < sim.loops.length := by
        rcases hd' with rfl | ⟨hdl, -, -⟩
        · exact (List.getElem?_eq_some_iff.mp hL'').1
        · exact hdl
      have := below_unique wf hdl (hpe''.trans hpe.symm) hd' hd
      subst this
      rw [List.map_cons, List.nodup_cons] at hnd
      exact hnd.1 (List.mem_map.mpr ⟨y, hy, hye'⟩)
    have hgrow := foldl_max_ge (fun x : Graph.Loop × ℕ => n + x.1.nodes.2) tl
      (max nx (n + L.nodes.2))
    obtain ⟨cs2, r2, hrun2, ha2, ht2, hs2, hc2, hro2, hrs2, hv2, hp2⟩ :=
      loops_here wf hloop hn hbase tl (max nx (n + L.nodes.2)) r1
        (fun y hy => hxs y (by simp [hy]))
        (by rw [List.map_cons, List.nodup_cons] at hnd; exact hnd.2)
        (by omega)
        (fun k hk p hp hl => by
          by_cases hkl : sim.env.base.nodes + k < n + L.nodes.2
          · exact ha1 k (by omega) p hp hl
          · rw [hv1 _ (by omega)]
            exact ha k (by omega) p hp hl)
        ht1 hs1
        (fun y hy e' hye' d hd' hreachd => by
          rw [hro1 (sim.env.base.loops + d) (fun d' hdd' => by
            have : d' = d := by omega
            subst this
            exact hdisj y hy e' hye' d' hd')]
          exact hc y (by simp [hy]) e' hye' d hd' hreachd)
        (by rw [hrs1]; exact hbig)
    refine ⟨cs1 ++ cs2, r2, fun rest => ?_, ha2, ht2, hs2, ?_, ?_, hrs2.trans hrs1, ?_, ?_⟩
    · rw [List.append_assoc, List.foldlM_cons]
      have h1 : sim.hereStep f it n { r with hints := cs1 ++ (cs2 ++ rest) }
          (L, sim.env.base.loops + e) = some { r1 with hints := cs2 ++ rest } := by
        subst hstart
        exact hrun1 (cs2 ++ rest)
      rw [h1]
      exact hrun2 rest
    · intro y hy e' hye' d hd' hreachd
      rcases List.mem_cons.mp hy with rfl | hy
      · have : e' = e := by simp only at hye'; omega
        subst this
        rw [hro2 _ (fun y' hy' e'' hye'' d' hdd' => by
          have : d' = d := by omega
          subst this
          intro hd''
          exact hdisj y' hy' e'' hye'' d' hd'' hd')]
        exact hc1 d hd' hreachd
      · exact hc2 y hy e' hye' d hd' hreachd
    · intro l hl
      rw [hro2 l (fun y hy => hl y (by simp [hy])),
        hro1 l (fun d hd => hl (L, sim.env.base.loops + e) (by simp) e rfl d hd)]
    · intro m hm
      simp only [List.foldl_cons] at hm
      rw [hv2 m hm, hv1 m (by omega)]
    · obtain ⟨X, ws₁, hX, hw₁, hl₁⟩ := hp1
      obtain ⟨Y, ws₂, hY, hw₂, hl₂⟩ := hp2
      refine ⟨X ++ Y, ws₁ ++ ws₂, by rw [hY, hX, Array.append_assoc], ?_, hl₁.append hl₂⟩
      rw [List.map_cons, List.foldlM_cons]
      simp only [Nat.add_sub_cancel_left]
      rw [hstart] at hw₁
      rw [hw₁]
      show List.foldlM _ ([] ++ ws₁) _ = _
      rw [List.nil_append, foldlM_append, hw₂]
      rfl

end Sim

end Loops

section Step

/-- An effect never reads the choices left: running it with others in their place gives the same
run with those others. -/
theorem runEffect_hints (s : Graph.Scope) (inside : List (ℕ × ℕ)) (r : Graph.Run)
    (e : Graph.Effect) (H : List Graph.Value) :
    Graph.runEffect s inside { r with hints := H } e =
      (Graph.runEffect s inside r e).map fun r' => { r' with hints := H } := by
  have hv : Graph.argValue s.graph.consts s.table { r with hints := H } =
      Graph.argValue s.graph.consts s.table r := rfl
  unfold Graph.runEffect
  rw [hv]
  cases Graph.marks s.graph inside e.selector with
  | none => rfl
  | some m =>
    cases m with
    | false => simp
    | true =>
      simp only [Option.bind_eq_bind, Option.bind_some, Bool.not_true, Bool.false_eq_true,
        ↓reduceIte]
      cases e.args.mapM (Graph.argValue s.graph.consts s.table r) with
      | none => rfl
      | some vs =>
        simp only [Option.bind_some]
        cases e.kind <;> split <;> simp_all

theorem effects_hints (s : Graph.Scope) (inside : List (ℕ × ℕ)) (H : List Graph.Value) :
    ∀ (es : List Graph.Effect) (r : Graph.Run),
      es.foldlM (Graph.runEffect s inside) { r with hints := H } =
        (es.foldlM (Graph.runEffect s inside) r).map fun r' => { r' with hints := H }
  | [], r => rfl
  | e :: es, r => by
    rw [List.foldlM_cons, List.foldlM_cons, runEffect_hints]
    cases Graph.runEffect s inside r e with
    | none => rfl
    | some r' =>
      simp only [Option.map_some, Option.bind_eq_bind, Option.bind_some]
      exact effects_hints s inside H es r'

namespace Sim

variable {sim : Sim}

theorem hi_le_table (wf : sim.WF) (sc : Option ℕ) :
    sim.hi sc ≤ sim.env.base.nodes + sim.env.table.nodes.length := by
  cases sc with
  | none => exact le_rfl
  | some e =>
    cases hL : sim.loops[e]? with
    | none => simp [hi, hL]
    | some L =>
      simp only [hi, hL, Option.map_some, Option.getD_some]
      exact (wf.loopsIn e L hL).2

/-- A child of scope `sc` runs inside `sc`'s block. -/
theorem child_within (wf : sim.WF) {sc : Option ℕ} {e : ℕ} {L : Graph.Loop}
    (hL : sim.loops[e]? = some L) (hpe : parentOf sim.env.table sim.env.base e = sc) :
    sim.lo sc ≤ L.nodes.1 ∧ L.nodes.1 + L.nodes.2 ≤ sim.hi sc := by
  cases sc with
  | none =>
    have := wf.loopsIn e L hL
    exact ⟨this.1, this.2⟩
  | some p =>
    have hpl : p < sim.env.table.loops.length :=
      (wf.forest.earlier e p hpe).trans (parentOf_lt hpe)
    obtain ⟨P, hP⟩ : ∃ P, sim.env.table.loops[p]? = some P :=
      ⟨_, List.getElem?_eq_getElem hpl⟩
    obtain ⟨h1, h2⟩ := wf.forest.within e p hpe L P hL hP
    have hP' : sim.loops[p]? = some P := hP
    simp only [lo, hi, hP', Option.map_some, Option.getD_some]
    exact ⟨h1, h2⟩

/-- A loop at or below a child of scope `sc` is below `sc`. -/
theorem below_of_child (wf : sim.WF) {sc : Option ℕ} {e d : ℕ}
    (hpe : parentOf sim.env.table sim.env.base e = sc) (hd : d < sim.loops.length)
    (h : d = e ∨ sim.Below (some e) d) : sim.Below sc d := by
  have hE := wf.forest.earlier
  have hdl : d < sim.env.table.loops.length := hd
  have hm := mem_of_atOrBelow h
  obtain ⟨pre, hD, hpre⟩ := mem_outward (F := sim.env.table.loops.length) hE d hdl hm
  have hel : e < sim.env.table.loops.length := by
    have := le_of_mem_outward (F := sim.env.table.loops.length) hE d hdl e hm
    omega
  refine ⟨hd, ?_, ?_⟩
  · show sc ∈ outward sim.env.table sim.env.base sim.env.table.loops.length (some d)
    rw [hD, outward_some hE hel, hpe]
    obtain ⟨tl, htl⟩ := outward_head (table := sim.env.table) (base := sim.env.base)
      sim.env.table.loops.length sc
    rw [htl]
    simp
  · intro hsd
    subst hsd
    rcases h with rfl | ⟨-, -, hne⟩
    · have := hE d d hpe
      omega
    · have := hE e d hpe
      have := le_of_mem_outward (F := sim.env.table.loops.length) hE d hdl e hm
      omega

theorem write_runs (r : Graph.Run) (p : Graph.Placed) (n : ℕ) (v : Option Graph.Value) :
    (r.write p n v).runs = r.runs := by
  unfold Graph.Run.write
  split <;> rfl

theorem write_publics (r : Graph.Run) (p : Graph.Placed) (n : ℕ) (v : Option Graph.Value) :
    (r.write p n v).publics = r.publics := by
  unfold Graph.Run.write
  split <;> rfl

theorem write_size (r : Graph.Run) (p : Graph.Placed) (n : ℕ) (v : Option Graph.Value) :
    (r.write p n v).values.size = r.values.size := by
  unfold Graph.Run.write
  split <;> simp

theorem partition_calls (sim : Sim) (sc : Option ℕ) (i : ℕ) :
    (sim.pendingCalls sc i).partition (fun c => decide (c.results.1 ≤ sim.lo sc + i)) =
      ((sim.pendingCalls sc i).filter (fun c => decide (c.results.1 ≤ sim.lo sc + i)),
        sim.pendingCalls sc (i + 1)) :=
  partition_pending _ _ _ _

theorem partition_effects (sim : Sim) (sc : Option ℕ) (i : ℕ) :
    (sim.pendingEffects sc i).partition (fun e => decide (e.after ≤ sim.lo sc + i)) =
      ((sim.pendingEffects sc i).filter (fun e => decide (e.after ≤ sim.lo sc + i)),
        sim.pendingEffects sc (i + 1)) :=
  partition_pending _ _ _ _

/-- `walk`'s step at a node inside a child it walked already: the effects due listed, nothing
else. -/
theorem walkStep_skip {env : Env} {fuel : ℕ} {owner : Option ℕ} {q n nx : ℕ}
    {es : List Graph.Effect} {ws ws' : List Walk}
    (hw : walkDue env owner q (es.partition (·.after ≤ n)).1 ws = .ok (ws ++ ws'))
    (hlt : n < nx) :
    walkStep env fuel owner q (es, ws, nx) n =
      .ok ((es.partition (·.after ≤ n)).2, ws ++ ws', nx) := by
  unfold walkStep
  simp only [hw, hlt, ↓reduceIte]
  rfl

/-- `walk`'s step at a node no child holds: the effects due listed, then each loop starting
there. -/
theorem walkStep_run {env : Env} {fuel : ℕ} {owner : Option ℕ} {q n nx : ℕ}
    {es : List Graph.Effect} {ws ws' ws'' : List Walk}
    (hw : walkDue env owner q (es.partition (·.after ≤ n)).1 ws = .ok (ws ++ ws'))
    (hge : ¬ n < nx)
    (hh : (env.table.loops.zipIdx.filter fun (y : Graph.Loop × ℕ) =>
        y.1.parent == owner.map (· + env.base.loops) && y.1.nodes.1 == n).foldlM
      (fun (out : List Walk) (y : Graph.Loop × ℕ) => (out ++ ·) <$> loopWalk env fuel q y.2 y.1 n)
      [] = .ok ws'') :
    walkStep env fuel owner q (es, ws, nx) n =
      .ok ((es.partition (·.after ≤ n)).2, ws ++ ws' ++ ws'',
        (env.table.loops.zipIdx.filter fun (y : Graph.Loop × ℕ) =>
          y.1.parent == owner.map (· + env.base.loops) && y.1.nodes.1 == n).foldl
          (fun next (y : Graph.Loop × ℕ) => max next (n + y.1.nodes.2)) n) := by
  unfold walkStep
  simp only [hw, hge, ↓reduceIte]
  show (do
    let out ← (env.table.loops.zipIdx.filter fun (y : Graph.Loop × ℕ) =>
        y.1.parent == owner.map (· + env.base.loops) && y.1.nodes.1 == n).foldlM
      (fun (out : List Walk) (y : Graph.Loop × ℕ) => (out ++ ·) <$> loopWalk env fuel q y.2 y.1 n)
      (ws ++ ws')
    pure _) = _
  rw [foldlM_append, hh]
  rfl

/-- `walk`'s fold one node further. -/
theorem walkFold_succ {env : Env} {fuel : ℕ} {owner : Option ℕ} {q lo i : ℕ}
    {init x x' : List Graph.Effect × List Walk × ℕ}
    (h : (List.range' lo i).foldlM (walkStep env fuel owner q) init = .ok x)
    (h' : walkStep env fuel owner q x (lo + i) = .ok x') :
    (List.range' lo (i + 1)).foldlM (walkStep env fuel owner q) init = .ok x' := by
  rw [List.range'_concat, List.foldlM_append, h, Nat.one_mul]
  show List.foldlM (walkStep env fuel owner q) x [lo + i] = _
  rw [List.foldlM_cons, h']
  rfl

theorem zipIdx_filter_local {α : Type} (p : α → Bool) :
    ∀ (l : List α) (k j : ℕ), (((l.zipIdx (k + j)).filter fun y => p y.1).map
        fun y => (y.1, y.2 - k)) = (l.zipIdx j).filter fun y => p y.1
  | [], _, _ => rfl
  | a :: l, k, j => by
    have ih := zipIdx_filter_local p l k (j + 1)
    simp only [List.zipIdx_cons, List.filter_cons]
    rw [show k + j + 1 = k + (j + 1) by omega]
    split <;> simp [ih]

/-- The loops G's block runs at node `n` of scope `sc`, by their indices among the table's. -/
theorem here_local (wf : sim.WF) (sc : Option ℕ) (n : ℕ) :
    (sim.here sc n).map (fun y => (y.1, y.2 - sim.env.base.loops)) =
      sim.env.table.loops.zipIdx.filter fun y =>
        y.1.parent == sc.map (· + sim.env.base.loops) && y.1.nodes.1 == n := by
  unfold here
  rw [wf.table, wf.loop, List.filter_filter]
  have := zipIdx_filter_local (fun L : Graph.Loop =>
    L.parent == sc.map (· + sim.env.base.loops) && L.nodes.1 == n)
    sim.env.table.loops sim.env.base.loops 0
  rw [Nat.add_zero] at this
  rw [← this]
  congr 2
  funext y
  simp only [owner, Bool.and_comm]
  rfl

/-- One step of the fold of scope `sc`'s block in frame `q`, from where it stands after its first
`i` nodes: the calls and effects due run, then the node is skipped inside a child already run,
or the loops starting at it run, then the node itself where no loop holds it. The step takes a
fixed list of choices and the fold stands after `i + 1` nodes. -/
theorem block_step (wf : sim.WF) {spec : PublishSpec} {f : ℕ} {sc : Option ℕ} {q : ℕ}
    {it : Iteration} (hit : sim.env.frames.at sc q = some it)
    (hnode : sim.NodeStep) (heff : sim.EffectStep spec sc q it)
    (hcall : sim.CallStep f sc q it) (hloop : sim.LoopStep spec f sc q it)
    (hbase : sim.env.base.nodes ≤ sim.lo sc)
    {r₀ : Graph.Run} (hbig : sim.env.base.loops + sim.loops.length ≤ r₀.runs.size)
    {i : ℕ} (hi : sim.lo sc + i < sim.hi sc)
    {st : Graph.Run × List Graph.Effect × List Graph.Call × ℕ}
    (hF : sim.Folded spec f sc q r₀ i st) :
    ∃ cs st', (∀ rest, blockStep sim.scope it.inside (sim.owner sc) f
        ({ st.1 with hints := cs ++ rest }, st.2) (sim.lo sc + i) =
        some ({ st'.1 with hints := rest }, st'.2)) ∧
      sim.Folded spec f sc q r₀ (i + 1) st' := by
  obtain ⟨cs1, r1, hrun1, ha1, ht1, hs1, hruns1, hout1, hpub1, hkept1⟩ :=
    calls_due wf hcall hbase hF
  obtain ⟨ws, nxw, X0, hfoldW, hnxw1, hnxw2, hl0, hX0⟩ := hF.walked
  obtain ⟨r, es, cls, next⟩ := st
  have hes : es = sim.pendingEffects sc i := hF.effects
  have hcs : cls = sim.pendingCalls sc i := hF.calls
  simp only at hrun1 ha1 hruns1 hout1 hpub1 hkept1 hfoldW hnxw1 hnxw2 hX0
  have hge : sim.lo sc + i ≤ next := hF.ge
  have hdueE : ∀ e ∈ (sim.pendingEffects sc i).filter
      (fun e => decide (e.after ≤ sim.lo sc + i)),
      e ∈ sim.effectsOf sc ∧
        min e.after (sim.hi sc) ≤ sim.env.base.nodes + (next - sim.env.base.nodes) := by
    intro e he
    rw [List.mem_filter] at he
    obtain ⟨hp, hd⟩ := he
    simp only [decide_eq_true_eq] at hd
    refine ⟨(List.mem_filter.mp hp).1, by omega⟩
  obtain ⟨X2, ws2, hX2, hw2, hl2⟩ := effects_due heff hit wf.graph _ r1 ws hdueE ha1 ht1
  have hdue : walkDue sim.env sc q (es.partition (·.after ≤ sim.lo sc + i)).1 ws =
      .ok (ws ++ ws2) := by
    rw [hes, partition_effects]
    exact hw2
  have hpend : (es.partition (·.after ≤ sim.lo sc + i)).2 = sim.pendingEffects sc (i + 1) := by
    rw [hes, partition_effects]
  have hpre : ∀ rest, blockStep sim.scope it.inside (sim.owner sc) f
      ({ r with hints := cs1 ++ rest }, es, cls, next) (sim.lo sc + i) = (do
        let ra := { r1 with publics := r1.publics ++ X2, hints := rest }
        if sim.lo sc + i < next then
          pure (ra, sim.pendingEffects sc (i + 1), sim.pendingCalls sc (i + 1), next)
        else do
          let rb ← (sim.here sc (sim.lo sc + i)).foldlM (sim.hereStep f it (sim.lo sc + i)) ra
          let nx := (sim.here sc (sim.lo sc + i)).foldl
            (fun m x => max m (sim.lo sc + i + x.1.nodes.2)) (sim.lo sc + i)
          if nx = sim.lo sc + i then do
            let rc ← Graph.nodeStep sim.scope it.inside rb (sim.lo sc + i)
            pure (rc, sim.pendingEffects sc (i + 1), sim.pendingCalls sc (i + 1),
              sim.lo sc + i + 1)
          else pure (rb, sim.pendingEffects sc (i + 1), sim.pendingCalls sc (i + 1), nx)) := by
    intro rest
    unfold blockStep
    simp only [show sim.scope.tables = sim.g.placed from rfl,
      show sim.scope.graph = sim.g from rfl, show sim.scope.table = sim.pl from rfl]
    rw [hcs, hes, partition_calls, partition_effects]
    simp only [Option.bind_eq_bind]
    rw [hrun1 rest, Option.bind_some, effects_hints, hX2, Option.map_some, Option.bind_some]
    rfl
  have hloi : sim.lo sc ≤ sim.lo sc + i := Nat.le_add_right _ _
  have htab := hi_le_table wf sc
  by_cases hskip : sim.lo sc + i < next
  · refine ⟨cs1, ({ r1 with publics := r1.publics ++ X2 }, sim.pendingEffects sc (i + 1),
      sim.pendingCalls sc (i + 1), next), fun rest => ?_, ?_⟩
    · rw [hpre rest]
      simp only [hskip, ↓reduceIte]
      rfl
    obtain ⟨eJ, LJ, hLJ, hpJ, hsJ, heJ⟩ := hF.jump hskip
    simp only at hsJ heJ
    have hnot : ∀ e' L', sim.loops[e']? = some L' →
        parentOf sim.env.table sim.env.base e' = sc → L'.nodes.1 ≠ sim.lo sc + i := by
      intro e' L' hL' hp' heq
      exact start_not_inside wf hL' hLJ (hp'.trans hpJ.symm) (by omega) (by omega)
    refine ⟨by simp only; omega, hF.le, fun h => ?_, rfl, rfl, ha1, ht1, hs1,
      by simp only; rw [hruns1]; exact hF.runsSize, fun m hm hk => hkept1 m hm hk,
      fun e' L' hL' hp' hlt => ?_, fun e' L' hL' hp' d hd hrd => ?_,
      fun l hl => ?_, fun m hm => ?_,
      ⟨ws ++ ws2, next, X0 ++ X2, ?_, le_rfl, fun _ => rfl, hl0.append hl2, ?_⟩⟩
    · exact ⟨eJ, LJ, hLJ, hpJ, by omega, heJ⟩
    · have := hnot e' L' hL' hp'
      exact hF.children e' L' hL' hp' (by omega)
    · have hne := hnot e' L' hL' hp'
      simp only
      rw [hruns1, hF.counted e' L' hL' hp' d hd hrd]
      congr 2
      by_cases hlt : L'.nodes.1 < sim.lo sc + i
      · simp [hlt, show L'.nodes.1 < sim.lo sc + (i + 1) by omega]
      · simp [hlt, show ¬ L'.nodes.1 < sim.lo sc + (i + 1) by omega]
    · simp only
      rw [hruns1]
      exact hF.runsOther l hl
    · show r1.value sim.pl m = r₀.value sim.pl m
      rw [hout1 m hm, hF.outside m hm]
    · refine walkFold_succ hfoldW ?_
      rw [← hpend, ← hnxw2 hskip]
      exact walkStep_skip hdue (by rw [hnxw2 hskip]; exact hskip)
    · show r1.publics ++ X2 = _
      rw [hpub1, hX0, Array.append_assoc]
  · have hnext : next = sim.lo sc + i := by omega
    subst hnext
    have hc0 : ∀ x ∈ sim.here sc (sim.lo sc + i), ∀ e, x.2 = sim.env.base.loops + e → ∀ d,
        (d = e ∨ sim.Below (some e) d) → sim.Reached d →
          (({ r1 with publics := r1.publics ++ X2 } : Graph.Run).runs[sim.env.base.loops + d]?
            ).getD 0 = runsAt sim.env d (firstFrames sim.env sc q d) := by
      intro x hx e hxe d hd hrd
      obtain ⟨e', hxe', hL', hp', hst'⟩ := mem_here wf hx
      have : e' = e := by omega
      subst this
      have := hF.counted e' x.1 hL' hp' d hd hrd
      rw [hst'] at this
      simp only [lt_irrefl, ↓reduceIte] at this
      show (r1.runs[sim.env.base.loops + d]?).getD 0 = _
      rw [hruns1]
      exact this
    obtain ⟨cs3, r3, hrun3, ha3, ht3, hs3, hc3, hro3, hrs3, hv3, hp3⟩ :=
      loops_here wf hloop hi (by omega) (sim.here sc (sim.lo sc + i)) (sim.lo sc + i)
        { r1 with publics := r1.publics ++ X2 } (fun x hx => mem_here wf hx)
        (here_nodup sim sc _) le_rfl ha1 ht1 hs1 hc0
        (by show sim.env.base.loops + sim.loops.length ≤ r1.runs.size
            rw [hruns1, hF.runsSize]
            exact hbig)
    obtain ⟨X3, ws3, hX3, hw3, hl3⟩ := hp3
    have hwrun : walkStep sim.env f sc q (es, ws, nxw) (sim.lo sc + i) =
        .ok (sim.pendingEffects sc (i + 1), ws ++ ws2 ++ ws3,
          (sim.here sc (sim.lo sc + i)).foldl
            (fun m x => max m (sim.lo sc + i + x.1.nodes.2)) (sim.lo sc + i)) := by
      rw [← hpend]
      have hh := hw3
      rw [here_local wf] at hh
      rw [walkStep_run hdue (by omega) hh, ← here_local wf, List.foldl_map]
    have hfold1 := walkFold_succ hfoldW hwrun
    have hFc := hF.counted
    have hFch := hF.children
    have hFro := hF.runsOther
    have hFout := hF.outside
    have hFrs := hF.runsSize
    clear hF hc0
    generalize hn : sim.lo sc + i = n at *
    generalize hnx : (sim.here sc n).foldl (fun m x => max m (n + x.1.nodes.2)) n = nx at *
    have hnxge : n ≤ nx := hnx ▸ foldl_max_ge _ _ _
    have hnxle : nx ≤ sim.hi sc := by
      rw [← hnx]
      refine foldl_max_le _ _ _ (by omega) (fun x hx => ?_)
      obtain ⟨e', -, hL', hp', hst'⟩ := mem_here wf hx
      have := (child_within wf hL' hp').2
      show n + x.1.nodes.2 ≤ sim.hi sc
      omega
    have hend : ∀ e' L', sim.loops[e']? = some L' →
        parentOf sim.env.table sim.env.base e' = sc → L'.nodes.1 < n + 1 →
        L'.nodes.1 + L'.nodes.2 ≤ nx := by
      intro e' L' hL' hp' hlt
      by_cases hst : L'.nodes.1 = n
      · have hmem := mem_here_of wf hL' hp'
        rw [hst] at hmem
        have := le_foldl_max (fun x : Graph.Loop × ℕ => n + x.1.nodes.2) _ n _ hmem
        rw [hnx] at this
        simp only at this
        omega
      · have := hFch e' L' hL' hp' (by omega)
        simp only at this
        omega
    have hcount : ∀ e' L', sim.loops[e']? = some L' →
        parentOf sim.env.table sim.env.base e' = sc → ∀ d, (d = e' ∨ sim.Below (some e') d) →
        sim.Reached d → (r3.runs[sim.env.base.loops + d]?).getD 0 = runsAt sim.env d
          (firstFrames sim.env sc (if L'.nodes.1 < sim.lo sc + (i + 1) then q + 1 else q) d) := by
      intro e' L' hL' hp' d hd hrd
      have hdl : d < sim.loops.length := by
        rcases hd with rfl | ⟨hdl, -, -⟩
        · exact (List.getElem?_eq_some_iff.mp hL').1
        · exact hdl
      by_cases hst : L'.nodes.1 = n
      · have hmem := mem_here_of wf hL' hp'
        rw [hst] at hmem
        rw [hc3 _ hmem e' rfl d hd hrd]
        simp [show L'.nodes.1 < sim.lo sc + (i + 1) by omega]
      · have hro := hro3 (sim.env.base.loops + d) (fun x hx e'' hxe'' d' hdd' hd'' => by
          have : d' = d := by omega
          subst this
          obtain ⟨e3, hxe3, hL3, hp3', hst3⟩ := mem_here wf hx
          have : e3 = e'' := by omega
          subst this
          have := below_unique wf hdl (hp3'.trans hp'.symm) hd'' hd
          subst this
          rw [hL3] at hL'
          cases hL'
          exact hst hst3)
        rw [hro]
        show (r1.runs[sim.env.base.loops + d]?).getD 0 = _
        rw [hruns1, hFc e' L' hL' hp' d hd hrd]
        congr 2
        by_cases hlt : L'.nodes.1 < n
        · simp [hlt, show L'.nodes.1 < sim.lo sc + (i + 1) by omega]
        · simp [hlt, show ¬ L'.nodes.1 < sim.lo sc + (i + 1) by omega]
    have hother : ∀ l, (∀ d, l = sim.env.base.loops + d → ¬ sim.Below sc d) →
        r3.runs[l]? = r₀.runs[l]? := by
      intro l hl
      rw [hro3 l (fun x hx e' hxe' d hld hd => by
        obtain ⟨e3, hxe3, hL3, hp3', -⟩ := mem_here wf hx
        have : e3 = e' := by omega
        subst this
        have hdl : d < sim.loops.length := by
          rcases hd with rfl | ⟨hdl, -, -⟩
          · exact (List.getElem?_eq_some_iff.mp hL3).1
          · exact hdl
        exact hl d hld (below_of_child wf hp3' hdl hd))]
      show r1.runs[l]? = _
      rw [hruns1]
      exact hFro l hl
    have hout : ∀ m, (m < sim.lo sc ∨ sim.hi sc ≤ m) →
        r3.value sim.pl m = r₀.value sim.pl m := by
      intro m hm
      rw [hv3 m (by omega)]
      show r1.value sim.pl m = r₀.value sim.pl m
      rw [hout1 m hm, hFout m hm]
    have hruns3 : r3.runs.size = r₀.runs.size := by
      rw [hrs3]
      show r1.runs.size = _
      rw [hruns1]
      exact hFrs
    have hpub : r3.publics = r₀.publics ++ (X0 ++ X2 ++ X3) := by
      rw [hX3]
      show r1.publics ++ X2 ++ X3 = _
      rw [hpub1, hX0]
      simp [Array.append_assoc]
    by_cases hflat : nx = n
    · subst hflat
      have hk : nx - sim.env.base.nodes < sim.env.table.nodes.length := by omega
      have hkn : sim.env.base.nodes + (nx - sim.env.base.nodes) = nx := by omega
      have hscope : sim.scopeOf (nx - sim.env.base.nodes) = sc := by
        rw [wf.scopes _ hk, hkn]
        refine scope_own wf (by omega) hi (fun e' L' hL' hp' hrun => ?_)
        obtain ⟨h1, h2⟩ := hrun
        have := hend e' L' hL' hp' (by omega)
        omega
      have hkept : sim.Kept (nx - sim.env.base.nodes) →
          sim.GoodAt r3 q (sim.env.base.nodes + (nx - sim.env.base.nodes)) := by
        intro ⟨node, hnode', hop⟩
        rw [hkn]
        refine GoodAt.congr (hkept1 nx le_rfl ?_) (hv3 nx (by omega))
        rcases hop with hop | ⟨j, hop⟩
        · obtain ⟨e, L, hL, ⟨x, hx, hxn⟩, hsc⟩ := wf.statesIn _ node hnode' hop
          rw [hkn] at hxn hsc
          rw [wf.scopes _ hk, hkn] at hscope
          rw [hscope] at hsc
          subst hsc
          refine .inl ⟨x, ?_, hxn⟩
          have hL' : sim.loops[e]? = some L := hL
          simp only [statesOf, hL', Option.map_some, Option.getD_some]
          exact hx
        · obtain ⟨c, hc, hc1, hc2⟩ := wf.returnedIn _ node hnode' ⟨j, hop⟩
          rw [hkn] at hc1 hc2
          have hsr := wf.results c hc (by omega) nx hc1 hc2
          rw [wf.scopes _ hk, hkn] at hscope
          rw [hscope] at hsr
          have hown : c.owner = sim.owner sc := by
            rw [hsr]
            cases ho : c.owner with
            | none => rfl
            | some l =>
              have := (wf.owners c hc l ho).1
              simp only [owner, Option.map_some, Option.some.injEq]
              omega
          obtain ⟨j', hj'⟩ := List.mem_iff_getElem?.mp hc
          refine .inr ⟨j', c, by rw [wf.table]; exact hj', hown, by omega, by omega, hc1, hc2⟩
      obtain ⟨w, cs4, hrun4, hwty, hwgood⟩ := hnode (nx - sim.env.base.nodes) sc q it r3 hk
        hscope hit ha3 ht3 hs3 hkept
      rw [hkn] at hrun4
      refine ⟨cs1 ++ (cs3 ++ cs4), (r3.write sim.pl nx w, sim.pendingEffects sc (i + 1),
        sim.pendingCalls sc (i + 1), nx + 1), fun rest => ?_, ?_⟩
      · rw [List.append_assoc, hpre (cs3 ++ cs4 ++ rest)]
        simp only [lt_irrefl, ↓reduceIte, List.append_assoc]
        rw [Option.bind_eq_bind, hrun3 (cs4 ++ rest), Option.bind_some, hrun4 rest,
          Option.bind_some]
        rfl
      · refine ⟨by simp only; omega, by simp only; omega, fun h => by simp only at h; omega, rfl,
          rfl, ?_, ?_, ?_, ?_, ?_, fun e' L' hL' hp' hlt => ?_, fun e' L' hL' hp' d hd hrd => ?_,
          fun l hl => ?_, fun m hm => ?_,
          ⟨ws ++ ws2 ++ ws3, nx, X0 ++ X2 ++ X3, hfold1, by simp only; omega,
            fun h => by simp only at h; omega, (hl0.append hl2).append hl3, ?_⟩⟩
        · have := Agrees.step wf.node (by rw [hs3]; exact hk) hscope ha3
            (w := w) (fun hl => by
              obtain ⟨v, hv, hg⟩ := hwgood hl
              exact ⟨v, hv, (hwty v hv).1, hg⟩)
          rw [hkn] at this
          simp only
          rw [show nx + 1 - sim.env.base.nodes = nx - sim.env.base.nodes + 1 by omega]
          exact this
        · intro k v hv
          simp only at hv
          rw [value_write (by rw [wf.node]; omega) (by rw [hs3, wf.node]; omega)] at hv
          split at hv
          · rename_i heq
            have := hwty v hv
            rw [show k = nx - sim.env.base.nodes by omega] at *
            exact this
          · exact ht3 k v hv
        · simp only [Sized]
          rw [write_size]
          exact hs3
        · simp only
          rw [write_runs]
          exact hruns3
        · intro m hm hkb
          simp only at hm
          refine GoodAt.congr (GoodAt.congr (hkept1 m (by omega) hkb) (hv3 m (by omega))) ?_
          rw [value_write (by rw [wf.node]; omega) (by rw [hs3, wf.node]; omega)]
          simp only [show m ≠ nx by omega, ↓reduceIte]
        · have := hend e' L' hL' hp' (by omega)
          simp only
          omega
        · simp only
          rw [write_runs]
          exact hcount e' L' hL' hp' d hd hrd
        · simp only
          rw [write_runs]
          exact hother l hl
        · simp only
          rw [value_write (by rw [wf.node]; omega) (by rw [hs3, wf.node]; omega)]
          simp only [show m ≠ nx by omega, ↓reduceIte]
          exact hout m hm
        · simp only
          rw [write_publics, hpub]
    · refine ⟨cs1 ++ cs3, (r3, sim.pendingEffects sc (i + 1), sim.pendingCalls sc (i + 1), nx),
        fun rest => ?_, ?_⟩
      · rw [List.append_assoc, hpre (cs3 ++ rest)]
        simp only [lt_irrefl, ↓reduceIte]
        rw [Option.bind_eq_bind, hrun3 rest, Option.bind_some]
        simp only [hflat, ↓reduceIte]
        rfl
      · refine ⟨by simp only; omega, hnxle, fun h => ?_, rfl, rfl, ha3, ht3, hs3, hruns3,
          fun m hm hkb => ?_, fun e' L' hL' hp' hlt => hend e' L' hL' hp' (by omega),
          fun e' L' hL' hp' d hd hrd => hcount e' L' hL' hp' d hd hrd, hother, hout,
          ⟨ws ++ ws2 ++ ws3, nx, X0 ++ X2 ++ X3, hfold1, le_rfl, fun _ => rfl,
            (hl0.append hl2).append hl3, hpub⟩⟩
        · rcases foldl_max_cases (fun x : Graph.Loop × ℕ => n + x.1.nodes.2)
            (sim.here sc n) n with heq | ⟨x, hx, heq⟩
          · rw [hnx] at heq
            exact absurd heq hflat
          · obtain ⟨e', -, hL', hp', hst'⟩ := mem_here wf hx
            rw [hnx] at heq
            refine ⟨e', x.1, hL', hp', by omega, ?_⟩
            simp only at heq ⊢
            omega
        · simp only at hm
          exact GoodAt.congr (hkept1 m (by omega) hkb) (hv3 m (by omega))

end Sim

end Step

section Whole

namespace Sim

variable {sim : Sim}

/-- A loop's nodes lie inside every loop on its chain. -/
theorem range_chain (wf : sim.WF) :
    ∀ k, k < sim.env.table.loops.length → ∀ e K E, sim.loops[k]? = some K →
      sim.loops[e]? = some E →
      some e ∈ outward sim.env.table sim.env.base sim.env.table.loops.length (some k) →
      E.nodes.1 ≤ K.nodes.1 ∧ K.nodes.1 + K.nodes.2 ≤ E.nodes.1 + E.nodes.2 := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hk e K E hK hE hm
    rw [outward_some wf.forest.earlier hk] at hm
    simp only [List.mem_cons, Option.some.injEq] at hm
    rcases hm with rfl | hm
    · rw [hK] at hE
      cases hE
      omega
    · cases hp : parentOf sim.env.table sim.env.base k with
      | none => rw [hp] at hm; simp [outward] at hm
      | some p =>
        rw [hp] at hm
        have hpk := wf.forest.earlier k p hp
        obtain ⟨P, hP⟩ : ∃ P, sim.env.table.loops[p]? = some P :=
          ⟨_, List.getElem?_eq_getElem (by omega)⟩
        obtain ⟨h1, h2⟩ := wf.forest.within k p hp K P hK hP
        obtain ⟨h3, h4⟩ := ih p hpk (by omega) e P E hP hE hm
        omega

/-- No loop at or below a child of scope `sc` starting where `sc`'s block ends is reached. -/
theorem unreached_child (wf : sim.WF) {sc : Option ℕ} {e : ℕ} {E : Graph.Loop}
    (hE : sim.loops[e]? = some E) (hpe : parentOf sim.env.table sim.env.base e = sc)
    (hend : sim.hi sc ≤ E.nodes.1) {d : ℕ} (hd : d = e ∨ sim.Below (some e) d) :
    ¬ sim.Reached d := by
  rintro ⟨D, hD, hreach⟩
  have hwe := child_within wf hE hpe
  rcases hd with rfl | ⟨hdl, hm, hne⟩
  · rw [hD] at hE
    cases hE
    rw [hpe] at hreach
    omega
  · have hdl' : d < sim.env.table.loops.length := hdl
    replace hm : some e ∈ outward sim.env.table sim.env.base sim.env.table.loops.length
        (some d) := hm
    obtain ⟨pre, hpre, hgt⟩ := mem_outward (F := sim.env.table.loops.length)
      wf.forest.earlier d hdl' hm
    cases hp : parentOf sim.env.table sim.env.base d with
    | none =>
      rw [outward_some wf.forest.earlier hdl', hp] at hm
      simp only [List.mem_cons, Option.some.injEq, outward, reduceCtorEq] at hm
      rcases hm with hm | hm | hm
      · exact hne (by rw [hm])
      · exact hm
      · simp at hm
    | some p =>
      have hpd := wf.forest.earlier d p hp
      obtain ⟨P, hP⟩ : ∃ P, sim.env.table.loops[p]? = some P :=
        ⟨_, List.getElem?_eq_getElem (by omega)⟩
      have hmp : some e ∈ outward sim.env.table sim.env.base sim.env.table.loops.length
          (some p) := by
        rw [outward_some wf.forest.earlier hdl', hp] at hm
        simp only [List.mem_cons, Option.some.injEq] at hm
        rcases hm with hm | hm
        · exact absurd (by rw [hm]) hne
        · exact hm
      obtain ⟨h1, h2⟩ := range_chain wf p (by omega) e P E hP hE hmp
      obtain ⟨h3, h4⟩ := wf.forest.within d p hp D P hD hP
      rw [hp] at hreach
      have hP' : sim.loops[p]? = some P := hP
      simp only [hi, hP', Option.map_some, Option.getD_some] at hreach
      omega

/-- The calls left after a block's fold, none returning anything, run in turn: they take a fixed
list of choices and keep every value and the counters. -/
theorem calls_left {f : ℕ} {sc : Option ℕ} {q : ℕ} {it : Iteration}
    (hcall : sim.CallStep f sc q it) (hbase : sim.env.base.nodes ≤ sim.hi sc) :
    ∀ (cls : List Graph.Call) (r : Graph.Run),
      (∀ c ∈ cls, c ∈ sim.callsOf sc ∧ c.results.2 = 0) →
      sim.Agrees r sc q (sim.hi sc - sim.env.base.nodes) → sim.Typed r → sim.Sized r →
      ∃ cs r', (∀ rest, cls.foldlM (fun r c => Graph.runCall sim.scope it.inside c
          (fun x1 x2 => Graph.callWith sim.g.placed c.table x1
            (Graph.runTable f sim.g sim.g.placed) x2) r)
          { r with hints := cs ++ rest } = some { r' with hints := rest }) ∧
        (∀ m, r'.value sim.pl m = r.value sim.pl m) ∧ r'.runs = r.runs ∧ sim.Typed r' ∧
        sim.Sized r' ∧ r'.publics = r.publics
  | [], r, _, _, ht, hs =>
    ⟨[], r, fun rest => by simp, fun _ => rfl, rfl, ht, hs, rfl⟩
  | c :: cls, r, hcls, ha, ht, hs => by
    obtain ⟨hc, hn⟩ := hcls c (by simp)
    obtain ⟨cs1, r1, hrun1, hruns1, hpub1, ht1, hs1, hother1, -⟩ :=
      hcall c hc r (sim.hi sc - sim.env.base.nodes) (by omega) ha ht hs
    have hsame : ∀ m, r1.value sim.pl m = r.value sim.pl m := fun m =>
      hother1 m (by omega)
    obtain ⟨cs2, r2, hrun2, hsame2, hruns2, ht2, hs2, hpub2⟩ :=
      calls_left hcall hbase cls r1 (fun c' h' => hcls c' (by simp [h']))
        (Agrees.congr ha fun k _ => hsame _) ht1 hs1
    refine ⟨cs1 ++ cs2, r2, fun rest => ?_, fun m => (hsame2 m).trans (hsame m),
      hruns2.trans hruns1, ht2, hs2, ?_⟩
    · rw [List.append_assoc, List.foldlM_cons, hrun1 (cs2 ++ rest)]
      exact hrun2 rest
    · exact hpub2.trans hpub1

/-- G's block of scope `sc` in frame `q`, from the steps of its nodes, effects, calls and child
loops. -/
theorem block_sim (wf : sim.WF) {spec : PublishSpec} {f : ℕ} {sc : Option ℕ} {q : ℕ}
    {it : Iteration} (hit : sim.env.frames.at sc q = some it) (hnode : sim.NodeStep)
    (heff : sim.EffectStep spec sc q it) (hcall : sim.CallStep f sc q it)
    (hloop : sim.LoopStep spec f sc q it) (hbase : sim.env.base.nodes ≤ sim.lo sc)
    (hlohi : sim.lo sc ≤ sim.hi sc) : sim.BlockSpec spec (f + 1) sc q it := by
  intro r ha ht hs hst hcnt hbig
  have hF0 : sim.Folded spec f sc q r 0 (r, sim.effectsOf sc, sim.callsOf sc, sim.lo sc) := by
    refine ⟨le_refl _, hlohi, fun h => by simp at h, ?_, ?_, ha, ht, hs, rfl,
      fun m hm hk => ?_, fun e L hL hp hlt => ?_, fun e L hL hp d hd hrd => ?_,
      fun _ _ => rfl, fun _ _ => rfl,
      ⟨[], sim.lo sc, #[], by simp [pure, Except.pure], le_rfl, fun h => by simp at h, .nil,
        by simp⟩⟩
    · simp [pendingEffects]
    · simp [pendingCalls]
    · rcases hk with ⟨x, hx, rfl⟩ | ⟨-, -, -, -, h, -⟩
      · exact hst x hx hm
      · omega
    · have := (child_within wf hL hp).1
      omega
    · have := (child_within wf hL hp).1
      simp only [show ¬ L.nodes.1 < sim.lo sc + 0 by omega, ↓reduceIte]
      exact hcnt e L hL hp d hd hrd
  obtain ⟨cs1, st, hfold⟩ := foldlM_chosen
    (f := blockStep sim.scope it.inside (sim.owner sc) f)
    (fun (st : Graph.Run × List Graph.Effect × List Graph.Call × ℕ) hs =>
      ({ st.1 with hints := hs }, st.2))
    (sim.Folded spec f sc q r) (List.range' (sim.lo sc) (sim.hi sc - sim.lo sc)) 0
    (fun i hi st hst => by
      rw [List.length_range'] at hi
      rw [List.getElem_range', Nat.one_mul]
      have hst' : sim.Folded spec f sc q r i st := by simpa using hst
      obtain ⟨cs, st', h1, h2⟩ :=
        block_step (i := i) wf hit hnode heff hcall hloop hbase hbig (by omega) hst'
      exact ⟨cs, st', fun rest => ⟨h1 rest, by simpa using h2⟩⟩)
    (r, sim.effectsOf sc, sim.callsOf sc, sim.lo sc) hF0
  rw [Nat.zero_add, List.length_range'] at hfold
  obtain ⟨r1, es, cls, next⟩ := st
  have hF := (hfold []).2
  have hnext : next = sim.hi sc := by
    have := hF.ge
    have := hF.le
    simp only at *
    omega
  subst hnext
  have hcls : cls = sim.pendingCalls sc (sim.hi sc - sim.lo sc) := hF.calls
  have hes : es = sim.pendingEffects sc (sim.hi sc - sim.lo sc) := hF.effects
  have hzero : ∀ c ∈ cls, c ∈ sim.callsOf sc ∧ c.results.2 = 0 := by
    intro c hc
    rw [hcls] at hc
    unfold pendingCalls at hc
    rw [List.mem_filter] at hc
    obtain ⟨hco, hp⟩ := hc
    refine ⟨hco, ?_⟩
    by_contra hn
    obtain ⟨h1, h2, -⟩ := results_within wf hco (by omega) le_rfl (by omega)
    simp only [decide_eq_true_eq] at hp
    omega
  obtain ⟨cs2, r2, hrun2, hsame2, hruns2, ht2, hs2, hpub2⟩ :=
    calls_left hcall (by omega) cls r1 hzero hF.agrees hF.typed hF.sized
  have hdueE : ∀ e ∈ es, e ∈ sim.effectsOf sc ∧
      min e.after (sim.hi sc) ≤ sim.env.base.nodes + (sim.hi sc - sim.env.base.nodes) := by
    intro e he
    rw [hes] at he
    unfold pendingEffects at he
    exact ⟨(List.mem_filter.mp he).1, by omega⟩
  obtain ⟨ws, nxw, X1, hfoldW, -, -, hl1, hX1⟩ := hF.walked
  obtain ⟨X3, ws3, hX3, hw3, hl3⟩ := effects_due heff hit wf.graph es r2 ws hdueE
    (Agrees.congr hF.agrees fun k _ => hsame2 _) ht2
  have hinit : sim.env.table.effects.filter (·.owner == sc.map (· + sim.env.base.loops)) =
      sim.effectsOf sc := by
    unfold effectsOf owner
    rw [wf.table]
  refine ⟨cs1 ++ cs2, { r2 with publics := r2.publics ++ X3 }, fun rest => ?_,
    Agrees.congr hF.agrees fun k _ => hsame2 _, ht2, hs2,
    fun e L hL hp d hd hrd => ?_, fun l hl => ?_, ?_, fun m hm => ?_,
    ⟨X1 ++ X3, ws ++ ws3, ?_, ?_, hl1.append hl3⟩⟩
  · rw [block_eq, List.append_assoc]
    have h := (hfold (cs2 ++ rest)).1
    simp only at h
    simp only [show sim.scope.tables = sim.g.placed from rfl,
      show sim.scope.graph = sim.g from rfl, show sim.scope.table = sim.pl from rfl]
    rw [Option.bind_eq_bind]
    rw [show (sim.pl.table.effects.filter (·.owner == sim.owner sc)) = sim.effectsOf sc
        from rfl,
      show (sim.pl.table.calls.filter (·.owner == sim.owner sc)) = sim.callsOf sc from rfl, h,
      Option.bind_some]
    simp only [Option.bind_eq_bind]
    rw [hrun2 rest, Option.bind_some, effects_hints, hX3, Option.map_some]
  · show (r2.runs[sim.env.base.loops + d]?).getD 0 = _
    rw [hruns2, hF.counted e L hL hp d hd hrd]
    by_cases hlt : L.nodes.1 < sim.hi sc
    · simp [show L.nodes.1 < sim.lo sc + (sim.hi sc - sim.lo sc) by omega]
    · exact absurd hrd (unreached_child wf hL hp (by omega) hd)
  · show r2.runs[l]? = _
    rw [hruns2]
    exact hF.runsOther l hl
  · show r2.runs.size = _
    rw [hruns2]
    exact hF.runsSize
  · show r2.value sim.pl m = _
    rw [hsame2 m]
    exact hF.outside m hm
  · show r2.publics ++ X3 = _
    rw [hpub2, hX1, Array.append_assoc]
  · rw [walk_eq, hinit, hfoldW]
    exact hw3

end Sim

end Whole

end Heka.Sound
