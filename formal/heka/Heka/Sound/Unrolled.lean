-- SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
-- SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
-- SPDX-License-Identifier: MIT OR Apache-2.0

module

public import Heka.Sound.Passes.Frames

/-!
# The checks frame by frame

The run simulation reads each check in a form stated here frame by frame, on the frames
`Env.frames` reads off the classes, and the theorems about each class check prove that it gives
what its form here gives. A node runs in a frame where its guard marks it (`Env.runs`), each
frame starts on a row (`Env.frameRow`), and a selector marks frames of its scope (`Env.runsOn`).
A read finds its operand in the frame where G's run leaves it (`Frames.locate`, `Env.target`).
The reads of the table's observable events (`Env.seeds`) and those each live node makes
(`Env.stepReads`) bound liveness, and the class liveness keeps every live node where it runs
and every read live where it lands (`ClassLiveness.Closed`, over `ClassLiveness.Live` and
`ClassLiveness.Reads`). The rows a group of roots is needed on (`needed`), the publish effects
in run order (`walk`), a call's endpoints (`requests`), the answers of a table function in
every block (`answers`), Π's endpoint for each of them (`endpoint`) and a node that runs
in no frame (`runsNowhere`) are stated the same way. The checker runs none of these forms.

G's run refuses a selector or a guard it cannot decide, and the checker refuses one first.
A row set `runsOn` accepts is decided on every frame of its scope (`runsOn_spec`), and every
node's guard on every frame of its own scope once `Env.guarded` accepts (`guarded_frames`).
-/

@[expose] public section

namespace Heka.Check

open Statement Hekate

/-- Frame of scope `target` whose value a reader in frame `p` of scope `from_`
reads, as G's run leaves its values: out to the innermost scope holding both,
then in through each inner loop's last iteration of its run in that frame.
`none` where an inner loop does not run there, whose nodes G's run clears. -/
def Frames.locate (f : Frames) (table : Graph.Table) (base : Base) (from_ : Option ℕ) (p : ℕ)
    (target : Option ℕ) : Option ℕ := do
  let fuel := table.loops.length
  let up := outward table base fuel from_
  let down := outward table base fuel target
  let meet ← up.find? down.contains
  let mut scope := from_
  let mut pos := p
  for _ in up do
    if scope == meet then break
    match scope with
    | none => break
    | some k =>
      let it ← f.at (some k) pos
      scope := parentOf table base k
      pos := it.parent.getD 0
  (down.takeWhile (· != meet)).reverse.foldlM (init := pos) fun pos s =>
    match s with
    | some k => f.exitAt k pos
    | none => none

/-- Whether node `k` of the table runs in frame `p` of its scope (`Env.runsAt`). -/
def Env.runs (env : Env) (k p : ℕ) : Bool :=
  match env.frames.at ((env.scopes[k]?).getD none) p with
  | some it => env.runsAt k it
  | none => false

/-- Row frame `p` of scope `scope` starts on in the block. -/
def Env.frameRow (env : Env) (scope : Option ℕ) (p : ℕ) : ℕ :=
  ((env.frames.at scope p).map (·.row)).getD 0

/-- Frames of scope `owner` whose row `rows` marks, as G's `marks` reads them,
refused where `rows` reads a column of a loop those frames are not in. -/
def Env.runsOn (env : Env) (owner : Option ℕ) (rows : Graph.Rows) (what : String) :
    Except Refusal (List ℕ) :=
  (List.range (env.frames.size owner)).filterMapM fun q =>
    match (env.frames.at owner q).map fun it => Graph.marks env.cx.graph it.inside rows with
    | some (some m) => pure (if m then some q else none)
    | _ => throw (Refusal.record env.index s!"{what} runs on a column of a loop it is not in")

/-- Read of an operand: the scope and frame of the reader,
the row its constraint reads the operand on, and the operand. -/
structure Read where
  scope : Option ℕ
  frame : ℕ
  row : ℕ
  arg : Graph.Arg

/-- Node a read names, counted from the table's first, with the frame of its scope
G's run reads it in (`Frames.locate`), `none` for a constant. G's run holds no value
of the node there where its loop does not run, its guard does not mark it or, for
a call's result, the call does not run, which leaves the reader none: refused. -/
def Env.target (env : Env) (r : Read) : Except Refusal (Option (ℕ × ℕ)) :=
  match r.arg with
  | .const _ => pure none
  | .node m => do
    let refuse := Refusal.record env.index
    require (inRange env.base.nodes env.table.nodes.length m)
      (refuse s!"node {m}, read live, is no node of the table")
    let k := m - env.base.nodes
    let some q := env.frames.locate env.table env.base r.scope r.frame ((env.scopes[k]?).getD none)
      | throw (refuse s!"node {m} is read live in a frame its loop does not run")
    require (env.runs k q)
      (refuse s!"node {m} is read live in a frame its guard, or the call it is a result of, does \
        not mark")
    pure (some (k, q))

/-- Bit the test of a select holds in frame `p` of scope `here`, where the test is
a node reading a fixed column of G. The column is read in the frame of the node's scope
whose value G's run leaves the select (`Frames.locate`). `none` for any other test. -/
def Env.frameBit (env : Env) (here : Option ℕ) (p : ℕ) (test : Graph.Arg) : Option Bool := do
  let .node t := test | none
  guard (inRange env.base.nodes env.nodes.size t)
  let k := t - env.base.nodes
  let .column col ← (env.nodes[k]?).map (·.op) | none
  let target := (env.scopes[k]?).getD none
  let q ← env.frames.locate env.table env.base here p target
  let it ← env.frames.at target q
  match Graph.column env.cx.graph it.inside col with
  | some (.word 1 b) => some (b.getLsbD 0)
  | _ => none

/-- Operands a select of operands `args` reads in frame `p` of scope `here`.
They are its test and the arm the test's bit picks where the test reads
a fixed column of G (`Env.frameBit`), and all of `args` for any other test. -/
def Env.selectReads (env : Env) (here : Option ℕ) (p : ℕ) (args : List Graph.Arg) :
    List Graph.Arg :=
  match args with
  | [test, x, y] =>
    match env.frameBit here p test with
    | some bit => [test, if bit then x else y]
    | none => args
  | args => args

/-- Reads node `k` makes live in frame `p`, each on the row its constraint reads it: a node's
operands on its own row, a state's start on its run's opening row, the value a path passes
on the last row of the iteration before, and a stream's element of the iteration's index.
A select reads the operands `Env.selectReads` gives, its test and the arm picked where
the test is fixed. A stream live outside every loop or in an iteration G's run streams it
nothing in, past its elements or its tape, and a node reading a fixed column live in a frame
outside the column's loop are refused: G's run gives them no value there. A placeholder
and a recurrence's mark are refused live anywhere, G's run giving them no value at all. -/
def Env.stepReads (env : Env) (k p : ℕ) : Except Refusal (List Read) := do
  let refuse := Refusal.record env.index
  let n := env.base.nodes + k
  let some node := env.table.nodes[k]? | pure []
  let here := (env.scopes[k]?).getD none
  let some it := env.frames.at here p | pure []
  match node.op with
  | .state =>
    let some l := here | throw (refuse s!"state {n} is in no loop")
    let some L := env.table.loops[l]? | throw (refuse s!"state {n} is in no loop")
    let some si := L.states.findIdx? (·.node == n) | throw (refuse s!"node {n} is no state")
    if it.counter L == 0 then
      match L.states[si]? with
      | some st => pure [⟨parentOf env.table env.base l, it.parent.getD 0, it.row, st.start⟩]
      | none => pure []
    else
      let some prev := env.frames.at here (p - 1) | pure []
      let block := ((env.body.loops[l]?).map (·.block)).getD 1
      match firstPath env.cx.graph prev.inside L.paths with
      | some q =>
        match (L.paths[q]?).bind (·.next[si]?) with
        | some a => pure [⟨here, p - 1, prev.row + block - 1, a⟩]
        | none => throw (refuse s!"a path of loop {env.base.loops + l} passes state {n} nothing")
      | none => throw (refuse s!"no path of loop {env.base.loops + l} takes an iteration")
  | .prim _ | .gather | .commit =>
    pure (node.args.map fun a => ⟨here, p, it.row + env.row k, a⟩)
  | .select =>
    pure ((env.selectReads here p node.args).map fun a => ⟨here, p, it.row + env.row k, a⟩)
  | .stream =>
    let nothing := refuse s!"stream {n} is live in iteration {it.index}, where G's run streams \
      it nothing"
    require it.inside.head?.isSome
      (refuse s!"stream {n} is live outside every loop, where G's run streams it nothing")
    match env.table.tapes.find? (·.1 == n) with
    | some (_, tape) =>
      let slot : ℤ := (tape.base : ℤ) + tape.stride * ((it.index : ℤ) - tape.first)
      require (decide (tape.first ≤ it.index ∧ it.index < tape.first + tape.count ∧ 0 ≤ slot))
        nothing
      pure []
    | none =>
      match node.args[it.index]? with
      | some a => pure [⟨here, p, it.row + env.row k, a⟩]
      | none => throw nothing
  | .column c =>
    let some col := env.cx.columns[c]? | throw (refuse s!"fixed column {c} is none of G's")
    require (it.inside.any (·.1 == col.owner))
      (refuse s!"node {n} reads fixed column {c} live in iteration {it.index}, outside the \
        column's loop, where G's run gives it no value")
    pure []
  | .placeholder | .recurred => throw (refuse s!"node {n} is live, where G's run gives it no value")
  | _ => pure []

/-- Reads of the table's observable events, each on the row its constraint reads it:
an effect's on the row its operand is ready on, a call's on the call's row, or on its
own row where the call passes it by tape (`Context.passes`), a builtin that can refuse
itself on its own row, a table function's results on the row they are all ready on,
and the inputs its callers key (`Env.keyed`) on the row its `args` answer keys them all
on. Refused where G's run would refuse to decide where an effect or a call runs, and
where an effect reads a value of a loop outside its own, which no row of its holds. -/
def Env.seeds (env : Env) : Except Refusal (List Read) := do
  let refuse := Refusal.record env.index
  let mut reads : List Read := []
  for (e, i) in env.table.effects.zipIdx do
    let owner := e.owner.map (· - env.base.loops)
    let what := s!"effect {env.base.effects + i}"
    for q in ← env.runsOn owner e.selector what do
      for a in e.args do
        match a with
        | .const _ => pure ()
        | .node m =>
          match env.ready owner (m - env.base.nodes) with
          | some r => reads := reads ++ [⟨owner, q, env.frameRow owner q + r, a⟩]
          | none => throw (refuse s!"{what} reads node {m} of a loop outside its own")
  for (c, i) in env.table.calls.zipIdx do
    let owner := c.owner.map (· - env.base.loops)
    let row := ((env.body.calls[i]?).map (·.row)).getD 0
    for q in ← env.runsOn owner c.selector s!"call {env.base.calls + i}" do
      reads := reads ++ c.args.zipIdx.map fun (a, j) =>
        let off := match a with
          | .node m => if env.cx.passes c.table j then env.row (m - env.base.nodes) else row
          | .const _ => row
        ⟨owner, q, env.frameRow owner q + off, a⟩
  for (node, k) in env.table.nodes.zipIdx do
    if refuses node then
      let here := (env.scopes[k]?).getD none
      for q in List.range (env.frames.size here) do
        if env.runs k q then
          reads := reads ++ [⟨here, q, env.frameRow here q + env.row k, .node (env.base.nodes + k)⟩]
  if env.index > 0 then
    let ready := env.table.results.map fun
      | .node m => (env.ready none (m - env.base.nodes)).getD 0
      | .const _ => 0
    let row := ready.foldl max 0
    reads := reads ++ env.table.results.map fun a => ⟨none, 0, row, a⟩
    if env.table.protocol matches .args then
      let inputs := env.keyed
      let keyed := (inputs.map fun m => env.row (m - env.base.nodes)).foldl max 0
      reads := reads ++ inputs.map fun m => ⟨none, 0, keyed, .node m⟩
  pure reads

/-- Whether node `k` of the table, counted from its first, runs in no frame of its scope. -/
def runsNowhere (env : Env) (k : ℕ) : Bool :=
  (List.range (env.frames.size ((env.scopes[k]?).getD none))).all fun q => !env.runs k q

/-- Rows the gate of a group of roots must set in one block, the ones
G's run needs the group's constraint on, frame by frame (`neededIn`). -/
def needed (env : Env) (b : Certificate.Body) (r : Certificate.Roots) :
    Except Refusal (List ℕ) := do
  let (scope, at_) ← neededIn env b r
  (env.frames.list scope).filterMapM fun it => return (← at_ it).map (it.row + ·)

/-- Publish effects of the table in the order G's run makes them, from its nodes `lo` to `hi`
in frame `q` of scope `owner`, as G's `block` walks them with `fuel` loops of nesting. Before
each node it lists the effects due by it, at the first node of each loop the scope holds,
the effects of every iteration of the loop's run in that frame, and last the effects left. -/
def walk (env : Env) : ℕ → Option ℕ → ℕ → ℕ → ℕ →
    Except Refusal (List (Graph.Effect × Option ℕ × ℕ))
  | 0, _, _, _, _ => throw (.record env.index "its loops nest deeper than it holds loops")
  | fuel + 1, owner, q, lo, hi => do
    let global := owner.map (· + env.base.loops)
    let inside := ((env.frames.at owner q).map (·.inside)).getD []
    let runs (e : Graph.Effect) : Except Refusal Bool :=
      match e.kind, Graph.marks env.cx.graph inside e.selector with
      | .assert, _ => pure false
      | .publish, some m => pure m
      | .publish, none => throw (.record env.index "a publish runs on a column of no loop it is in")
    let mut pending := env.table.effects.filter (·.owner == global)
    let mut out := []
    let mut next := lo
    for n in [lo:hi] do
      let (due, rest) := pending.partition (·.after ≤ n)
      pending := rest
      for e in due do
        if ← runs e then out := out ++ [(e, owner, q)]
      if n < next then continue
      let here := env.table.loops.zipIdx.filter fun (L, _) => L.parent == global && L.nodes.1 == n
      for (L, l) in here do
        match env.frames.exitAt l q with
        | some exit =>
          for p in [exit - L.trip:exit + 1] do
            out := out ++ (← walk env fuel (some l) p n (n + L.nodes.2))
        | none => pure ()
      next := here.foldl (fun next (L, _) => max next (n + L.nodes.2)) n
    for e in pending do
      if ← runs e then out := out ++ [(e, owner, q)]
    pure out

/-- Endpoint G demands of a table over all its rows. It holds its bus, its side,
the slots its key holds before its rank slot, the count of the arguments passed by
tape that the key leaves out, and the rows of the table it emits on, in order. -/
structure Wanted where
  bus : String
  side : Side
  slots : List Slot
  left : ℕ
  rows : List ℕ

/-- Rows `rows` of one block, in each of the table's blocks in turn. -/
def everyBlock (h : Certificate.Height) (rows : List ℕ) : List ℕ :=
  (List.range h.blocks).flatMap fun blk => rows.map (blk * h.block + ·)

/-- Endpoints call `i` of the table demands (`callEnds`), each emitting on its rows in
every frame the call runs in and in every block, none where the call runs on no row,
with the times it runs over the table's blocks. `callDemands` reads them in boxes. -/
def requests (env : Env) (b : Certificate.Body) (o : Certificate.Offsets) (h : Certificate.Height)
    (c : Graph.Call) (i : ℕ) : Except Refusal (List Wanted × ℕ) := do
  let owner := c.owner.map (· - env.base.loops)
  let frames ← env.runsOn owner c.selector s!"call {i}"
  let ends ← callEnds env b o c i
  let starts := frames.map (env.frameRow owner ·)
  let wanted : List Wanted := ends.map fun e =>
    ⟨e.bus, e.side, e.slots, e.left, everyBlock h (starts.flatMap fun r => e.rows.map (r + ·))⟩
  pure (wanted.filter (!·.rows.isEmpty), h.blocks * frames.length)

/-- Answers table function `index` of G gives its callers (`answerEnds`), each
emitting on its rows in every block. `answerDemands` reads them in boxes. -/
def answers (env : Env) (b : Certificate.Body) (o : Certificate.Offsets) (h : Certificate.Height)
    (opens : List ℕ) : Except Refusal (List Wanted) := do
  return (← answerEnds env b o h opens).map fun e =>
    ⟨e.bus, e.side, e.slots, e.left, everyBlock h e.rows⟩

/-- Π's endpoint `(bus, spec)` is the one `w` G demands (`endpointShape`),
its selector's emits at the table's height `w`'s rows, in order. -/
def endpoint (index : ℕ) (t : Table) (o next : Certificate.Offsets) (n : ℕ) (w : Wanted)
    (bus : String) (spec : BusSpec) : Checked := do
  let refuse := Refusal.record index
  let what := s!"its endpoint on {w.bus}"
  let shape ← endpointShape index t o next n w.bus w.side w.slots w.left bus spec
  require (increasing w.rows) (refuse s!"{what} would emit twice on one row G's run needs")
  let emits := emitRows n (some shape)
  match (emits.zip w.rows).find? fun (x, y) => x != y with
  | some (x, y) => throw (refuse s!"{what} emits on row {x} where G's run needs row {y}")
  | none =>
    require (emits.length == w.rows.length)
      (refuse s!"{what} emits {emits.length} times where G's run needs {w.rows.length}")

end Heka.Check

namespace Heka.Sound

open Statement Hekate Heka.Check

variable {cutBound : ℕ}

/-- Where `Env.runsOn` accepts, G's `marks` decides every frame
of the scope, and each frame it marks is among those given. -/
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

/-- Scope `Env.of` records for node `k` is the table's own scope of the node. -/
theorem scopes_of {cx : Context} {index : ℕ} {table : Graph.Table} {base : Base}
    {b : Certificate.Body} {lcs : Array LoopClasses} {k : ℕ} (hk : k < table.nodes.length) :
    ((Env.of cx index table base b lcs).scopes[k]?).getD none =
      scope table (base.nodes + k) := by
  simp only [Env.of, Array.getElem?_map, List.getElem?_toArray, List.getElem?_range hk,
    Option.map_some, Option.getD_some]

/-- Guard `Env.of` records for node `k` is the table's
guard of the node, `.every` where it has none. -/
theorem guards_of {cx : Context} {index : ℕ} {table : Graph.Table} {base : Base}
    {b : Certificate.Body} {lcs : Array LoopClasses} {k : ℕ} (hk : k < table.nodes.length) :
    ((Env.of cx index table base b lcs).guards[k]?).getD .every =
      ((table.guards.find? (·.1 == base.nodes + k)).map (·.2)).getD .every := by
  simp only [Env.of, Array.getElem?_map, List.getElem?_toArray, List.getElem?_range hk,
    Option.map_some, Option.getD_some, keyedAt_keyedBy]

/-- G's `marks` decides each node's guard in every frame of the scope the node runs in. -/
def Guards (env : Env) : Prop :=
  ∀ k, k < env.table.nodes.length → ∀ q, q < env.frames.size ((env.scopes[k]?).getD none) →
    ∃ it b, env.frames.at ((env.scopes[k]?).getD none) q = some it ∧
      Graph.marks env.cx.graph it.inside ((env.guards[k]?).getD .every) = some b

/-- Once `Env.guarded` accepts on the pass classes of a table's loops,
G's `marks` decides each node's guard in every frame of its scope. -/
theorem guarded_frames {cx : Context} {index : ℕ} {table : Graph.Table} {base : Base}
    {b : Certificate.Body} {fixed : List FixedRead} {lcs : Array LoopClasses}
    (hcx : cx = Context.of cx.graph)
    (hp : passClasses cx index table base b fixed cutBound = .ok lcs)
    (hlen : b.loops.length = table.loops.length)
    (h : (Env.of cx index table base b lcs).guarded = .ok ()) :
    Guards (Env.of cx index table base b lcs) := by
  have hf : iterations cx index table base b = .ok (Env.of cx index table base b lcs).frames :=
    iterations_eq (env := Env.of cx index table base b lcs) hcx hp hlen
  set frames := (Env.of cx index table base b lcs).frames with hframes
  intro k hk q hq
  have hk' : k < table.nodes.length := hk
  rw [scopes_of hk'] at hq ⊢
  rw [guards_of hk']
  change q < frames.size (scope table (base.nodes + k)) at hq
  change ∃ it b, frames.at (scope table (base.nodes + k)) q = some it ∧
    Graph.marks cx.graph it.inside (((table.guards.find? (·.1 == base.nodes + k)).map
      (·.2)).getD .every) = some b
  unfold Env.guarded at h
  obtain ⟨⟨⟩, hfor, -⟩ := bind_ok.mp h
  have hstep := forIn_each (by yields) hfor k (List.mem_range.mpr hk)
  simp only [scopes_of hk', guards_of hk'] at hstep
  obtain ⟨⟨⟩, hinner, -⟩ := bind_ok.mp hstep
  have hclass : ∀ D ∈ frameBoxes lcs (scope table (base.nodes + k)),
      (Graph.marks cx.graph (passInside lcs (pointAt D (D.map fun _ => 0)) table.loops.length
        (scope table (base.nodes + k))) (((table.guards.find? (·.1 == base.nodes + k)).map
          (·.2)).getD .every)).isSome := fun D hD => by
    have := forIn_each (by yields) hinner D hD
    obtain ⟨⟨⟩, hreq, -⟩ := bind_ok.mp this
    exact require_ok.mp hreq
  cases hs : scope table (base.nodes + k) with
  | none =>
    rw [hs] at hq hclass
    obtain rfl : q = 0 := by simpa [Frames.size] using hq
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (hclass [] (by simp [frameBoxes]))
    exact ⟨.top, v, rfl, by simpa [passInside, Iteration.top] using hv⟩
  | some l =>
    rw [hs] at hq hclass
    obtain ⟨its, hits, hqi⟩ : ∃ its, frames.its[l]? = some its ∧ q < its.size := by
      cases hi : frames.its[l]? with
      | none => simp [Frames.size, hi] at hq
      | some its => exact ⟨its, rfl, by simpa [Frames.size, hi] using hq⟩
    have hat : frames.at (some l) q = some its[q] := by
      simp [Frames.at, hits, hqi]
    obtain ⟨hl, D, hD, y, hy, -, hit⟩ := frame_class hcx hf hp hlen hat
    obtain ⟨C, hC, hm, rfl⟩ := frameBoxes_mem hl D hD
    have hy0 := first_mem (classes_cut hp hlen hl C hC)
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (hclass C.box hD)
    refine ⟨its[q], v, hat, ?_⟩
    rw [hit, ← hv]
    cases hg : table.guards.find? (·.1 == base.nodes + k) with
    | none => simp [Graph.marks]
    | some g =>
      have hgm : g.2 ∈ marksOn cx table base l := by
        simp only [marksOn, List.mem_append]
        refine .inl (.inl (.inl (.inr (List.mem_map.mpr
          ⟨g, List.mem_filter.mpr ⟨List.mem_of_find?_eq_some hg, ?_⟩, rfl⟩))))
        have hg1 := List.find?_some hg
        simp only [beq_iff_eq] at hg1
        rw [hg1, hs]
        simp
      simp only [passFrame, Option.map_some, Option.getD_some]
      exact marks_stable hcx hp hlen hl hgm hC hm hy hy0

/-- Frame read `r` is one that a class read of `crs` makes at a pass of its box. -/
def ClassCovers (lcs : Array LoopClasses) (fuel : ℕ) (crs : List LiveRead) (r : Read) : Prop :=
  ∃ r' ∈ crs, ∃ q x, (passList lcs fuel r'.scope)[q]? = some x ∧ x ∈ points r'.box ∧
    r = ⟨r'.scope, q, (passFrame lcs fuel r'.scope x).row + r'.off, .node r'.node⟩

/-- Node `k` of `env`'s table found live in frame `p` of its
scope, where the class holding the frame's pass is live. -/
def _root_.Heka.Check.ClassLiveness.Live (cl : ClassLiveness) (env : Env) (k p : ℕ) : Prop :=
  ∃ c D y, (frameBoxes env.lcs ((env.scopes[k]?).getD none))[c]? = some D ∧
    (passList env.lcs env.table.loops.length ((env.scopes[k]?).getD none))[p]? = some y ∧
      y ∈ points D ∧ isLive cl.live k c = true

/-- Node `k` of `env`'s table read live in frame `p` of its scope on row `row`, where
a recorded class read made at a pass of its box reaches that frame on that row. -/
def _root_.Heka.Check.ClassLiveness.Reads (cl : ClassLiveness) (env : Env) (k p row : ℕ) :
    Prop :=
  ∃ rd, ClassCovers env.lcs env.table.loops.length cl.reads.toList rd ∧
    env.target rd = .ok (some (k, p)) ∧ rd.row = row

/-- Class liveness `cl` closed under the reads of `env`'s table. Every
node live in a frame runs there, and every seed read and every read of
a live node names a node live where it is read, recorded with its row. -/
def _root_.Heka.Check.ClassLiveness.Closed (cl : ClassLiveness) (env : Env) : Prop :=
  ∃ seeds, env.seeds = .ok seeds ∧ (∀ k p, cl.Live env k p → env.runs k p = true) ∧
    (∀ r ∈ seeds, ∃ t, env.target r = .ok t ∧ ∀ k q, t = some (k, q) →
      cl.Live env k q ∧ cl.Reads env k q r.row) ∧
    (∀ k p, cl.Live env k p → ∃ rs, env.stepReads k p = .ok rs ∧ ∀ r ∈ rs, ∃ t,
      env.target r = .ok t ∧ ∀ k' q', t = some (k', q') →
        cl.Live env k' q' ∧ cl.Reads env k' q' r.row)

end Heka.Sound
