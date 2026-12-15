-- SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
-- SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
-- SPDX-License-Identifier: MIT OR Apache-2.0

module

public import Heka.Check.Basic

/-!
# The checker: liveness

The trace must agree with G's run only where a value can still reach what the run shows; pins
and one-hot families leave every other row free. The checker finds those places from G alone,
trusting neither C nor G's own summary of its reads.

A node's value in a frame is live where it can reach an observable event (`liveness`):

- an effect's operands, where the effect runs;
- a call's arguments, where the call runs;
- a chiplet's results;
- a builtin that can refuse on its operands' values (`refuses`), where it runs: its refusal is
  the run's.

A refusal that depends on types alone is ruled out by the typing check, the same on every row.

Liveness flows backward through reads. A live node makes its operands live where it reads them.
A live state makes its start live at its run's first iteration, and the value a path passes it at
a later one. Every read names a node that runs in the frame it is read from: where a node's
guard, loop or call does not run, G's run gives it no value, and the checker refuses the read.

A read across loops finds its operand in the frame `Frames.locate` gives. That is the frame G's
run reads only where G evaluates in order and its loops form a forest, which `ordered` requires.

The search is checked, not trusted: every node found live runs where it is found, and every read
of an event or of a live node names a node found live. A select's arms and a gather's items all
count as read, as the circuit reads them all.

Each read is recorded with the row its constraint reads it on (`Liveness.reads`):

- a node's operands, on its own row, and a builtin that can refuse, on its own row;
- an effect's operand, on the row it is ready on; a call's, on the call's row;
- a state's start, on its run's opening row; a path's value, on the last row of the iteration it
  leaves;
- a chiplet's results, on the row they are all ready on; a table function's inputs, on the row
  its `args` answer reads them.

Where such a row is not the value's own, `copies` must carry the value there.
-/

@[expose] public section

namespace Heka.Check

open Statement Hekate

/-- Whether node `node`'s builtin can refuse on its operands' values: a checked sum, difference,
negation or product of words past its width, and a quotient or an inverse of zero in a field, as
G's `wordPrim` and `fieldPrim` refuse them. -/
def refuses (node : Graph.Node) : Bool :=
  match node.op, node.ty with
  | .prim name, .word _ => ["+", "inc", "-", "dec", "*"].any (·.toList == name)
  | .prim name, .field _ => ["/", "inv"].any (·.toList == name)
  | _, _ => false

/-- Whether an operand is node `m`. -/
def isNode (m : ℕ) : Graph.Arg → Bool
  | .node i => i == m
  | .const _ => false

/-- How many records of G read node `m` of the table: as an operand, an effect's or a call's,
a state's start, a path's value or one of the table's results. -/
def readers (table : Graph.Table) (m : ℕ) : ℕ :=
  let count (as : List Graph.Arg) := (as.filter (isNode m)).length
  (table.nodes.map fun n => count n.args).sum + (table.effects.map fun e => count e.args).sum +
    (table.calls.map fun c => count c.args).sum +
    (table.loops.map fun L => count (L.states.map (·.start)) +
      (L.paths.map fun p => count p.next).sum).sum + count table.results

/-- G evaluates table `index` in order, and its loops form a forest:

- every operand comes before the run reaches its reader: a node, an effect or a call, a state's
  start before its loop, a path's value within its loop;
- every node, loop, call and effect it names is the table's own;
- each loop's nodes lie inside its parent's, and loops of one parent share no node;
- each state sits in its own loop, and each call returns into the loop it runs in. -/
def ordered (index : ℕ) (table : Graph.Table) (base : Base) : Checked := do
  let refuse := Refusal.record index
  let last := base.nodes + table.nodes.length
  let before (bound : ℕ) : Graph.Arg → Bool
    | .node m => base.nodes ≤ m && m < bound
    | .const _ => true
  let own : Option ℕ → Bool
    | none => true
    | some l => base.loops ≤ l && l < base.loops + table.loops.length
  let close : Option ℕ → ℕ
    | some l => ((table.loops[l - base.loops]?).map fun L => L.nodes.1 + L.nodes.2).getD 0
    | none => last
  for (node, k) in table.nodes.zipIdx do
    require (node.args.all (before (base.nodes + k)))
      (refuse s!"node {base.nodes + k} reads a node of another table or evaluated after it")
  for (e, k) in table.effects.zipIdx do
    require (own e.owner) (refuse s!"effect {base.effects + k} runs in a loop of another table")
    require (e.args.all (before (min e.after (close e.owner))))
      (refuse s!"effect {base.effects + k} reads a node of another table or evaluated after it")
  for (c, k) in table.calls.zipIdx do
    let (first, count) := c.results
    require (own c.owner) (refuse s!"call {base.calls + k} runs in a loop of another table")
    require (base.nodes ≤ first && first + count ≤ last)
      (refuse s!"call {base.calls + k} returns into nodes of another table")
    require (c.args.all (before (min first (close c.owner))))
      (refuse s!"call {base.calls + k} reads a node of another table or evaluated after it")
    require ((List.range' first count).all fun n =>
        scope table n == c.owner.map (· - base.loops))
      (refuse s!"call {base.calls + k} returns into nodes of another loop than its own")
  for (L, k) in table.loops.zipIdx do
    let (first, count) := L.nodes
    require (own L.parent && base.nodes ≤ first && first + count ≤ last)
      (refuse s!"loop {base.loops + k} runs nodes or sits in a loop of another table")
    require (L.states.all fun st => first ≤ st.node && st.node < first + count)
      (refuse s!"loop {base.loops + k} carries a state that is no node of it")
    require (L.states.all fun st => scope table st.node == some k)
      (refuse s!"loop {base.loops + k} carries a state that sits in a loop inside it")
    require (L.states.all fun st => before first st.start)
      (refuse s!"loop {base.loops + k} starts a state on a node evaluated after it opens")
    require (L.paths.all fun p => p.next.all (before (first + count)))
      (refuse s!"loop {base.loops + k} passes a value of a node past its last")
    let within : Bool := match L.parent with
      | some p =>
        match table.loops[p - base.loops]? with
        | some P => P.nodes.1 ≤ first && first + count ≤ P.nodes.1 + P.nodes.2
        | none => false
      | none => true
    require within (refuse s!"loop {base.loops + k} runs nodes outside its parent's")
    require ((table.loops.take k).all fun M =>
        M.parent != L.parent || M.nodes.1 + M.nodes.2 ≤ first || first + count ≤ M.nodes.1)
      (refuse s!"loop {base.loops + k} holds nodes of a loop beside it")
  require (table.results.all (before last)) (refuse "a result is no node of the table")

/-- What liveness reads of one table: G, the table, C's records of it, its frames, the scope and
guard of each node. -/
structure Env where
  cx : Context
  index : ℕ
  table : Graph.Table
  base : Base
  body : Certificate.Body
  frames : Frames
  scopes : Array (Option ℕ)
  guards : Array Graph.Rows

def Env.of (cx : Context) (index : ℕ) (table : Graph.Table) (base : Base)
    (body : Certificate.Body) (frames : Frames) : Env :=
  let nodes := (List.range table.nodes.length).toArray
  { cx, index, table, base, body, frames
    scopes := nodes.map fun k => scope table (base.nodes + k)
    guards := nodes.map fun k =>
      ((table.guards.find? (·.1 == base.nodes + k)).map (·.2)).getD .every }

/-- Whether node `k` of the table, counted from its first, runs in frame `p` of its scope: its
guard marks the iteration, as G's `nodeStep` decides, and a call's result only where the call's
selector marks it, where G's `runCall` writes it. -/
def Env.runs (env : Env) (k p : ℕ) : Bool :=
  match env.frames.at ((env.scopes[k]?).getD none) p with
  | some it =>
    Graph.marks env.cx.graph it.inside ((env.guards[k]?).getD .every) == some true &&
      match ((env.table.nodes[k]?).map (·.op) : Option Graph.Op) with
      | some (.returned i) =>
        (env.cx.calls[i]?).any fun c => Graph.marks env.cx.graph it.inside c.selector == some true
      | _ => true
  | none => false

/-- Node `k`'s row in the frames of its scope, counted from each frame's first. -/
def Env.row (env : Env) (k : ℕ) : ℕ := (env.body.rows[k]?).getD 0

/-- The row frame `p` of scope `scope` starts on in the block. -/
def Env.frameRow (env : Env) (scope : Option ℕ) (p : ℕ) : ℕ :=
  ((env.frames.at scope p).map (·.row)).getD 0

/-- The row, counted from a frame of scope `owner`, on which node `k` is ready to be read there:
its own row where `owner` holds it, the last row of the run of the loop inside `owner` holding it
where it is deeper, the schedule's `reach`, and `none` where it is outside `owner`. -/
def Env.ready (env : Env) (owner : Option ℕ) (k : ℕ) : Option ℕ :=
  let here := (env.scopes[k]?).getD none
  if here == owner then some (env.row k)
  else
    match here with
    | none => none
    | some l =>
      reach env.table env.base env.body (owner.map (· + env.base.loops)) env.table.loops.length l

/-- The frames of scope `owner` whose row `rows` marks, as G's `marks` reads them, refused where
`rows` reads a column of a loop those frames are not in. -/
def Env.runsOn (env : Env) (owner : Option ℕ) (rows : Graph.Rows) (what : String) :
    Except Refusal (List ℕ) :=
  (List.range (env.frames.size owner)).filterMapM fun q =>
    match (env.frames.at owner q).map fun it => Graph.marks env.cx.graph it.inside rows with
    | some (some m) => pure (if m then some q else none)
    | _ => throw (Refusal.record env.index s!"{what} runs on a column of a loop it is not in")

/-- Every iteration of every loop before its exit has a path that takes it, as G's `runLoop`
needs to pass its states on: where no path does, or one reads a column of a loop the iteration
is not in, G's run refuses whether or not a state is live. -/
def Env.paths (env : Env) : Checked := do
  for (L, l) in env.table.loops.zipIdx do
    for it in env.frames.list (some l) do
      if it.counter L < L.trip then
        require (firstPath env.cx.graph it.inside L.paths).isSome
          (.record env.index
            s!"no path of loop {env.base.loops + l} takes its iteration {it.index}")

/-- Every guard marks or leaves each frame of its node's
scope, as G's `nodeStep` needs: a guard reading a column of
a loop the frame is not in refuses G's run, read or not. -/
def Env.guarded (env : Env) : Checked := do
  for k in List.range env.table.nodes.length do
    let _ ← env.runsOn ((env.scopes[k]?).getD none) ((env.guards[k]?).getD .every)
      s!"node {env.base.nodes + k}'s guard"
    pure ()

/-- A read of an operand: the scope and frame of the reader, the row its constraint reads the
operand on, and the operand. -/
structure Read where
  scope : Option ℕ
  frame : ℕ
  row : ℕ
  arg : Graph.Arg

/-- The node a read names, counted from the table's first, with the frame of its scope G's run
reads it in (`Frames.locate`), `none` for a constant. G's run holds no value of the node there
where its loop does not run, its guard does not mark it or, for a call's result, the call does
not run, which leaves the reader none: refused. -/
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

/-- The reads node `k` makes live in frame `p`, each on the row its constraint reads it: a node's
operands on its own row, a state's start on its run's opening row, the value a path passes on the
last row of the iteration before, and a stream's element of the iteration's index. A stream live
outside every loop or in an iteration G's run streams it nothing in, past its elements or its
tape, and a node reading a fixed column live in a frame outside the column's loop are refused:
G's run gives them no value there. A placeholder and a recurrence's mark are refused live
anywhere, G's run giving them no value at all. -/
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
  | .prim _ | .select | .gather | .commit =>
    pure (node.args.map fun a => ⟨here, p, it.row + env.row k, a⟩)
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

/-- The reads of the table's observable events, each on the row its constraint reads it: an
effect's on the row its operand is ready on, a call's on the call's row, a builtin that can refuse
itself on its own row, a table function's results on the row they are all ready on, and the inputs
of one called by `args` on the row its answer keys them all on. Refused where G's run would refuse
to decide where an effect or a call runs, and where an effect reads a value of a loop outside its
own, which no row of its holds. -/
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
      reads := reads ++ c.args.map fun a => ⟨owner, q, env.frameRow owner q + row, a⟩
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
      let inputs := inputsBySlot env.table env.base.nodes
      let keyed := (inputs.map fun m => env.row (m - env.base.nodes)).foldl max 0
      reads := reads ++ inputs.map fun m => ⟨none, 0, keyed, .node m⟩
  pure reads

/-- The nodes found live, by frame of their scope, and the ones still to follow back. -/
structure Sweep where
  live : Array (Array Bool)
  work : List (ℕ × ℕ)

/-- Marks node `k` live in frame `p` where it is not live yet. -/
def Sweep.mark (s : Sweep) (k p : ℕ) : Sweep :=
  match (s.live[k]?).bind (·[p]?) with
  | some false =>
    { s with live := s.live.modify k (·.setIfInBounds p true), work := (k, p) :: s.work }
  | _ => s

/-- Marks live the node a read names in the frame G's run reads it in. -/
def Sweep.read (s : Sweep) (env : Env) (r : Read) : Except Refusal Sweep := do
  match ← env.target r with
  | some (k, q) => pure (s.mark k q)
  | none => pure s

/-- What liveness finds of one table: the frames each node is live in, node by node from the
table's first and frame by frame of its scope, and every live read of a node with its row: the
node, the frame of its scope it is read from, and the row it is read on. -/
structure Liveness where
  live : Array (Array Bool)
  reads : Array (ℕ × ℕ × ℕ)

/-- Whether node `k` is live in frame `p`. -/
def isLive (live : Array (Array Bool)) (k p : ℕ) : Bool := ((live[k]?).bind (·[p]?)).getD false

/-- Liveness of table `index`: the frames in which each node's value reaches an observable event
(`Env.seeds`), found by following each live node back through its reads (`Env.stepReads`), and
every read of a live node or an event recorded with its row; then the live inputs of a table
function its `args` answer binds, read on the last row any input sits on. The search is held to
what it finds: every node found live runs where it is, and every read of an event and of a live
node names a node live where it is read. -/
def liveness (env : Env) : Except Refusal Liveness := do
  let refuse := Refusal.record env.index
  let seeds ← env.seeds
  let mut s : Sweep := ⟨env.scopes.map fun sc => Array.replicate (env.frames.size sc) false, []⟩
  for r in seeds do
    s ← s.read env r
  let total := (s.live.map (·.size)).foldl (· + ·) 0
  for _ in [0:total + 1] do
    match s.work with
    | [] => break
    | (k, p) :: rest =>
      s := { s with work := rest }
      for r in ← env.stepReads k p do
        s ← s.read env r
  let pairs := (List.range s.live.size).flatMap fun k =>
    ((List.range ((s.live[k]?.map Array.size).getD 0)).filter (isLive s.live k)).map (k, ·)
  for (k, p) in pairs do
    require (env.runs k p)
      (refuse s!"node {env.base.nodes + k} is found live in frame {p}, which it does not run in")
  let followed ← pairs.flatMapM fun (k, p) => env.stepReads k p
  let mut reads : Array (ℕ × ℕ × ℕ) := #[]
  for r in seeds ++ followed do
    match ← env.target r with
    | some (k, q) =>
      require (isLive s.live k q)
        (refuse s!"node {env.base.nodes + k}, read live, is not found live in frame {q}")
      reads := reads.push (k, q, r.row)
    | none => pure ()
  if env.index > 0 && env.table.protocol matches .args then
    let inputs := (List.range env.table.nodes.length).filter fun k =>
      (env.table.nodes[k]?).any (·.op matches .input _)
    let row := (inputs.map env.row).foldl max 0
    for k in inputs do
      if isLive s.live k 0 then
        reads := reads.push (k, 0, row)
  pure ⟨s.live, reads⟩

end Heka.Check
