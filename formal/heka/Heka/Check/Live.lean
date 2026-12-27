-- SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
-- SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
-- SPDX-License-Identifier: MIT OR Apache-2.0

module

public import Heka.Check.Index

/-!
# The checker: liveness

The trace must agree with G's run only where a value can still reach what the run shows; pins
and one-hot families leave every other row free. The checker finds those places from G alone,
trusting neither C nor G's own summary of its reads.

A node's value in a frame is live where it can reach an observable event (`classLiveness`):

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

A read across loops reaches its operand out at the innermost scope holding
both the reader and the operand, then in through the exit of each loop below
it (`Env.readBox`). The frame it reaches is the one G's run reads only where
G evaluates in order and its loops form a forest, which `ordered` requires.

The sweep marks a node live in classes of passes (`Heka.Check.Passes`), a bit per node
and class (`LiveBits`). A box is the set of passes of one scope that one progression
of counters per loop gives, and each class is one. A read made on a box marks live each
class of its target's scope the box reaches (`Env.readKey`, `Env.boxTargets`), once for
each node and box (`Sweep.reach`), and the reads of a live class are made on its whole
box (`Env.classReads`). A class marked live can hold passes no read of the value reaches,
and the checks then hold the value there too. Holding a value on more passes than its
reads need can refuse a correct program and never accepts a wrong one. The sweep's
work follows the program's nodes, reads and classes, whatever a loop's trip count.

The sweep's result is checked in turn. Every node found live runs where it is found,
and every read of an event or of a live node names a node found live. A select's
test and the arm it picks count as read where the test reads a fixed column of G,
which the checker evaluates on each class (`Env.testBit`). Both arms of any other
select and every item of a gather count as read, as the circuit reads them all.

Each read is recorded with the box of passes it is made on and
the row its constraint reads it on (`ClassLiveness.reads`):

- a node's operands, on its own row, and a builtin that can refuse, on its own row;
- an effect's operand, on the row it is ready on; a call's, on the call's row, and one
  the call passes by tape (`Context.passes`) on its own row, as no cell of the table reads it;
- a state's start, on its run's opening row; a path's value, on the last row of the iteration it
  leaves;
- a chiplet's results, on the row they are all ready on; a table function's inputs
  that its callers key (`Env.keyed`), on the row its `args` answer reads them.

Where such a row is not the value's own, `copiesClasses` must find the value there, a committed
one carried by its copies and a fixed column of G held in the columns Π fixes for it.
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

/-- What the checks read of one table, with G, the table, C's records of it,
its pass classes and their index, and the scope and guard of each node. -/
structure Env where
  cx : Context
  index : ℕ
  table : Graph.Table
  base : Base
  body : Certificate.Body
  lcs : Array LoopClasses
  classIndex : Array ClassIndex
  scopes : Array (Option ℕ)
  guards : Array Graph.Rows
  /-- Table's nodes, which the checks read by index once per node, read, root or class. -/
  nodes : Array Graph.Node
  nodes_eq : nodes = table.nodes.toArray
  /-- Arguments of each node of the table, which liveness reads by index once per pass. -/
  args : Array (Array Graph.Arg)
  args_eq : args = table.nodes.toArray.map (·.args.toArray)
  /-- C's control bit of each selector, by selector (`keyedBy`). -/
  gates : Array (Option (ℕ × ℕ))
  gates_eq : gates = keyedBy (·.1) (keyBase (·.1) body.gates) body.gates.length body.gates
  /-- C's row of each node of the table, read by index as `nodes` is. -/
  rows : Array ℕ
  rows_eq : rows = body.rows.toArray
  /-- C's face, need and cell records of each node of the table, by node (`keyedBy`). -/
  faces : Array (Option Certificate.Place)
  faces_eq : faces = keyedBy (·.index) base.nodes table.nodes.length body.faces
  needs : Array (Option (ℕ × Certificate.Faces))
  needs_eq : needs = keyedBy (·.1) base.nodes table.nodes.length body.needs
  cells : Array (Option Certificate.Place)
  cells_eq : cells = keyedBy (·.index) base.nodes table.nodes.length body.cells
  /-- Parent of each loop, counted from the table's first, read at each step out of a loop. -/
  parents : Array (Option ℕ)
  parents_eq : parents = table.loops.toArray.map fun L => L.parent.map (· - base.loops)

def Env.of (cx : Context) (index : ℕ) (table : Graph.Table) (base : Base)
    (body : Certificate.Body) (lcs : Array LoopClasses) : Env :=
  let indices := (List.range table.nodes.length).toArray
  let guarded := keyedBy (·.1) base.nodes table.nodes.length table.guards
  { cx, index, table, base, body, lcs
    classIndex := lcs.map ClassIndex.of
    scopes := indices.map fun k => scope table (base.nodes + k)
    guards := indices.map fun k =>
      ((keyedAt guarded (·.1) base.nodes table.guards (base.nodes + k)).map (·.2)).getD .every
    nodes := table.nodes.toArray
    nodes_eq := rfl
    args := table.nodes.toArray.map (·.args.toArray)
    args_eq := rfl
    gates := keyedBy (·.1) (keyBase (·.1) body.gates) body.gates.length body.gates
    gates_eq := rfl
    rows := body.rows.toArray
    rows_eq := rfl
    faces := keyedBy (·.index) base.nodes table.nodes.length body.faces
    faces_eq := rfl
    needs := keyedBy (·.1) base.nodes table.nodes.length body.needs
    needs_eq := rfl
    cells := keyedBy (·.index) base.nodes table.nodes.length body.cells
    cells_eq := rfl
    parents := table.loops.toArray.map fun L => L.parent.map (· - base.loops)
    parents_eq := rfl }

/-- Node `k` read off `nodes` is the table's node `k`. -/
@[simp] theorem Env.nodes_getElem? (env : Env) (k : ℕ) :
    env.nodes[k]? = env.table.nodes[k]? := by
  rw [env.nodes_eq, List.getElem?_toArray]

/-- `nodes` holds one entry per node of the table. -/
@[simp] theorem Env.nodes_size (env : Env) : env.nodes.size = env.table.nodes.length := by
  rw [env.nodes_eq, List.size_toArray]

/-- Arguments read off `args` are those of the table's node. -/
@[simp] theorem Env.args_getElem? (env : Env) (k : ℕ) :
    env.args[k]? = (env.table.nodes[k]?).map (·.args.toArray) := by
  rw [env.args_eq, Array.getElem?_map, List.getElem?_toArray]

/-- Arguments read off `args` for a node of the table are its own. -/
theorem Env.args_at (env : Env) {k : ℕ} (hk : k < env.table.nodes.length) :
    (env.args[k]?).getD #[] = env.table.nodes[k].args.toArray := by
  rw [env.args_getElem?, List.getElem?_eq_getElem hk]
  rfl

/-- C's selector record of selector `s`, read off `gates`. -/
def Env.gateAt (env : Env) (s : ℕ) : Option (ℕ × ℕ) :=
  keyedAt env.gates (·.1) (keyBase (·.1) env.body.gates) env.body.gates s

/-- `gateAt` finds the selector record searching C's selectors finds. -/
theorem Env.gateAt_eq (env : Env) (s : ℕ) : env.gateAt s = env.body.gates.find? (·.1 == s) :=
  keyedAt_eq env.gates_eq s

/-- Row `k` read off `rows` is C's row of node `k`. -/
@[simp] theorem Env.rows_getElem? (env : Env) (k : ℕ) : env.rows[k]? = env.body.rows[k]? := by
  rw [env.rows_eq, List.getElem?_toArray]

/-- C's face record of node `m`, counted from G's first. -/
def Env.faceAt (env : Env) (m : ℕ) : Option Certificate.Place :=
  keyedAt env.faces (·.index) env.base.nodes env.body.faces m

/-- Faces C records node `m`'s readers to take, counted from G's first. -/
def Env.needAt (env : Env) (m : ℕ) : Option (ℕ × Certificate.Faces) :=
  keyedAt env.needs (·.1) env.base.nodes env.body.needs m

/-- C's cell record of node `m`, counted from G's first. -/
def Env.cellAt (env : Env) (m : ℕ) : Option Certificate.Place :=
  keyedAt env.cells (·.index) env.base.nodes env.body.cells m

/-- `faceAt` finds the face record searching C's faces finds. -/
@[simp] theorem Env.faceAt_eq (env : Env) (m : ℕ) :
    env.faceAt m = env.body.faces.find? (·.index == m) :=
  keyedAt_eq env.faces_eq m

/-- `needAt` finds the need record searching C's needs finds. -/
@[simp] theorem Env.needAt_eq (env : Env) (m : ℕ) :
    env.needAt m = env.body.needs.find? (·.1 == m) :=
  keyedAt_eq env.needs_eq m

/-- `cellAt` finds the cell record searching C's cells finds. -/
@[simp] theorem Env.cellAt_eq (env : Env) (m : ℕ) :
    env.cellAt m = env.body.cells.find? (·.index == m) :=
  keyedAt_eq env.cells_eq m

/-- Box of class `c` of scope `sc`, as `frameBoxes` lists the classes. -/
def Env.classBox (env : Env) : Option ℕ → ℕ → Option (List Progression)
  | none, c => if c = 0 then some [] else none
  | some l, c => (env.classIndex[l]?).bind (·.boxes[c]?)

/-- Classes of scope `sc` meeting box `B`, each with its index as `frameBoxes` lists them. -/
def Env.meeting (env : Env) : Option ℕ → List Progression → List (List Progression × ℕ)
  | none, B => if B.isEmpty then [([], 0)] else []
  | some l, B =>
    match env.classIndex[l]? with
    | some ix => (CutTree.meeting ix.depth ix.tree B).filterMap fun C => (ix.ranks[C]?).map (C, ·)
    | none => []

/-- Whether box `B` meets a class of loop `l` on whose passes the loop does not run. -/
def Env.meetsOutside (env : Env) (l : ℕ) (B : List Progression) : Bool :=
  match env.classIndex[l]? with
  | some ix => (CutTree.meeting ix.depth ix.tree B).any fun C => !ix.ranks.contains C
  | none => false

/-- Ranks of the passes of boxes `Ds` of the classes of scope `owner`, read off its cut's tree. -/
def Env.ranksOf (env : Env) (owner : Option ℕ) (Ds : List (List Progression)) : RankIndex :=
  match owner.bind (env.classIndex[·]?) with
  | some ix => RankIndex.of ix.depth ix.tree Ds
  | none => RankIndex.of 0 () Ds

/-- Whether node `k` of the table, counted from its first, runs in frame `it` of
its scope: its guard marks the iteration, as G's `nodeStep` decides, and a call's
result only where the call's selector marks it, where G's `runCall` writes it. -/
def Env.runsAt (env : Env) (k : ℕ) (it : Iteration) : Bool :=
  Graph.marks env.cx.graph it.inside ((env.guards[k]?).getD .every) == some true &&
    match ((env.nodes[k]?).map (·.op) : Option Graph.Op) with
    | some (.returned i) =>
      (env.cx.calls[i]?).any fun c => Graph.marks env.cx.graph it.inside c.selector == some true
    | _ => true

/-- Node `k`'s row in the frames of its scope, counted from each frame's first. -/
def Env.row (env : Env) (k : ℕ) : ℕ := (env.rows[k]?).getD 0

/-- Row `Env.of` reads for node `k` is C's row of the node. -/
theorem Env.of_row (cx : Context) (index : ℕ) (table : Graph.Table) (base : Base)
    (body : Certificate.Body) (lcs : Array LoopClasses) (k : ℕ) :
    (Env.of cx index table base body lcs).row k = (body.rows[k]?).getD 0 := by
  simp only [Env.row, Env.rows_getElem?]
  rfl

/-- Point of global index `g` of loop `l`, read off the loop's classes. It is
`none` past the loop's passes and refused where no class holds the pass. -/
def Env.pointOf (env : Env) (l g : ℕ) : Except Refusal (Option (List ℕ)) := do
  let some lc := env.lcs[l]? | return none
  if lc.total ≤ g then return none
  match lc.runs.select (g / (lc.trip + 1)) with
  | some p => return some (p ++ [g % (lc.trip + 1)])
  | none =>
    throw (.record env.index s!"loop {lc.index} holds no pass of global index {g} in its classes")

/-- Frame of global index `g` of loop `l` read off the loop's classes (`passFrame`).
It is `none` past the loop's passes and refused where no class holds the pass. -/
def Env.frameOf (env : Env) (l g : ℕ) : Except Refusal (Option Iteration) := do
  return (← env.pointOf l g).map (passFrame env.lcs env.table.loops.length (some l))

/-- Global index of the exit of the run of loop `c` in frame `q` of its parent's
scope, read off the classes, `none` where the loop does not run there. -/
def Env.exitOf (env : Env) (c q : ℕ) : Except Refusal (Option ℕ) := do
  let some lc := env.lcs[c]? | return none
  let z ← match lc.parent with
    | none => pure (if q = 0 then some [] else none)
    | some p => env.pointOf p q
  return z.bind fun z => if runsOn lc z then some (lc.global (z ++ [lc.trip])) else none

/-- Frame `p` of scope `scope` read off the classes. It is the one frame
of the block at table top and the frame `Env.frameOf` reads for a loop. -/
def Env.scopeFrame (env : Env) : Option ℕ → ℕ → Except Refusal (Option Iteration)
  | none, 0 => pure (some .top)
  | none, _ + 1 => pure none
  | some l, p => env.frameOf l p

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

/-- Inputs of the table that its callers key on its `args` bus, in slot
order, which are all its inputs but those passed by tape (`Context.passes`). -/
def Env.keyed (env : Env) : List ℕ :=
  ((inputsBySlot env.table env.base.nodes).zipIdx.filter fun (_, j) =>
    !env.cx.passes env.index j).map (·.1)

/-- Boxes of the pass classes of scope `owner` whose passes G's `marks` marks by `rows`, read
on each class's first pass. Refused where `marks` reads a column of a loop a pass is not in. -/
def Env.markedBoxes (env : Env) (owner : Option ℕ) (rows : Graph.Rows) (what : String) :
    Except Refusal (List (List Progression)) :=
  (frameBoxes env.lcs owner).filterMapM fun D =>
    match Graph.marks env.cx.graph
        (passInside env.lcs (pointAt D (D.map fun _ => 0)) env.table.loops.length owner) rows with
    | some m => pure (if m then some D else none)
    | none => throw (.record env.index s!"{what} runs on a column of a loop it is not in")

/-- Every iteration of every loop before its exit has a path that takes it, as G's `runLoop`
needs to pass its states on: where no path does, or one reads a column of a loop the iteration
is not in, G's run refuses whether or not a state is live. -/
def Env.paths (env : Env) : Checked := do
  for (L, l) in env.table.loops.zipIdx do
    for D in frameBoxes env.lcs (some l) do
      let y := pointAt D (D.map fun _ => 0)
      if y.getD (D.length - 1) 0 < L.trip then
        require (firstPath env.cx.graph (passInside env.lcs y env.table.loops.length (some l))
            L.paths).isSome
          (.record env.index s!"no path of loop {env.base.loops + l} takes its iteration \
            {((env.lcs[l]?).map (·.global y)).getD 0}")

/-- Every guard marks or leaves each frame of its node's
scope, as G's `nodeStep` needs: a guard reading a column of
a loop the frame is not in refuses G's run, read or not. -/
def Env.guarded (env : Env) : Checked := do
  for k in List.range env.table.nodes.length do
    let sc := (env.scopes[k]?).getD none
    for D in frameBoxes env.lcs sc do
      require (Graph.marks env.cx.graph (passInside env.lcs (pointAt D (D.map fun _ => 0))
          env.table.loops.length sc) ((env.guards[k]?).getD .every)).isSome
        (.record env.index
          s!"node {env.base.nodes + k}'s guard runs on a column of a loop it is not in")

/-- Classes each node of a table is live in, a bit per node and class of its scope, eight to a byte:
node `k` has `counts[k]` bits from bit `starts[k]`, and bit `i` is bit `i % 8` of byte `i / 8`. -/
structure LiveBits where
  counts : Array ℕ
  starts : Array ℕ
  /-- Node `k`'s bits start where those of the nodes before it end, which keeps them apart. -/
  starts_eq : starts = (prefixSums 0 counts.toList).toArray
  bytes : ByteArray
  /-- Bytes enough for the bits of every node. -/
  size_eq : bytes.size = (counts.toList.sum + 7) / 8

/-- Bits of nodes whose scopes have `counts` classes each, none set. -/
def LiveBits.of (counts : Array ℕ) : LiveBits :=
  ⟨counts, (prefixSums 0 counts.toList).toArray, rfl,
    ⟨Array.replicate ((counts.toList.sum + 7) / 8) 0⟩, Array.size_replicate⟩

/-- Whether node `k` has class `p` in its scope. -/
def LiveBits.has (live : LiveBits) (k p : ℕ) : Bool := (live.counts[k]?).any (p < ·)

/-- Position of node `k`'s bit for class `p` of its scope. -/
def LiveBits.bit (live : LiveBits) (k p : ℕ) : ℕ := live.starts.getD k 0 + p

/-- Whether node `k` is live in class `p` of its scope. -/
def isLive (live : LiveBits) (k p : ℕ) : Bool :=
  live.has k p && (live.bytes[live.bit k p / 8]?).any fun w => w.toNat.testBit (live.bit k p % 8)

/-- Bits `live` with node `k` live in class `p` of its scope where it has that class. -/
def LiveBits.set (live : LiveBits) (k p : ℕ) : LiveBits :=
  if live.has k p then
    let i := live.bit k p
    let w := (live.bytes[i / 8]?).getD 0
    { live with
      bytes := live.bytes.set! (i / 8) (UInt8.ofNat (w.toNat ||| 2 ^ (i % 8)))
      size_eq := by rw [ByteArray.size_set!]; exact live.size_eq }
  else live

/-- Nodes found live, by class of their scope, the ones still to
follow back, and the node and box of each read already followed. -/
structure Sweep where
  live : LiveBits
  work : List (ℕ × ℕ)
  seen : Std.HashSet (ℕ × List Progression)

/-- Marks node `k` live in class `p` of its scope where it has that class and is not live yet. -/
def Sweep.mark (s : Sweep) (k p : ℕ) : Sweep :=
  if s.live.has k p && !isLive s.live k p then
    { s with live := s.live.set k p, work := (k, p) :: s.work }
  else s

/-- Reader of a node of G in its run, as a refusal of the read names it. -/
inductive LiveReader where
  /-- Node of G by its index, which reads its operands, a state its start and its path's value. -/
  | node (n : ℕ)
  /-- Effect of G by its index, which reads its operands. -/
  | effect (i : ℕ)
  /-- Call of G by its index, which reads its arguments. -/
  | call (i : ℕ)
  /-- G's run, which refuses where a builtin that can refuse does. -/
  | run
  /-- Table's answer to its callers, which reads its results and the inputs they key. -/
  | answer

/-- Read of G's node `node` that `reader` makes on each pass of box
`box` of scope `scope`, on the row `off` rows past the pass's first. -/
structure LiveRead where
  scope : Option ℕ
  box : List Progression
  off : ℕ
  node : ℕ
  reader : LiveReader

/-- Read of operand `a` that `reader` makes on each pass of box `box` of scope
`scope`, on the row `off` rows past the pass's first, `none` for a constant. -/
def LiveRead.of (scope : Option ℕ) (box : List Progression) (off : ℕ) (reader : LiveReader) :
    Graph.Arg → Option LiveRead
  | .node m => some ⟨scope, box, off, m, reader⟩
  | .const _ => none

/-- Innermost scope holding both scope `a` and scope `b`, out along their loops' parents. -/
def Env.meet (env : Env) (a b : Option ℕ) : Option (Option ℕ) :=
  (outwardIn env.parents env.table.loops.length a).find?
    (outwardIn env.parents env.table.loops.length b).contains

/-- Box of the passes of scope `target` that a read made on box `box` of scope `scope`
reaches, out to the scope holding both and in through the exit of each loop below it. -/
def Env.readBox (env : Env) (scope : Option ℕ) (box : List Progression) (target : Option ℕ) :
    Option (List Progression) := do
  let fuel := env.table.loops.length
  let down := outwardIn env.parents fuel target
  let meet ← env.meet scope target
  let entered ← (down.takeWhile (· != meet)).reverse.mapM id
  let kept := ((meet.bind fun l => env.lcs[l]?).map (·.dims.length)).getD 0
  pure (box.take kept ++ entered.map fun l => ⟨((env.lcs[l]?).map (·.trip)).getD 0, 1, 1⟩)

/-- Words that name `reader` in a refusal of its read, a node of G with its kind. -/
def Env.readerText (env : Env) : LiveReader → String
  | .node n =>
    match ((env.nodes[n - env.base.nodes]?).map (·.op) : Option Graph.Op) with
    | some (.prim _) => s!"node {n}, a builtin,"
    | some .select => s!"node {n}, a select,"
    | some .gather => s!"node {n}, a gather,"
    | some .commit => s!"node {n}, a commit,"
    | some .state => s!"node {n}, a state,"
    | some .stream => s!"node {n}, a stream,"
    | _ => s!"node {n}"
  | .effect i => s!"effect {i}"
  | .call i => s!"call {i}"
  | .run => "G's run"
  | .answer => "its answer"

/-- Node read `r` names, counted from the table's first, with the box of the passes of its scope
`r` reaches (`Env.readBox`). Refused where `r` names no node of the table or reaches no pass. -/
def Env.readKey (env : Env) (r : LiveRead) : Except Refusal (ℕ × List Progression) := do
  let refuse := Refusal.record env.index
  require (inRange env.base.nodes env.nodes.size r.node)
    (refuse s!"{env.readerText r.reader} reads node {r.node}, which is no node of the table")
  let k := r.node - env.base.nodes
  let some box := env.readBox r.scope r.box ((env.scopes[k]?).getD none)
    | throw (refuse s!"{env.readerText r.reader} reads node {r.node} on no pass of the node's \
        own scope")
  pure (k, box)

/-- Refusal of read `r` off a pass. Its node, node `k` of the table, has no value on the first pass
of class `C` of its scope `here`, which its guard does not mark or on which, for a call's result,
the call does not run. The refusal names the reader, the node, the pass and which of the two. -/
def Env.offPass (env : Env) (r : LiveRead) (k : ℕ) (here : Option ℕ) (C : List Progression) :
    Refusal :=
  let y := pointAt C (C.map fun _ => 0)
  let place : String := match here with
    | some l =>
      let pass := ((env.lcs[l]?).map fun (lc : LoopClasses) => lc.global y).getD 0
      s!"on pass {pass} of loop {env.base.loops + l}"
    | none => "in the frame at table top"
  let marked := Graph.marks env.cx.graph (passFrame env.lcs env.table.loops.length here y).inside
    ((env.guards[k]?).getD .every) == some true
  let why := if marked then "where the call it is a result of does not run"
    else s!"which node {r.node}'s guard does not mark"
  .record env.index s!"{env.readerText r.reader} reads node {r.node} {place}, {why}"

/-- Classes of node `k`'s scope holding a pass of box `box`, the node counted from the table's first
and read by `r`. Refused, in words that name `r`'s reader, where the box reaches a pass the node's
loop does not run, or a class on whose first pass the node has no value (`Env.offPass`). -/
def Env.boxTargets (env : Env) (r : LiveRead) (k : ℕ) (box : List Progression) :
    Except Refusal (List ℕ) := do
  let here := (env.scopes[k]?).getD none
  require (here.all fun l => !env.meetsOutside l box)
    (.record env.index s!"{env.readerText r.reader} reads node {r.node} on a pass that node \
      {r.node}'s loop does not run")
  let hits := env.meeting here box
  match hits.find? fun (C, _) => !env.runsAt k (passFrame env.lcs env.table.loops.length here
      (pointAt C (C.map fun _ => 0))) with
  | some (C, _) => throw (env.offPass r k here C)
  | none => pure (hits.map (·.2))

/-- Marks the node read `r` names live in each class of its scope holding a pass `r`
reaches, passing over a node and box it followed before, which would mark nothing new. -/
def Sweep.reach (s : Sweep) (env : Env) (r : LiveRead) : Except Refusal Sweep := do
  let (k, box) ← env.readKey r
  if s.seen.contains (k, box) then return s
  let cs ← env.boxTargets r k box
  pure { cs.foldl (fun s c => s.mark k c) s with seen := s.seen.insert (k, box) }

/-- Reads of the table's observable events, each made on a box of
passes where the event runs, on the row its constraint reads it on. -/
def Env.seedReads (env : Env) : Except Refusal (List LiveRead) := do
  let refuse := Refusal.record env.index
  let effects ← env.table.effects.zipIdx.flatMapM fun (e, i) => do
    let owner := e.owner.map (· - env.base.loops)
    let what := s!"effect {env.base.effects + i}"
    (← env.markedBoxes owner e.selector what).flatMapM fun D =>
      e.args.filterMapM fun a =>
        match a with
        | .const _ => pure none
        | .node m =>
          match env.ready owner (m - env.base.nodes) with
          | some r => pure (some ⟨owner, D, r, m, .effect (env.base.effects + i)⟩)
          | none => throw (refuse s!"{what} reads node {m} of a loop outside its own")
  let calls ← env.table.calls.zipIdx.flatMapM fun (c, i) => do
    let owner := c.owner.map (· - env.base.loops)
    let row := ((env.body.calls[i]?).map (·.row)).getD 0
    let boxes ← env.markedBoxes owner c.selector s!"call {env.base.calls + i}"
    pure (boxes.flatMap fun D => c.args.zipIdx.filterMap fun (a, j) =>
      match a with
      | .node m =>
        some ⟨owner, D, if env.cx.passes c.table j then env.row (m - env.base.nodes) else row, m,
          .call (env.base.calls + i)⟩
      | .const _ => none)
  let refusing := env.table.nodes.zipIdx.flatMap fun (node, k) =>
    let here := (env.scopes[k]?).getD none
    if refuses node then
      ((frameBoxes env.lcs here).filter fun D => env.runsAt k
        (passFrame env.lcs env.table.loops.length here (pointAt D (D.map fun _ => 0)))).map
          fun D => ⟨here, D, env.row k, env.base.nodes + k, .run⟩
    else []
  let ready := env.table.results.map fun
    | .node m => (env.ready none (m - env.base.nodes)).getD 0
    | .const _ => 0
  let inputs := env.keyed
  let keyed := (inputs.map fun m => env.row (m - env.base.nodes)).foldl max 0
  let tops : List LiveRead :=
    if env.index > 0 then
      env.table.results.filterMap (LiveRead.of none [] (ready.foldl max 0) .answer) ++
        if env.table.protocol matches .args then inputs.map fun m => ⟨none, [], keyed, m, .answer⟩
        else []
    else []
  pure (effects ++ calls ++ refusing ++ tops)

/-- Slot of its table's tape that a stream with tape `tape` reads on iteration `k`
of its loop, a negative number where the slot lies before the table's tape. -/
def tapeSlot (tape : Graph.Tape) (k : ℕ) : ℤ :=
  (tape.base : ℤ) + tape.stride * ((k : ℤ) - tape.first)

/-- Whether a stream with tape `tape` reads a slot of its table's tape on iteration `k` of its
loop, which is where `k` is one of the tape's iterations and its slot is not negative. -/
def streamsOn (tape : Graph.Tape) (k : ℕ) : Bool :=
  decide (tape.first ≤ k ∧ k < tape.first + tape.count ∧ 0 ≤ tapeSlot tape k)

/-- Bit the test of a select holds on every pass of box `D` of scope `here`, where
the test is a node reading a fixed column of G that holds one bit on every class
of the node's scope a read from `D` reaches, and `none` for any other test. -/
def Env.testBit (env : Env) (here : Option ℕ) (D : List Progression) (test : Graph.Arg) :
    Option Bool := do
  let .node t := test | none
  guard (inRange env.base.nodes env.nodes.size t)
  let k := t - env.base.nodes
  let .column col ← (env.nodes[k]?).map (·.op) | none
  let target := (env.scopes[k]?).getD none
  let box ← env.readBox here D target
  let bits ← (env.meeting target box).mapM fun (C, _) =>
    match Graph.column env.cx.graph
        (passInside env.lcs (pointAt C (C.map fun _ => 0)) env.table.loops.length target) col with
    | some (.word 1 b) => some (b.getLsbD 0)
    | _ => none
  let bit ← bits.head?
  guard (bits.all (· == bit))
  pure bit

/-- Reads node `k` makes live on the passes of class `c` of its scope, each on a box of
the passes making it and on the row its constraint reads it on. A state's path is read on
the passes before, split by their classes, and a stream's elements one pass at a time.
A select whose test reads a fixed column of G reads the test and the arm its bit
picks on the class (`Env.testBit`), and any other select reads its three operands. -/
def Env.classReads (env : Env) (k c : ℕ) : Except Refusal (List LiveRead) := do
  let refuse := Refusal.record env.index
  let fuel := env.table.loops.length
  let n := env.base.nodes + k
  let some node := env.nodes[k]? | pure []
  let here := (env.scopes[k]?).getD none
  let some D := env.classBox here c | pure []
  let it := passFrame env.lcs fuel here (pointAt D (D.map fun _ => 0))
  match node.op with
  | .state =>
    let some l := here | throw (refuse s!"state {n} is in no loop")
    let some L := env.table.loops[l]? | throw (refuse s!"state {n} is in no loop")
    let some si := L.states.findIdx? (·.node == n) | throw (refuse s!"node {n} is no state")
    let some Q := D.getLast? | pure []
    let starts : List LiveRead := match Q.contains 0, L.states[si]? with
      | true, some st =>
        (LiveRead.of (env.parents[l]?).join D.dropLast
          (((env.lcs[l]?).map (·.start)).getD 0) (.node n) st.start).toList
      | _, _ => []
    let some J := Q.inter ⟨1, 1, L.trip⟩ | pure starts
    let block := ((env.body.loops[l]?).map (·.block)).getD 1
    let before := D.dropLast ++ [⟨J.first - 1, J.step, J.count⟩]
    let paths ← (env.meeting here before).filterMapM fun (C, _) => do
      let some B := boxInter before C | pure none
      let prev := passFrame env.lcs fuel here (pointAt B (B.map fun _ => 0))
      match firstPath env.cx.graph prev.inside L.paths with
      | some q =>
        match (L.paths[q]?).bind (·.next[si]?) with
        | some a => pure (LiveRead.of here B (block - 1) (.node n) a)
        | none => throw (refuse s!"a path of loop {env.base.loops + l} passes state {n} nothing")
      | none => throw (refuse s!"no path of loop {env.base.loops + l} takes an iteration")
    pure (starts ++ paths)
  | .prim _ | .gather | .commit =>
    pure (node.args.filterMap (LiveRead.of here D (env.row k) (.node n)))
  | .select =>
    let read := match node.args with
      | [test, x, y] =>
        match env.testBit here D test with
        | some bit => [test, if bit then x else y]
        | none => node.args
      | args => args
    pure (read.filterMap (LiveRead.of here D (env.row k) (.node n)))
  | .stream =>
    let last := passFrame env.lcs fuel here (pointAt D (D.map (·.count - 1)))
    require it.inside.head?.isSome
      (refuse s!"stream {n} is live outside every loop, where G's run streams it nothing")
    match env.table.tapes.find? (·.1 == n) with
    | some (_, tape) =>
      require (streamsOn tape it.index && streamsOn tape last.index)
        (refuse s!"stream {n} is live in iterations {it.index} through {last.index}, in some of \
          which its tape streams it nothing")
      pure []
    | none =>
      let args := (env.args[k]?).getD #[]
      require (last.index < args.size)
        (refuse s!"stream {n} is live in iterations {it.index} through {last.index}, past the \
          {args.size} elements it streams")
      pure ((points D).filterMap fun y =>
        (args[(passFrame env.lcs fuel here y).index]?).bind
          (LiveRead.of here (y.map fun v => ⟨v, 1, 1⟩) (env.row k) (.node n)))
  | .column col =>
    let some C := env.cx.columns[col]? | throw (refuse s!"fixed column {col} is none of G's")
    require (it.inside.any (·.1 == C.owner))
      (refuse s!"node {n} reads fixed column {col} live outside the column's loop, where \
        G's run gives it no value")
    pure []
  | .placeholder | .recurred => throw (refuse s!"node {n} is live, where G's run gives it no value")
  | _ => pure []

/-- Liveness of one table by classes. It holds the classes each node is live in, node by node
from the table's first and class by class of its scope, and every live read of a node. -/
structure ClassLiveness where
  live : LiveBits
  reads : Array LiveRead

/-- Liveness of table `index` by classes. It marks live each class of a node's scope
holding a pass where the node's value reaches an observable event (`Env.seedReads`),
following each live class back through its reads (`Env.classReads`), and records
every read of a live node or an event. It is held to what it finds. Every node found
live runs on its class, and every read names a node live in each class it reaches. -/
def classLiveness (env : Env) : Except Refusal ClassLiveness := do
  let refuse := Refusal.record env.index
  let seeds ← env.seedReads
  let counts := env.scopes.map fun
    | none => 1
    | some l => ((env.classIndex[l]?).map (·.boxes.size)).getD 0
  let mut s : Sweep := ⟨LiveBits.of counts, [], {}⟩
  for r in seeds do
    s ← s.reach env r
  let total := s.live.counts.foldl (· + ·) 0
  for _ in [0:total + 1] do
    match s.work with
    | [] => break
    | (k, c) :: rest =>
      s := { s with work := rest }
      for r in ← env.classReads k c do
        s ← s.reach env r
  let pairs := (List.range s.live.counts.size).flatMap fun k =>
    ((List.range (s.live.counts.getD k 0)).filter (isLive s.live k)).map (k, ·)
  for (k, c) in pairs do
    let here := (env.scopes[k]?).getD none
    let some D := env.classBox here c
      | throw (refuse s!"node {env.base.nodes + k} is found live in a class its scope lacks")
    require (env.runsAt k (passFrame env.lcs env.table.loops.length here
        (pointAt D (D.map fun _ => 0))))
      (refuse s!"node {env.base.nodes + k} is found live in a class of its scope it does not \
        run in")
  let followed ← pairs.flatMapM fun (k, c) => env.classReads k c
  let mut reads : Array LiveRead := #[]
  let mut checked : Std.HashSet (ℕ × List Progression) := {}
  for r in seeds ++ followed do
    let (k, box) ← env.readKey r
    if !checked.contains (k, box) then
      let cs ← env.boxTargets r k box
      require (cs.all (isLive s.live k))
        (refuse s!"node {env.base.nodes + k}, read live, is not found live in a class it is \
          read in")
      checked := checked.insert (k, box)
    reads := reads.push r
  if env.index > 0 && env.table.protocol matches .args then
    let inputs := env.keyed.map (· - env.base.nodes)
    let row := (inputs.map env.row).foldl max 0
    for k in inputs do
      if isLive s.live k 0 then
        reads := reads.push ⟨none, [], row, env.base.nodes + k, .answer⟩
  pure ⟨s.live, reads⟩

end Heka.Check
