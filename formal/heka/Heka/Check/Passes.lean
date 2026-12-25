-- SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
-- SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
-- SPDX-License-Identifier: MIT OR Apache-2.0

module

public import Heka.Check.Tree

/-!
# Passes in classes

heka-check groups the passes of each loop into classes and runs each check once per
class instead of once per pass, which ties its work to the count of classes, at most
the bytes of the input for each loop, however many passes a loop runs. A check made
on one pass of a class holds on every pass of it when everything the check reads on
a pass takes one value on the class, and the classes are built to make that hold.

A pass is a point of counters, one per loop it stands in, outermost first, each counting
its loop's passes in one run (`LoopClasses.dims`). G's run numbers it by a global index,
the count of passes of the runs before it plus its own counter (`LoopClasses.global`),
and the schedule C gives places it on a row affine in its counters (`passRow`, `rowForm`).

A loop's classes are the boxes of one `cutBox` over its counters (`passClasses`), and the cut
reads everything a check reads on a pass. It reads its parent's reads, which puts each
class inside one class of the parent. It also reads the selectors and guards G decides on
the pass (`loopMarks`), the first pass and the exit of each run (`endsRead`), the columns
and streams of G (`columnReads`), and every fixed column of Π on each row the pass reads
(`rowRead`), the columns that repeat by no period there merged into one read (`fixedReads`).
Liveness on a pass reads how the loops inside it run there as well, and the cut reads
their run conditions (`innerConditions`), the rows each runs on, the guards of its nodes,
the selectors of the calls they are results of and the bounds of its streams. A condition that
a loop inside owns reaches the cut through that loop's runs on a first cut (`innerReads`).
A column read at a loop's global index splits at the pass of each breakpoint's rank
(`RankIndex.select`), and its period carries over to the counters through the loop's runs.
On each class the cut makes, every read of a check then takes one value, and the check made
on the class's first pass stands for each of its passes, with the rows bounded on its last.
-/

@[expose] public section

namespace Heka.Check

open Statement Hekate

/-- Class of a loop's passes, a box of the counters of the loops it stands in. -/
structure PassClass where
  box : List Progression
  /-- Whether the loop runs on the box's points, which makes them passes. -/
  member : Bool

/-- Pass classes of loop `index` of G, with what the checks read of the loop. -/
structure LoopClasses where
  index : ℕ
  /-- Position of the loop's parent in the table, `none` at table top. -/
  parent : Option ℕ
  trip : ℕ
  /-- Row of the loop's first pass, counted from the first row of its parent's pass. -/
  start : ℕ
  /-- Rows of one pass. -/
  block : ℕ
  /-- Rows from a pass's first holding every row its checks read, and the row after each. -/
  span : ℕ
  /-- Count of values of each counter, one per loop
  the loop stands in, outermost first, its own last. -/
  dims : List ℕ
  /-- Boxes of its parent's pass classes the loop runs on, the block's empty box at table top. -/
  runsIn : List (List Progression)
  /-- Ranks of the points of `runsIn` among the points of its parent's cut. -/
  runs : RankIndex
  /-- Reads of its parent's cut, among the reads of its own. -/
  outer : List BoxRead
  /-- Reads of its own cut. -/
  reads : List BoxRead
  classes : List PassClass
  /-- Tree of its own cut, built once for its classes and the runs of the loops inside it. -/
  tree : CutTree dims.length
  tree_eq : tree = cutTree dims reads

/-- Global index of the pass at point `x`, the passes of the runs before it plus its counter. -/
def LoopClasses.global (lc : LoopClasses) (x : List ℕ) : ℕ :=
  lc.runs.rank (x.take (lc.dims.length - 1)) * (lc.trip + 1) + x.getD (lc.dims.length - 1) 0

/-- Count of the loop's passes in one block. -/
def LoopClasses.total (lc : LoopClasses) : ℕ := lc.runs.size * (lc.trip + 1)

/-- Place values of counts `ns`, each coordinate weighing the product of the counts after it. -/
def radix : List ℕ → List ℕ
  | [] => []
  | _ :: ns => ns.prod :: radix ns

/-- Whether box `D` holds point `x`. -/
def holds (D : List Progression) (x : List ℕ) : Bool :=
  D.length == x.length && (D.zip x).all fun (Q, v) => Q.contains v

/-- Whether loop `K` runs on the pass at point `z` of its parent,
that is, whether one of the boxes it runs in holds the point. -/
def runsOn (K : LoopClasses) (z : List ℕ) : Bool := K.runs.has z

/-- Boxes of the pass classes of loop `p` of `lcs`, the block's empty box at table top. -/
def frameBoxes (lcs : Array LoopClasses) : Option ℕ → List (List Progression)
  | none => [[]]
  | some p => ((lcs[p]?).map fun P => (P.classes.filter PassClass.member).map PassClass.box).getD []

/-- Loops a pass at point `x` stands in, from loop `k`
out, with their global indices as G's run counts them. -/
def passInside (lcs : Array LoopClasses) (x : List ℕ) : ℕ → Option ℕ → List (ℕ × ℕ)
  | _, none => []
  | 0, some _ => []
  | fuel + 1, some k =>
    match lcs[k]? with
    | some lc => (lc.index, lc.global x) :: passInside lcs x fuel lc.parent
    | none => []

/-- Row of the pass at point `x` of loop `k` in its block, summed from `k`
out: each loop's first row plus its counter times the rows of one pass. -/
def passRow (lcs : Array LoopClasses) (x : List ℕ) : ℕ → Option ℕ → ℕ
  | _, none => 0
  | 0, some _ => 0
  | fuel + 1, some k =>
    match lcs[k]? with
    | some lc =>
      lc.start + x.getD (lc.dims.length - 1) 0 * lc.block + passRow lcs x fuel lc.parent
    | none => 0

/-- Frame of the pass at point `y` of scope `o`: its row,
the loops it stands in, and the position of its parent's frame. -/
def passFrame (lcs : Array LoopClasses) (fuel : ℕ) (o : Option ℕ) (y : List ℕ) : Iteration :=
  ⟨passRow lcs y fuel o, passInside lcs y fuel o,
    (o.bind fun k => (lcs[k]?).bind (·.parent)).bind fun p => (lcs[p]?).map (·.global y)⟩

/-- Loop `index` of G among loop `k` and the loops it stands in. -/
def enclosing (lcs : Array LoopClasses) (index : ℕ) : ℕ → Option ℕ → Option LoopClasses
  | _, none => none
  | 0, some _ => none
  | fuel + 1, some k => do
    let lc ← lcs[k]?
    if lc.index == index then some lc else enclosing lcs index fuel lc.parent

/-- Reads over a loop's counters that keep a value with breakpoints `breaks`
and period `period`, read at the global index of loop `o`, one value on each
class. One read holds a threshold at the pass of each breakpoint's rank, and
the period sits on the counter of `o` and, through its runs, outside it. -/
def columnReads (index : ℕ) (o : LoopClasses) (breaks : List ℕ) (period : ℕ) :
    Except Refusal (List BoxRead) := do
  let d := o.dims.length - 1
  let thresholds ← breaks.filterMapM fun b => do
    if o.total ≤ b then
      return none
    match o.runs.select (b / (o.trip + 1)) with
    | some p => return some (List.zipWith (· * ·) (radix o.dims) (p ++ [b % (o.trip + 1)])).sum
    | none =>
      throw (.record index s!"loop {o.index} holds no pass of global index {b} in its \
        classes, a breakpoint of a value read on its passes")
  let own : List BoxRead :=
    if period ≤ 1 then [] else [⟨#[], .nil, period, 0, List.replicate d 0 ++ [1], 1, []⟩]
  let runs := cycle (o.trip + 1) period
  let outer : List BoxRead :=
    if runs ≤ 1 then []
    else (cutSteps o.outer (o.dims.take d)).zipIdx.map fun (s, i) =>
      ⟨#[], .nil, s * runs, 0, List.replicate i 0 ++ [1], 1, []⟩
  pure (⟨rising thresholds, rising_lt _, 1, 0, radix o.dims, 1, []⟩ :: own ++ outer)

/-- Scope of each node of a table, counted from its first, with what each loop's checks read of
the table and of the body C gives it, and of the loops inside it, found once for all its loops. -/
structure Scopes where
  nodes : Array (Option ℕ)
  /-- Column each node's guard marks it by, `none` where its guard is no column. -/
  marks : Array (Option ℕ)
  /-- Per loop, the loops inside it at any depth. -/
  inside : Array (List ℕ)
  /-- Per loop, the nodes of the loops inside it that run under a guard
  marked by a column, as the result of a call or as a stream. -/
  conditioned : Array (List ℕ)
  /-- Op and argument count of each node, which the cut reads by index. -/
  ops : Array (Graph.Op × ℕ)
  /-- Parent of each loop, counted from the table's first, `none` at table top. -/
  parents : Array (Option ℕ)
  /-- Per loop, the nodes in its scope, counted from the table's first, in order. -/
  loopNodes : Array (List ℕ)
  /-- Per loop, the selectors of its paths. -/
  paths : Array (List Graph.Rows)
  /-- Per loop, the `rows` of the loops it holds directly. -/
  childRows : Array (List Graph.Rows)
  /-- Per loop, the rows on which each guarded node in its scope runs. -/
  guardRows : Array (List Graph.Rows)
  /-- Per loop, the selectors of the effects it runs. -/
  effectRows : Array (List Graph.Rows)
  /-- Per loop, the selectors of the calls it makes. -/
  callRows : Array (List Graph.Rows)
  /-- Per loop, the rows C gives the nodes in its scope. -/
  nodeRows : Array (List ℕ)
  /-- Per loop, the rows C gives the calls it makes. -/
  callEnds : Array (List ℕ)
  /-- Per loop, the row past each run of the loops it holds directly. -/
  runEnds : Array (List ℕ)
  /-- Per node, a pair of breakpoints for each root of C that ties one of its elements. -/
  ties : Array (List (List ℕ))

/-- Scopes of the nodes of table `table`, whose first node is `base.nodes`,
with what each loop holds of the table and of its body `b`, and the loops
inside each loop and the nodes there that carry a run condition. -/
def Scopes.of (table : Graph.Table) (base : Base) (b : Certificate.Body) : Scopes :=
  let fuel := table.loops.length
  let nodes := (List.range table.nodes.length).toArray.map fun m => scope table (base.nodes + m)
  let parents := table.loops.toArray.map fun L => L.parent.map (· - base.loops)
  let around (p : ℕ) : List ℕ := (outwardIn parents fuel (parents[p]?).join).filterMap id
  let rel (o : Option ℕ) : Option ℕ :=
    o.bind fun p => if base.loops ≤ p then some (p - base.loops) else none
  let nodeScope (m : ℕ) : Option ℕ := (nodes[m]?).getD (scope table (base.nodes + m))
  let tied (r : Certificate.Roots) : Option ℕ :=
    match r.demand with
    | .element s _ => if base.nodes ≤ s then some (s - base.nodes) else none
    | _ => none
  let pair (r : Certificate.Roots) : List ℕ :=
    match r.demand with
    | .element _ e => [e, e + 1]
    | _ => []
  let marks := table.guards.foldr (init := Array.replicate table.nodes.length none) fun g marks =>
    if base.nodes ≤ g.1 then
      marks.modify (g.1 - base.nodes) fun _ =>
        match g.2 with
        | .marked c => some c
        | _ => none
    else marks
  let inside := (List.range fuel).foldl (init := Array.replicate fuel []) fun inside p =>
    (around p).foldl (fun inside a => inside.modify a (p :: ·)) inside
  let conditioned := table.nodes.zipIdx.foldl (init := Array.replicate fuel [])
    fun conditioned (node, m) =>
      match (nodes[m]?).join with
      | some p =>
        if ((marks[m]?).join.isSome || node.op matches .returned _ | .stream) then
          (around p).foldl (fun conditioned a => conditioned.modify a (m :: ·)) conditioned
        else conditioned
      | none => conditioned
  ⟨nodes, marks, inside, conditioned,
    table.nodes.toArray.map fun node => (node.op, node.args.length),
    parents, bucketsBy (fun m => (nodes[m]?).join) id fuel (List.range table.nodes.length),
    table.loops.toArray.map fun L => L.paths.map (·.selector),
    bucketsBy (rel ·.parent) (·.rows) fuel table.loops,
    bucketsBy (fun g => scope table g.1) (·.2) fuel table.guards,
    bucketsBy (rel ·.owner) (·.selector) fuel table.effects,
    bucketsBy (rel ·.owner) (·.selector) fuel table.calls,
    bucketsBy (nodeScope ·.2) (·.1) fuel b.rows.zipIdx,
    bucketsBy (rel ·.1.owner) (·.2.row) fuel (table.calls.zip b.calls),
    bucketsBy (rel ·.1.parent) (fun p => p.2.start + p.2.rows) fuel (table.loops.zip b.loops),
    bucketsBy tied pair table.nodes.length b.roots⟩

/-- Marks G reads on each pass of loop `k` of the table, its scopes `sc`, which are its
children's `rows`, its paths' selectors, the guards of the nodes it holds with the selectors
of the calls they return from, and the selectors of the effects and calls it runs. -/
def loopMarks (cx : Context) (sc : Scopes) (k : ℕ) : List Graph.Rows :=
  sc.childRows.getD k [] ++ sc.paths.getD k [] ++ sc.guardRows.getD k [] ++
    (sc.loopNodes.getD k []).filterMap (fun m =>
      match ((sc.ops[m]?).map (·.1) : Option Graph.Op) with
      | some (.returned i) => (cx.calls[i]?).map (·.selector)
      | _ => none) ++
    sc.effectRows.getD k [] ++ sc.callRows.getD k []

/-- Global indices on which whether G's run streams an element off `tape` may change: its first,
past its last, and past the last whose slot is on the tape where its stride runs backward. -/
def tapeBreaks (tape : Graph.Tape) : List ℕ :=
  [tape.first, tape.first + tape.count] ++
    if tape.stride < 0 then [tape.first + tape.base / tape.stride.natAbs + 1] else []

/-- Run conditions G decides on the passes of the loops inside loop `k` of the table, its
scopes `sc`, as the columns marking the rows of each loop below its children, the guards of
the nodes there and the selectors of the calls they are results of, each column once, and each
stream there with its loop and the breakpoints of its bounds on that loop's global index. -/
def innerConditions (cx : Context) (table : Graph.Table) (base : Base) (sc : Scopes) (k : ℕ) :
    List ℕ × List (ℕ × List ℕ) :=
  let marked : Graph.Rows → Option ℕ
    | .marked c => some c
    | _ => none
  let nodes := sc.conditioned.getD k []
  let rows := (sc.inside.getD k []).filterMap fun p =>
    (table.loops[p]?).bind fun L =>
      if L.parent == some (base.loops + k) then none else marked L.rows
  let selectors := nodes.filterMap fun m =>
    match ((sc.ops[m]?).map (·.1) : Option Graph.Op) with
    | some (.returned i) => (cx.calls[i]?).bind (marked ·.selector)
    | _ => none
  let streams := nodes.filterMap fun m =>
    match sc.ops[m]?, (sc.nodes[m]?).join with
    | some (op, count), some p =>
      if op matches .stream then
        some (p, ((table.tapes.find? (·.1 == base.nodes + m)).map (tapeBreaks ·.2)).getD
          [count])
      else none
    | _, _ => none
  let guards := nodes.filterMap fun m => (sc.marks[m]?).join
  (dedupSorted (rows ++ guards ++ selectors).mergeSort, streams)

/-- First row and step on each counter of the rows of loop `k`'s
passes, outermost first: each loop's first row and one pass's rows. -/
def rowForm (lcs : Array LoopClasses) : ℕ → Option ℕ → ℕ × List ℕ
  | _, none => (0, [])
  | 0, some _ => (0, [])
  | fuel + 1, some k =>
    match lcs[k]? with
    | some lc =>
      ((rowForm lcs fuel lc.parent).1 + lc.start, (rowForm lcs fuel lc.parent).2 ++ [lc.block])
    | none => (0, [])

/-- Count of rows from a pass's first that holds every row the checks
read on a pass of loop `k`, and the row after each, its scopes `sc`. -/
def loopSpan (sc : Scopes) (k : ℕ) (l : Certificate.Loop) : ℕ :=
  (l.block :: sc.nodeRows.getD k [] ++ sc.callEnds.getD k [] ++ sc.runEnds.getD k []).foldl max 0
    + 2

/-- Read on which a pass of `lc` is its run's first, a later one
before its exit, or its exit, one of the three on each class. -/
def endsRead (lc : LoopClasses) : BoxRead :=
  ⟨rising [1, lc.trip], rising_lt _, 1, 0, List.replicate (lc.dims.length - 1) 0 ++ [1], 1, []⟩

/-- Fixed column `col` of Π as the checks read it, in a table of `blocks` blocks of `block` rows
and `2 ^ numVars` rows in all, with its shape, every breakpoint of the shape over the table,
and each row of a block on which the value of some block may change, once and in order. -/
structure FixedRead where
  breaks : Array ℕ
  /-- Breakpoints rise, which lets a loop's read find the ones on its rows by halving. -/
  rising : breaks.toList.Pairwise (· < ·)
  shape : FixedShape
  block : ℕ
  blocks : ℕ
  numVars : ℕ
  col : ℕ
  /-- Every breakpoint of the shape over the table,
  rising, sorted once per seat for the cuts of rows. -/
  all : Array ℕ
  all_eq : all = Heka.Check.rising (fixedBreaks numVars shape)

/-- Fixed column `f` of Π as the checks read it, in
blocks of height `h` of a table of `2 ^ n` rows. -/
def FixedRead.of (h : Certificate.Height) (n : ℕ) (f : FixedColumn) : FixedRead :=
  ⟨Heka.Check.rising (((fixedBreaks n f.shape).filter (· < h.blocks * h.block)).map
      (· % h.block)), rising_lt _, f.shape, h.block, h.blocks, n, f.col,
    Heka.Check.rising (fixedBreaks n f.shape), rfl⟩

/-- Each fixed column of `fs` as the checks read it, in
blocks of height `h` of a table of `2 ^ n` rows. -/
def fixedRows (fs : List FixedColumn) (h : Certificate.Height) (n : ℕ) : List FixedRead :=
  fs.map (FixedRead.of h n)

/-- Read of column `x` of Π among a seat's reads `fixed`,
refused with `missing` where the seat fixes no such column. -/
def fixedRead (fixed : List FixedRead) (x : ℕ) (missing : Refusal) : Except Refusal FixedRead :=
  match fixed.find? (·.col = x) with
  | some r => pure r
  | none => throw missing

/-- Seat's reads `fixed` in slots by column, counted from its first column `first`. -/
def pinSlots (first : ℕ) (fixed : List FixedRead) : Array (Option FixedRead) :=
  keyedBy (·.col) first ((fixed.map (·.col)).foldl max 0 + 1 - first) fixed

/-- `fixedRead` off `pins`, the reads `pinSlots` lays out from `base`, for a check reading many. -/
def fixedReadAt (pins : Array (Option FixedRead)) (base : ℕ) (fixed : List FixedRead) (x : ℕ)
    (missing : Refusal) : Except Refusal FixedRead :=
  match keyedAt pins (·.col) base fixed x with
  | some r => pure r
  | none => throw missing

/-- `fixedReadAt` off the reads `keyedBy` column finds what `fixedRead` finds. -/
@[simp] theorem fixedReadAt_keyedBy (base size : ℕ) (fixed : List FixedRead) (x : ℕ)
    (missing : Refusal) :
    fixedReadAt (keyedBy (·.col) base size fixed) base fixed x missing =
      fixedRead fixed x missing := by
  have hp : (fun r : FixedRead => r.col == x) = fun r => decide (r.col = x) := by
    funext r
    exact Bool.eq_iff_iff.mpr (by simp only [beq_iff_eq, decide_eq_true_eq])
  simp only [fixedReadAt, fixedRead, keyedAt_keyedBy, hp]

/-- Whether rows `[a, z)` of a table of `blocks` blocks of `B` rows
hold a row whose place in its block lies in `[lo, hi)`. -/
def spanMeets (B blocks lo hi : ℕ) (span : ℕ × ℕ) : Bool :=
  let a := span.1
  let z := min span.2 (blocks * B)
  if z ≤ a ∨ hi ≤ lo then false
  else if B ≤ z - a then true
  else
    let a' := a % B
    let z' := a' + (z - a)
    if z' ≤ B then a' < hi && lo < z' else (a' < hi && lo < B) || lo < z' - B

/-- Whether fixed column `f` repeats with its period on a row whose place in its block lies in
`[lo, hi)`, as a cadence or a segment does on its active rows and any other shape everywhere. -/
def FixedRead.live (f : FixedRead) (lo hi : ℕ) : Bool :=
  match f.shape with
  | .cadence stride count origin _ =>
    spanMeets f.block f.blocks lo hi (origin, origin + stride * count)
  | .segments segs =>
    segs.any fun s => spanMeets f.block f.blocks lo hi (s.origin, s.origin + s.stride * s.count)
  | _ => true

/-- Residues modulo the period of fixed column `f` of the rows whose value
may differ from the value `c` rows on, alike in every block, `none` where
they differ between blocks or its shape does not repeat by a listed period. -/
def FixedRead.differs (f : FixedRead) (c : ℕ) : Option (List ℕ) :=
  match f.shape with
  | .cadence stride _ origin values =>
    if stride = 0 ∨ values.length ≠ stride then some []
    else if 1 < f.blocks ∧ f.block % stride ≠ 0 then none
    else
      let vs := values.toArray
      some ((List.range stride).filter fun t =>
        vs.getD ((t + stride - origin % stride) % stride) 0 !=
          vs.getD ((t + c + stride - origin % stride) % stride) 0)
  | .periodic period values =>
    if period < 2 ∨ (1 < f.blocks ∧ f.block % period ≠ 0) then none
    else
      let vs := values.toArray
      some ((List.range period).filter fun t => vs.getD t 0 != vs.getD ((t + c) % period) 0)
  | _ => none

/-- Read of fixed column `f` on the `span` rows from the first of each pass of a loop
whose rows have form `form` over counters of counts `dims`, with its breakpoints
among those rows, and its period and differing residues where it repeats on them. -/
def rowRead (span : ℕ) (form : ℕ × List ℕ) (dims : List ℕ) (f : FixedRead) : BoxRead :=
  let lo := form.1
  let hi := form.1 + width form.2 dims + span
  let live := f.live lo hi
  ⟨breaksIn f.breaks (lo + 1) hi, extract_rising f.rising _ _,
    if live then fixedPeriod f.shape else 1, form.1, form.2, span,
    if live then form.2.map f.differs else []⟩

/-- Reads `rowRead` makes of fixed columns `fixed`, those of period at most 1 merged into one
read of period 1 holding all their breakpoints, then each other read. A seat that pins a column
per element would otherwise carry a read per column into every piece of the loop's cut. -/
def fixedReads (span : ℕ) (form : ℕ × List ℕ) (dims : List ℕ) (fixed : List FixedRead) :
    List BoxRead :=
  let reads := fixed.map (rowRead span form dims)
  ⟨rising ((reads.filter (·.period ≤ 1)).flatMap (·.breaks.toList)), rising_lt _, 1, form.1,
    form.2, span, []⟩ :: reads.filter (1 < ·.period)

/-- Rows `row` through `row + count - 1` of every block of height `h`,
in classes on which each fixed column of `reads` takes one value, each
class by its first row, `none` where its cut would pass `cutBound`. -/
def rowClasses (h : Certificate.Height) (cutBound : ℕ) (reads : List FixedRead) (row count : ℕ) :
    Option (List ℕ) :=
  (cutBoxWithin cutBound [h.blocks, count] (reads.map fun f =>
    ⟨f.all, f.all_eq ▸ rising_lt _, fixedPeriod f.shape, row, [h.block, 1], 1, []⟩)).map
      fun boxes => boxes.map fun B =>
        row + (List.zipWith (· * ·) [h.block, 1] (pointAt B (B.map fun _ => 0))).sum

/-- Rows `row` through `row + count - 1` of every block of height `h`, in
classes on which each fixed column of `reads` takes one value on the row and
one on row `row` of the row's block, each class by row `row` of its first
block and by its first row, `none` where its cut would pass `cutBound`. -/
def rowPairs (h : Certificate.Height) (cutBound : ℕ) (reads : List FixedRead) (row count : ℕ) :
    Option (List (ℕ × ℕ)) :=
  (cutBoxWithin cutBound [h.blocks, count] (reads.flatMap fun f =>
    [⟨f.all, f.all_eq ▸ rising_lt _, fixedPeriod f.shape, row, [h.block, 1], 1, []⟩,
      ⟨f.all, f.all_eq ▸ rising_lt _, fixedPeriod f.shape, row, [h.block, 0], 1, []⟩])).map
      fun boxes => boxes.map fun B =>
        (row + (List.zipWith (· * ·) [h.block, 0] (pointAt B (B.map fun _ => 0))).sum,
          row + (List.zipWith (· * ·) [h.block, 1] (pointAt B (B.map fun _ => 0))).sum)

/-- Reads over the counters of loop `here`, `k` of the table, on whose classes a run
condition of loop `owner` inside it takes one value on all of `owner`'s passes below
each pass of `here`. The condition, a column or a stream's bounds, reads the global
index of `owner`, with breakpoints `breaks` and period `period`. The runs of `owner` in
the first cut `first` carry each breakpoint out to the pass of `here` holding it, which
two thresholds set in a class of its own. A period those runs do not keep becomes a read
on each counter of `here`, by the period it takes over the runs times the counter's
step, broken where the cut of `owner`'s parent splits that counter (`CutTree.bounds`). -/
def innerReads (index k : ℕ) (here : LoopClasses) (first : Array LoopClasses) (owner : ℕ)
    (breaks : List ℕ) (period : ℕ) : Except Refusal (List (List BoxRead)) := do
  let some inner := first[owner]? | return []
  let n := here.dims.length
  let thresholds ← columnReads index here (breaks.flatMap fun g =>
    match inner.runs.select (g / (inner.trip + 1)) with
    | some p => [here.global (p.take n), here.global (p.take n) + 1]
    | none => []) 1
  let cyc := cycle (inner.trip + 1) period
  match inner.parent.bind (first[·]?) with
  | some up =>
    if cyc ≤ 1 then return [thresholds] else
    let steps := cutSteps up.reads up.dims
    let bounds := if inner.parent == some k then [] else CutTree.bounds up.dims.length up.tree n
    return [thresholds, (List.range n).map fun i =>
      ⟨rising (bounds.getD i []), rising_lt _, steps.getD i 1 * cyc, 0,
        List.replicate i 0 ++ [1], 1, []⟩]
  | none => return [thresholds]

/-- Reads over the counters of loop `here`, `k` of the table, that keep one value on each class of
column `c` of G read on the passes of the loops `inside` it: its owner's `columnReads` where `here`
or a loop it stands in owns it, and `innerReads` where a loop inside it does. -/
def innerColumnReads (cx : Context) (index k : ℕ) (here : LoopClasses)
    (lcs first : Array LoopClasses) (fuel : ℕ) (inside : List ℕ) (c : ℕ) :
    Except Refusal (List (List BoxRead)) :=
  match cx.columns[c]? with
  | some col =>
    match (if col.owner == here.index then some here
        else enclosing lcs col.owner fuel here.parent) with
    | some o => return [← columnReads index o (shapeBreaks col.shape) (shapePeriod col.shape)]
    | none =>
      match inside.find? fun p => (first[p]?).any (·.index == col.owner) with
      | some p => innerReads index k here first p (shapeBreaks col.shape) (shapePeriod col.shape)
      | none => pure []
  | none => pure []

/-- Tree of the cut of loop `up`, that of the block's one empty box at table top. -/
def outerTree : (up : Option LoopClasses) → CutTree ((up.map (·.dims)).getD []).length
  | some P => P.tree
  | none => ()

/-- Classes of loop `k` of table `index`, its scopes `sc`, from the classes `lcs` of the loops
before it, with the classes `first` of a first cut for the run conditions of the loops
inside it. Refused where its parent is no earlier loop, where its `rows` reads a column
of a loop a pass is not in, or where its cut may take more than `cutBound` pieces. -/
def loopClasses (cx : Context) (index : ℕ) (table : Graph.Table) (base : Base) (sc : Scopes)
    (fixed : List FixedRead) (cutBound : ℕ) (first lcs : Array LoopClasses)
    (L : Graph.Loop) (l : Certificate.Loop) (k : ℕ) : Except Refusal LoopClasses := do
  let refuse := Refusal.record index
  let fuel := table.loops.length
  require (L.parent.all fun p => base.loops ≤ p && p - base.loops < k)
    (refuse s!"loop {l.index}'s parent is no earlier loop of its table")
  let parent := L.parent.map (· - base.loops)
  let up := parent.bind (lcs[·]?)
  let outerDims := (up.map (·.dims)).getD []
  let outer := (up.map (·.reads)).getD []
  let frames : List (List Progression) := match up with
    | some P => (P.classes.filter (·.member)).map (·.box)
    | none => [[]]
  let runsIn ← frames.filterMapM fun D => do
    let inside := passInside lcs (pointAt D (D.map fun _ => 0)) fuel parent
    match Graph.marks cx.graph inside L.rows with
    | none => throw (refuse s!"loop {l.index} runs on a column of a loop it is not in")
    | some true => pure (some D)
    | some false => pure none
  let dims := outerDims ++ [L.trip + 1]
  let runs := RankIndex.of outerDims.length (outerTree up) runsIn
  let here : LoopClasses :=
    ⟨l.index, parent, L.trip, l.start, l.block, loopSpan sc k l, dims, runsIn, runs,
      outer, [], [], cutTree dims [], rfl⟩
  let owned (c : ℕ) : Except Refusal (List BoxRead) :=
    match cx.columns[c]? with
    | some col =>
      let owner := if col.owner == l.index then some here
        else enclosing lcs col.owner fuel parent
      match owner with
      | some o => columnReads index o (shapeBreaks col.shape) (shapePeriod col.shape)
      | none => pure []
    | none => pure []
  let marked := (loopMarks cx sc k).filterMap fun rows =>
    match rows with
    | .marked c => some c
    | _ => none
  let read := (sc.loopNodes.getD k []).filterMap fun m =>
    match ((sc.ops[m]?).map (·.1) : Option Graph.Op) with
    | some (.column c) => some c
    | _ => none
  let rowsReads ← (dedupSorted (marked ++ read).mergeSort).mapM owned
  let nodeReads ← (sc.loopNodes.getD k []).mapM fun m =>
    match (sc.ops[m]? : Option (Graph.Op × ℕ)) with
    | some (.stream, count) =>
      columnReads index here ((((table.tapes.find? (·.1 == base.nodes + m)).map
        (tapeBreaks ·.2)).getD (List.range (count + 1))) ++ (sc.ties.getD m []).flatten) 1
    | _ => pure []
  let conditions := innerConditions cx table base sc k
  let ofColumns ← conditions.1.mapM
    (innerColumnReads cx index k here lcs first fuel (sc.inside.getD k []))
  let ofStreams ← conditions.2.mapM fun s => innerReads index k here first s.1 s.2 1
  let form := rowForm lcs fuel parent
  let reads := outer ++ rowsReads.flatten ++
    (endsRead here :: (nodeReads ++ ofColumns.flatten ++ ofStreams.flatten).flatten ++
      fixedReads here.span (form.1 + l.start, form.2 ++ [l.block]) dims fixed)
  let some boxes := cutBoxWithin cutBound dims reads
    | throw (refuse s!"loop {l.index}'s cut may take more pieces than the checker's {cutBound}")
  let classes := boxes.map fun B =>
    ⟨B, runs.has ((pointAt B (B.map fun _ => 0)).take outerDims.length)⟩
  pure { here with reads, classes, tree := cutTree dims reads, tree_eq := rfl }

/-- Whether a loop of the table reads a run condition that only the runs of a loop inside it
carry, a stream's bounds or a column that loop owns, which `innerReads` reads off a first cut. -/
def Scopes.deep (sc : Scopes) (cx : Context) (table : Graph.Table) (base : Base)
    (b : Certificate.Body) : Bool :=
  let loops := b.loops.toArray
  (List.range table.loops.length).any fun k =>
    let around := ((outwardIn sc.parents table.loops.length (some k)).filterMap id).filterMap
      fun p => (loops[p]?).map (·.index)
    let conditions := innerConditions cx table base sc k
    !conditions.2.isEmpty ||
      conditions.1.any fun c => (cx.columns[c]?).any (!around.contains ·.owner)

/-- Passes of each loop of table `index` in classes, in table order, the table's
scopes found once for them all, refused where a loop's cut takes more than `cutBound`
pieces. Where a loop reads a run condition that only the runs of a loop inside it carry
(`Scopes.deep`), the loops are cut twice, the second time through the runs of the first. -/
def passClasses (cx : Context) (index : ℕ) (table : Graph.Table) (base : Base)
    (b : Certificate.Body) (fixed : List FixedRead) (cutBound : ℕ) :
    Except Refusal (Array LoopClasses) := do
  let sc := Scopes.of table base b
  let cut (first : Array LoopClasses) : Except Refusal (Array LoopClasses) :=
    (table.loops.zip b.loops).zipIdx.foldlM (init := #[]) fun lcs ((L, l), k) => do
      pure (lcs.push (← loopClasses cx index table base sc fixed cutBound first lcs L l k))
  let first ← cut #[]
  if sc.deep cx table base b then cut first else pure first

end Heka.Check
