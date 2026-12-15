-- SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
-- SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
-- SPDX-License-Identifier: MIT OR Apache-2.0

module

public import Heka.Certificate
public import Hekate.Air.Sat
public import Statement.Graph.Run

/-!
# The checker's vocabulary

The checker reads the staged graph G, the program Π and the certificate C together, and its
checks share one vocabulary: what a refusal names (`Refusal`), G with its records indexed
(`Context`), the widths and levels of G's types as Π's columns hold them, and the frames G's run
computes in.

A frame is the block at table top, or one iteration of a loop in one block, with the row C's
schedule puts it on and the loops and counters it stands in, as G's run builds them
(`iterations`). Every row a check compares is a row of some frame, and every value G's run gives
a node is given in some frame: frames are where the trace and the run meet.
-/

@[expose] public section

namespace Heka.Check

open Statement Hekate

/-- Where and why the checker refuses an instance. -/
inductive Refusal where
  | graph (reason : String)
  | seats (tables seats : ℕ)
  | native (table : ℕ)
  | main
  | program (table : ℕ) (reason : String)
  | record (table : ℕ) (reason : String)
  | column (table column : ℕ) (reason : String)
  | roots (table : ℕ) (reason : String)
  | fixed (table : ℕ) (reason : String)
deriving Repr

/-- The refusal as `heka-check` prints it, tables of G and of Π named apart. -/
def Refusal.text : Refusal → String
  | .graph reason => s!"G: {reason}"
  | .seats tables placed => s!"C seats {placed} tables where G holds {tables}"
  | .native table => s!"table {table} of G: G and C disagree on whether a native stands for it"
  | .main => "the main table of G does not sit at the start of the main table of Π"
  | .program table reason => s!"table {table} of Π: {reason}"
  | .record table reason => s!"table {table} of G: {reason}"
  | .column table index reason => s!"table {table} of G, column {index}: {reason}"
  | .roots table reason => s!"table {table} of G, roots: {reason}"
  | .fixed table reason => s!"table {table} of G, fixed columns: {reason}"

/-- A check's verdict: on, or refused at the first departure. -/
abbrev Checked := Except Refusal Unit

def require (ok : Bool) (refusal : Refusal) : Checked :=
  if ok then pure () else throw refusal

/-- A record's part as C spells it. -/
def spelled (text : List Char) : String := String.ofList text

def typeText : ColumnType → String
  | .bit => "Bit"
  | .b8 => "B8"
  | .b16 => "B16"
  | .b32 => "B32"
  | .b64 => "B64"
  | .b128 => "B128"

/-- Each number below the next. -/
def increasing : List ℕ → Bool
  | a :: b :: rest => a < b && increasing (b :: rest)
  | _ => true

def inRange (first count i : ℕ) : Bool := first ≤ i && i < first + count

section Types

def towerBits : Graph.Tower → ℕ
  | .gf8 => 8
  | .gf16 => 16
  | .gf32 => 32
  | .gf64 => 64
  | .gf128 => 128
  | .gf256 => 256

/-- The bits a value of a type spans: a word's width, a tower level's, none for an integer. -/
def scalarBits : Graph.Scalar → ℕ
  | .word w => w
  | .field t => towerBits t
  | .int _ => 0

/-- The columns a value takes read whole: two halves for a `gf256`, one otherwise. -/
def limbs : Graph.Scalar → ℕ
  | .field .gf256 => 2
  | _ => 1

/-- The column type a tower element read whole sits in, each half of a `gf256` in a `B128`. -/
def level : Graph.Tower → ColumnType
  | .gf8 => .b8
  | .gf16 => .b16
  | .gf32 => .b32
  | .gf64 => .b64
  | .gf128 => .b128
  | .gf256 => .b128

/-- The level an entry's field cell lives at for operands of `bits` bits,
`heka_rt::kernel::tower_of`. -/
def towerOf (bits : ℕ) : Graph.Tower :=
  if bits ≤ 8 then .gf8
  else if bits ≤ 16 then .gf16
  else if bits ≤ 32 then .gf32
  else if bits ≤ 64 then .gf64
  else if bits ≤ 128 then .gf128
  else .gf256

def constBits : Graph.Constant → ℕ
  | .int _ => 0
  | .bool _ => 1
  | .word w _ => w
  | .field t _ => towerBits t

end Types

/-- G with its records indexed in G's numbering: nodes, constants, fixed columns, loops, calls
and effects. -/
structure Context where
  graph : Graph
  nodes : Array Graph.Node
  consts : Array Graph.Constant
  columns : Array Graph.Column
  loops : Array Graph.Loop
  calls : Array Graph.Call
  effects : Array Graph.Effect

def Context.of (g : Graph) : Context where
  graph := g
  nodes := (g.tables.flatMap Graph.Table.nodes).toArray
  consts := g.consts.toArray
  columns := g.columns.toArray
  loops := (g.tables.flatMap Graph.Table.loops).toArray
  calls := (g.tables.flatMap Graph.Table.calls).toArray
  effects := (g.tables.flatMap Graph.Table.effects).toArray

def Context.argBits (cx : Context) : Graph.Arg → ℕ
  | .node i => (cx.nodes[i]?.map fun n => scalarBits n.ty).getD 0
  | .const i => (cx.consts[i]?.map constBits).getD 0

/-- The level node `i`'s field cell lives at: its widest operand's, rounded up to a level. -/
def Context.cellLevel (cx : Context) (i : ℕ) : Graph.Tower :=
  towerOf (((cx.nodes[i]?.map (·.args)).getD []).foldl (fun m a => max m (cx.argBits a)) 0)

/-- The global index of the first node, loop, call and effect of table `t`. -/
structure Base where
  nodes : ℕ
  loops : ℕ
  calls : ℕ
  effects : ℕ

def base (g : Graph) (t : ℕ) : Base :=
  let before := g.tables.take t
  ⟨(before.map (·.nodes.length)).sum, (before.map (·.loops.length)).sum,
    (before.map (·.calls.length)).sum, (before.map (·.effects.length)).sum⟩

/-- Whether `height` is `2 ^ n`, and `n`. -/
def numVars (height : ℕ) : Option ℕ :=
  let n := Nat.log2 height
  if 2 ^ n == height then some n else none

section Frames

/-- One iteration of a loop in one block: the row it starts on, the loops it stands in with their
iteration counters, innermost first, as G's run counts them, and its parent loop's iteration it
runs in, by position, `none` for a loop at table top. -/
structure Iteration where
  row : ℕ
  inside : List (ℕ × ℕ)
  parent : Option ℕ

/-- The frame at table top: the block itself. -/
def Iteration.top : Iteration := ⟨0, [], none⟩

/-- The iterations of each loop of a table in one block, each loop's in its run order, and for
each loop and each frame of its parent the position of the last iteration of its run there,
`none` where it does not run there. -/
structure Frames where
  its : Array (Array Iteration)
  exits : Array (Array (Option ℕ))

/-- The frames of a scope: the block at table top, or each iteration of the loop. -/
def Frames.size (f : Frames) : Option ℕ → ℕ
  | none => 1
  | some k => ((f.its[k]?).map (·.size)).getD 0

/-- Frame `p` of a scope: the block at table top, its one frame, or iteration `p` of the loop. -/
def Frames.at (f : Frames) : Option ℕ → ℕ → Option Iteration
  | none, 0 => some .top
  | none, _ + 1 => none
  | some k, p => (f.its[k]?).bind (·[p]?)

def Frames.list (f : Frames) : Option ℕ → List Iteration
  | none => [.top]
  | some k => ((f.its[k]?).map (·.toList)).getD []

/-- The index among `table`'s loops of the innermost one holding node `n`. -/
def scope (table : Graph.Table) (n : ℕ) : Option ℕ :=
  let holding := table.loops.zipIdx.filter fun (L, _) =>
    L.nodes.1 ≤ n && n < L.nodes.1 + L.nodes.2
  holding.getLast?.map (·.2)

/-- The index among `table`'s loops of loop `k`'s parent, `none` at table top. -/
def parentOf (table : Graph.Table) (base : Base) (k : ℕ) : Option ℕ :=
  (table.loops[k]?).bind fun L => L.parent.map (· - base.loops)

/-- The inputs of G's table `table`, whose first node is `first`, in slot order: the order in which
G's `bind` gives them a call's arguments. -/
def inputsBySlot (table : Graph.Table) (first : ℕ) : List ℕ :=
  ((table.nodes.zipIdx.filterMap fun (node, k) =>
    match node.op with
    | .input slot => some (slot, first + k)
    | _ => none).mergeSort fun a c => a.1 ≤ c.1).map (·.2)

/-- The row, in one iteration of `owner` or in the block at table top, on which a node of loop
`k` reaches readers in `owner`: the last row of the run of the loop inside `owner` that holds
it, the schedule's `reach`, with `fuel` steps out. -/
def reach (table : Graph.Table) (base : Base) (b : Certificate.Body) (owner : Option ℕ) :
    ℕ → ℕ → Option ℕ
  | 0, _ => none
  | fuel + 1, k => do
    let L ← table.loops[k]?
    if L.parent == owner then
      let l ← b.loops[k]?
      pure (l.start + l.rows - 1)
    else
      let p ← L.parent
      reach table base b owner fuel (p - base.loops)

/-- The index of the first path that marks the iteration `inside` stands on, `none` where none
does or one reads a column of a loop it does not stand in: G's `firstPath`. -/
def firstPath (g : Graph) (inside : List (ℕ × ℕ)) : List Graph.Path → Option ℕ
  | [] => none
  | p :: ps => do
    if ← Graph.marks g inside p.selector then some 0 else (firstPath g inside ps).map (· + 1)

/-- The iteration's index as G's run counts it, on across its loop's runs: the element a stream
reads there. -/
def Iteration.index (it : Iteration) : ℕ := (it.inside.head?.map (·.2)).getD 0

/-- The iteration's place in its run: 0 for the first, the loop's `trip` for the exit. -/
def Iteration.counter (it : Iteration) (L : Graph.Loop) : ℕ := it.index % (L.trip + 1)

/-- The frames of table `index`'s loops in one block, by C's schedule and G's loops: a loop at
table top runs once where its rows mark, and a nested loop once on each iteration of its parent
its rows mark, each run its `trip` iterations and its exit, counted on across runs. Refused
where G's run would refuse to decide whether a loop runs. -/
def iterations (cx : Context) (index : ℕ) (table : Graph.Table) (base : Base)
    (b : Certificate.Body) : Except Refusal Frames :=
  (table.loops.zip b.loops).foldlM (init := (⟨#[], #[]⟩ : Frames)) fun f (L, l) => do
    let orphan := Refusal.record index s!"loop {l.index}'s parent is no earlier loop of its table"
    let parents : Array (Option ℕ × Iteration) ← match L.parent with
      | none => pure #[(none, .top)]
      | some p =>
        match f.its[p - base.loops]? with
        | some its =>
          if base.loops ≤ p then pure (its.mapIdx fun q it => (some q, it)) else throw orphan
        | none => throw orphan
    let mut iters : Array Iteration := #[]
    let mut exits : Array (Option ℕ) := #[]
    let mut run := 0
    for (q, it) in parents do
      match Graph.marks cx.graph it.inside L.rows with
      | none => throw (.record index s!"loop {l.index} runs on a column of a loop it is not in")
      | some false => exits := exits.push none
      | some true =>
        for j in List.range (L.trip + 1) do
          iters := iters.push
            ⟨it.row + l.start + j * l.block, (l.index, run * (L.trip + 1) + j) :: it.inside, q⟩
        exits := exits.push (some (iters.size - 1))
        run := run + 1
    pure ⟨f.its.push iters, f.exits.push exits⟩

/-- The scopes from `scope` out to table top, `scope` first, with `fuel` steps out. -/
def outward (table : Graph.Table) (base : Base) : ℕ → Option ℕ → List (Option ℕ)
  | _, none => [none]
  | 0, some k => [some k]
  | fuel + 1, some k => some k :: outward table base fuel (parentOf table base k)

/-- The frame of scope `target` whose value a reader in frame `p` of scope `from_` reads, as G's
run leaves its values: out to the innermost scope holding both, then in through each inner loop's
last iteration of its run in that frame. `none` where an inner loop does not run there, whose
nodes G's run clears. -/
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
      let it ← (f.its[k]?).bind (·[pos]?)
      scope := parentOf table base k
      pos := it.parent.getD 0
  (down.takeWhile (· != meet)).reverse.foldlM (init := pos) fun pos s =>
    match s with
    | some k => ((f.exits[k]?).bind (·[pos]?)).join
    | none => none

end Frames

end Heka.Check
