-- SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
-- SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
-- SPDX-License-Identifier: MIT OR Apache-2.0

module

public import Heka.Check.Types

/-!
# The checker

The checker accepts an instance only where the program Π is the circuit the staged graph G
demands under the certificate C's placement, and it believes none of C's claims. Every check
of rows, roots, boundaries and buses reads one correspondence: which table of Π each table
of G sits in, from which column, root and fixed column, and which record of C places each
column and names each root's demand. A wrong correspondence would make those checks compare
the wrong cells, which is why each part of it is held to Π and to G before anything reads it.

Every check must hold on every pass of every loop. A loop runs once on each pass of its
parent that its `rows` marks, the table's top counting as one pass in each block, and each
run takes one pass for each of its iterations, the exit's included (`Heka.Check.Basic`).
The checker groups each loop's passes into classes on which everything a check reads
takes one value (`Heka.Check.Passes`), and checks each class once, on its first pass,
with the rows bounded on its last. A loop's classes are the pieces its cut splits
its passes into, set apart by the breakpoints and periods of what its checks read.
The checks of a seat's fixed columns, copies and gated groups cut its blocks into classes
the same way, and the checks of its endpoints cut each box of G's emits into pieces.

Every cut may take at most `cutBound` pieces, which `verdict` sets to the bytes of the input,
and the checker refuses a cut that may take more. The work on a scope then grows with its
nodes times its classes, whatever the trip counts, and stays polynomial in the input. A loop
over a stream whose elements G lists breaks at each of them, and checks each of those passes
as a class of its own. A correct program needs more pieces where the periods of what it reads
multiply, as two columns of coprime periods read over one long run do, and is refused there,
which costs completeness alone, since the end theorems hold for every bound.

The checks run in order and refuse at the first departure, naming it (`Refusal`):

- G's run ends within the fuel `run` gives (`fueled`): each table needs two more than its
  loops and more than each table it calls. A table that calls itself never meets this.

- G holds to its run's typing (`Heka.Check.Types`): every read is of the type its reader
  takes it at, from a node the run writes, which the checks after it take for granted.

- C seats each table of G once: the main table at the start of Π's main table,
  in one block, and a native's chiplets only where G marks a native. Each of
  those chiplets is the table its crate's `formal/` defines and proves for
  the native's blocks (`Heka.Check.Native`), and no table of G sits in it.

- The seats cover Π's tables: each table of Π holds the tables of G that C seats there, from
  their offsets, and the offsets tile its columns, roots, fixed columns, boundaries and endpoints.

- Each record names its own table's nodes, loops, calls, fixed columns and
  selectors, each section in order, and each loop record gives its run one
  block of rows for each of its passes, its exit's included (`records`).

- Every virtual column of a table hkc builds is placed by exactly one record, on a column of
  the type its face needs (`Heka.Face`): a bit on a `Bit` column, a word read whole on a column
  at least its width, and a tower element on a column of its own level. The types are read off
  the virtual layout, which must be the one the table's layout and expander give (`expandedLayout`),
  as hekate's verifier requires: the cells the verifier holds to their fields are the physical
  ones, and a stated type the expander does not give would hold no virtual cell to it.

- Every root belongs to exactly one group, whose kind fits its demand, whose
  demand names an object of G of that kind and whose selectors C places.
  Every fixed column of Π is one the placement fixes, and each is fixed once.

- G evaluates each table in order (`ordered`). Each loop's passes split into classes
  (`passClasses`), and a loop whose parent is no earlier loop of its table, or whose `rows`
  reads a column of a loop its passes are not in, is refused. Every iteration of a loop before
  its exit has a path that takes it (`Env.paths`), each guard decides every pass of its node's
  scope (`Env.guarded`), and every fixed column of G a table places holds the value each
  node reads off it on every row where that read is live (`valuesClasses`, `Heka.Check.Live`).

- Every height the verifier admits keeps what the checker holds at hkc's. No fixed
  shape's value moves with the height, which leaves every comparison on hkc's rows
  true on a taller table. A shorter one, where every fixed shape and boundary still
  fits, must still hold every block (`program`). And a root reading the next row is
  needed only where that row lies in its own block (`gated`, `carried`), never on
  the last row, whose next is row 0 at one height and a padding row at a taller one.

- Every value read live where it is not computed is right there (`copiesClasses`):
  a committed value read on a later row than its own is carried there by its
  copy roots, their gate set on each row between; a fixed column of G read
  past its node's own row keeps there, in each column Π fixes for it, the value
  it has on that row (`steady`); any other value, which no column keeps and
  each reader recomputes on its own row, is read live on its own row alone.
  Where reader and target meet in a loop, each row from the target's own up to
  the one before the read, and for a fixed column of G the read's row too, must
  be one the checks of the loop's pass read (`loopSpan`), or the checker refuses.

- Every row a live value is held on, its own and each one it is read on, lies inside
  its block (`inBlockClasses`): a row past it is the next block's or past the trace.

- Every gated group but a pin holds on every row G's run needs it on (`neededClasses`),
  in every block: the control bit of its selector, as Π fixes it, is set there.
  A gate set on more rows only adds constraints, which costs completeness and never
  soundness, and a pin is held to no rows, since it only restricts and no comparison
  with G's run reads a value off its rows. Where G's run would refuse to decide a row,
  on a column of a loop it is not in or with no path to take, the checker refuses.

- The boundaries tie G's run to the public values (`boundaries`). Each public value is
  bound to the cells holding the same entry of G's public vector (`slots`), the public
  inputs by their tape slot and then each value a publish makes in the order G's `block`
  runs it (`walkClasses`), one slot per limb. No two inputs read one tape slot and no
  stream reads one slot on two of its iterations (`tape`), and each input sits at table
  top, or its one slot would be read on every row of its loop. Each state of the main table
  that starts at a literal holds the value G's run starts it at on its loop's opening row
  (`literals`). Π has no other boundary and declares no other public value. A state live at
  its run's opening must be opened by its seed root, its literal's boundaries or its `:pair`
  table's response (`openedClasses`): without one, the trace could start it at any value.

- The buses tie each call to the block of its callee that answers it (`buses`). An ordered
  bus balances exactly where its t-th request and t-th response carry one key, its rank
  slot keeping two emits of a key apart in characteristic two. G demands an `args` request
  on a call's arguments, those passed by tape left out, and a `ret` request on its results,
  or one `pair` request whose `port` roots carry the arguments into the result cells on
  the call's row (`callDemands`), a native's on its own bus with its words in and out of
  the native's type. Each table function answers in every block (`answerDemands`), a `:pair`
  table on its loop's opening row, where its results hold the states its inputs open
  (`pairOpened`), and on the exit row. Each of these endpoints is keyed by the columns of G's
  values in the run's types, its rank last, and selected by a bounded shape that emits on G's
  rows in order at every chiplet height (`endpointDemand`), and Π holds no endpoint besides
  them and those of C's binds. A table function then runs one block per time a call reaches
  it, each call's ranks starting where the calls before it end, as C records them (`ranks`).

- Two cells that read one tape slot hold one value (`bindings`). G's run holds one value in
  each slot of the circuit's inputs, whichever of its nodes read it, where the trace holds
  a cell for each reader, an input or a stream that reads the tape. C binds the two readers
  of a shared slot, one as holder and the other as its follower, and Π holds for each bind
  a `Permutation` endpoint on the `tape` bus of the circuit's body (`bindDemand`). Its key
  opens with the holder's row, the follower's row and a channel, three numbers that name one
  cell of the holder, and ends with the reader's value, which lets the bus balance only where
  the two cells hold one value. Each number is a constant, the row of the emit, or a column Π
  fixes. The checker reads such a column on every emit, and refuses a bind that reads one on
  more emits than `cutBound` (`bindLane`). A slot three readers read is refused. A stream that
  reads a tape is passed by tape (`Context.passes`) where a call of the circuit's body takes it
  as an argument in the stream's own loop, a loop at table top, and no other record names it.
  The call's table answers by `args`, is no native and is called by the body alone, and every
  call of it takes such a stream at that input. The stream takes no cell in the circuit's body
  and no slot of the call's `args` key, and its reader is the input of the table function it is
  passed at, in the block that answers the call's run on each pass, bound in that table's seat.

- Every root holds what G demands of it (`Heka.Check.Roots`). Each group of roots C names is
  rebuilt from G and C's placement, a template per kind and per lowering, and its roots in
  Π must equal it as polynomials in normal form over the cells and the nodes Π shares, each
  up to a nonzero constant (`Heka.Check.Poly`), within bounds past which the checker refuses
  the program. Every group G's run needs must be among them, and every committed value's
  faces must be its value, which is what the lowerings' theorems assume of their operands.
-/

@[expose] public section

namespace Heka.Check

open Statement Hekate

section Columns

/-- What a placed column must be: a `Bit` column, a column
at least as wide as a word, or a column of one type. -/
inductive Fit where
  | bit
  | atLeast (bits : ℕ)
  | exactly (ty : ColumnType)

def Fit.accepts : Fit → ColumnType → Bool
  | .bit, ty => ty == .bit
  | .atLeast bits, ty => bits ≤ ty.width
  | .exactly t, ty => ty == t

/-- What each column a value of type `ty` takes read whole must be. -/
def wordFit : Graph.Scalar → Fit
  | .field t => .exactly (level t)
  | ty => .atLeast (scalarBits ty)

/-- One record's claim on one column of its table, counted from the table's first. -/
structure Claim where
  column : ℕ
  fit : Fit
  record : String

/-- Claims of one record placing a value: its whole column or columns, then its bits. -/
def placeClaims (name : String) (p : Certificate.Place) (count : ℕ) (fit : Fit) : List Claim :=
  let record := s!"{name} {p.index}"
  ((p.word.map fun w => (List.range count).map fun k => ⟨w + k, fit, record⟩).getD []) ++
    (List.range p.count).map fun k => ⟨p.first + k, .bit, record⟩

def bitClaims (record : String) (first count : ℕ) : List Claim :=
  (List.range count).map fun k => ⟨first + k, .bit, record⟩

/-- Whether loop `loop`'s clock starts at column `first`: a column riding it takes its bits. -/
def rides (b : Certificate.Body) (loop first : ℕ) : Bool :=
  b.clocks.any fun c => c.loop == loop && c.first == first

/-- Every record's claims, one list per record. -/
def claims (cx : Context) (b : Certificate.Body) : List (List Claim) :=
  let node (i : ℕ) := cx.nodes[i]?
  let column (i : ℕ) := cx.columns[i]?
  b.faces.map (fun p =>
      let ty := ((node p.index).map (·.ty)).getD (.int 0)
      placeClaims "face" p (limbs ty) (wordFit ty)) ++
    b.cells.map (fun p =>
      let t := cx.cellLevel p.index
      placeClaims "cells" p (limbs (.field t)) (.exactly (level t))) ++
    b.columns.map (fun p =>
      let ty := ((column p.index).map (·.ty)).getD (.int 0)
      placeClaims "column" p (limbs ty) (wordFit ty)) ++
    (b.hots.filter fun h =>
      !rides b (((column h.column).map (·.owner)).getD 0) h.first).map (fun h =>
        bitClaims s!"hot {h.column}" h.first h.values.length) ++
    b.clocks.map (fun c => bitClaims s!"clock {c.loop}" c.first c.offsets.length) ++
    b.gates.map (fun g => bitClaims s!"gate {g.1}" g.2 1) ++
    b.tails.map (fun t => bitClaims "tail" t.1 t.2) ++
    b.zeros.map (fun z => bitClaims "zero" z.1 z.2)

/-- Virtual layout hekate's verifier holds a table to (`validate_virtual_columns`):
each bit an entry expands and each control bit a `Bit` column, each column an entry
passes through its storage, and the layout itself where the table has no expander. -/
def expandedLayout (t : Table) : List ColumnType :=
  match t.expander with
  | some x => x.entries.flatMap fun e =>
    match e.kind with
    | .expandBits count storage => List.replicate (count * storage.width) .bit
    | .passThrough count storage => List.replicate count storage
    | .controlBits count => List.replicate count .bit
  | none => t.layout

/-- Length of `expandedLayout`, summed from its entries' counts without listing a column. -/
def expandedWidth (t : Table) : ℕ :=
  match t.expander with
  | some x => (x.entries.map fun e =>
    match e.kind with
    | .expandBits count storage => count * storage.width
    | .passThrough count _ => count
    | .controlBits count => count).sum
  | none => t.layout.length

/-- Each claim's column inside the table's `width` columns and of the type its
use needs, read off the virtual layout from the table's first column `first`. -/
def fits (table : ℕ) (layout : List ColumnType) (first width : ℕ) (cs : List Claim) : Checked :=
  let types := layout.toArray
  cs.forM fun c => do
    require (c.column < width) (.column table c.column s!"{c.record} past the table's columns")
    match types[first + c.column]? with
    | some ty =>
      require (c.fit.accepts ty) (.column table c.column s!"{c.record} on a {typeText ty} column")
    | none => throw (.column table c.column s!"{c.record} past the program's columns")

/-- Columns from 0 below `width`, each claimed by exactly one record:
where the claimed columns in order first depart from 0, 1, 2, the column
there is claimed twice or the one expected is claimed by none. -/
def covers (table width : ℕ) (records : List (List Claim)) : Checked := do
  let columns := records.flatMap fun cs => (cs.map (·.column)).eraseDups
  let sorted := columns.mergeSort
  match (List.range width).zip sorted |>.find? fun (k, c) => k != c with
  | some (k, c) =>
    if c < k then throw (.column table c "placed by two records")
    else throw (.column table k "placed by no record")
  | none =>
    if sorted.length < width then throw (.column table sorted.length "placed by no record")
    else if 0 < width && sorted[width]? == some (width - 1) then
      throw (.column table (width - 1) "placed by two records")
    else require (sorted.length == width) (.column table width "past the table's columns")

end Columns

section Fixed

/-- Whether virtual column `v` of `t` views columns a fresh entry commits. -/
def isView (t : Table) (v : ℕ) : Bool :=
  match t.expander with
  | none => false
  | some x => go x.entries v
where
  go : List ExpansionEntry → ℕ → Bool
    | [], _ => false
    | e :: es, v => if v < e.sources.length then e.reuse else go es (v - e.sources.length)

/-- Whether a fixed column of G placed with whole column `word`, counted from
the table's first column `first` of `t`, has its bits fixed too: where it has no
word, or a word column of its own rather than a view of its bits or a control bit. -/
def ownBits (t : Table) (first : ℕ) (word : Option ℕ) : Bool :=
  match word with
  | none => true
  | some w => !isView t (first + w) && t.virtualLayout[first + w]? != some .bit

/-- Columns of a table that hold a fixed column of G of type `ty` placed
by `p`, counted from the table's first column `first` of `t`: its word
limb by limb, then its bits where they are fixed too (`ownBits`). -/
def placeCells (t : Table) (first : ℕ) (ty : Graph.Scalar) (p : Certificate.Place) : List ℕ :=
  p.word.toList.flatMap (fun w => (List.range (limbs ty)).map (w + ·)) ++
    if ownBits t first p.word then (List.range p.count).map (p.first + ·) else []

/-- Columns of a table the placement fixes, counted from the table's first
column `first` of `t`: each selector's control bit; a fixed column of G's
word and, where it has bits of its own (`ownBits`), its bits; the one-hot
bits of a column not riding its clock; every clock bit and every zero. -/
def fixedColumns (cx : Context) (t : Table) (first : ℕ) (b : Certificate.Body) : List ℕ :=
  let ofColumn (p : Certificate.Place) : List ℕ :=
    placeCells t first (((cx.columns[p.index]?).map (·.ty)).getD (.int 0)) p
  b.gates.map (·.2) ++ b.columns.flatMap ofColumn ++
    (b.hots.filter fun h =>
      !rides b (((cx.columns[h.column]?).map (·.owner)).getD 0) h.first).flatMap
        (fun h => (List.range h.values.length).map (h.first + ·)) ++
    b.clocks.flatMap (fun c => (List.range c.offsets.length).map (c.first + ·)) ++
    b.zeros.flatMap fun z => (List.range z.2).map (z.1 + ·)

/-- Columns of a table that hold fixed column `c` of G, counted from the table's
first column `first` of `t`: the word limb by limb, the bits where they are fixed
too (`ownBits`), and the one-hot bits where the placement gives those. -/
def columnCells (cx : Context) (t : Table) (first : ℕ) (b : Certificate.Body) (c : ℕ) : List ℕ :=
  let ty := ((cx.columns[c]?).map (·.ty)).getD (.int 0)
  (b.columns.filter (·.index == c)).flatMap (placeCells t first ty) ++
    (b.hots.filter (·.column == c)).flatMap fun hot =>
      (List.range hot.values.length).map (hot.first + ·)

/-- Fixed columns of Π's table `t` a seat with offsets `o` pins, the `count` from its first. -/
def seatFixed (t : Table) (o : Certificate.Offsets) (count : ℕ) : List FixedColumn :=
  (t.fixed.drop o.fixed).take count

/-- Link columns of the table, counted from its first and rising. A link
column is one the key of a bind's endpoint in Π opens with, and the bind reads
off it, on the row of each emit, the row the other reader reads the same slot
on. Refused where such a key opens with a column outside the table's own. -/
def linkColumns (index : ℕ) (t : Table) (o next : Certificate.Offsets) (binds : ℕ) :
    Except Refusal (List ℕ) := do
  let own := (t.buses.take next.endpoints).drop o.endpoints
  let read := (own.drop (own.length - binds)).flatMap fun (_, spec) =>
    (spec.slots.take 3).filterMap fun s =>
      match s with
      | .column c => some c
      | _ => none
  require (read.all fun c => o.columns ≤ c && c < next.columns)
    (.record index "the key of a bind opens with a column outside the table's own")
  pure (rising (read.map (· - o.columns))).toList

end Fixed

section Records

/-- Kind of a group of roots fits the demand it names. -/
def serves : Certificate.Kind → Certificate.Demand → Bool
  | .entry, .node _ | .define, .node _ | .copy, .node _ | .pin, .node _ | .packed, .node _ => true
  | .tie, .element _ _ => true
  | .transition, .step _ _ => true
  | .seed, .start _ => true
  | .assert, .effect _ | .assertEq, .effect _ => true
  | .port, .port _ _ => true
  | .tail, .tail _ => true
  | _, _ => false

/-- Selectors a gate reads, and whether its form fits a group of `kind`: a pin's
names the rows its value lives on, every other group's the rows it holds on. -/
def selectors (kind : Certificate.Kind) : Certificate.Gate → Option (List ℕ)
  | .always => if kind == .pin then none else some []
  | .never => if kind == .pin then some [] else none
  | .bit s => some [s]
  | .either s t | .disjoint s t => if kind == .pin then some [s, t] else none

/-- Demand names an object of G of its kind in table `table`, which holds `nodes` nodes,
`effects` effects and `calls` calls, where C records `tails` tails of the table. -/
def Context.names (cx : Context) (table : Graph.Table) (base : Base)
    (nodes effects calls tails : ℕ) : Certificate.Demand → Bool
  | .node n => inRange base.nodes nodes n
  | .step state path => table.loops.any fun l =>
    l.states.any (·.node == state) && path < l.paths.length
  | .start state => table.loops.any fun l => l.states.any (·.node == state)
  | .effect e => inRange base.effects effects e &&
    (cx.effects[e]?.map fun x => x.kind matches .assert).getD false
  | .port call k => inRange base.calls calls call &&
    (cx.calls[call]?.map fun c =>
      k < c.results.2 &&
        ((cx.graph.tables[c.table]?).map fun t => t.protocol matches .pair).getD false).getD false
  | .element stream k => inRange base.nodes nodes stream &&
    (cx.nodes[stream]?.map fun n => n.op matches .stream).getD false &&
    k < cx.argCounts.getD stream 0
  | .tail k => k < tails

/-- Records of table `index` of G name its own objects, each section in order, and each
loop record gives its run one block of rows for each of its passes, its exit's included. -/
def records (cx : Context) (index : ℕ) (table : Graph.Table) (b : Certificate.Body) :
    Checked := do
  let base := base cx.graph index
  let refuse := Refusal.record index
  let owned (column : ℕ) :=
    (cx.columns[column]?.map fun c => inRange base.loops table.loops.length c.owner).getD false
  require (b.loops.map (·.index) == List.range' base.loops table.loops.length)
    (refuse "its loop records are not its loops, in order")
  require (b.loops.all (0 < ·.block))
    (refuse "a loop record gives its iterations no rows, where a transition holds the next \
      iteration's state off its row")
  for (L, l) in table.loops.zip b.loops do
    require (l.rows == (L.trip + 1) * l.block)
      (refuse s!"loop {l.index}'s record gives its run {l.rows} rows, where its {L.trip + 1} \
        passes of {l.block} rows take {(L.trip + 1) * l.block}")
  require (b.calls.map (·.index) == List.range' base.calls table.calls.length)
    (refuse "its call records are not its calls, in order")
  require (b.rows.length == table.nodes.length) (refuse "its rows are not one per node")
  for (name, nodes) in [("face", b.faces.map (·.index)), ("need", b.needs.map (·.1)),
      ("cells", b.cells.map (·.index))] do
    require (increasing nodes && nodes.all (inRange base.nodes table.nodes.length))
      (refuse s!"its {name} records are not its own nodes, in order")
  for (name, columns) in [("column", b.columns.map (·.index)), ("hot", b.hots.map (·.column))] do
    require (increasing columns && columns.all owned)
      (refuse s!"its {name} records are not fixed columns of its loops, in order")
  require (increasing (b.clocks.map (·.loop)) &&
      b.clocks.all fun c => inRange base.loops table.loops.length c.loop)
    (refuse "its clock records are not its loops, in order")
  require (increasing (b.gates.map (·.1))) (refuse "its selectors are not in order")
  let first := keyBase (·.1) b.gates
  let placed := keyedBy (·.1) first b.gates.length b.gates
  let names := cx.names table base table.nodes.length table.effects.length table.calls.length
    b.tails.length
  for r in b.roots do
    let kind := spelled (Certificate.kindText r.kind)
    let demand := spelled (Certificate.demandText r.demand)
    let gate := spelled (Certificate.gateText r.gate)
    require (serves r.kind r.demand) (refuse s!"a group of {kind} roots names {demand}")
    require (names r.demand) (refuse s!"{demand} names nothing it holds")
    match selectors r.kind r.gate with
    | some ss =>
      require (ss.all fun s => (keyedAt placed (·.1) first b.gates s).isSome)
        (refuse s!"{gate} reads a selector C does not place")
    | none => throw (refuse s!"a group of {kind} roots under {gate}")

end Records

section Rows

/-- Scope of the frames group `r` can be needed in, and the row it is needed on in each,
counted from the frame's first, `none` where the frame does not need it. A node's group
is needed on the node's row where its guard marks the iteration, a transition on the last
row of each iteration before the exit that a path takes first, a seed on the opening row
of each run, an assertion on the row its value is ready on where its effect runs, a port
on its call's row where the call runs, and a tie on the row of a stream's element. -/
def neededIn (env : Env) (b : Certificate.Body) (r : Certificate.Roots) :
    Except Refusal (Option ℕ × (Iteration → Except Refusal (Option ℕ))) := do
  let base := env.base
  let table := env.table
  let refuse := Refusal.record env.index
  let rowOf (n : ℕ) := env.row (n - base.nodes)
  let within (owner : Option ℕ) : Except Refusal (Option ℕ) :=
    match owner with
    | none => pure none
    | some l =>
      if base.loops ≤ l && l - base.loops < table.loops.length then pure (some (l - base.loops))
      else throw (refuse s!"loop {l} is not one of its loops")
  let runsOn (rows : Graph.Rows) (what : String) (row : ℕ) (it : Iteration) :
      Except Refusal (Option ℕ) :=
    match Graph.marks env.cx.graph it.inside rows with
    | some m => pure (if m then some row else none)
    | none => throw (refuse s!"{what} runs on a column of a loop it is not in")
  let loopOf (state : ℕ) : Except Refusal (Graph.Loop × ℕ) :=
    match table.loops.zipIdx.find? fun (L, _) => L.states.any (·.node == state) with
    | some found => pure found
    | none => throw (refuse s!"node {state} is no state of its loops")
  match r.kind, r.demand with
  | .entry, .node n | .define, .node n =>
    let k := n - base.nodes
    pure ((env.scopes[k]?).getD none, fun it =>
      pure (if env.runsAt k it then some (rowOf n) else none))
  | .transition, .step state path => do
    let (L, k) ← loopOf state
    let block := ((b.loops[k]?).map (·.block)).getD 1
    pure (some k, fun it =>
      if it.counter L < L.trip then
        match firstPath env.cx.graph it.inside L.paths with
        | some q => pure (if q == path then some (block - 1) else none)
        | none => throw (refuse s!"no path of loop {base.loops + k} takes an iteration")
      else pure none)
  | .seed, .start state => do
    let (L, k) ← loopOf state
    pure (some k, fun it => pure (if it.counter L == 0 then some 0 else none))
  | .assert, .effect e | .assertEq, .effect e => do
    let some effect := env.cx.effects[e]? | throw (refuse s!"effect {e} is none of G's")
    let some (.node a) := effect.args.head? | throw (refuse s!"effect {e} asserts no node")
    let unreached := refuse s!"effect {e} asserts a value its loop does not reach"
    let ready ← match scope table a with
      | none => if effect.owner.isNone then pure (rowOf a) else throw unreached
      | some k =>
        if effect.owner == some (base.loops + k) then pure (rowOf a)
        else
          match reach table base b effect.owner table.loops.length k with
          | some row => pure row
          | none => throw unreached
    pure (← within effect.owner, runsOn effect.selector s!"effect {e}" ready)
  | .port, .port call _ => do
    let some c := env.cx.calls[call]? | throw (refuse s!"call {call} is none of G's")
    let row := ((b.calls.find? (·.index == call)).map (·.row)).getD 0
    pure (← within c.owner, runsOn c.selector s!"call {call}" row)
  | .tie, .element stream k => do
    let s := stream - base.nodes
    match (env.scopes[s]?).getD none with
    | none => throw (refuse s!"stream {stream} is in no loop")
    | some l =>
      pure (some l, fun it =>
        pure (if it.index == k && env.runsAt s it then some (rowOf stream) else none))
  | _, _ => pure (none, fun _ => pure none)

/-- Boxes of passes outside which group `r` is needed on no pass, `none`
where its demand names no single pass. A tie names its element's pass,
and no box where that lies past the passes of the stream's loop. -/
def neededBoxes (env : Env) (r : Certificate.Roots) :
    Except Refusal (Option (List (List Progression))) :=
  match r.kind, r.demand with
  | .tie, .element stream k =>
    match (env.scopes[stream - env.base.nodes]?).getD none with
    | some l => do
      let x ← env.pointOf l k
      pure (some (x.map fun y => y.map fun v => ⟨v, 1, 1⟩).toList)
    | none => pure none
  | _, _ => pure none

/-- For each class of the scope `neededIn` names whose first pass needs group
`r`, the row it is needed on there and in the class's last pass, the largest
in the class. The classes are the ones meeting the boxes `neededBoxes` gives,
read off the cut's tree, and every class of the scope where it gives none. -/
def neededClasses (env : Env) (b : Certificate.Body) (r : Certificate.Roots) :
    Except Refusal (List (ℕ × ℕ)) := do
  let (scope, at_) ← neededIn env b r
  let fuel := env.table.loops.length
  let classes : List (List Progression) := match scope, ← neededBoxes env r with
    | some l, some boxes => boxes.flatMap fun B => (env.meeting (some l) B).map Prod.fst
    | _, _ => frameBoxes env.lcs scope
  classes.filterMapM fun D => do
    let first := passFrame env.lcs fuel scope (pointAt D (D.map fun _ => 0))
    let last := passRow env.lcs (pointAt D (D.map (·.count - 1))) fuel scope
    return (← at_ first).map fun row => (first.row + row, last + row)

/-- Rows of one block on which a node of the table reads fixed column `column`
of G live, a class at a time. Each class gives the node's row on its first pass
and on its last, the largest of the class, and the value it reads on the first,
the column's value at the counter of the column's loop, as G's `column` reads it. -/
def readsClasses (env : Env) (cl : ClassLiveness) (b : Certificate.Body) (column : ℕ) :
    Except Refusal (List (ℕ × ℕ × ℕ)) := do
  let refuse := Refusal.record env.index
  let some col := env.cx.columns[column]? | throw (refuse s!"fixed column {column} is none of G's")
  let fuel := env.table.loops.length
  let readers := env.table.nodes.zipIdx.filter fun (node, _) =>
    match node.op with
    | .column c => c == column
    | _ => false
  readers.flatMapM fun (_, k) => do
    let here := (env.scopes[k]?).getD none
    let row := (b.rows[k]?).getD 0
    let live := (frameBoxes env.lcs here).zipIdx.filter fun (_, c) => isLive cl.live k c
    live.mapM fun (D, _) => do
      let first := passFrame env.lcs fuel here (pointAt D (D.map fun _ => 0))
      let last := passRow env.lcs (pointAt D (D.map (·.count - 1))) fuel here
      match first.inside.find? (·.1 == col.owner) with
      | some (_, counter) => pure (first.row + row, last + row, col.shape.read counter)
      | none =>
        throw (refuse s!"node {env.base.nodes + k} reads fixed column {column} outside its loop")

/-- Every fixed column of G that a table places holds, in every block, the value each node
reads off it live. Its whole columns hold the value limb by limb. Its bit columns, none or
one per bit of the value, hold its bits where they are its own (`ownBits`) and are otherwise
views of its word's column. Its one-hot bits are each 0 or 1, at most one of them set, and
each value they mark has two limbs below 2¹²⁸. The value of the one set, zero where none is,
is the column's value, the sum the roots read its word and bits off and the item a gather
picks. The rows are checked a class at a time (`readsClasses`), on the first pass of each class
a node reads the column live in, with the class's last row inside the block, and in the first
block of each class of blocks on which the fixed columns read take one value (`rowClasses`). -/
def valuesClasses (env : Env) (cl : ClassLiveness) (t : Table) (o : Certificate.Offsets)
    (h : Certificate.Height) (n : ℕ) (b : Certificate.Body) (fixed : List FixedRead)
    (cutBound : ℕ) : Checked := do
  let refuse := Refusal.record env.index
  let at_ (c row : ℕ) : Except Refusal ℕ :=
    match t.pin (o.columns + c) with
    | some shape => pure (Coords.toNat (shape.valueAtRow row n))
    | none => throw (refuse s!"column {c} holds a fixed column of G and is not fixed")
  let pins := pinSlots o.columns fixed
  let each (column : ℕ) (cols : List ℕ) (f : ℕ → List ℕ → Checked) : Checked := do
    let live ← readsClasses env cl b column
    unless live.isEmpty do
      let reads ← cols.mapM fun c => fixedReadAt pins o.columns fixed (o.columns + c)
        (refuse s!"column {c} holds a fixed column of G its seat does not fix")
      for (first, last, v) in live do
        require (last < h.block)
          (refuse s!"fixed column {column} is read live on row {last}, past its block of \
            {h.block}")
        let some rows := rowClasses h cutBound reads first 1
          | throw (refuse s!"the blocks of row {first} of fixed column {column} may fall into \
              more classes than the checker's {cutBound}")
        f v rows
  for p in b.columns do
    let ty := ((env.cx.columns[p.index]?).map (·.ty)).getD (.int 0)
    let half := 2 ^ 128
    let limb (v k : ℕ) := if limbs ty == 2 then (if k == 0 then v % half else v / half) else v
    let own := ownBits t o.columns p.word
    require (p.count == 0 || p.count == scalarBits ty)
      (refuse s!"fixed column {p.index} has {p.count} bit columns where its value has \
        {scalarBits ty} bits")
    if !own && p.count != 0 then
      let views := match p.word.bind fun w => sourceOf t (o.columns + w) with
        | some (.whole phys) => (List.range p.count).all fun k =>
          sourceOf t (o.columns + p.first + k) == some (.bit phys k)
        | _ => false
      require views
        (refuse s!"fixed column {p.index}'s bits are neither fixed nor views of its word's column")
    each p.index (placeCells t o.columns ty p) fun v rows => do
      for row in rows do
        for w in p.word.toList do
          for k in List.range (limbs ty) do
            require ((← at_ (w + k) row) == limb v k)
              (refuse s!"fixed column {p.index} leaves its value off row {row}")
        if own then
          for k in List.range p.count do
            require ((← at_ (p.first + k) row) == if v.testBit k then 1 else 0)
              (refuse s!"fixed column {p.index} leaves bit {k} of its value off row {row}")
  for hot in b.hots do
    require (hot.values.all fun (low, high) => low < 2 ^ 128 && high < 2 ^ 128)
      (refuse s!"the one-hot bits of fixed column {hot.column} mark a value past its limbs")
    let values := hot.values.map fun (low, high) => low + high * 2 ^ 128
    each hot.column ((List.range hot.values.length).map (hot.first + ·)) fun v rows => do
      for row in rows do
        let on ← (List.range values.length).mapM fun k => at_ (hot.first + k) row
        let sum := (values.zip on).foldl (init := 0) fun x (value, bit) =>
          if bit == 1 then x ^^^ value else x
        require (on.all (· ≤ 1) && (on.filter (· == 1)).length ≤ 1 && sum == v)
          (refuse s!"the one-hot bits of fixed column {hot.column} leave its value off row {row}")

/-- Gate of the copy roots of each node of the table,
counted from its first, `none` for a node with none. -/
def copyGates (env : Env) (b : Certificate.Body) : Array (Option Certificate.Gate) :=
  b.roots.foldl (init := Array.replicate env.table.nodes.length none) fun a r =>
    match r.kind, r.demand with
    | .copy, .node m => a.setIfInBounds (m - env.base.nodes) (some r.gate)
    | _, _ => a

/-- Copy gate of node `k` of the table, counted from its first, set on
every row from `own` up to the one before `read`, in every block: the copy
roots carry the node's value from its own row to the row it is read on. -/
def carried (env : Env) (o : Certificate.Offsets) (h : Certificate.Height) (n : ℕ)
    (fixed : List FixedRead) (pins : Array (Option FixedRead)) (cutBound : ℕ)
    (gate : Option Certificate.Gate) (k own read : ℕ) : Checked := do
  let refuse := Refusal.record env.index
  let m := env.base.nodes + k
  require (read < h.block)
    (refuse s!"node {m} is read on row {read}, past its block of {h.block}, where a copy's next \
      row is another block's or wraps")
  match gate with
  | some .always => pure ()
  | some (.bit s) =>
    let some (_, control) := env.gateAt s |
      throw (refuse s!"the copies of node {m} read no selector")
    let F ← fixedReadAt pins o.columns fixed (o.columns + control)
      (refuse s!"selector {s} has no fixed control bit in its seat")
    let some rows := rowClasses h cutBound [F] own (read - own)
      | throw (refuse s!"rows {own} to {read} of node {m}'s copies may take more classes over \
          the blocks than the checker's {cutBound}")
    for at_ in rows do
      require (F.shape.valueAtRow at_ n != 0)
        (refuse s!"node {m} is read on row {at_ / h.block * h.block + read}, its copies leave \
          row {at_} off")
  | _ => throw (refuse s!"node {m} is read on row {read}, past its own row {own}, uncopied")

/-- Columns `cols` of the table, counted from its first, each fixed and holding on every row
from `own` through `read`, a row of the block, what it holds on row `own`, in every block. Node
`k` reads them on row `own`, and its reader finds that row's value on each of those rows. -/
def steady (env : Env) (o : Certificate.Offsets) (h : Certificate.Height) (n : ℕ)
    (fixed : List FixedRead) (pins : Array (Option FixedRead)) (cutBound : ℕ) (cols : List ℕ)
    (k own read : ℕ) : Checked := do
  let refuse := Refusal.record env.index
  let m := env.base.nodes + k
  require (read < h.block)
    (refuse s!"node {m} is read on row {read}, past its block of {h.block}, where the fixed \
      column of G it reads is another block's or past the last block")
  let reads ← cols.mapM fun c => fixedReadAt pins o.columns fixed (o.columns + c)
    (refuse s!"column {c}, which holds a fixed column of G read past its node's own row, \
      is one its seat leaves unfixed")
  let some rows := rowPairs h cutBound reads own (read - own + 1)
    | throw (refuse s!"rows {own} to {read} of the fixed column of G that node {m} reads may \
        take more classes over the blocks than the checker's {cutBound}")
  for (from_, at_) in rows do
    for F in reads do
      require (F.shape.valueAtRow at_ n == F.shape.valueAtRow from_ n)
        (refuse s!"node {m} is read on row {at_ / h.block * h.block + read}, and on row {at_} \
          column {F.col - o.columns}, which holds the fixed column of G the node reads, leaves \
          what it holds on the node's own row {from_}")

/-- Every value read live where it is not computed is in place on the row read, on every pass of
the read's box. The gap from the target's own row to the row read only grows over those passes,
and the check reads the first and the last. A committed value and a fixed column of G must be read
no earlier than the target's own row on the first, and any other value, which no column keeps,
on that row on both. Read past that row on the last, a committed value is carried by its copies
(`carried`) and a fixed column of G keeps the value it has on that row (`steady`), each on the last
pass of each class of the scope where reader and target meet. Where they meet in a loop, every row
`carried` or `steady` reads, up to the row before the read or through it, must be one its pass's
checks read (`loopSpan`), where the cut leaves each fixed column of Π one value on each class. -/
def copiesClasses (env : Env) (cl : ClassLiveness) (t : Table) (o : Certificate.Offsets)
    (h : Certificate.Height) (n : ℕ) (b : Certificate.Body) (fixed : List FixedRead)
    (cutBound : ℕ) : Checked := do
  let refuse := Refusal.record env.index
  let size := env.table.nodes.length
  let fuel := env.table.loops.length
  let committed : Array Bool := b.faces.foldl (init := Array.replicate size false) fun a p =>
    a.setIfInBounds (p.index - env.base.nodes) true
  let gates := copyGates env b
  let pins := pinSlots o.columns fixed
  let first (B : List Progression) : List ℕ := pointAt B (B.map fun _ => 0)
  let last (B : List Progression) : List ℕ := pointAt B (B.map (·.count - 1))
  for r in cl.reads do
    let k := r.node - env.base.nodes
    let here := (env.scopes[k]?).getD none
    let unrun := refuse s!"node {r.node} is read where its copies find no pass of its loop"
    let some box := env.readBox r.scope r.box here | throw unrun
    let some meet := env.meet r.scope here | throw unrun
    let own (y : List ℕ) : ℕ := passRow env.lcs y fuel here + env.row k
    let read (x : List ℕ) : ℕ := passRow env.lcs x fuel r.scope + r.off
    let served (within : ℕ → ℕ → Bool) (held : ℕ → ℕ → Checked) : Checked := do
      require (own (first box) ≤ read (first r.box))
        (refuse s!"node {r.node} is read on row {read (first r.box)}, before its own row \
          {own (first box)}")
      if own (last box) < read (last r.box) then
        match meet with
        | none => held (own (last box)) (read (last r.box))
        | some l =>
          let outer := passRow env.lcs (last r.box) fuel meet
          let past := read (last r.box) - outer
          let span := ((env.lcs[l]?).map (·.span)).getD 0
          require (within past span)
            (refuse s!"node {r.node} is read on row {read (last r.box)}, {past} rows past the \
              first of its pass of loop {env.base.loops + l}, beyond the {span} rows its checks \
              read")
          let depth := ((env.lcs[l]?).map (·.dims.length)).getD 0
          for (C, _) in env.meeting meet (r.box.take depth) do
            match boxInter C (r.box.take C.length) with
            | some I =>
              let at_ := passRow env.lcs (last I) fuel meet
              held (at_ + (own (last box) - outer)) (at_ + past)
            | none => pure ()
    if (committed[k]?).getD false then
      served (fun past span => past ≤ span)
        (carried env o h n fixed pins cutBound (gates[k]?).join k)
    else
      match (env.nodes[k]?).map (·.op) with
      | some (Graph.Op.column c) =>
        served (fun past span => past < span)
          (steady env o h n fixed pins cutBound (columnCells env.cx t o.columns b c) k)
      | _ =>
        require (read (first r.box) == own (first box))
          (refuse s!"node {r.node}, kept in no column, is read on row {read (first r.box)}, off \
            its own row {own (first box)}")
        require (read (last r.box) == own (last box))
          (refuse s!"node {r.node}, kept in no column, drifts off its own row {own (last box)} \
            to row {read (last r.box)} over the passes of its read")

/-- Every row a live value is held on lies inside its block, a class at a time. Each live
node's own row is checked on the last pass of each class it is live in, and each live read's
row on the last pass of its box, the largest any pass of the class or box starts on. -/
def inBlockClasses (env : Env) (cl : ClassLiveness) (h : Certificate.Height) : Checked := do
  let refuse := Refusal.record env.index
  let fuel := env.table.loops.length
  let last (scope : Option ℕ) (B : List Progression) : ℕ :=
    passRow env.lcs (pointAt B (B.map (·.count - 1))) fuel scope
  for k in List.range cl.live.counts.size do
    let here := (env.scopes[k]?).getD none
    for c in List.range (cl.live.counts.getD k 0) do
      if isLive cl.live k c then
        let own := ((env.classBox here c).map (last here)).getD 0 + env.row k
        require (own < h.block)
          (refuse s!"node {env.base.nodes + k} is live on row {own}, past its block of \
            {h.block}")
  for r in cl.reads do
    let row := last r.scope r.box + r.off
    require (row < h.block)
      (refuse s!"node {r.node} is read past its block of {h.block}, on row {row}")

/-- Every gated group of roots of the table holds on every row G's run needs it on
(`neededIn`), with the control bit of each selector its gate reads set there, as the program
fixes it, in every block of the table's height. The rows are checked a class at a time
(`neededClasses`, `rowClasses`), the bound of the block on a class's last pass and the selector
on its first pass, in the first block of each class of blocks on which the control bit
takes one value. A transition reads the next row, and every row it is needed on has its next
row in the same block, since on a block's last row the next row would be another block's,
or on the table's last row row 0 at one height and a padding row at a taller one. -/
def gated (env : Env) (o : Certificate.Offsets) (h : Certificate.Height) (n : ℕ)
    (b : Certificate.Body) (fixed : List FixedRead) (cutBound : ℕ) : Checked := do
  let refuse := Refusal.record env.index
  for r in b.roots do
    if r.kind == .transition then
      for (_, last) in ← neededClasses env b r do
        require (last + 1 < h.block)
          (refuse s!"a transition for {spelled (Certificate.demandText r.demand)} needs row \
            {last}, whose next row is past its block of {h.block}")
  let pins := pinSlots o.columns fixed
  for r in b.roots do
    match r.kind, r.gate with
    | .pin, _ | _, .always => pure ()
    | _, .bit s => do
      let what := s!"a group of {spelled (Certificate.kindText r.kind)} roots for \
        {spelled (Certificate.demandText r.demand)}"
      let some (_, control) := env.gateAt s | throw (refuse s!"{what} reads no selector")
      let F ← fixedReadAt pins o.columns fixed (o.columns + control)
        (refuse s!"selector {s} has no fixed control bit in its seat")
      for (row, last) in ← neededClasses env b r do
        require (last < h.block)
          (refuse s!"{what} needs row {last}, which lies past its block of {h.block}")
        let some rows := rowClasses h cutBound [F] row 1
          | throw (refuse s!"{what} needs row {row}, which may take more classes over the blocks \
              than the checker's {cutBound}")
        for at_ in rows do
          require (F.shape.valueAtRow at_ n != 0)
            (refuse s!"{what} needs row {at_}, which selector {s} leaves off")
    | _, _ => throw (refuse s!"a group of roots under a gate it cannot hold under")

end Rows

section Boundaries

/-- Part of `v` limb `k` of a value of type `ty` holds:
its low or high half for a `gf256`, all of it otherwise. -/
def limbOf (ty : Graph.Scalar) (v k : ℕ) : ℕ :=
  if limbs ty == 2 then (if k == 0 then v % 2 ^ 128 else v / 2 ^ 128) else v

/-- Face C places node `k` of the table with, counted from the table's first. -/
def faceOf (env : Env) (k : ℕ) : Option Certificate.Place :=
  env.faceAt (env.base.nodes + k)

/-- `faceOf` finds the face record searching C's faces finds. -/
theorem faceOf_eq (env : Env) (k : ℕ) :
    faceOf env k = env.body.faces.find? (·.index == env.base.nodes + k) :=
  Env.faceAt_eq env _

/-- Columns that hold node `k`'s value whole, one per limb: its whole columns, or its
one bit column where it is a bit kept in bits, as hkc's `whole` reads a placement. -/
def wholeColumns (env : Env) (k : ℕ) : Option (List ℕ) := do
  let p ← faceOf env k
  let node ← env.nodes[k]?
  match p.word with
  | some w => pure ((List.range (limbs node.ty)).map (w + ·))
  | none => if p.count == 1 then pure [p.first] else none

/-- Tape slots a reader of type `ty` at `slot` takes: a `gf256`
both its halves take, as G's run lays its inputs out (`layout`). -/
def tapeSlots (ty : Graph.Scalar) (slot : ℕ) : List ℕ :=
  match ty with
  | .field .gf256 => [slot, slot + 1]
  | _ => [slot]

/-- Progression of the first slot of each element tape `t` reads, in slot
order, over the elements whose slot `base + stride · j` lies on the tape. -/
def slotProgression (t : Graph.Tape) : Progression :=
  if 0 ≤ t.stride then ⟨t.base, t.stride.toNat, t.count⟩
  else
    let n := min t.count (t.base / t.stride.natAbs + 1)
    ⟨t.base - t.stride.natAbs * (n - 1), t.stride.natAbs, n⟩

/-- Slots stream `x` of type `ty` reads off the tape, one
progression for each slot of an element and two for a `gf256`. -/
def streamSlots (ty : Graph.Scalar) (x : ℕ × Graph.Tape) : List Progression :=
  let p := slotProgression x.2
  match ty with
  | .field .gf256 => [p, ⟨p.first + 1, p.step, p.count⟩]
  | _ => [p]

/-- Number that one of the three slots a lane's key opens with holds on the lane's
emits, `first` on its first emit and `step` more on each emit after it. -/
structure Affine where
  first : ℕ
  step : ℤ
deriving DecidableEq, Repr

/-- Number the slot holds on emit `j`. -/
def Affine.at (a : Affine) (j : ℕ) : ℤ := a.first + a.step * j

/-- Emits of the endpoint that binds reader `node` of the tape of the circuit's body on
slots another reader reads too. Emit `j` of its `count` reads slot `slot + stride · j` in
the cell of `cell`, the node whose columns hold the reader's value, which is the reader
or the input of a table function it is passed at. That cell sits `rows · j` rows past
row `row` of its table, and the key opens there with the numbers of `x`, `y` and `z`,
which stand for the holder's row, the follower's row and a channel of the bus. -/
structure Lane where
  node : ℕ
  cell : ℕ
  role : Certificate.Role
  count : ℕ
  slot : ℕ
  stride : ℤ
  row : ℕ
  rows : ℕ
  x : Affine
  y : Affine
  z : Affine

/-- Slots the lane emits on, in slot order. -/
def Lane.emits (L : Lane) : Progression := slotProgression ⟨0, L.slot, L.stride, L.count⟩

/-- Index of the emit on which the lane reads slot `s`. -/
def Lane.emitOf (L : Lane) (s : ℕ) : ℕ := (((s : ℤ) - L.slot) / L.stride).toNat

/-- Three numbers the lane's key opens with on emit `j`. -/
def Lane.keyAt (L : Lane) (j : ℕ) : ℤ × ℤ × ℤ := (L.x.at j, L.y.at j, L.z.at j)

/-- Count of the slots of `I` the lane emits on. -/
def Lane.shares (L : Lane) (I : Progression) : ℕ := ((L.emits.inter I).map (·.count)).getD 0

/-- Reader of a table's tape with its type, its progressions of slots and the lanes
that bind it. It is an input, a stream that reads the tape, or one progression
of the passes on which a stream passed by tape has a cell (`PassedStream`). -/
structure TapeReader where
  node : ℕ
  ty : Graph.Scalar
  slots : List Progression
  lanes : List Lane

/-- Slots readers `A` and `B` both read as the first slot of an element, `none` where they share
none. Slots of one that end before the other's begin are decided first, which spares the Chinese
remainder of `Progression.inter` on most of the pairs of streams `unbound` goes through. -/
def TapeReader.shared (A B : TapeReader) : Option Progression := do
  let P ← A.slots.head?
  let Q ← B.slots.head?
  if P.first + (P.count - 1) * P.step < Q.first ∨ Q.first + (Q.count - 1) * Q.step < P.first then
    none
  else P.inter Q

/-- Whether readers `A` and `B` are bound on slots `I`, a stretch of the slots they share. One lane
of each emits on any of them, the two lanes take the two roles and emit on all of `I`, the readers
read one type, and on the first and the last slot of `I` the two keys open with the same three
numbers. Each number is affine in the slot, which makes the two ends stand for the slots between. -/
def boundOn (I : Progression) (A B : TapeReader) : Bool :=
  match A.lanes.filter (0 < ·.shares I), B.lanes.filter (0 < ·.shares I) with
  | [a], [b] =>
    A.ty == B.ty && a.role != b.role && a.shares I == I.count && b.shares I == I.count &&
      [I.first, I.first + (I.count - 1) * I.step].all fun s =>
        a.keyAt (a.emitOf s) == b.keyAt (b.emitOf s)
  | _, _ => false

/-- For each lane of `lanes` that emits on slots of `I`, the count
of the slots of `I` that come before the first slot it emits on. -/
def laneStarts (I : Progression) (lanes : List Lane) : List ℕ :=
  lanes.filterMap fun L => (L.emits.inter I).map fun J => (J.first - I.first) / I.step

/-- First slot of a stretch of `I`, the slots readers `A` and `B` share, on which
the two are not bound (`boundOn`), `none` where they are bound on every stretch.
A stretch runs from a slot on which a lane of either reader starts to emit on `I` to
the next such slot, which lets one lane of a reader face several lanes of the other. -/
def unboundOn (I : Progression) (A B : TapeReader) : Option ℕ :=
  let ends := (laneStarts I A.lanes ++ laneStarts I B.lanes).mergeSort ++ [I.count]
  ((0 :: ends).zip ends).findSome? fun (a, b) =>
    let J : Progression := ⟨I.first + a * I.step, I.step, b - a⟩
    if a < b && !boundOn J A B then some J.first else none

/-- Tape slot that one of readers `A` and `B` reads as the low half of
a `gf256` and the other as its high half, `none` where there is no such slot. -/
def TapeReader.crosses (A B : TapeReader) : Option ℕ :=
  (A.slots.drop 1).findSome? (fun P =>
      (B.slots.take 1).findSome? fun Q => (P.inter Q).map (·.first)) <|>
    (B.slots.drop 1).findSome? fun P =>
      (A.slots.take 1).findSome? fun Q => (P.inter Q).map (·.first)

/-- Tape slot readers `A` and `B` both read and are not bound on, `none` where they share
no slot or are bound on every stretch of the slots they share (`unboundOn`). A slot one
reads as the low half of a `gf256` and the other as its high half is bound by nothing. -/
def clash (A B : TapeReader) : Option ℕ :=
  match A.crosses B, A.shared B with
  | some c, _ => some c
  | none, some I => unboundOn I A B
  | none, none => none

/-- Tape slot readers `A` and `B` both read that no one value fills for both, `none` where there
is none. They read it as elements of two types, or as the two halves of two `gf256` elements. -/
def mistyped (A B : TapeReader) : Option ℕ :=
  A.crosses B <|> if A.ty == B.ty then none else (A.shared B).map (·.first)

/-- First two of readers `rs` that read one tape slot they are not
bound on (`clash`), with that slot, and `none` where no two do. -/
def unbound : List TapeReader → Option (ℕ × ℕ × ℕ)
  | [] => none
  | A :: rs => (rs.findSome? fun B => (clash A B).map fun s => (A.node, B.node, s)) <|> unbound rs

/-- First of inputs `inputs` and of streams `streams` that read one tape slot they are
not bound on (`clash`), with that slot, and `none` where no input and stream do. -/
def unmet (inputs streams : List TapeReader) : Option (ℕ × ℕ × ℕ) :=
  inputs.findSome? fun A => streams.findSome? fun B => (clash A B).map fun s => (A.node, B.node, s)

/-- Count of the slots lane `f` of reader `B` emits on that another reader of `rs` reads too. -/
def credited (rs : List TapeReader) (B : TapeReader) (f : Lane) : ℕ :=
  (rs.map fun A => if A.node == B.node then 0 else ((A.shared B).map f.shares).getD 0).sum

/-- First follower lane of readers `rs` that emits on a slot no other reader
reads, with the count of its emits other readers do read, and `none` where
every follower emit meets another reader. A stream passed by tape is several
readers of one node, and a lane of it is credited over all of them. -/
def loose (rs : List TapeReader) : Option (Lane × ℕ) :=
  rs.findSome? fun B => B.lanes.findSome? fun f =>
    let met := ((rs.filter (·.node == B.node)).map fun P => credited rs P f).sum
    if f.role == .follower && met != f.count then some (f, met) else none

/-- Each input of the table takes a tape slot no other input reads, a `gf256` both the slots it
takes (`tapeSlots`), and no stream reads one slot on two iterations or as the two halves of two
`gf256` elements. Two readers of one slot take one value in the run and two cells in the trace.
A slot a stream reads and an input or another stream reads too is left to `bindings`, which holds
the two bound there. A stream's slots are checked as progressions (`streamSlots`). Each input sits
at table top, since G's run reads an input's one slot on every row a loop around it runs, where
the trace holds a cell on each. An input C commits nowhere is an element of one stream row at most,
read off the stream's arguments, and the cell of that element is the one cell holding its value. -/
def tape (env : Env) : Checked := do
  let inputs := env.table.nodes.flatMap fun node =>
    match node.op with
    | .input slot => tapeSlots node.ty slot
    | _ => []
  let halves := env.table.tapes.map fun x =>
    streamSlots (((env.nodes[x.1 - env.base.nodes]?).map (·.ty)).getD (.int 0)) x
  let streams := halves.flatten
  let read := inputs.mergeSort
  let repeated := ((read.zip read.tail).find? fun (a, b) => a == b).map (·.1)
  require repeated.isNone
    (.record env.index s!"two of its inputs read tape slot {repeated.getD 0}")
  let stalled := streams.find? fun P => 1 < P.count && P.step == 0
  require stalled.isNone
    (.record env.index s!"a stream of it reads tape slot {(stalled.map (·.first)).getD 0} on \
      each of its {(stalled.map (·.count)).getD 0} iterations")
  let crossed := halves.findSome? fun
    | [low, high] => (low.inter high).map (·.first)
    | _ => none
  require crossed.isNone
    (.record env.index s!"a stream of it reads tape slot {crossed.getD 0} as the low half of one \
      element and the high half of another")
  require ((inputsBySlot env.table env.base.nodes).all fun m =>
      (env.scopes[m - env.base.nodes]?).getD none == none)
    (.record env.index "an input of it sits in a loop, its one tape slot read on each of the \
      loop's rows")
  let elements (m : ℕ) := env.table.nodes.zipIdx.flatMap fun (node, s) =>
    if node.op matches .stream && !env.table.tapes.any (·.1 == env.base.nodes + s) then
      (node.args.zipIdx.filter (isNode m ·.1)).map fun (_, j) => (s, j)
    else []
  require ((inputsBySlot env.table env.base.nodes).all fun m =>
      (faceOf env (m - env.base.nodes)).isSome || (elements m).length ≤ 1)
    (.record env.index "an input C commits nowhere is an element of two stream rows")

/-- Value G's run gives constant `c` passed as a value of type
`ty` (`argOf`), `none` where it is no value of that type. -/
def constAs (env : Env) (ty : Graph.Scalar) (c : ℕ) : Option Graph.Value :=
  let placed : Graph.Placed := ⟨env.table, env.base.nodes, env.base.loops⟩
  Graph.argOf env.cx.graph.consts placed ⟨#[], #[], #[], []⟩ ty (.const c)

/-- Constant boundaries the main table's literal starts take: for each state of a loop at table top
whose start is a constant and which no seed root opens, its cells at its run's opening row, each
with the part it holds of the value G's run starts the state at (`Start::Bound` in hkc's layout). -/
def literals (env : Env) (b : Certificate.Body) : Except Refusal (List (ℕ × ℕ × ℕ)) := do
  let refuse := Refusal.record env.index
  let seeded (st : ℕ) := b.roots.any fun r => r.kind == .seed && r.demand == .start st
  if env.index != 0 then return []
  let placed : Graph.Placed := ⟨env.table, env.base.nodes, env.base.loops⟩
  let mut out := []
  for (L, l) in env.table.loops.zipIdx do
    if L.parent.isSome then continue
    let some first ← env.frameOf l 0 | continue
    let opening := first.row
    for st in L.states do
      match st.start with
      | .const c =>
        if seeded st.node then continue
        let some ty := placed.ty st.node | throw (refuse s!"state {st.node} is no node of it")
        let some v := constAs env ty c |
          throw (refuse s!"state {st.node} starts at constant {c}, no value of its type")
        let some p := faceOf env (st.node - env.base.nodes) |
          throw (refuse s!"state {st.node} starts at a constant and has no face")
        let cells := match p.word with
          | some w => (List.range (limbs ty)).map fun k => (w + k, opening, limbOf ty v.number k)
          | none => (List.range p.count).map fun k =>
            (p.first + k, opening, if v.number.testBit k then 1 else 0)
        out := out ++ cells
      | .node _ => pure ()
  pure out

/-- States the response of a `:pair` table function opens, one per result in order:
each result a state of one loop at the table's top, started by the input of its place
by slot, which is of its type and which nothing else reads, the response reading it at
each run's opening (`Start::Opened`). The input is live through its state's start; C
commits it nowhere, or a seed root ties it to the state, which the response binds. -/
def pairOpened (env : Env) : Except Refusal (List ℕ) := do
  let refuse := Refusal.record env.index
  if env.index == 0 || !(env.table.protocol matches .pair) then return []
  let inputs := inputsBySlot env.table env.base.nodes
  let results := env.table.results
  let ty (m : ℕ) := (env.nodes[m - env.base.nodes]?).map (·.ty)
  require (inputs.length == results.length)
    (refuse s!"its response opens one state per result, {results.length}, from \
      {inputs.length} inputs")
  let mut loop : Option ℕ := none
  let mut states := []
  for (a, input) in results.zip inputs do
    let .node m := a | throw (refuse "its response returns a constant, which opens no state")
    let some (L, l) := env.table.loops.zipIdx.find? fun (L, _) => L.states.any (·.node == m) |
      throw (refuse s!"its result {m} is no state its response opens")
    require (L.parent.isNone && (loop.isNone || loop == some l))
      (refuse s!"its result {m} is no state of the one loop at its top its response opens")
    loop := some l
    require (L.states.any fun st => st.node == m && isNode input st.start &&
        readers env.table input == 1 && ty input == ty m)
      (refuse s!"its result {m} starts at no input of its place by slot and its type that \
        nothing else reads")
    require ((faceOf env (input - env.base.nodes)).isNone ||
        env.body.roots.any fun r => r.kind == .seed && r.demand == .start m)
      (refuse s!"its result {m} starts at input {input}, which C commits and no seed root ties \
        to it")
    states := states ++ [m]
  pure states

/-- Every state sits on its loop's first row, and every state live on its run's
opening is opened by its seed root, by the boundaries of its literal start where
its loop sits at the main table's top, or by its `:pair` table's response, checked
a class at a time. A state is live on its run's opening where it is live in
a class of its loop whose last counter takes the value 0, its run's first pass. -/
def openedClasses (env : Env) (cl : ClassLiveness) (b : Certificate.Body) (opens : List ℕ) :
    Checked := do
  let refuse := Refusal.record env.index
  for (L, l) in env.table.loops.zipIdx do
    for st in L.states do
      let k := st.node - env.base.nodes
      require (env.row k == 0)
        (refuse s!"state {st.node} sits off its loop's first row, where its start and its \
          transitions hold it")
      let live := (frameBoxes env.lcs (some l)).zipIdx.any fun (D, c) =>
        isLive cl.live k c && (D.getLast?.map (·.contains 0)).getD false
      if !live then continue
      let seeded := b.roots.any fun r => r.kind == .seed && r.demand == .start st.node
      let literal := env.index == 0 && L.parent.isNone && st.start matches .const _
      require (seeded || literal || opens.contains st.node)
        (refuse s!"state {st.node} is live and nothing opens it")

/-- Boxes of the classes of loop `l` where a publish of its own runs or is refused. -/
def ownPublishing (env : Env) (l : ℕ) : List (List Progression) :=
  match env.lcs[l]? with
  | some lc => (lc.classes.filter fun C => C.member && env.table.effects.any fun e =>
      (e.kind matches .publish) && e.owner == some (l + env.base.loops) &&
        Graph.marks env.cx.graph (passInside env.lcs (pointAt C.box (C.box.map fun _ => 0))
          env.table.loops.length (some l)) e.selector != some false).map (·.box)
  | none => []

/-- Publishes G's run makes in the table, one for each publish and each pass of its scope on which
its selector marks, read off the scope's classes, on each of which every pass marks alike. -/
def publishCount (env : Env) : ℕ :=
  let fuel := env.table.loops.length
  let marked (e : Graph.Effect) (owner : Option ℕ) (x : List ℕ) : Bool :=
    Graph.marks env.cx.graph (passInside env.lcs x fuel owner) e.selector == some true
  env.table.effects.foldl (init := 0) fun n e =>
    if !(e.kind matches .publish) then n
    else
      match e.owner with
      | none => if marked e none [] then n + 1 else n
      | some g =>
        let l := g - env.base.loops
        match env.lcs[l]? with
        | some lc => lc.classes.foldl (init := n) fun m C =>
            if C.member && marked e (some l) (pointAt C.box (C.box.map fun _ => 0)) then
              m + C.box.foldl (fun p Q => p * Q.count) 1
            else m
        | none => n

/-- Indexes in `trees` of loop `l` and of each loop inside it, those choosing no box dropped. -/
def publishingTrees (env : Env) (trees : Array ChosenIndex) (l : ℕ) : List ChosenIndex :=
  let inner := ((List.range env.lcs.size).filter fun c =>
      decide (l < c) && (env.lcs[c]?).any (·.parent == some l)).attach.flatMap fun ⟨c, hc⟩ =>
    have : env.lcs.size - c < env.lcs.size - l := by
      simp only [List.mem_filter, List.mem_range, Bool.and_eq_true, decide_eq_true_eq] at hc
      omega
    publishingTrees env trees c
  ((trees[l]?).filter ChosenIndex.any).toList ++ inner
termination_by env.lcs.size - l

/-- Indexes of each loop's publishing classes and those of the loops inside it, built once. -/
def publishingIndex (env : Env) : Array (List ChosenIndex) :=
  let trees := (List.range env.lcs.size).toArray.map fun d =>
    match env.classIndex[d]? with
    | some ix => ChosenIndex.of ix.depth ix.tree (ownPublishing env d)
    | none => ChosenIndex.of 0 () []
  (List.range env.lcs.size).toArray.map (publishingTrees env trees)

/-- Counters of the passes of a run of a loop in the pass of its parent at
point `x` that lie in a box one of `ts` chooses, in increasing order. -/
def publishingAt (ts : List ChosenIndex) (x : List ℕ) : List ℕ :=
  dedupSorted ((ts.flatMap (·.under x)).flatMap fun Q =>
    List.range' Q.first Q.count Q.step).mergeSort

/-- Effect of a block, or loop of the block by its position in the table, as G's run meets it. -/
inductive WalkStep where
  | effect (e : Graph.Effect)
  | loop (l : ℕ)

/-- Step of `walkSteps` at node `n`, which adds the effects due there and, past the loops met
before, the loops of `kids` that start at `n`, and keeps the first node past the loops met. -/
def walkStepsAt (kids : List (Graph.Loop × ℕ)) (s : List Graph.Effect × Array WalkStep × ℕ)
    (n : ℕ) : List Graph.Effect × Array WalkStep × ℕ :=
  let due := s.1.partition (·.after ≤ n)
  let out := s.2.1 ++ due.1.map WalkStep.effect
  if n < s.2.2 then (due.2, out, s.2.2)
  else
    let here := kids.filter (·.1.nodes.1 == n)
    (due.2, out ++ here.map (WalkStep.loop ·.2),
      here.foldl (fun next y => max next (n + y.1.nodes.2)) n)

/-- Effects and loops of the block of scope `owner` over nodes `[lo, hi)`, in the order G's run
meets them on every pass, each loop at its first node unless a loop met before holds that node. -/
def walkSteps (env : Env) (owner : Option ℕ) (lo hi : ℕ) : List WalkStep :=
  let global := owner.map (· + env.base.loops)
  let s := (List.range' lo (hi - lo)).foldl
    (walkStepsAt (env.table.loops.zipIdx.filter (·.1.parent == global)))
    (env.table.effects.filter (·.owner == global), #[], lo)
  (s.2.1 ++ s.1.map WalkStep.effect).toList

/-- Publishes G's run makes in the block of scope `owner` on its pass at `x`, in order, each with
its scope and the global index of its pass, over the steps `here` and `steps` list. A loop's run
is entered only on the passes in the publishing boxes `pubs` indexes, as no other pass publishes. -/
def walkClasses (env : Env) (pubs : Array (List ChosenIndex))
    (steps : Array (List WalkStep)) :
    ℕ → Option ℕ → List ℕ → List WalkStep → Except Refusal (List (Graph.Effect × Option ℕ × ℕ))
  | 0, _, _, _ => throw (.record env.index "its loops nest deeper than it holds loops")
  | fuel + 1, owner, x, here => do
    let q := ((owner.bind (env.lcs[·]?)).map (·.global x)).getD 0
    let inside := passInside env.lcs x env.table.loops.length owner
    let runs (e : Graph.Effect) : Except Refusal Bool :=
      match e.kind, Graph.marks env.cx.graph inside e.selector with
      | .assert, _ => pure false
      | .publish, some m => pure m
      | .publish, none => throw (.record env.index "a publish runs on a column of no loop it is in")
    let mut out : Array (Graph.Effect × Option ℕ × ℕ) := #[]
    for step in here do
      match step with
      | .effect e => if ← runs e then out := out.push (e, owner, q)
      | .loop l =>
        if (env.lcs[l]?).any (runsOn · x) then
          for j in publishingAt (pubs.getD l []) x do
            out := out ++ (← walkClasses env pubs steps fuel (some l) (x ++ [j]) (steps.getD l []))
    pure out.toList

/-- Cells each public slot reads, in slot order, as G's run makes its public vector: each public
input by its tape slot, at its row, or where C commits it nowhere, at the row of the one stream
element that reads it off a stream's arguments (`tape`); then each value each publish makes,
in the order G's run makes them (`walkClasses`), on the row it is ready on. A `bit` of a value
kept in bits, itself with no face record, reads that bit's column, as hkc's `column` does:
read only on its own row, where it reads its operand. Every value takes one slot per limb. -/
def slots (env : Env) : Except Refusal (List (ℕ × ℕ)) := do
  let refuse := Refusal.record env.index
  let inputs := (env.table.nodes.zipIdx.filterMap fun (node, k) =>
      match node.op, node.seed.kind with
      | .input slot, .«public» => some (slot, k)
      | _, _ => none).mergeSort fun a c => a.1 ≤ c.1
  let mut out := []
  for (_, k) in inputs do
    match wholeColumns env k with
    | some cs => out := out ++ cs.map (·, env.row k)
    | none =>
      let m := env.base.nodes + k
      require (faceOf env k).isNone
        (refuse s!"public input {m} is kept in bits alone, which no cell holds whole")
      let stream := env.table.nodes.zipIdx.findSome? fun (node, s) =>
        if node.op matches .stream && !env.table.tapes.any (·.1 == env.base.nodes + s) then
          (node.args.findIdx? (isNode m)).map (s, ·)
        else none
      let unplaced := refuse s!"public input {m} is placed in no cell"
      let some (s, j) := stream | throw unplaced
      let some l := (env.scopes[s]?).getD none | throw unplaced
      let some it ← env.frameOf l j | throw unplaced
      let some cs := wholeColumns env s | throw unplaced
      out := out ++ cs.map (·, it.row + env.row s)
  let pubs := publishingIndex env
  let steps := (env.table.loops.zipIdx.map fun (L, l) =>
    walkSteps env (some l) L.nodes.1 (L.nodes.1 + L.nodes.2)).toArray
  let published ← walkClasses env pubs steps (env.table.loops.length + 1) none []
    (walkSteps env none env.base.nodes (env.base.nodes + env.table.nodes.length))
  for (e, owner, q) in published do
    let some frame ← env.scopeFrame owner q |
      throw (refuse s!"a publish runs on pass {q} of a scope that has no such pass")
    for a in e.args do
      let .node m := a | throw (refuse "a publish makes a constant public")
      let k := m - env.base.nodes
      let some ready := env.ready owner k |
        throw (refuse s!"a publish reads node {m} out of its loop")
      let row := frame.row + ready
      let unkept := refuse s!"a publish reads node {m}, kept in no cell"
      let columns ← match wholeColumns env k with
        | some cs => pure cs
        | none =>
          match env.nodes[k]? with
          | some node =>
            match node.op, node.args with
            | .prim name, [.node v, .const c] =>
              let j := v - env.base.nodes
              match env.cx.consts[c]?, faceOf env j, env.nodes[j]? with
              | some (.int place), some p, some read =>
                if name == "bit".toList && place < scalarBits read.ty && place < p.count &&
                    (faceOf env k).isNone then
                  pure [p.first + place]
                else throw unkept
              | _, _, _ => throw unkept
            | _, _ => throw unkept
          | none => throw unkept
      out := out ++ columns.map (·, row)
  pure out

/-- Boundaries tie G's run to the public values and the literal starts. The table's
boundaries are the main table's literal starts (`literals`) and public slots in slot order
(`slots`), each once, and no other table's any, the program's public input count the slot
count. Its publishes, counted off its classes (`publishCount`), take no more slots than
the boundaries leave before `slots` lists them pass by pass. Each input reads a tape slot of
its own (`tape`), and each state live at its run's opening is opened (`openedClasses`). -/
def boundaries (env : Env) (cl : ClassLiveness) (t : Table) (o next : Certificate.Offsets)
    (declared : ℕ) (b : Certificate.Body) (opens : List ℕ) : Checked := do
  let refuse := Refusal.record env.index
  tape env
  openedClasses env cl b opens
  if env.index != 0 then
    require (env.table.effects.all fun e => !(e.kind matches .publish))
      (refuse "a table function publishes, which only the circuit's body does")
  let literal := (← literals env b).map fun (c, r, v) => (o.columns + c, r, v)
  let room := next.boundaries - o.boundaries - literal.length
  let slot ←
    if env.index == 0 then do
      let published := publishCount env
      require (published ≤ room)
        (refuse s!"its publishes run on {published} passes, more than the {room} public slots \
          its boundaries leave")
      pure ((← slots env).map fun (c, r) => (o.columns + c, r))
    else pure []
  let held := (t.boundaries.drop o.boundaries).take (next.boundaries - o.boundaries)
  require (next.boundaries - o.boundaries == literal.length + slot.length)
    (refuse s!"the program holds {next.boundaries - o.boundaries} boundaries where its literal \
      starts and public slots take {literal.length + slot.length}")
  let constants := held.filterMap fun bc =>
    match bc.target with
    | .constant v => some (bc.col, bc.row, Coords.toNat v)
    | .publicInput _ => none
  require (constants.isPerm literal)
    (refuse "its constant boundaries are not its literal starts' cells and values")
  let publics := (held.filterMap fun bc =>
    match bc.target with
    | .publicInput i => some (i, bc.col, bc.row)
    | .constant _ => none).mergeSort fun a c => a.1 ≤ c.1
  require (publics == slot.zipIdx.map fun ((c, r), i) => (i, c, r))
    (refuse "its public slots are not the cells its public values sit in, in slot order")
  if env.index == 0 then
    require (declared == slot.length)
      (refuse s!"the program takes {declared} public inputs where its slots are {slot.length}")

end Boundaries

section Buses

/-- Endpoint G demands of a table each time a call runs or a table function answers
one. It holds its bus, its side, the slots its key holds before its rank slot,
the count of the arguments passed by tape that the key leaves out, and the rows it
emits on, counted from the first row of the call's pass or of the answering block. -/
structure RunEnd where
  bus : String
  side : Side
  slots : List Slot
  left : ℕ
  rows : List ℕ

/-- Emits of an endpoint over the index tuples of a box of `counts` values on each coordinate,
at tuple `t` the emit of index `rankAt t` on row `rowAt t`, both affine in the tuple. -/
structure EmitBox where
  counts : List ℕ
  row : ℕ
  rowSteps : List ℕ
  rank : ℕ
  rankSteps : List ℕ

/-- Row of the emit of box `e` at index tuple `t`. -/
def EmitBox.rowAt (e : EmitBox) (t : List ℕ) : ℕ := e.row + (List.zipWith (· * ·) e.rowSteps t).sum

/-- Index among its endpoint's emits of the emit of box `e` at index tuple `t`. -/
def EmitBox.rankAt (e : EmitBox) (t : List ℕ) : ℕ :=
  e.rank + (List.zipWith (· * ·) e.rankSteps t).sum

/-- Endpoint G demands of a table with its rows in boxes, with its bus, its side,
the slots its key holds before its rank slot, the count of the arguments passed by
tape that the key leaves out, the count of its emits and boxes holding each of them. -/
structure Demand where
  bus : String
  side : Side
  slots : List Slot
  left : ℕ
  count : ℕ
  boxes : List EmitBox

/-- Columns a key reads node `k`'s value off, one per limb, as hkc's buses read them: the whole
columns of the fixed column of G the node reads, or the node's own (`wholeColumns`). -/
def keyColumns (env : Env) (b : Certificate.Body) (k : ℕ) : Option (List ℕ) := do
  let node ← env.nodes[k]?
  match node.op with
  | .column c =>
    let p ← b.columns.find? (·.index == c)
    match p.word with
    | some w => pure ((List.range (limbs node.ty)).map (w + ·))
    | none => if p.count == 1 then pure [p.first] else none
  | _ => wholeColumns env k

/-- Whether G's run passes operand `a` as a value of type `ty`: a node
of that type, or a constant that is a value of it (`constAs`). -/
def typedAs (env : Env) (ty : Graph.Scalar) : Graph.Arg → Bool
  | .node m => (env.nodes[m - env.base.nodes]?).any (·.ty == ty)
  | .const c => (constAs env ty c).isSome

/-- Slots operand `a` takes in a key as a value of type `ty`, one per limb: a node of that
type by the columns holding it (`keyColumns`), a constant by the value G's run gives it. -/
def argSlots (env : Env) (b : Certificate.Body) (o : Certificate.Offsets) (ty : Graph.Scalar)
    (a : Graph.Arg) : Except Refusal (List Slot) := do
  let refuse := Refusal.record env.index
  match a with
  | .node m =>
    let k := m - env.base.nodes
    require (typedAs env ty a) (refuse s!"node {m} is keyed as a type other than its own")
    let some cs := keyColumns env b k | throw (refuse s!"node {m} is keyed and kept in no column")
    pure (cs.map fun c => .column (o.columns + c))
  | .const c =>
    let some v := constAs env ty c | throw (refuse s!"constant {c} is keyed as a type it is no \
      value of")
    pure ((List.range (limbs ty)).map fun k => .const (limbOf ty v.number k))

/-- Slots node `m` of the table takes in a key, by the columns holding it whole. -/
def ownSlots (env : Env) (b : Certificate.Body) (o : Certificate.Offsets) (m : ℕ) :
    Except Refusal (List Slot) :=
  match env.nodes[m - env.base.nodes]? with
  | some node => argSlots env b o node.ty (.node m)
  | none => throw (Refusal.record env.index s!"node {m} is no node of it")

/-- Node `m` of the table, as a result of call `i` inside the loop `owner` the call runs in. -/
def returnsInto (env : Env) (owner : Option ℕ) (what : String) (i m : ℕ) :
    Except Refusal Graph.Node := do
  let refuse := Refusal.record env.index
  let k := m - env.base.nodes
  let some node := env.nodes[k]? | throw (refuse s!"{what} returns into no node of it")
  let ofCall : Bool := match node.op with
    | .returned j => j == i
    | _ => false
  require ofCall (refuse s!"{what} returns into node {m}, which is no result of it")
  require ((env.scopes[k]?).getD none == owner)
    (refuse s!"{what} returns into node {m}, outside the loop it runs in")
  pure node

/-- Endpoints call `i` of the table, G's record `c`, demands, each with the rows it
emits on, counted from the first row of a pass it runs on: an `args` request on its
arguments, as the types of its callee's inputs by slot, and a `ret` request on its
results, each where it has keys; or one `pair` request on its results, whose `port`
roots carry the arguments into them on the call's row, the results arriving on the row
after, on the native's bus with the native's words where the callee is a native. -/
def callEnds (env : Env) (b : Certificate.Body) (o : Certificate.Offsets) (c : Graph.Call)
    (i : ℕ) : Except Refusal (List RunEnd) := do
  let refuse := Refusal.record env.index
  let what := s!"call {i}"
  let some callee := env.cx.graph.tables[c.table]? | throw (refuse s!"{what} calls no table of G")
  let native ← match callee.native with
    | some name =>
      match nativeOf name with
      | some n => pure (some n)
      | none => throw (refuse s!"{what} calls the native {String.ofList name}, which the checker \
          holds no model of")
    | none => pure none
  let some record := b.calls.find? (·.index == i) | throw (refuse s!"{what} has no record")
  let owner := c.owner.map (· - env.base.loops)
  let calleeFirst := (base env.cx.graph c.table).nodes
  let calleeType (u : ℕ) := (callee.nodes[u - calleeFirst]?).map (·.ty)
  let inputs := match native with
    | some n => List.replicate n.words n.word
    | none => (inputsBySlot callee calleeFirst).filterMap calleeType
  let (first, count) := c.results
  let returned := List.range' first count
  match native with
  | some n =>
    require (count == n.words)
      (refuse s!"{what} takes {count} results of a native returning {n.words}")
    for m in returned do
      let node ← returnsInto env owner what i m
      require (node.ty == n.word)
        (refuse s!"{what} returns into node {m} a result of another type")
  | none =>
    require (callee.results.length == count)
      (refuse s!"{what} takes {count} results of a table returning {callee.results.length}")
    for (a, m) in callee.results.zip returned do
      let node ← returnsInto env owner what i m
      match a with
      | .node u =>
        require (calleeType u == some node.ty)
          (refuse s!"{what} returns into node {m} a result of another type")
      | .const _ => pure ()
  let results := (← returned.mapM (ownSlots env b o)).flatten
  let name := String.ofList callee.name
  match callee.protocol with
  | .args =>
    require native.isNone (refuse s!"{what} calls a native other than by one paired endpoint")
    require (inputs.length == c.args.length)
      (refuse s!"{what} passes {c.args.length} arguments to a table taking {inputs.length}")
    let (handed, keyed) := (c.args.zip inputs).zipIdx.partition fun (_, j) =>
      env.cx.passes c.table j
    require (handed.all fun ((a, ty), _) => typedAs env ty a)
      (refuse s!"{what} passes by tape an argument of a type other than its input's")
    let args := (← keyed.mapM fun ((a, ty), _) => argSlots env b o ty a).flatten
    let retRow := env.row (first - env.base.nodes)
    require (returned.all fun m => env.row (m - env.base.nodes) == retRow)
      (refuse s!"{what} returns on more than one row")
    pure ((if keyed.isEmpty then []
        else [⟨name ++ "::args", .request, args, handed.length, [record.row]⟩]) ++
      (if count == 0 then [] else [⟨name ++ "::ret", .request, results, 0, [retRow]⟩]))
  | .pair =>
    require (inputs.length == c.args.length && count == c.args.length)
      (refuse s!"{what} passes {c.args.length} arguments and takes {count} results of a `:pair` \
        table taking {inputs.length}")
    require ((c.args.zip inputs).all fun (a, ty) => typedAs env ty a)
      (refuse s!"{what} passes an argument of a type other than its input's")
    for k in List.range count do
      require (b.roots.any (·.demand == .port i k))
        (refuse s!"{what} carries its argument {k} into its result by no `port` roots")
    require (returned.all fun m => env.row (m - env.base.nodes) == record.row + 1)
      (refuse s!"{what} returns off the row after its own")
    let bus := match native with
      | some n => n.bus
      | none => name ++ "::pair"
    pure [⟨bus, .request, results, 0, [record.row, record.row + 1]⟩]

/-- Demand `e` of a call that runs on the passes of boxes `boxes` of scope
`owner`, `runs` passes in all. For each of those boxes and each row `e`
emits on in a pass, it holds a box over the table's blocks and the box's
passes, whose emits `rank` orders by the passes of `boxes` before each. -/
def demandOf (env : Env) (h : Certificate.Height) (owner : Option ℕ)
    (boxes : List (List Progression)) (runs : ℕ) (rank : List ℕ → ℕ) (e : RunEnd) : Demand :=
  let w := e.rows.length
  ⟨e.bus, e.side, e.slots, e.left, h.blocks * (w * runs), boxes.flatMap fun D =>
    let ns := D.map (·.count)
    let order := fun t => rank (pointAt D t)
    let row := fun t => passRow env.lcs (pointAt D t) env.table.loops.length owner
    let z := ns.map fun _ => 0
    e.rows.zipIdx.map fun (off, j) =>
      ⟨h.blocks :: ns, row z + off, h.block :: corners ns row, w * order z + j,
        w * runs :: (corners ns order).map (w * ·)⟩⟩

/-- Endpoints call `i` of the table demands (`callEnds`) with their
rows in boxes, and the times it runs over the table's blocks, read off
the classes of the scope it runs in (`Env.markedBoxes`, `demandOf`). -/
def callDemands (env : Env) (b : Certificate.Body) (o : Certificate.Offsets)
    (h : Certificate.Height) (c : Graph.Call) (i : ℕ) : Except Refusal (List Demand × ℕ) := do
  let owner := c.owner.map (· - env.base.loops)
  let boxes ← env.markedBoxes owner c.selector s!"call {i}"
  let ends ← callEnds env b o c i
  let runs := (boxes.map fun D => (D.map (·.count)).prod).sum
  let ranks := env.ranksOf owner boxes
  pure ((ends.map (demandOf env h owner boxes runs ranks.rank)).filter (0 < ·.count),
    h.blocks * runs)

/-- Answers table function `index` of G gives its callers, each with the rows of a block
it emits on: an `args` answer on its inputs in slot order, on the last row any of them
sits on, and a `ret` answer on its results, on the row they are all ready on, each where
it has keys and the table has blocks; or one `pair` answer on its results, on the opening
row of their loop's run, where they hold the states its response opens (`pairOpened`),
and on the run's exit row, where they hold the results. The main table answers nothing. -/
def answerEnds (env : Env) (b : Certificate.Body) (o : Certificate.Offsets)
    (h : Certificate.Height) (opens : List ℕ) : Except Refusal (List RunEnd) := do
  let refuse := Refusal.record env.index
  if env.index == 0 then return []
  let name := String.ofList env.table.name
  let callers := env.cx.calls.toList.filter (·.table == env.index)
  let results := env.table.results
  match env.table.protocol with
  | .args =>
    let inputs := env.keyed
    let left := (inputsBySlot env.table env.base.nodes).length - inputs.length
    let taken := (← inputs.mapM (ownSlots env b o)).flatten
    let inputRow := (inputs.map fun m => env.row (m - env.base.nodes)).foldl max 0
    let resultRow := (results.map fun
      | .node m => (env.ready none (m - env.base.nodes)).getD 0
      | .const _ => 0).foldl max 0
    let given := (← results.zipIdx.mapM fun (a, k) =>
      match a with
      | .node m => ownSlots env b o m
      | .const _ =>
        let types := callers.filterMap fun c => (env.cx.nodes[c.results.1 + k]?).map (·.ty)
        match types.head? with
        | some ty =>
          if types.all (· == ty) then argSlots env b o ty a
          else throw (refuse s!"its calls take its constant result {k} as different types")
        | none => throw (refuse s!"no call takes its constant result {k}")).flatten
    pure ((if inputs.isEmpty || h.blocks == 0 then []
        else [⟨name ++ "::args", .response, taken, left, [inputRow]⟩]) ++
      (if results.isEmpty || h.blocks == 0 then []
        else [⟨name ++ "::ret", .response, given, 0, [resultRow]⟩]))
  | .pair =>
    match opens.head? with
    | none => pure []
    | some m =>
      let k := m - env.base.nodes
      let some l := (env.scopes[k]?).getD none | throw (refuse s!"its result {m} is in no loop")
      let some L := env.table.loops[l]? | throw (refuse s!"its result {m} is in no loop")
      let some exit ← env.exitOf l 0 | throw (refuse s!"the loop its response opens never runs")
      let opening := ((← env.frameOf l (exit - L.trip)).map (·.row)).getD 0
      let some closing := env.ready none k | throw (refuse s!"its result {m} is ready on no row")
      let slots := (← opens.mapM (ownSlots env b o)).flatten
      pure [⟨name ++ "::pair", .response, slots, 0, [opening, closing]⟩]

/-- Answers table function `index` of G gives its callers (`answerEnds`) with their
rows in boxes, one for each row of a block it emits on, over the table's blocks. -/
def answerDemands (env : Env) (b : Certificate.Body) (o : Certificate.Offsets)
    (h : Certificate.Height) (opens : List ℕ) : Except Refusal (List Demand) := do
  return (← answerEnds env b o h opens).map fun e =>
    ⟨e.bus, e.side, e.slots, e.left, h.blocks * e.rows.length,
      e.rows.zipIdx.map fun (r, j) => ⟨[h.blocks], r, [h.block], j, [e.rows.length]⟩⟩

/-- Shape that pins the selector of endpoint `what`, of spec `spec`, on a column of
the table, a bounded indicator shape. A bounded shape emits on the same rows at every
height admitting it, where a periodic one would emit more times on a taller table. -/
def selectorShape (index : ℕ) (t : Table) (o next : Certificate.Offsets) (n : ℕ) (what : String)
    (spec : BusSpec) : Except Refusal FixedShape := do
  let refuse := Refusal.record index
  let some c := spec.selector | throw (refuse s!"{what} has no selector")
  require (o.columns ≤ c && c < next.columns)
    (refuse s!"{what} selects on a column of another table")
  let some shape := t.pin c | throw (refuse s!"{what} selects on a column the program does not fix")
  require ((shape matches .cadence .. | .segments .. | .sparse ..) && decide (OrderedShape n shape))
    (refuse s!"{what} selects on a shape that is no bounded indicator fitting its height")
  pure shape

/-- Selector shape of Π's endpoint `(bus, spec)` where it is one G demands on bus `want`,
of side `side` and keyed by `slots`: on that bus, an ordered `Permutation` endpoint keyed by
the slots, then the rank slot of the side, with no receive selector, and a selector pinned on
the table's columns to a bounded indicator shape (`selectorShape`). -/
def endpointShape (index : ℕ) (t : Table) (o next : Certificate.Offsets) (n : ℕ) (want : String)
    (side : Side) (slots : List Slot) (left : ℕ) (bus : String) (spec : BusSpec) :
    Except Refusal FixedShape := do
  let refuse := Refusal.record index
  let what := s!"its endpoint on {want}"
  require (bus == want)
    (refuse s!"the program holds an endpoint on {bus} where G demands one on {want}")
  require (spec.kind == .permutation && spec.recvSelector.isNone)
    (refuse s!"{what} is no permutation endpoint of one selector")
  let keys := "keys other slots than G's values and the rank of its side"
  require (spec.slots == slots ++ [.emitRank] && spec.rankSide == some side)
    (refuse (if left == 0 then s!"{what} {keys}"
      else s!"{what} {keys}, where G passes {left} of the arguments by tape and no key holds them"))
  selectorShape index t o next n what spec

/-- Bounded selector shape `shape` as cadence segments emitting on the rows `emitRows` lists, in
its order, a cadence as its one segment and each row a sparse shape marks as one of its own. -/
def emitSegments : FixedShape → List CadenceSegment
  | .cadence stride count origin values => [⟨stride, count, origin, values⟩]
  | .segments segs => segs
  | .sparse entries =>
    (sortRows ((entries.filter fun e => e.2 = 1).map Prod.fst)).map fun r => ⟨1, 1, r, [1]⟩
  | _ => []

/-- Count of the emits of segments `segs`. -/
def emitCount (segs : List CadenceSegment) : ℕ :=
  (segs.map fun s => s.count * (indicatorOffsets s.values).length).sum

/-- Index of the first emit of each of segments `segs`, counted from `k`, then past their last. -/
def emitBreaks (k : ℕ) (segs : List CadenceSegment) : List ℕ :=
  prefixSums k (segs.map fun s => s.count * (indicatorOffsets s.values).length)

/-- Multiple of the count of each segment's emits in one of its periods, in segments `segs`. -/
def emitPeriod (segs : List CadenceSegment) : ℕ :=
  segs.foldl (fun p s => Nat.lcm p (max (indicatorOffsets s.values).length 1)) 1

/-- Emits of cadence segments by index: the segments that emit, each one's
offsets, and the index of each one's first emit followed by their count, rising. -/
structure EmitTable where
  segs : Array CadenceSegment
  offsets : Array (Array ℕ)
  firsts : Array ℕ

/-- Emit table of segments `segs`, the ones that emit nothing left out. -/
def EmitTable.of (segs : List CadenceSegment) : EmitTable :=
  let live := segs.filter fun s => 0 < s.count * (indicatorOffsets s.values).length
  ⟨live.toArray, (live.map fun s => (indicatorOffsets s.values).toArray).toArray,
    (emitBreaks 0 live).toArray⟩

/-- Row of emit `k` of table `T`, in the last segment whose first emit
is at most `k`, found by halving, and `none` past the last emit. -/
def EmitTable.at (T : EmitTable) (k : ℕ) : Option ℕ :=
  let i := lowerBound T.firsts (k + 1) - 1
  (T.segs[i]?).map fun s =>
    let js := T.offsets.getD i #[]
    let j := k - T.firsts.getD i 0
    s.origin + j / js.size * s.stride + js.getD (j % js.size) 0

/-- Index tuples `corners` reads a function at on a box of counts `ns`,
the origin and one step along each coordinate of more than one value. -/
def cornerPoints : List ℕ → List (List ℕ)
  | [] => [[]]
  | n :: ns => (cornerPoints ns).map (0 :: ·) ++ if 1 < n then [1 :: ns.map fun _ => 0] else []

/-- First emit of box `e`, by its index and the row G's run needs it on, that table
`emits` does not hold there, read on pieces `pieces` of the box. On each piece,
where both sides are affine in the tuple, they are compared at `cornerPoints`. -/
def boxMiss (emits : EmitTable) (pieces : List (List Progression)) (e : EmitBox) :
    Option (ℕ × ℕ) :=
  pieces.findSome? fun B => (cornerPoints (B.map (·.count))).findSome? fun u =>
    let t := pointAt B u
    if emits.at (e.rankAt t) == some (e.rowAt t) then none else some (e.rankAt t, e.rowAt t)

/-- Selector shape `shape` of endpoint `what` emits `count` times, on the rows
`boxes` give in order, which the check reads box by box. The shape's emits rise
row by row, as every shape the seat's height admits does, and on each box are
the rows of the emits of the same index (`boxMiss`). Each box is cut where its
emits change segment or residue of `emitPeriod`, into at most `cutBound` pieces. -/
def shapeEmits (index : ℕ) (what : String) (shape : FixedShape) (count : ℕ) (boxes : List EmitBox)
    (cutBound : ℕ) : Checked := do
  let refuse := Refusal.record index
  let segs := emitSegments shape
  require (emitCount segs == count)
    (refuse s!"{what} emits {emitCount segs} times where G's run needs {count}")
  let emits := EmitTable.of segs
  let breaks := rising (emitBreaks 0 segs)
  let period := emitPeriod segs
  for e in boxes do
    let some pieces := cutBoxWithin cutBound e.counts
        [⟨breaks, rising_lt _, period, e.rank, e.rankSteps, 1, []⟩]
      | throw (refuse s!"{what} may cut a box of G's emits into more pieces than the checker's \
          {cutBound}")
    match boxMiss emits pieces e with
    | some (k, y) =>
      throw (refuse s!"{what} does not emit on row {y}, where G's run needs its emit {k}")
    | none => pure ()

/-- Π's endpoint `(bus, spec)` is the one `d` G demands (`endpointShape`),
and its selector emits on `d`'s rows in order (`shapeEmits`). -/
def endpointDemand (index : ℕ) (t : Table) (o next : Certificate.Offsets) (n : ℕ) (d : Demand)
    (bus : String) (spec : BusSpec) (cutBound : ℕ) : Checked := do
  let shape ← endpointShape index t o next n d.bus d.side d.slots d.left bus spec
  shapeEmits index s!"its endpoint on {d.bus}" shape d.count d.boxes cutBound

/-- Bus the readers of the tape of the circuit's body are bound on, named after the body. -/
def tapeBus (cx : Context) : String :=
  String.ofList ((cx.graph.tables.head?.map (·.name)).getD []) ++ "::tape"

/-- Row of each emit of a lane of `count` emits, the first on row `row` and each next `rows`
rows on, as the number a key slot holds there. A lane of one emit holds one constant. -/
def ownRow (count row rows : ℕ) : Affine := ⟨row, if count == 1 then 0 else rows⟩

/-- Values fixed shape `shape` holds on rows `row + rows · j` for `j < count` of
a table of `2 ^ n` rows, what `valueAtRow` gives on each. A sparse or a dense shape
is read in one pass, where reading it row by row would walk it once for each emit. -/
def laneValues (shape : FixedShape) (n row rows count : ℕ) : List GF256 :=
  match shape, rows with
  | .sparse entries, rows + 1 =>
    let emit (e : ℕ × GF256) : Option ℕ :=
      if row ≤ e.1 ∧ (e.1 - row) % (rows + 1) = 0 then some ((e.1 - row) / (rows + 1)) else none
    (bucketsBy emit Prod.snd count entries).toList.map (·.sum)
  | .dense values, rows =>
    let held := values.toArray
    (List.range count).map fun j => held.getD (row + rows * j) 0
  | shape, rows => (List.range count).map fun j => shape.valueAtRow (row + rows * j) n

/-- Number whose value on emit `j` is entry `j` of `vs`, and `none` where `vs` is empty, holds
a value of `2 ^ 128` or more, or does not step by one amount from each emit to the next. -/
def Affine.through (vs : List ℕ) : Option Affine :=
  match vs with
  | [] => none
  | first :: rest =>
    let a : Affine := ⟨first, (rest.head?.map fun next => (next : ℤ) - first).getD 0⟩
    if vs.zipIdx.all fun (v, j) => v < 2 ^ 128 && (v : ℤ) == a.at j then some a else none

/-- Numbers the three opening slots of a key hold on the emits of a lane of `count` emits,
the first on row `row` and each next `rows` rows on, in table `t` of `2 ^ n` rows. A slot is
a constant below `2 ^ 128`, the row of the emit read off the whole row index, or a column Π fixes,
read on the row of each emit (`laneValues`). It is `none` where the key opens with fewer slots,
with a slot of another kind, or with a column whose values make no number (`Affine.through`). -/
def opening (t : Table) (n count row rows : ℕ) (slots : List Slot) :
    Option (Affine × Affine × Affine) :=
  let number (s : Slot) : Option Affine :=
    match s with
    | .const v => if v < 2 ^ 128 then some ⟨v, 0⟩ else none
    | .rowIndexLeBytes b => if b = 8 then some (ownRow count row rows) else none
    | .column c => do
      Affine.through ((laneValues (← t.pin c) n row rows count).map Coords.toNat)
    | _ => none
  match slots with
  | a :: b :: c :: _ => do pure (← number a, ← number b, ← number c)
  | _ => none

/-- Π's endpoint `(bus, spec)` is the one of lane `L` of the table. It sits on
the tape bus of the circuit's body (`tapeBus`) as a `Permutation` endpoint of
one selector. Its key holds the columns of the lane's cell whole after the three
slots `bindLane` reads the lane's numbers off, and its selector emits on the row
of each of the lane's emits, in order (`selectorShape`, `shapeEmits`). -/
def bindDemand (env : Env) (t : Table) (o next : Certificate.Offsets) (n : ℕ)
    (b : Certificate.Body) (L : Lane) (bus : String) (spec : BusSpec) (cutBound : ℕ) :
    Checked := do
  let refuse := Refusal.record env.index
  let what := s!"its endpoint binding node {L.node}"
  require (bus == tapeBus env.cx)
    (refuse s!"the program holds an endpoint on {bus} where C binds node {L.node} on \
      {tapeBus env.cx}")
  require (spec.kind == .permutation && spec.recvSelector.isNone)
    (refuse s!"{what} is no permutation endpoint or takes a receive selector")
  let values ← ownSlots env b o L.cell
  require (spec.slots.drop 3 == values)
    (refuse s!"{what} keys other slots after its three numbers than the columns of node {L.cell}")
  let shape ← selectorShape env.index t o next n what spec
  shapeEmits env.index what shape L.count [⟨[L.count], L.row, [L.rows], 0, [1]⟩] cutBound

/-- Π holds the endpoints G and C demand of the table, each once and in order: its calls'
requests, then its answers, each the endpoint Π holds there, read off the pass classes
(`callDemands`, `answerDemands`, `endpointDemand`), then the endpoint of each lane C binds
(`bindDemand`). Gives each call of the table with the times it runs over the table's blocks. -/
def buses (env : Env) (t : Table) (o next : Certificate.Offsets) (n : ℕ) (h : Certificate.Height)
    (b : Certificate.Body) (opens : List ℕ) (lanes : List Lane) (cutBound : ℕ) :
    Except Refusal (List (ℕ × ℕ)) := do
  let refuse := Refusal.record env.index
  let mut wanted : List Demand := []
  let mut runs := []
  for (c, i) in env.table.calls.zipIdx do
    let (es, times) ← callDemands env b o h c (env.base.calls + i)
    wanted := wanted ++ es
    runs := runs ++ [(env.base.calls + i, times)]
  wanted := wanted ++ (← answerDemands env b o h opens)
  let held := (t.buses.drop o.endpoints).take (next.endpoints - o.endpoints)
  let taken := wanted.length + lanes.length
  require (next.endpoints - o.endpoints == taken && held.length == taken)
    (refuse s!"the program holds {next.endpoints - o.endpoints} endpoints where its calls, \
      answers and bindings take {taken}")
  for (w, (bus, spec)) in wanted.zip held do
    endpointDemand env.index t o next n w bus spec cutBound
  for (L, (bus, spec)) in lanes.zip (held.drop wanted.length) do
    bindDemand env t o next n b L bus spec cutBound
  pure runs

/-- Every table function runs one block for each time a call reaches it, and the main
table for none: the times the calls to it run sum to its blocks; each call's ranks
start where the calls before it on its callee end, counted in the order of the program's
endpoints, and number its emits, as C records them; and its callers emit fewer than
`omegaOrder` times on each of its buses, where the rank labels stay apart. `runs`
holds each call with its caller and the times it runs, in the program's order. -/
def ranks (cx : Context) (c : Certificate) (runs : List (ℕ × ℕ × ℕ)) : Checked := do
  for (seat, u) in c.seats.zipIdx do
    let some callee := cx.graph.tables[u]? |
      throw (.record u "C seats it and G holds no such table")
    let step := if callee.protocol matches .pair then 2 else 1
    let calls := runs.filter fun (_, i, _) => (cx.calls[i]?.map (·.table)) == some u
    let blocks := match u, seat with
      | 0, _ => 0
      | _, .placed _ _ h _ => h.blocks
      | _, .native _ _ h => h.blocks
      | _, .unplaced => 0
    let total := (calls.map (·.2.2)).sum
    require (total == blocks)
      (.record u s!"it runs {blocks} blocks where the calls to it run {total} times")
    require (total * step < omegaOrder)
      (.record u s!"the calls to it take {total * step} ranks, past `omegaOrder`")
    let mut first := 0
    for (caller, i, times) in calls do
      let record : Option Certificate.Call := match c.seats[caller]? with
        | some (.placed _ _ _ b) => b.calls.find? (·.index == i)
        | _ => none
      let some r := record | throw (Refusal.record caller s!"call {i} has no record")
      require (r.first == first && r.count == times * step)
        (.record caller s!"call {i} records ranks from {r.first}, {r.count} of them, where it \
          takes them from {first}, {times * step} of them")
      first := first + times * step

end Buses

/-- Whether `l` holds no value twice, read off its sorted order. -/
def noRepeats (l : List ℕ) : Bool :=
  let s := l.mergeSort
  ((s.zip s.tail).find? fun (a, b) => a == b).isNone

section Binds

/-- Stream of the circuit's body that a call passes by tape (`Context.passes`), with what a bind
of its cell reads. It holds the stream's tape, the table called, the input of that table whose
cell holds the stream's value, the call's first rank on the table, and each progression of passes
the call runs on with the rank of its first pass and the ranks from each pass to the next. -/
structure PassedStream where
  stream : ℕ
  tape : Graph.Tape
  callee : ℕ
  input : ℕ
  first : ℕ
  runs : List (Progression × ℕ × ℕ)

/-- Run `r` of a call joined with run `q` after it, where the two make one progression of passes
whose ranks rise by one amount from each pass to the next, and `none` where they do not. -/
def joinRun (r q : Progression × ℕ × ℕ) : Option (Progression × ℕ × ℕ) :=
  let (P, a, d) := r
  let (Q, b, e) := q
  let step := if 1 < Q.count then Q.step else if 1 < P.count then P.step else Q.first - P.first
  let rise := if 1 < Q.count then e else if 1 < P.count then d else b - a
  if 0 < step ∧ 0 < P.count ∧ 0 < Q.count ∧ (P.count = 1 ∨ P.step = step ∧ d = rise) ∧
      Q.first = P.first + P.count * step ∧ b = a + P.count * rise then
    some (⟨P.first, step, P.count + Q.count⟩, a, rise)
  else none

/-- Runs `runs` of one call, each joined to the run after it where the two make one (`joinRun`).
A loop's cut may leave one pass in each class, and a call on every pass is then still one run. -/
def joinRuns (runs : List (Progression × ℕ × ℕ)) : List (Progression × ℕ × ℕ) :=
  runs.foldr (init := []) fun r joined =>
    match joined with
    | [] => [r]
    | q :: rest =>
      match joinRun r q with
      | some both => both :: rest
      | none => r :: joined

/-- Streams that the calls of the table pass by tape (`Context.passes`), which only calls of
the circuit's body do. A passed stream that C places in a column of the body is refused. Its value
sits in the input it is passed at, and such a column would be a cell of its slot nothing binds. -/
def passedStreams (env : Env) (b : Certificate.Body) : Except Refusal (List PassedStream) :=
  let refuse := Refusal.record env.index
  env.table.calls.zipIdx.flatMapM fun (c, i) => do
    let what := s!"call {env.base.calls + i}"
    let streams := c.args.zipIdx.filter fun (_, j) => env.cx.passes c.table j
    if streams.isEmpty then pure [] else
    let owner := c.owner.map (· - env.base.loops)
    let boxes ← env.markedBoxes owner c.selector what
    let ranks := env.ranksOf owner boxes
    let classed := boxes.filterMap fun
      | [P] => some (P, ranks.rank [P.first],
          (corners [P.count] fun t => ranks.rank (pointAt [P] t)).headD 0)
      | _ => none
    require (classed.length == boxes.length)
      (refuse s!"{what} passes a stream by tape and runs in no loop at table top")
    let runs := joinRuns classed
    let some record := b.calls.find? (·.index == env.base.calls + i)
      | throw (refuse s!"{what} has no record")
    let inputs := match env.cx.graph.tables[c.table]? with
      | some callee => inputsBySlot callee (base env.cx.graph c.table).nodes
      | none => []
    streams.mapM fun (a, j) => do
      let read := match a with
        | .node m => (env.table.tapes.find? (·.1 == m)).map fun x => (m, x.2)
        | .const _ => none
      let some (m, tape) := read
        | throw (refuse s!"{what} passes by tape an argument that reads no tape")
      let some input := inputs[j]?
        | throw (refuse s!"{what} passes by tape an argument its callee takes at no input")
      require (env.faceAt m).isNone
        (refuse s!"{what} passes stream {m} by tape, and C places the stream in a column of \
          the body, where the input it is passed at holds its value")
      pure ⟨m, tape, c.table, input, record.first, runs⟩

/-- Cell, slot and row of the first emit of bind `d` of C, then the slots and the rows from each
emit to the next. A bind of the circuit's body names a reader whose cell is its own. That reader
is a stream that reads a tape in a loop at table top, bound on passes the stream reads a tape
slot on, or an input at table top, which emits once, on its own row. A bind of a table function
names a stream that a call passes the table by tape (`passed`). Its cell is the input the stream
is passed at, in the block that answers the call's run on each pass, and the bind emits on passes
the call runs on whose blocks are evenly spaced, as the rows of one endpoint's emits are. -/
def bindEmits (env : Env) (h : Certificate.Height) (passed : List PassedStream)
    (d : Certificate.Bind) : Except Refusal (ℕ × ℕ × ℤ × ℕ × ℕ) := do
  let refuse := Refusal.record env.index
  let what := s!"its bind of node {d.node}"
  let k := d.node - env.base.nodes
  let op := if env.base.nodes ≤ d.node then (env.nodes[k]?).map (·.op) else none
  require (0 < d.count && (d.count == 1 || 0 < d.step))
    (refuse s!"{what} emits on no pass, or on one pass more than once")
  let last := d.first + (d.count - 1) * d.step
  match env.index, env.table.tapes.find? (·.1 == d.node), op with
  | 0, some (_, tape), _ =>
    require (!passed.any (·.stream == d.node))
      (refuse s!"{what} names a stream that a call passes by tape, whose cell is its callee's")
    let some lc := ((env.scopes[k]?).getD none).bind (env.lcs[·]?)
      | throw (refuse s!"{what} names a stream in no loop")
    require lc.parent.isNone (refuse s!"{what} names a stream of a loop inside another")
    require (streamsOn tape d.first && streamsOn tape last)
      (refuse s!"{what} emits on passes {d.first} through {last}, on some of which its tape \
        streams nothing")
    pure (d.node, (tapeSlot tape d.first).toNat, tape.stride * d.step,
      lc.start + d.first * lc.block + env.row k, d.step * lc.block)
  | 0, none, some (.input slot) =>
    require ((env.scopes[k]?).getD none == none) (refuse s!"{what} names an input in a loop")
    require (d.first == 0 && d.count == 1)
      (refuse s!"{what} names an input, which reads its slot once, and emits on {d.count} \
        passes from pass {d.first}")
    pure (d.node, slot, 1, env.row k, 0)
  | 0, none, _ =>
    throw (refuse s!"{what} names no stream of it that reads a tape and no input of it")
  | _ + 1, _, _ =>
    let some H := passed.find? fun H => H.stream == d.node && H.callee == env.index
      | throw (refuse s!"{what} names no stream that a call passes it by tape")
    let rankOf (p : ℕ) : Option ℕ := H.runs.findSome? fun (P, rank, rise) =>
      if P.contains p then some (rank + (p - P.first) / P.step * rise) else none
    let some rank := rankOf d.first
      | throw (refuse s!"{what} emits on pass {d.first}, on which the call that passes its \
          stream does not run")
    let rise := if d.count == 1 then 0 else (rankOf (d.first + d.step)).getD rank - rank
    let met := H.runs.filterMap fun (P, _, _) => P.inter ⟨d.first, d.step, d.count⟩
    let ran := (met.map (·.count)).sum
    require (ran == d.count)
      (refuse s!"{what} emits on {d.count} passes from pass {d.first}, and the call that passes \
        its stream runs on {ran} of them")
    require (met.all fun I => [I.first, I.first + (I.count - 1) * I.step].all fun p =>
        rankOf p == some (rank + (p - d.first) / d.step * rise))
      (refuse s!"{what} emits on passes {d.first} through {last}, which the table answers in \
        blocks that are not evenly spaced")
    pure (H.input, (tapeSlot H.tape d.first).toNat, H.tape.stride * d.step,
      (H.first + rank) * h.block + env.row (H.input - env.base.nodes), rise * h.block)

/-- Lane of bind `d` of C, whose endpoint in Π has spec `spec`, on the emits `bindEmits` gives.
Its three numbers are those the key opens with (`opening`). A link column among them is read
on every emit, and a bind that reads one emits at most `cutBound` times. A holder's key opens
with its own row, and its channel is one constant. Under a channel below `2 ^ 64` the holder
names one row of its followers on every emit, and that row is below `2 ^ 64` as well. Any other
channel is `2 ^ 64` more than the reader's number, which no other reader's holder takes. -/
def bindLane (env : Env) (t : Table) (n : ℕ) (h : Certificate.Height)
    (passed : List PassedStream) (d : Certificate.Bind) (spec : BusSpec) (cutBound : ℕ) :
    Except Refusal Lane := do
  let refuse := Refusal.record env.index
  let what := s!"its bind of node {d.node}"
  let (cell, slot, stride, row, rows) ← bindEmits env h passed d
  require (d.count ≤ cutBound || (spec.slots.take 3).all fun s => !(s matches .column _))
    (refuse s!"{what} reads a link column on each of its {d.count} emits, more than the \
      checker's {cutBound}")
  let some (x, y, z) := opening t n d.count row rows spec.slots
    | throw (refuse s!"{what} has an endpoint whose key opens with other slots than three, \
        each a constant, its row or a fixed column that steps by one amount from emit to emit")
  match d.role with
  | .holder =>
    require (x == ownRow d.count row rows && z.step == 0)
      (refuse s!"{what} holds under a key that opens with another number than its row, or \
        under a channel that changes with the emit")
    require (if z.first < 2 ^ 64 then y.step == 0 && decide (y.first < 2 ^ 64)
        else z.first == 2 ^ 64 + d.node)
      (refuse s!"{what} holds under channel {z.first}, where a channel below 2 ^ 64 goes with \
        one row of its followers, below 2 ^ 64 too, and any other is its reader's own")
  | .follower => pure ()
  pure ⟨d.node, cell, d.role, d.count, slot, stride, row, rows, x, y, z⟩

/-- Lanes of the binds C lists for the table, in C's order, each read with its endpoint in
Π, the endpoints of the binds being the last of the table's own (`bindLane`). The circuit's
body binds its own readers, and a table function the streams passed to it by tape. -/
def bindLanes (env : Env) (t : Table) (o next : Certificate.Offsets) (n : ℕ)
    (h : Certificate.Height) (passed : List PassedStream) (cutBound : ℕ) :
    Except Refusal (List Lane) := do
  let refuse := Refusal.record env.index
  let binds := env.body.binds
  let held := (t.buses.take next.endpoints).drop (next.endpoints - binds.length)
  require (binds.length ≤ next.endpoints - o.endpoints && held.length == binds.length)
    (refuse s!"C lists {binds.length} binds where the program holds \
      {next.endpoints - o.endpoints} endpoints of its own")
  (binds.zip held).mapM fun (d, _, spec) => bindLane env t n h passed d spec cutBound

/-- Each tape slot two readers of the circuit's body read, two streams (`unbound`) or an input and
a stream (`unmet`), is one C binds them on, one as holder and the other as its follower, which is
where Π's bus holds their two cells equal. A follower emits on no slot it reads alone (`loose`),
where its key would answer to no holder. A stream passed by tape has a cell only on the passes its
call runs on, and is one reader for each progression of them (`passed`). On its other passes no
cell holds its slot, where G's run still reads one value, and each reader that shares a slot of
its tape reads it as one type (`mistyped`). No two holders take one channel below `2 ^ 64` with one
row of their followers, which keeps the keys of two holders apart on the one bus every table binds
on. `lanes` are the lanes of C's binds in every table, each naming its reader by G's number. -/
def bindings (cx : Context) (passed : List PassedStream) (lanes : List Lane) : Checked := do
  let marks := lanes.filterMap fun L =>
    if L.role == .holder && L.z.first < 2 ^ 64 then some (L.z.first * 2 ^ 64 + L.y.first)
    else none
  require (noRepeats marks)
    (.record 0 "two binds of its tape hold slots under one channel and one row of their \
      followers")
  let some table := cx.graph.tables.head? | pure ()
  let typeOf (m : ℕ) := ((cx.nodes[m]?).map (·.ty)).getD (.int 0)
  let passing (m : ℕ) := passed.find? (·.stream == m)
  let streams : List TapeReader := table.tapes.flatMap fun x =>
    let ty := typeOf x.1
    let bound := lanes.filter (·.node == x.1)
    match passing x.1 with
    | some H => H.runs.map fun (P, _, _) =>
      let slot := (tapeSlot x.2 P.first).toNat
      ⟨x.1, ty, streamSlots ty (x.1, ⟨0, slot, x.2.stride * P.step, P.count⟩), bound⟩
    | none => [⟨x.1, ty, streamSlots ty x, bound⟩]
  let tapes : List TapeReader := table.tapes.filterMap fun x =>
    (passing x.1).map fun _ => ⟨x.1, typeOf x.1, streamSlots (typeOf x.1) x, []⟩
  let inputs : List TapeReader := table.nodes.zipIdx.filterMap fun (node, k) =>
    match node.op with
    | .input slot =>
      let slots := (tapeSlots node.ty slot).map fun s => (⟨s, 1, 1⟩ : Progression)
      some ⟨k, node.ty, slots, lanes.filter (·.node == k)⟩
    | _ => none
  match unmet inputs streams <|> unbound streams with
  | some (a, b, s) =>
    throw (.record 0 s!"nodes {a} and {b} of it read tape slot {s}, and C does not bind \
      them there as holder and follower")
  | none => pure ()
  match loose (inputs ++ streams) with
  | some (f, met) =>
    throw (.record 0 s!"its bind of node {f.node} follows on {f.count} slots, and another \
      reader reads {met} of them")
  | none => pure ()
  let unfilled := tapes.findSome? fun T => (inputs ++ streams ++ tapes).findSome? fun R =>
    (mistyped T R).map fun s => (T.node, R.node, s)
  match unfilled with
  | some (a, b, s) =>
    throw (.record 0 s!"stream {a}, passed by tape, and node {b} read tape slot {s} as values \
      of two types or as the two halves of two values")
  | none => pure ()

end Binds

/-- `FixedShape.Valid` for a column of type `t` at `2 ^ n` rows, a sparse shape's
rows told apart by sorting them, where deciding `List.Nodup` compares every pair. -/
def validShape (t : ColumnType) (n : ℕ) : FixedShape → Bool
  | .sparse entries => decide (List.Forall (fun e => e.1 < 2 ^ n) entries) &&
      noRepeats (entries.map Prod.fst) && decide (FixedShape.BitDomain t (entries.map Prod.snd))
  | s => decide (s.Valid t n)

/-- `FixedColumn.ValidAll` at `2 ^ n` rows, each column's type read off
the layout by index and the pinned columns told apart by sorting them. -/
def validAll (fixed : List FixedColumn) (layout : List ColumnType) (n : ℕ) : Bool :=
  let types := layout.toArray
  (fixed.all fun f =>
    match types[f.col]? with
    | some t => validShape t n f.shape
    | none => false) && noRepeats (fixed.map (·.col))

/-- Whether Π admits table `t` at `2 ^ v` rows, each
fixed shape valid there and each boundary inside. -/
def admits (t : Table) (v : ℕ) : Bool :=
  validAll t.fixed t.virtualLayout v && t.boundaries.all (·.row < 2 ^ v)

/-- Seat of a table hkc builds, with the index of its table of G. -/
structure Seated where
  index : ℕ
  table : Graph.Table
  offsets : Certificate.Offsets
  height : Certificate.Height
  body : Certificate.Body

/-- Tables of G that C seats in table `p` of Π, in the order of their columns. -/
def seated (g : Graph) (c : Certificate) (p : ℕ) : List Seated :=
  let all := ((g.tables.zip c.seats).zipIdx).filterMap fun ((t, seat), i) =>
    match seat with
    | .placed q o h b => if q == p then some ⟨i, t, o, h, b⟩ else none
    | _ => none
  all.mergeSort fun a b => a.offsets.columns ≤ b.offsets.columns

/-- Table of G C seats in table `p` of Π, from its offsets to `next`, the next seat's or
the table's end. Its offsets are in order and its records its own, every column C claims
or the key of a bind opens with (`linkColumns`) is of the type its use needs and covered
once, its roots and fixed columns, those link columns among them, are the program's from its
offsets, its height is a power of two that Π admits and its blocks fit, the table evaluates
in order, its loops' passes cut into at most `cutBound` classes per loop (`passClasses`), and
its fixed values, copies, gated rows, boundaries, endpoints and roots hold. Gives each call
of the table with the times it runs, the lanes of its binds, and the streams passed by tape,
which the circuit's body finds (`passedStreams`) and every other seat takes as `passed`. -/
def checkSeat (cx : Context) (declared p : ℕ) (t : Table) (ar : Arena) (s : Seated)
    (next : Certificate.Offsets) (passed : List PassedStream) (cutBound : ℕ) :
    Except Refusal (List (ℕ × ℕ) × List Lane × List PassedStream) := do
  let o := s.offsets
  require (o.columns ≤ next.columns && o.boundaries ≤ next.boundaries &&
      o.endpoints ≤ next.endpoints)
    (.program p s!"the offsets of table {s.index} of G are out of order")
  records cx s.index s.table s.body
  let width := next.columns - o.columns
  require ((s.body.faces ++ s.body.cells ++ s.body.columns).all (·.count ≤ width) &&
      (s.body.tails ++ s.body.zeros).all (·.2 ≤ width))
    (.record s.index s!"C claims in one record more columns than its table's {width}")
  let links ← linkColumns s.index t o next s.body.binds.length
  let records := claims cx s.body ++ links.map fun c => [⟨c, .atLeast 32, s!"link {c}"⟩]
  fits s.index t.virtualLayout o.columns width records.flatten
  covers s.index width records
  let grouped := (s.body.roots.map (·.count)).sum
  require (o.roots + grouped == next.roots)
    (.roots s.index s!"C groups {grouped} where the program holds {next.roots - o.roots}")
  let fixed := fixedColumns cx t o.columns s.body ++ links
  require (o.fixed + fixed.length == next.fixed)
    (.fixed s.index s!"C fixes {fixed.length} where the program fixes {next.fixed - o.fixed}")
  let pins := seatFixed t o fixed.length
  let pinned := pins.map (·.col)
  let held := (pinned.map (· - o.columns)).mergeSort
  require (pinned.all (o.columns ≤ ·) && held == fixed.mergeSort)
    (.fixed s.index s!"the program fixes columns {held} where C's placement fixes \
      {fixed.mergeSort}")
  let h := s.height
  let refuse := Refusal.record s.index
  let some n := numVars h.height | throw (refuse s!"its height {h.height} is no power of two")
  require (n ≤ maxTableVars)
    (refuse s!"its height {h.height} is more than the {2 ^ maxTableVars} rows hekate admits in a \
      table")
  require (0 < h.block) (refuse "its blocks hold no rows")
  require (h.blocks * h.block ≤ h.height) (refuse "its blocks run past its height")
  require (admits t n)
    (refuse s!"the program does not admit its height of {h.height} rows, a fixed shape invalid \
      there or a boundary past it")
  let base := base cx.graph s.index
  ordered s.index s.table base
  let reads := fixedRows (pins.filter fun f => !links.contains (f.col - o.columns)) h n
  let lcs ← passClasses cx s.index s.table base s.body reads cutBound
  let env := Env.of cx s.index s.table base s.body lcs
  env.paths
  env.guarded
  let cl ← classLiveness env
  valuesClasses env cl t o h n s.body reads cutBound
  copiesClasses env cl t o h n s.body reads cutBound
  inBlockClasses env cl h
  gated env o h n s.body reads cutBound
  let opens ← pairOpened env
  let passed ← if s.index == 0 then passedStreams env s.body else pure passed
  let lanes ← bindLanes env t o next n h passed cutBound
  boundaries env cl t o next declared s.body opens
  let calls ← buses env t o next n h s.body opens lanes cutBound
  roots env cl t o ar
  pure (calls, lanes, passed)

/-- Table `p` of Π holds the tables C seats there, each from its offsets, tiling its columns,
roots, fixed columns, boundaries and endpoints (`checkSeat`); and every height at which Π admits
the table, its fixed shapes valid and its boundaries inside, holds every block of each. Gives
each call of those tables with its caller and the times it runs, the lanes of their binds,
and the streams passed by tape, which are `passed` unless the circuit's body sits here. -/
def program (cx : Context) (c : Certificate) (declared p : ℕ) (t : Table)
    (passed : List PassedStream) (cutBound : ℕ) :
    Except Refusal (List (ℕ × ℕ × ℕ) × List Lane × List PassedStream) := do
  let seats := seated cx.graph c p
  require (expandedWidth t == t.virtualLayout.length && t.virtualLayout == expandedLayout t)
    (.program p "its virtual layout is not the one its layout and expander give")
  require (t.fixed.all fun f => !(f.shape matches .lastRow | .custom _))
    (.program p "it fixes a column to a shape whose value moves with the height")
  match seats.head? with
  | none => throw (.program p "no table of G sits in it")
  | some first =>
    require (first.offsets == ⟨0, 0, 0, 0, 0⟩) (.program p "its first table of G has offsets")
  let ends : List Certificate.Offsets :=
    (seats.drop 1).map (·.offsets) ++
      [⟨t.virtualLayout.length, t.ast.roots.length, t.fixed.length, t.boundaries.length,
        t.buses.length⟩]
  let ar := Arena.of t.ast rootCap tableBudget symbolTerms
  for s in seats do
    let rows := s.height.blocks * s.height.block
    match (List.range (maxTableVars + 1)).find? fun v => 2 ^ v < rows && admits t v with
    | some v =>
      throw (.program p s!"it admits a height of {2 ^ v} rows, which cuts table {s.index} of \
        G's {rows}")
    | none => pure ()
  let mut runs := []
  let mut lanes := []
  let mut streams := passed
  for (s, next) in seats.zip ends do
    let (calls, bound, found) ← checkSeat cx declared p t ar s next streams cutBound
    runs := runs ++ calls.map fun (i, times) => (s.index, i, times)
    lanes := lanes ++ bound
    streams := found
  pure (runs, lanes, streams)

/-- Tables of Π C seats G's natives in, each the table its native's model gives at
the blocks C runs it in (`sameTable`); every other seat marks no native of G. -/
def natives (g : Graph) (π : Program) (c : Certificate) : Except Refusal (List ℕ) := do
  let tables := π.main :: π.chiplets
  let mut taken : List ℕ := []
  for ((t, seat), i) in (g.tables.zip c.seats).zipIdx do
    match seat, t.native with
    | .native p count h, some name =>
      let some n := nativeOf name |
        throw (.record i s!"it is the native {String.ofList name}, which the checker holds no \
          model of")
      require (h.block == n.block)
        (.record i s!"C runs its blocks in {h.block} rows where the native takes {n.block}")
      let want := n.tables h.blocks
      require (count == want.length)
        (.record i s!"C seats {count} tables of it where the native adds {want.length}")
      for (ref, k) in want.zipIdx do
        let q := p + k
        require (q != 0) (.program q "a native's table sits in the main table")
        require (!taken.contains q) (.program q "two natives' tables sit in it")
        let some got := tables[q]? |
          throw (.program q "a native's table sits past the program's tables")
        sameTable q got ref
        taken := taken ++ [q]
    | .native .., none | .unplaced, some _ | .placed .., some _ => throw (.native i)
    | .unplaced, none | .placed .., none => pure ()
  pure taken

section Fuel

/-- Fuel G's run of each table spends at most, found in as many rounds as G holds tables: two for
the table and its block, one for each of its loops, and the most any table it calls spends. -/
def needs (g : Graph) : Array ℕ :=
  (List.range g.tables.length).foldl (init := Array.replicate g.tables.length 0) fun need _ =>
    g.tables.toArray.map fun t =>
      2 + t.loops.length + t.calls.foldl (fun m c => max m ((need[c.table]?).getD 0)) 0

/-- G's run has the fuel it spends: each table needs two more than its loops and
more than each table it calls, and the main table no more than `run` gives. A table
that calls itself, directly or through the tables it calls, never meets it. -/
def fueled (g : Graph) : Checked := do
  let need := needs g
  for (t, i) in g.tables.zipIdx do
    let deepest := t.calls.foldl (fun m c => max m ((need[c.table]?).getD 0)) 0
    require (2 + t.loops.length + deepest ≤ (need[i]?).getD 0)
      (.record i "its calls reach a table that calls itself, directly or through other tables")
  require ((need[0]?).getD 0 ≤ 2 * (g.placed.size + Graph.loopCount g.placed) + 2)
    (.graph "its calls and loops nest deeper than the fuel G's run gives")

end Fuel

/-- Every count of G the checker lays out fits a table: a call returns at
most its table's nodes, and a loop nest's iterations in a block and a stream's
elements are at most the rows of the largest table hekate admits. -/
def bounded (g : Graph) : Checked := do
  let rows := 2 ^ maxTableVars
  for (t, i) in g.tables.zipIdx do
    let here := base g i
    for (c, k) in t.calls.zipIdx do
      require (c.results.2 ≤ t.nodes.length)
        (.record i s!"call {here.calls + k} returns {c.results.2} results, more than its \
          table's {t.nodes.length} nodes")
    let mut iterations : Array ℕ := #[]
    for (L, k) in t.loops.zipIdx do
      let times := (L.parent.bind fun p => iterations[p - here.loops]?).getD 1 * (L.trip + 1)
      require (times ≤ rows)
        (.record i s!"loop {here.loops + k} runs {times} iterations in a block, more than the \
          {rows} rows hekate admits in a table")
      iterations := iterations.push times
    for (n, tape) in t.tapes do
      require (tape.count ≤ rows)
        (.record i s!"stream {n} takes {tape.count} elements, more than the {rows} rows hekate \
          admits in a table")

/-- Checker's verdict: G's run has the fuel its calls and loops spend; G's counts fit a table;
G holds to its run's typing; G names each table once, which keeps each table's buses its own;
C seats each table of G in Π, a native's in the tables its model gives, the main table in one
block, as G's run runs the circuit's body once; every column, root, fixed column, boundary and
endpoint of each other table hkc builds is the one G demands under C's placement; G's fixed
columns hold their values where read live, every value read off its own row is carried or held
there, every gated group holds on the rows G needs, every tape slot two readers read is one C
binds them on, and every table function and native runs one block per time a call reaches it. No
cut a check makes takes more than `cutBound` pieces, set by `verdict` to the input's bytes. -/
def check (g : Graph) (π : Program) (c : Certificate) (cutBound : ℕ) : Checked := do
  fueled g
  bounded g
  types g
  let cx := Context.of g
  require (c.seats.length == g.tables.length) (.seats g.tables.length c.seats.length)
  for (t, i) in g.tables.zipIdx do
    require (!(g.tables.take i).any (·.name == t.name))
      (.record i "it takes an earlier table's name, and with it that table's buses")
  let taken ← natives g π c
  match c.seats.head? with
  | some (.placed 0 ⟨0, 0, 0, 0, 0⟩ h _) =>
    require (h.blocks == 1)
      (.record 0 s!"C runs it in {h.blocks} blocks, where G's run runs the circuit's body once")
  | _ => throw .main
  for (seat, i) in c.seats.zipIdx do
    match seat with
    | .placed q .. =>
      require (!taken.contains q) (.record i s!"C seats it in table {q} of Π, a native's")
    | .native .. | .unplaced => pure ()
  let mut runs := []
  let mut lanes := []
  let mut passed := []
  for (t, p) in (π.main :: π.chiplets).zipIdx do
    if !taken.contains p then
      let (ran, bound, streams) ← program cx c π.numPublicInputs p t passed cutBound
      runs := runs ++ ran
      lanes := lanes ++ bound
      passed := streams
  bindings cx passed lanes
  ranks cx c runs
  let seatedIn := c.seats.filterMap fun
    | .placed q .. => some q
    | _ => none
  require (seatedIn.all (· < π.chiplets.length + 1))
    (.program (π.chiplets.length + 1) "a table of G sits past the program's tables")

end Heka.Check
