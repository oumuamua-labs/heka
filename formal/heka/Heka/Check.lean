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

The checks run in order and refuse at the first departure, naming it (`Refusal`):

- G's run ends within the fuel `run` gives (`fueled`): each table needs two more than its loops
  and more than each table it calls. A table that calls itself never meets this.
- G holds to its run's typing (`Heka.Check.Types`): every read is of the type its reader takes it
  at, from a node the run writes, which the checks after it take for granted.
- C seats each table of G once: the main table at the start of Π's main table, in one block, and
  a native's chiplets only where G marks a native. Each of those chiplets is the table its crate's
  `formal/` defines and proves for the native's blocks (`Heka.Check.Native`), and no table of G
  sits in it.
- The seats cover Π's tables: each table of Π holds the tables of G that C seats there, from their
  offsets, and the offsets tile its columns, roots, fixed columns, boundaries and endpoints.
- Each record names its own table's nodes, loops, calls, fixed columns and selectors, each section
  in order.
- Every virtual column of a table hkc builds is placed by exactly one record, on a column of the
  type its face needs (`Heka.Face`): a bit on a `Bit` column, a word read whole on a column at
  least its width, and a tower element on a column of its own level. The types are read off the
  virtual layout, which must be the one the table's layout and expander give (`expandedLayout`),
  as hekate's verifier requires: the cells the verifier holds to their fields are the physical
  ones, and a stated type the expander does not give would hold no virtual cell to it.
- Every root belongs to exactly one group, whose kind fits its demand, whose demand names an object
  of G of that kind and whose selectors C places. Every fixed column of Π is one the placement
  fixes, and each is fixed once.
- G evaluates each table in order (`ordered`), the frames of its loops follow C's schedule
  (`iterations`), each guard decides every frame of its node's scope (`Env.guarded`), and
  every fixed column of G a table places holds the value each node reads off it on every row
  where that read is live (`values`, `Heka.Check.Live`).
- Every height the verifier admits keeps what the checker holds at hkc's. No fixed shape's value
  moves with the height, which leaves every comparison on hkc's rows true on a taller table. A
  shorter one, where every fixed shape and boundary still fits, must still hold every block
  (`program`). And a root reading the next row is needed only where that row lies in its own
  block (`gated`, `carried`), never on the last row, whose next is row 0 at one height and a
  padding row at a taller one.
- Every value read live where it is not computed is right there (`copies`): a committed value read
  on a later row than its own is carried there by its copy roots, their gate set on each row
  between; a value kept in no column, which each reader recomputes on its own row, is read live
  on its own row alone.
- Every row a live value is held on, its own and each one it is read on, lies inside its block
  (`inBlock`): a row past it is the next block's or past the trace.
- Every gated group holds on every row G's run needs it on (`needed`), in every block: the control
  bit of its selector, as Π fixes it, is set there. A gate set on more rows only adds constraints,
  which costs completeness and never soundness. Where G's run would refuse to decide a row, on a
  column of a loop it is not in or with no path to take, the checker refuses.
- The boundaries tie G's run to the public values (`boundaries`). Each public value is bound to
  the cells holding the same entry of G's public vector (`slots`), the public inputs by their tape
  slot and then each value a publish makes in the order G's `block` runs it (`walk`), one slot per
  limb. Each input and each element a stream reads off the tape takes a tape slot of its own
  (`tape`), or one value of the run would sit in two cells of the trace, and each input sits at
  table top, or its one slot would be read on every row of its loop. Each state of the main
  table that starts at a literal holds the value G's run starts it at on its loop's opening row
  (`literals`). Π has no other boundary and declares no other public value. A state live at its
  run's opening must be opened by its seed root, its literal's boundaries or its `:pair` table's
  response (`opened`): without one, the trace could start it at any value.
- The buses tie each call to the block of its callee that answers it (`buses`). An ordered bus
  balances exactly where its t-th request and t-th response carry one key, its rank slot keeping
  two emits of a key apart in characteristic two. G demands an `args` request on a call's
  arguments and a `ret` request on its results, or one `pair` request whose `port` roots carry
  the arguments into the result cells on the call's row (`requests`), a native's on its own bus
  with its words in and out of the native's type. Each table function answers
  in every block (`answers`), a `:pair` table on its loop's opening row, where its results hold
  the states its inputs open (`pairOpened`), and on the exit row. Π holds exactly these endpoints,
  each keyed by the columns of G's values in the run's types, its rank last, and selected by a
  bounded shape that emits on G's rows in order at every chiplet height (`endpoint`). A table
  function then runs one block per time a call reaches it, each call's ranks starting where the
  calls before it end, as C records them (`ranks`).
- Every root holds what G demands of it (`Heka.Check.Roots`). Each group of roots C names is
  rebuilt from G and C's placement, a template per kind and per lowering, and its roots in Π must
  equal it as polynomials in normal form over the cells and the nodes Π shares, each up to a
  nonzero constant (`Heka.Check.Poly`), within bounds past which the checker refuses the program.
  Every group G's run needs must be among them, and every committed value's faces must be its
  value, which is what the lowerings' theorems assume of their operands.

Pins are not held to rows: they only restrict, and no
comparison with G's run reads a value off its live rows.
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

/-- The claims of one record placing a value: its whole column or columns, then its bits. -/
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

/-- The virtual layout hekate's verifier holds a table to (`validate_virtual_columns`):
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

/-- The columns from 0 below `width`, each claimed by exactly one record:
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

/-- The columns of a table the placement fixes, counted from the table's
first column `first` of `t`: each selector's control bit; a fixed column of
G's word and, where it has bits of its own (`ownBits`), its bits; the one-hot
bits of a column not riding its clock; every clock bit and every zero. -/
def fixedColumns (cx : Context) (t : Table) (first : ℕ) (b : Certificate.Body) : List ℕ :=
  let ofColumn (p : Certificate.Place) : List ℕ :=
    let ty := ((cx.columns[p.index]?).map (·.ty)).getD (.int 0)
    let word := (p.word.map fun w => (List.range (limbs ty)).map (w + ·)).getD []
    word ++ if ownBits t first p.word then (List.range p.count).map (p.first + ·) else []
  b.gates.map (·.2) ++ b.columns.flatMap ofColumn ++
    (b.hots.filter fun h =>
      !rides b (((cx.columns[h.column]?).map (·.owner)).getD 0) h.first).flatMap
        (fun h => (List.range h.values.length).map (h.first + ·)) ++
    b.clocks.flatMap (fun c => (List.range c.offsets.length).map (c.first + ·)) ++
    b.zeros.flatMap fun z => (List.range z.2).map (z.1 + ·)

end Fixed

section Records

/-- The kind of a group of roots fits the demand it names. -/
def serves : Certificate.Kind → Certificate.Demand → Bool
  | .entry, .node _ | .define, .node _ | .copy, .node _ | .pin, .node _ | .packed, .node _ => true
  | .tie, .element _ _ => true
  | .transition, .step _ _ => true
  | .seed, .start _ => true
  | .assert, .effect _ | .assertEq, .effect _ => true
  | .port, .port _ _ => true
  | .tail, .tail _ => true
  | _, _ => false

/-- The selectors a gate reads, and whether its form fits a group of `kind`: a pin's
names the rows its value lives on, every other group's the rows it holds on. -/
def selectors (kind : Certificate.Kind) : Certificate.Gate → Option (List ℕ)
  | .always => if kind == .pin then none else some []
  | .never => if kind == .pin then some [] else none
  | .bit s => some [s]
  | .either s t | .disjoint s t => if kind == .pin then some [s, t] else none

/-- The demand names an object of G of its kind in table `table`. -/
def Context.names (cx : Context) (table : Graph.Table) (base : Base) (b : Certificate.Body) :
    Certificate.Demand → Bool
  | .node n => inRange base.nodes table.nodes.length n
  | .step state path => table.loops.any fun l =>
    l.states.any (·.node == state) && path < l.paths.length
  | .start state => table.loops.any fun l => l.states.any (·.node == state)
  | .effect e => inRange base.effects table.effects.length e &&
    (cx.effects[e]?.map fun x => x.kind matches .assert).getD false
  | .port call k => inRange base.calls table.calls.length call &&
    (cx.calls[call]?.map fun c =>
      k < c.results.2 &&
        ((cx.graph.tables[c.table]?).map fun t => t.protocol matches .pair).getD false).getD false
  | .element stream k => inRange base.nodes table.nodes.length stream &&
    (cx.nodes[stream]?.map fun n => n.op matches .stream && k < n.args.length).getD false
  | .tail k => k < b.tails.length

/-- The records of table `index` of G name its own objects, each section in order. -/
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
  let placed := b.gates.map (·.1)
  for r in b.roots do
    let kind := spelled (Certificate.kindText r.kind)
    let demand := spelled (Certificate.demandText r.demand)
    let gate := spelled (Certificate.gateText r.gate)
    require (serves r.kind r.demand) (refuse s!"a group of {kind} roots names {demand}")
    require (cx.names table base b r.demand) (refuse s!"{demand} names nothing it holds")
    match selectors r.kind r.gate with
    | some ss =>
      require (ss.all placed.contains) (refuse s!"{gate} reads a selector C does not place")
    | none => throw (refuse s!"a group of {kind} roots under {gate}")

end Records

section Rows

/-- The rows the gate of a group of roots must set in one block, the ones G's run needs the group's
constraint on: a node's own row where its guard marks the iteration, the last row of each iteration
before the exit that a path takes first, the opening row of each run, the row an asserted value is
ready on where its effect runs, a call's row where it runs, and the row of a stream's element. -/
def needed (env : Env) (b : Certificate.Body) (r : Certificate.Roots) :
    Except Refusal (List ℕ) := do
  let base := env.base
  let table := env.table
  let f := env.frames
  let refuse := Refusal.record env.index
  let rowOf (n : ℕ) := (b.rows[n - base.nodes]?).getD 0
  let within (owner : Option ℕ) : Except Refusal (List Iteration) :=
    match owner with
    | none => pure [.top]
    | some l =>
      if base.loops ≤ l && l - base.loops < f.its.size then pure (f.list (some (l - base.loops)))
      else throw (refuse s!"loop {l} is not one of its loops")
  let runsOn (frames : List Iteration) (rows : Graph.Rows) (what : String) :
      Except Refusal (List Iteration) :=
    frames.filterMapM fun it =>
      match Graph.marks env.cx.graph it.inside rows with
      | some m => pure (if m then some it else none)
      | none => throw (refuse s!"{what} runs on a column of a loop it is not in")
  let loopOf (state : ℕ) : Except Refusal (Graph.Loop × ℕ) :=
    match table.loops.zipIdx.find? fun (L, _) => L.states.any (·.node == state) with
    | some found => pure found
    | none => throw (refuse s!"node {state} is no state of its loops")
  match r.kind, r.demand with
  | .entry, .node n | .define, .node n =>
    let k := n - base.nodes
    let here := (env.scopes[k]?).getD none
    pure (((f.list here).zipIdx.filter fun (_, p) => env.runs k p).map fun (it, _) =>
      it.row + rowOf n)
  | .transition, .step state path => do
    let (L, k) ← loopOf state
    let block := ((b.loops[k]?).map (·.block)).getD 1
    (f.list (some k)).filterMapM fun it => do
      if it.counter L < L.trip then
        match firstPath env.cx.graph it.inside L.paths with
        | some q => pure (if q == path then some (it.row + block - 1) else none)
        | none => throw (refuse s!"no path of loop {base.loops + k} takes an iteration")
      else pure none
  | .seed, .start state => do
    let (L, k) ← loopOf state
    pure ((f.list (some k)).filterMap fun it => if it.counter L == 0 then some it.row else none)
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
    let runs ← runsOn (← within effect.owner) effect.selector s!"effect {e}"
    pure (runs.map (·.row + ready))
  | .port, .port call _ => do
    let some c := env.cx.calls[call]? | throw (refuse s!"call {call} is none of G's")
    let row := ((b.calls.find? (·.index == call)).map (·.row)).getD 0
    let runs ← runsOn (← within c.owner) c.selector s!"call {call}"
    pure (runs.map (·.row + row))
  | .tie, .element stream k => do
    let s := stream - base.nodes
    match (env.scopes[s]?).getD none with
    | none => throw (refuse s!"stream {stream} is in no loop")
    | some l =>
      pure (((f.list (some l)).zipIdx.filter fun (it, p) => it.index == k && env.runs s p).map
        fun (it, _) => it.row + rowOf stream)
  | _, _ => pure []

/-- The rows of one block on which a node of the table reads fixed column `column` of G live, each
with the value it reads there: the node's row in each frame it is live in, and the column's value
at the counter of the column's loop in that frame, as G's `column` reads it. -/
def reads (env : Env) (live : Array (Array Bool)) (b : Certificate.Body) (column : ℕ) :
    Except Refusal (List (ℕ × ℕ)) := do
  let refuse := Refusal.record env.index
  let some col := env.cx.columns[column]? | throw (refuse s!"fixed column {column} is none of G's")
  let readers := env.table.nodes.zipIdx.filter fun (node, _) =>
    match node.op with
    | .column c => c == column
    | _ => false
  readers.flatMapM fun (_, k) => do
    let here := (env.scopes[k]?).getD none
    let frames := (env.frames.list here).zipIdx.filter fun (_, p) =>
      ((live[k]?).bind (·[p]?)).getD false
    frames.mapM fun (it, _) =>
      match it.inside.find? (·.1 == col.owner) with
      | some (_, counter) => pure (it.row + ((b.rows[k]?).getD 0), col.shape.read counter)
      | none =>
        throw (refuse s!"node {env.base.nodes + k} reads fixed column {column} outside its loop")

/-- Every fixed column of G that a table places holds, in every block, the value each node reads off
it live (`reads`): its whole columns limb by limb; its bits, none or one per bit of its value, where
they are its own (`ownBits`), and otherwise the views of its word's column; and its one-hot bits
each 0 or 1, at most one of them set, the value of the one set or zero being it, the sum the roots
read its word and bits off and the item a gather picks, each value's two limbs below 2¹²⁸. -/
def values (env : Env) (live : Array (Array Bool)) (t : Table) (o : Certificate.Offsets)
    (h : Certificate.Height) (n : ℕ) (b : Certificate.Body) : Checked := do
  let refuse := Refusal.record env.index
  let at_ (c row : ℕ) : Except Refusal ℕ :=
    match t.pin (o.columns + c) with
    | some shape => pure (Coords.toNat (shape.valueAtRow row n))
    | none => throw (refuse s!"column {c} holds a fixed column of G and is not fixed")
  let each (column : ℕ) (f : ℕ → List ℕ → Checked) : Checked := do
    for (row, v) in ← reads env live b column do
      f v ((List.range h.blocks).map fun blk => blk * h.block + row)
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
    each p.index fun v rows => do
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
    each hot.column fun v rows => do
      for row in rows do
        let on ← (List.range values.length).mapM fun k => at_ (hot.first + k) row
        let sum := (values.zip on).foldl (init := 0) fun x (value, bit) =>
          if bit == 1 then x ^^^ value else x
        require (on.all (· ≤ 1) && (on.filter (· == 1)).length ≤ 1 && sum == v)
          (refuse s!"the one-hot bits of fixed column {hot.column} leave its value off row {row}")

/-- The copy gate of node `k` of the table, counted from its first, set on
every row from `own` up to the one before `read`, in every block: the copy
roots carry the node's value from its own row to the row it is read on. -/
def carried (env : Env) (t : Table) (o : Certificate.Offsets) (h : Certificate.Height) (n : ℕ)
    (b : Certificate.Body) (gate : Option Certificate.Gate) (k own read : ℕ) : Checked := do
  let refuse := Refusal.record env.index
  let m := env.base.nodes + k
  require (read < h.block)
    (refuse s!"node {m} is read on row {read}, past its block of {h.block}, where a copy's next \
      row is another block's or wraps")
  match gate with
  | some .always => pure ()
  | some (.bit s) =>
    let some (_, control) := b.gates.find? (·.1 == s) |
      throw (refuse s!"the copies of node {m} read no selector")
    let some shape := t.pin (o.columns + control) |
      throw (refuse s!"selector {s} has no fixed control bit")
    for r in List.range' own (read - own) do
      for blk in List.range h.blocks do
        let at_ := blk * h.block + r
        let row := blk * h.block + read
        require (shape.valueAtRow at_ n != 0)
          (refuse s!"node {m} is read on row {row}, its copies leave row {at_} off")
  | _ => throw (refuse s!"node {m} is read on row {read}, past its own row {own}, uncopied")

/-- Every value read live where it is not computed: a committed value read on a later row than its
own is carried there by its copies (`carried`), up to the last row it is read on in its frame; a
value hkc keeps in no column, which each reader recomputes from its operands on the reader's own
row, is read live on its own row alone. A committed value read before its own row is refused, its
column not holding it yet, as is a read of a frame its scope does not have. -/
def copies (env : Env) (lv : Liveness) (t : Table) (o : Certificate.Offsets)
    (h : Certificate.Height) (n : ℕ) (b : Certificate.Body) : Checked := do
  let refuse := Refusal.record env.index
  let size := env.table.nodes.length
  let committed : Array Bool := b.faces.foldl (init := Array.replicate size false) fun a p =>
    a.setIfInBounds (p.index - env.base.nodes) true
  let gates : Array (Option Certificate.Gate) :=
    b.roots.foldl (init := Array.replicate size none) fun a r =>
      match r.kind, r.demand with
      | .copy, .node m => a.setIfInBounds (m - env.base.nodes) (some r.gate)
      | _, _ => a
  let own (k q : ℕ) := env.frameRow ((env.scopes[k]?).getD none) q + env.row k
  let latest : Array (Array (Option ℕ)) :=
    lv.reads.foldl (init := env.scopes.map fun sc => Array.replicate (env.frames.size sc) none)
      fun latest (k, q, row) =>
        if (committed[k]?).getD false then
          latest.modify k (·.modify q fun last => some (max (last.getD row) row))
        else latest
  for (k, q, row) in lv.reads do
    let m := env.base.nodes + k
    if (committed[k]?).getD false then
      require (own k q ≤ row)
        (refuse s!"node {m} is read on row {row}, before its own row {own k q}")
      require ((((latest[k]?).bind (·[q]?)).join.map (row ≤ · : ℕ → Bool)).getD false)
        (refuse s!"node {m} is read in frame {q}, which its scope does not have")
    else
      require (row == own k q)
        (refuse s!"node {m}, kept in no column, is read on row {row}, off its own row {own k q}")
  for (frames, k) in latest.zipIdx do
    for (last, q) in frames.zipIdx do
      match last with
      | some read =>
        if own k q < read then carried env t o h n b (gates[k]?).join k (own k q) read
      | none => pure ()

/-- Every row a live value is held on lies inside its block: each live node's own row in each frame
it is live in, and each row a live read is on. The trace holds a block's rows alone, and a row
past them is the next block's or past the trace, where no root of this block holds. -/
def inBlock (env : Env) (lv : Liveness) (h : Certificate.Height) : Checked := do
  let refuse := Refusal.record env.index
  for (frames, k) in lv.live.zipIdx do
    for (live, q) in frames.zipIdx do
      if live then
        let own := env.frameRow ((env.scopes[k]?).getD none) q + env.row k
        require (own < h.block)
          (refuse s!"node {env.base.nodes + k} is live on row {own}, past its block of \
            {h.block}")
  for (k, _, row) in lv.reads do
    require (row < h.block)
      (refuse s!"node {env.base.nodes + k} is read on row {row}, past its block of {h.block}")

/-- Every gated group of roots of the table holds on every row G's run needs it on (`needed`):
the control bit of each selector its gate reads set there, as the program fixes it, in every
block of the table's height. A transition reads the next row, and every row it is needed
on has its next row in the same block: on a block's last row the next row would be another
block's, or on the table's last row row 0 at one height and a padding row at a taller one. -/
def gated (env : Env) (t : Table) (o : Certificate.Offsets) (h : Certificate.Height) (n : ℕ)
    (b : Certificate.Body) : Checked := do
  let refuse := Refusal.record env.index
  for r in b.roots do
    if r.kind == .transition then
      for row in ← needed env b r do
        require (row + 1 < h.block)
          (refuse s!"a transition for {spelled (Certificate.demandText r.demand)} needs row \
            {row}, whose next row is past its block of {h.block}")
  for r in b.roots do
    match r.kind, r.gate with
    | .pin, _ | _, .always => pure ()
    | _, .bit s => do
      let what := s!"a group of {spelled (Certificate.kindText r.kind)} roots for \
        {spelled (Certificate.demandText r.demand)}"
      let some (_, control) := b.gates.find? (·.1 == s) |
        throw (refuse s!"{what} reads no selector")
      let some shape := t.pin (o.columns + control) |
        throw (refuse s!"selector {s} has no fixed control bit")
      for row in ← needed env b r do
        require (row < h.block) (refuse s!"{what} needs row {row}, past its block of {h.block}")
        for blk in List.range h.blocks do
          let at_ := blk * h.block + row
          require (shape.valueAtRow at_ n != 0)
            (refuse s!"{what} needs row {at_}, which selector {s} leaves off")
    | _, _ => throw (refuse s!"a group of roots under a gate it cannot hold under")

end Rows

section Boundaries

/-- The part of `v` limb `k` of a value of type `ty` holds:
its low or high half for a `gf256`, all of it otherwise. -/
def limbOf (ty : Graph.Scalar) (v k : ℕ) : ℕ :=
  if limbs ty == 2 then (if k == 0 then v % 2 ^ 128 else v / 2 ^ 128) else v

/-- The face C places node `k` of the table with, counted from the table's first. -/
def faceOf (env : Env) (b : Certificate.Body) (k : ℕ) : Option Certificate.Place :=
  b.faces.find? (·.index == env.base.nodes + k)

/-- The columns that hold node `k`'s value whole, one per limb: its whole columns, or
its one bit column where it is a bit kept in bits, as hkc's `whole` reads a placement. -/
def wholeColumns (env : Env) (b : Certificate.Body) (k : ℕ) : Option (List ℕ) := do
  let p ← faceOf env b k
  let node ← env.table.nodes[k]?
  match p.word with
  | some w => pure ((List.range (limbs node.ty)).map (w + ·))
  | none => if p.count == 1 then pure [p.first] else none

/-- The tape slots a reader of type `ty` at `slot` takes: a `gf256`
both its halves take, as G's run lays its inputs out (`layout`). -/
def tapeSlots (ty : Graph.Scalar) (slot : ℕ) : List ℕ :=
  match ty with
  | .field .gf256 => [slot, slot + 1]
  | _ => [slot]

/-- Each input of the table and each element a stream reads off the tape takes a tape slot of its
own, a `gf256` both the slots it takes (`tapeSlots`): two readers of one slot take one value in
the run and two cells in the trace. Each input sits at table top: G's run reads an input's one
slot on every row a loop around it runs, where the trace holds a cell on each. An input C commits
nowhere is an element of one stream row at most, read off the stream's arguments: the cell of
that element is the one cell holding its value. -/
def tape (env : Env) : Checked := do
  let inputs := env.table.nodes.flatMap fun node =>
    match node.op with
    | .input slot => tapeSlots node.ty slot
    | _ => []
  let streamed := env.table.tapes.flatMap fun (n, t) =>
    let ty := ((env.table.nodes[n - env.base.nodes]?).map (·.ty)).getD (.int 0)
    (List.range t.count).flatMap fun (j : ℕ) =>
      let slot : ℤ := t.base + t.stride * j
      if 0 ≤ slot then tapeSlots ty slot.toNat else []
  let read := (inputs ++ streamed).mergeSort
  let twice := ((read.zip read.tail).find? fun (a, b) => a == b).map (·.1)
  require (decide (inputs ++ streamed).Nodup)
    (.record env.index s!"two of its readers of the tape read slot {twice.getD 0}")
  require ((inputsBySlot env.table env.base.nodes).all fun m =>
      (env.scopes[m - env.base.nodes]?).getD none == none)
    (.record env.index "an input of it sits in a loop, its one tape slot read on each of the \
      loop's rows")
  let elements (m : ℕ) := env.table.nodes.zipIdx.flatMap fun (node, s) =>
    if node.op matches .stream && !env.table.tapes.any (·.1 == env.base.nodes + s) then
      (node.args.zipIdx.filter (isNode m ·.1)).map fun (_, j) => (s, j)
    else []
  require ((inputsBySlot env.table env.base.nodes).all fun m =>
      (faceOf env env.body (m - env.base.nodes)).isSome || (elements m).length ≤ 1)
    (.record env.index "an input C commits nowhere is an element of two stream rows")

/-- The value G's run gives constant `c` passed as a value of type `ty` (`argOf`), `none` where
it is no value of that type. -/
def constAs (env : Env) (ty : Graph.Scalar) (c : ℕ) : Option Graph.Value :=
  let placed : Graph.Placed := ⟨env.table, env.base.nodes, env.base.loops⟩
  Graph.argOf env.cx.graph.consts placed ⟨#[], #[], #[], []⟩ ty (.const c)

/-- The constant boundaries the main table's literal starts take: for each state of a loop at
table top whose start is a constant and which no seed root opens, its cells at its run's opening
row, each with the part it holds of the value G's run starts the state at (`Start::Bound` in hkc's
layout). -/
def literals (env : Env) (b : Certificate.Body) : Except Refusal (List (ℕ × ℕ × ℕ)) := do
  let refuse := Refusal.record env.index
  let seeded (st : ℕ) := b.roots.any fun r => r.kind == .seed && r.demand == .start st
  if env.index != 0 then return []
  let placed : Graph.Placed := ⟨env.table, env.base.nodes, env.base.loops⟩
  let mut out := []
  for (L, l) in env.table.loops.zipIdx do
    if L.parent.isSome then continue
    let some exit := ((env.frames.exits[l]?).bind (·[0]?)).join | continue
    let opening := env.frameRow (some l) (exit - L.trip)
    for st in L.states do
      match st.start with
      | .const c =>
        if seeded st.node then continue
        let some ty := placed.ty st.node | throw (refuse s!"state {st.node} is no node of it")
        let some v := constAs env ty c |
          throw (refuse s!"state {st.node} starts at constant {c}, no value of its type")
        let some p := faceOf env b (st.node - env.base.nodes) |
          throw (refuse s!"state {st.node} starts at a constant and has no face")
        let cells := match p.word with
          | some w => (List.range (limbs ty)).map fun k => (w + k, opening, limbOf ty v.number k)
          | none => (List.range p.count).map fun k =>
            (p.first + k, opening, if v.number.testBit k then 1 else 0)
        out := out ++ cells
      | .node _ => pure ()
  pure out

/-- The states the response of a `:pair` table function opens, one per result in order: each
result a state of one loop at the table's top, started by the input of its place by slot, which
is of its type and which nothing else reads, the response reading it at each run's opening
(`Start::Opened`). The input is live through its state's start; C commits it nowhere, or a seed
root ties it to the state, which the response binds. -/
def pairOpened (env : Env) : Except Refusal (List ℕ) := do
  let refuse := Refusal.record env.index
  if env.index == 0 || !(env.table.protocol matches .pair) then return []
  let inputs := inputsBySlot env.table env.base.nodes
  let results := env.table.results
  let ty (m : ℕ) := (env.table.nodes[m - env.base.nodes]?).map (·.ty)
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
    require ((faceOf env env.body (input - env.base.nodes)).isNone ||
        env.body.roots.any fun r => r.kind == .seed && r.demand == .start m)
      (refuse s!"its result {m} starts at input {input}, which C commits and no seed root ties \
        to it")
    states := states ++ [m]
  pure states

/-- Every state sits on its loop's first row, where its start opens it and each transition passes
it on, and every state live on its run's opening is opened by something: its seed root, its
literal's constant boundaries (`literals`), or the response of its `:pair` table
(`pairOpened`), which the table's endpoints bind. -/
def opened (env : Env) (lv : Liveness) (b : Certificate.Body) (opens : List ℕ) : Checked := do
  let refuse := Refusal.record env.index
  for (L, l) in env.table.loops.zipIdx do
    for st in L.states do
      let k := st.node - env.base.nodes
      require (env.row k == 0)
        (refuse s!"state {st.node} sits off its loop's first row, where its start and its \
          transitions hold it")
      let live := (env.frames.list (some l)).zipIdx.any fun (it, q) =>
        it.counter L == 0 && ((lv.live[k]?).bind (·[q]?)).getD false
      if !live then continue
      let seeded := b.roots.any fun r => r.kind == .seed && r.demand == .start st.node
      let literal := env.index == 0 && L.parent.isNone && st.start matches .const _
      require (seeded || literal || opens.contains st.node)
        (refuse s!"state {st.node} is live and nothing opens it")

/-- The publish effects of the table in the order G's run makes them, from its nodes `lo` to `hi`
in frame `q` of scope `owner`: before each node, the effects due by it; at the first node of each
loop the scope holds, every iteration of the loop's run in that frame; then the effects left. As
G's `block` walks them, with `fuel` loops of nesting. -/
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
        match ((env.frames.exits[l]?).bind (·[q]?)).join with
        | some exit =>
          for p in [exit - L.trip:exit + 1] do
            out := out ++ (← walk env fuel (some l) p n (n + L.nodes.2))
        | none => pure ()
      next := here.foldl (fun next (L, _) => max next (n + L.nodes.2)) n
    for e in pending do
      if ← runs e then out := out ++ [(e, owner, q)]
    pure out

/-- The cells each public slot reads, in slot order, as G's run makes its public vector: each
public input by its tape slot, at its row, or where C commits it nowhere, at the row of the one
stream element that reads it off a stream's arguments (`tape`); then each value each publish
makes, in the order G's run makes them
(`walk`), on the row it is ready on. A `bit` of a value kept in bits, itself with no face record,
reads that bit's column, as hkc's `column` does: read only on its own row, where it reads its
operand. Every value takes one slot per limb. -/
def slots (env : Env) (b : Certificate.Body) : Except Refusal (List (ℕ × ℕ)) := do
  let refuse := Refusal.record env.index
  let inputs := (env.table.nodes.zipIdx.filterMap fun (node, k) =>
      match node.op, node.seed.kind with
      | .input slot, .«public» => some (slot, k)
      | _, _ => none).mergeSort fun a c => a.1 ≤ c.1
  let mut out := []
  for (_, k) in inputs do
    match wholeColumns env b k with
    | some cs => out := out ++ cs.map (·, env.frameRow none 0 + env.row k)
    | none =>
      let m := env.base.nodes + k
      require (faceOf env b k).isNone
        (refuse s!"public input {m} is kept in bits alone, which no cell holds whole")
      let stream := env.table.nodes.zipIdx.findSome? fun (node, s) =>
        if node.op matches .stream && !env.table.tapes.any (·.1 == env.base.nodes + s) then
          (node.args.findIdx? (isNode m)).map (s, ·)
        else none
      let unplaced := refuse s!"public input {m} is placed in no cell"
      let some (s, j) := stream | throw unplaced
      let some l := (env.scopes[s]?).getD none | throw unplaced
      let some it := env.frames.at (some l) j | throw unplaced
      let some cs := wholeColumns env b s | throw unplaced
      out := out ++ cs.map (·, it.row + env.row s)
  let published ← walk env (env.table.loops.length + 1) none 0 env.base.nodes
    (env.base.nodes + env.table.nodes.length)
  for (e, owner, q) in published do
    for a in e.args do
      let .node m := a | throw (refuse "a publish makes a constant public")
      let k := m - env.base.nodes
      let some ready := env.ready owner k |
        throw (refuse s!"a publish reads node {m} out of its loop")
      let row := env.frameRow owner q + ready
      let unkept := refuse s!"a publish reads node {m}, kept in no cell"
      let columns ← match wholeColumns env b k with
        | some cs => pure cs
        | none =>
          match env.table.nodes[k]? with
          | some node =>
            match node.op, node.args with
            | .prim name, [.node v, .const c] =>
              let j := v - env.base.nodes
              match env.cx.consts[c]?, faceOf env b j, env.table.nodes[j]? with
              | some (.int place), some p, some read =>
                if name == "bit".toList && place < scalarBits read.ty && place < p.count &&
                    (faceOf env b k).isNone then
                  pure [p.first + place]
                else throw unkept
              | _, _, _ => throw unkept
            | _, _ => throw unkept
          | none => throw unkept
      out := out ++ columns.map (·, row)
  pure out

/-- The boundaries tie G's run to the public values and the literal starts: the table's boundaries
are the main table's literal starts (`literals`) and public slots in slot order (`slots`), each
once, and no other table's any, the program's public input count the slot count. Each input reads
a tape slot of its own (`tape`), and each state live at its run's opening is opened (`opened`). -/
def boundaries (env : Env) (lv : Liveness) (t : Table) (o next : Certificate.Offsets)
    (declared : ℕ) (b : Certificate.Body) (opens : List ℕ) : Checked := do
  let refuse := Refusal.record env.index
  tape env
  opened env lv b opens
  if env.index != 0 then
    require (env.table.effects.all fun e => !(e.kind matches .publish))
      (refuse "a table function publishes, which only the circuit's body does")
  let literal := (← literals env b).map fun (c, r, v) => (o.columns + c, r, v)
  let slot ←
    if env.index == 0 then do pure ((← slots env b).map fun (c, r) => (o.columns + c, r))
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

/-- An endpoint G demands of a table: its bus, its side, the slots its key holds before its rank
slot, and the rows its selector marks, in the order it emits on them. -/
structure Wanted where
  bus : String
  side : Side
  slots : List Slot
  rows : List ℕ

/-- Rows `rows` of one block, in each of the table's blocks in turn. -/
def everyBlock (h : Certificate.Height) (rows : List ℕ) : List ℕ :=
  (List.range h.blocks).flatMap fun blk => rows.map (blk * h.block + ·)

/-- The columns a key reads node `k`'s value off, one per limb, as hkc's buses read them: the
whole columns of the fixed column of G the node reads, or the node's own (`wholeColumns`). -/
def keyColumns (env : Env) (b : Certificate.Body) (k : ℕ) : Option (List ℕ) := do
  let node ← env.table.nodes[k]?
  match node.op with
  | .column c =>
    let p ← b.columns.find? (·.index == c)
    match p.word with
    | some w => pure ((List.range (limbs node.ty)).map (w + ·))
    | none => if p.count == 1 then pure [p.first] else none
  | _ => wholeColumns env b k

/-- Whether G's run passes operand `a` as a value of type `ty`: a node of that type, or a constant
that is a value of it (`constAs`). -/
def typedAs (env : Env) (ty : Graph.Scalar) : Graph.Arg → Bool
  | .node m => (env.table.nodes[m - env.base.nodes]?).any (·.ty == ty)
  | .const c => (constAs env ty c).isSome

/-- The slots operand `a` takes in a key as a value of type `ty`, one per limb: a node of that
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

/-- The slots node `m` of the table takes in a key, by the columns holding it whole. -/
def ownSlots (env : Env) (b : Certificate.Body) (o : Certificate.Offsets) (m : ℕ) :
    Except Refusal (List Slot) :=
  match env.table.nodes[m - env.base.nodes]? with
  | some node => argSlots env b o node.ty (.node m)
  | none => throw (Refusal.record env.index s!"node {m} is no node of it")

/-- Node `m` of the table, as a result of call `i` inside the loop `owner` the call runs in. -/
def returnsInto (env : Env) (owner : Option ℕ) (what : String) (i m : ℕ) :
    Except Refusal Graph.Node := do
  let refuse := Refusal.record env.index
  let k := m - env.base.nodes
  let some node := env.table.nodes[k]? | throw (refuse s!"{what} returns into no node of it")
  let ofCall : Bool := match node.op with
    | .returned j => j == i
    | _ => false
  require ofCall (refuse s!"{what} returns into node {m}, which is no result of it")
  require ((env.scopes[k]?).getD none == owner)
    (refuse s!"{what} returns into node {m}, outside the loop it runs in")
  pure node

/-- The endpoints call `i` of the table, G's record `c`, demands, with the times it runs over the
table's blocks: an `args` request on its arguments, as the types of its callee's inputs by slot,
and a `ret` request on its results, each where it has keys; or one `pair` request on its results,
whose `port` roots carry the arguments into them on the call's row, the results arriving on the
row after, on the native's bus with the native's words where the callee is a native. Each emits on
the call's rows in every frame it runs in, in every block. -/
def requests (env : Env) (b : Certificate.Body) (o : Certificate.Offsets) (h : Certificate.Height)
    (c : Graph.Call) (i : ℕ) : Except Refusal (List Wanted × ℕ) := do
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
  let frames ← env.runsOn owner c.selector what
  let starts := frames.map (env.frameRow owner ·)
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
  let times := h.blocks * frames.length
  match callee.protocol with
  | .args =>
    require native.isNone (refuse s!"{what} calls a native other than by one paired endpoint")
    require (inputs.length == c.args.length)
      (refuse s!"{what} passes {c.args.length} arguments to a table taking {inputs.length}")
    let args := (← (c.args.zip inputs).mapM fun (a, ty) => argSlots env b o ty a).flatten
    let retRow := env.row (first - env.base.nodes)
    require (returned.all fun m => env.row (m - env.base.nodes) == retRow)
      (refuse s!"{what} returns on more than one row")
    let argRows := everyBlock h (starts.map (· + record.row))
    let retRows := everyBlock h (starts.map (· + retRow))
    let sent : List Wanted :=
      if c.args.isEmpty || argRows.isEmpty then []
      else [⟨name ++ "::args", .request, args, argRows⟩]
    let taken : List Wanted :=
      if count == 0 || retRows.isEmpty then []
      else [⟨name ++ "::ret", .request, results, retRows⟩]
    pure (sent ++ taken, times)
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
    let rows := everyBlock h (starts.flatMap fun r => [r + record.row, r + record.row + 1])
    pure ((if rows.isEmpty then [] else [⟨bus, .request, results, rows⟩]), times)

/-- The answers table function `index` of G gives its callers: an `args` answer on its inputs in
slot order, on the last row any of them sits on, and a `ret` answer on its results, on the row
they are all ready on, each where it has keys; or one `pair` answer on its results, on the opening
row of their loop's run, where they hold the states its response opens (`pairOpened`), and on the
run's exit row, where they hold the results. Each emits in every block. The main table answers
nothing. -/
def answers (env : Env) (b : Certificate.Body) (o : Certificate.Offsets) (h : Certificate.Height)
    (opens : List ℕ) : Except Refusal (List Wanted) := do
  let refuse := Refusal.record env.index
  if env.index == 0 then return []
  let name := String.ofList env.table.name
  let callers := env.cx.calls.toList.filter (·.table == env.index)
  let results := env.table.results
  match env.table.protocol with
  | .args =>
    let inputs := inputsBySlot env.table env.base.nodes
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
    let argRows := if inputs.isEmpty then [] else everyBlock h [inputRow]
    let retRows := if results.isEmpty then [] else everyBlock h [resultRow]
    pure ((if argRows.isEmpty then [] else [⟨name ++ "::args", .response, taken, argRows⟩]) ++
      (if retRows.isEmpty then [] else [⟨name ++ "::ret", .response, given, retRows⟩]))
  | .pair =>
    match opens.head? with
    | none => pure []
    | some m =>
      let k := m - env.base.nodes
      let some l := (env.scopes[k]?).getD none | throw (refuse s!"its result {m} is in no loop")
      let some L := env.table.loops[l]? | throw (refuse s!"its result {m} is in no loop")
      let some exit := ((env.frames.exits[l]?).bind (·[0]?)).join |
        throw (refuse s!"the loop its response opens never runs")
      let opening := env.frameRow (some l) (exit - L.trip)
      let some closing := env.ready none k | throw (refuse s!"its result {m} is ready on no row")
      let slots := (← opens.mapM (ownSlots env b o)).flatten
      pure [⟨name ++ "::pair", .response, slots, everyBlock h [opening, closing]⟩]

/-- Π's endpoint `(bus, spec)` is the one `w` G demands: on `w`'s bus, an ordered `Permutation`
endpoint keyed by `w`'s slots, then the rank slot of `w`'s side, with no receive selector, and a
selector pinned on the table's columns to a bounded indicator shape whose emits at the table's
height are `w`'s rows, in order. A bounded shape emits on the same rows at every height admitting
it, where a periodic one would answer more calls on a taller chiplet. -/
def endpoint (index : ℕ) (t : Table) (o next : Certificate.Offsets) (n : ℕ) (w : Wanted)
    (bus : String) (spec : BusSpec) : Checked := do
  let refuse := Refusal.record index
  let what := s!"its endpoint on {w.bus}"
  require (bus == w.bus)
    (refuse s!"the program holds an endpoint on {bus} where G demands one on {w.bus}")
  require (spec.kind == .permutation && spec.recvSelector.isNone)
    (refuse s!"{what} is no permutation endpoint of one selector")
  require (spec.slots == w.slots ++ [.emitRank] && spec.rankSide == some w.side)
    (refuse s!"{what} keys other slots than G's values and the rank of its side")
  let some c := spec.selector | throw (refuse s!"{what} has no selector")
  require (o.columns ≤ c && c < next.columns)
    (refuse s!"{what} selects on a column of another table")
  let some shape := t.pin c | throw (refuse s!"{what} selects on a column the program does not fix")
  require ((shape matches .cadence .. | .segments .. | .sparse ..) && decide (OrderedShape n shape))
    (refuse s!"{what} selects on a shape that is no bounded indicator fitting its height")
  require (increasing w.rows) (refuse s!"{what} would emit twice on one row G's run needs")
  let emits := emitRows n (some shape)
  match (emits.zip w.rows).find? fun (x, y) => x != y with
  | some (x, y) => throw (refuse s!"{what} emits on row {x} where G's run needs row {y}")
  | none =>
    require (emits.length == w.rows.length)
      (refuse s!"{what} emits {emits.length} times where G's run needs {w.rows.length}")

/-- Π holds the endpoints G demands of the table, each once and in order: its calls' requests,
then its answers (`requests`, `answers`), each the endpoint Π holds there (`endpoint`). Gives each
call of the table with the times it runs over the table's blocks. -/
def buses (env : Env) (t : Table) (o next : Certificate.Offsets) (n : ℕ) (h : Certificate.Height)
    (b : Certificate.Body) (opens : List ℕ) : Except Refusal (List (ℕ × ℕ)) := do
  let refuse := Refusal.record env.index
  let mut wanted : List Wanted := []
  let mut runs := []
  for (c, i) in env.table.calls.zipIdx do
    let (es, times) ← requests env b o h c (env.base.calls + i)
    wanted := wanted ++ es
    runs := runs ++ [(env.base.calls + i, times)]
  wanted := wanted ++ (← answers env b o h opens)
  let held := (t.buses.drop o.endpoints).take (next.endpoints - o.endpoints)
  require (next.endpoints - o.endpoints == wanted.length && held.length == wanted.length)
    (refuse s!"the program holds {next.endpoints - o.endpoints} endpoints where its calls and \
      answers take {wanted.length}")
  for (w, (bus, spec)) in wanted.zip held do
    endpoint env.index t o next n w bus spec
  pure runs

/-- Every table function runs one block for each time a call reaches it, and the main table for
none: the times the calls to it run sum to its blocks; each call's ranks start where the calls
before it on its callee end, counted in the order of the program's endpoints, and number its emits,
as C records them; and its callers emit fewer than `omegaOrder` times on each of its buses, where
the rank labels stay apart. `runs` holds each call with its caller and the times it runs, in the
program's order. -/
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

/-- A seat of a table hkc builds, with the index of its table of G. -/
structure Seated where
  index : ℕ
  table : Graph.Table
  offsets : Certificate.Offsets
  height : Certificate.Height
  body : Certificate.Body

/-- The tables of G that C seats in table `p` of Π, in the order of their columns. -/
def seated (g : Graph) (c : Certificate) (p : ℕ) : List Seated :=
  let all := ((g.tables.zip c.seats).zipIdx).filterMap fun ((t, seat), i) =>
    match seat with
    | .placed q o h b => if q == p then some ⟨i, t, o, h, b⟩ else none
    | _ => none
  all.mergeSort fun a b => a.offsets.columns ≤ b.offsets.columns

/-- A table of G C seats in table `p` of Π, from its offsets to `next`, the next seat's or
the table's end: its offsets in order, its records its own, every column it claims of the type its
use needs and covered once, its roots and fixed columns the program's from its offsets, its height
a power of two its blocks fit, the table evaluated in order, its fixed values, copies, gated rows,
boundaries, endpoints and roots held. Gives each call of the table with the times it runs. -/
def checkSeat (cx : Context) (declared p : ℕ) (t : Table) (ar : Arena)
    (s : Seated) (next : Certificate.Offsets) : Except Refusal (List (ℕ × ℕ)) := do
  let o := s.offsets
  require (o.columns ≤ next.columns && o.boundaries ≤ next.boundaries &&
      o.endpoints ≤ next.endpoints)
    (.program p s!"the offsets of table {s.index} of G are out of order")
  records cx s.index s.table s.body
  let width := next.columns - o.columns
  require ((s.body.faces ++ s.body.cells ++ s.body.columns).all (·.count ≤ width) &&
      (s.body.tails ++ s.body.zeros).all (·.2 ≤ width))
    (.record s.index s!"C claims in one record more columns than its table's {width}")
  let records := claims cx s.body
  for cs in records do
    fits s.index t.virtualLayout o.columns width cs
  covers s.index width records
  let grouped := (s.body.roots.map (·.count)).sum
  require (o.roots + grouped == next.roots)
    (.roots s.index s!"C groups {grouped} where the program holds {next.roots - o.roots}")
  let fixed := fixedColumns cx t o.columns s.body
  require (o.fixed + fixed.length == next.fixed)
    (.fixed s.index s!"C fixes {fixed.length} where the program fixes {next.fixed - o.fixed}")
  let pinned := ((t.fixed.drop o.fixed).take fixed.length).map (·.col)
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
  let base := base cx.graph s.index
  ordered s.index s.table base
  let env := Env.of cx s.index s.table base s.body (← iterations cx s.index s.table base s.body)
  env.paths
  env.guarded
  let lv ← liveness env
  values env lv.live t o h n s.body
  copies env lv t o h n s.body
  inBlock env lv h
  gated env t o h n s.body
  let opens ← pairOpened env
  boundaries env lv t o next declared s.body opens
  let calls ← buses env t o next n h s.body opens
  roots env lv t o ar
  pure calls

/-- Table `p` of Π holds the tables C seats there, each from its offsets, tiling its columns,
roots, fixed columns, boundaries and endpoints (`checkSeat`); and every height at which Π admits
the table, its fixed shapes valid and its boundaries inside, holds every block of each. Gives each
call of those tables with its caller and the times it runs. -/
def program (cx : Context) (c : Certificate) (declared p : ℕ) (t : Table) :
    Except Refusal (List (ℕ × ℕ × ℕ)) := do
  let seats := seated cx.graph c p
  require (t.virtualLayout == expandedLayout t)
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
  let admitted (v : ℕ) : Bool :=
    decide (FixedColumn.ValidAll t.fixed t.virtualLayout v) && t.boundaries.all (·.row < 2 ^ v)
  for s in seats do
    let rows := s.height.blocks * s.height.block
    match (List.range (maxTableVars + 1)).find? fun v => admitted v && 2 ^ v < rows with
    | some v =>
      throw (.program p s!"it admits a height of {2 ^ v} rows, which cuts table {s.index} of \
        G's {rows}")
    | none => pure ()
  let mut runs := []
  for (s, next) in seats.zip ends do
    let calls ← checkSeat cx declared p t ar s next
    runs := runs ++ calls.map fun (i, times) => (s.index, i, times)
  pure runs

/-- The tables of Π C seats G's natives in, each the table its native's model gives at the blocks
C runs it in (`sameTable`); every other seat marks no native of G. -/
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

/-- The fuel G's run of each table spends at most, found in as many rounds as G holds tables: two
for the table and its block, one for each of its loops, and the most any table it calls spends. -/
def needs (g : Graph) : Array ℕ :=
  (List.range g.tables.length).foldl (init := Array.replicate g.tables.length 0) fun need _ =>
    g.tables.toArray.map fun t =>
      2 + t.loops.length + t.calls.foldl (fun m c => max m ((need[c.table]?).getD 0)) 0

/-- G's run has the fuel it spends: each table needs two more than its loops and more than each
table it calls, and the main table no more than `run` gives. A table that calls itself, directly
or through the tables it calls, never meets it. -/
def fueled (g : Graph) : Checked := do
  let need := needs g
  for (t, i) in g.tables.zipIdx do
    let deepest := t.calls.foldl (fun m c => max m ((need[c.table]?).getD 0)) 0
    require (2 + t.loops.length + deepest ≤ (need[i]?).getD 0)
      (.record i "its calls reach a table that calls itself, directly or through other tables")
  require ((need[0]?).getD 0 ≤ 2 * (g.placed.size + Graph.loopCount g.placed) + 2)
    (.graph "its calls and loops nest deeper than the fuel G's run gives")

end Fuel

/-- Every count of G the checker lays out fits a table:
a call returns at most its table's nodes, and a loop
nest's iterations in a block and a stream's elements
are at most the rows of the largest table hekate admits. -/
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

/-- The checker's verdict: G's run has the fuel its calls and loops spend; G's counts fit a table;
G holds to its run's typing; G names each table once, which keeps each table's buses its own; C
seats each table of G in Π, a native's in the tables its model gives, the main table in one block,
as G's run runs the circuit's body once; every column, root, fixed
column, boundary and endpoint of each other table hkc builds is the one G demands under C's
placement; G's fixed columns hold their values where read live, every value read off its own row
is carried there, every gated group holds on the rows G needs, and every table function and
native runs one block per time a call reaches it. -/
def check (g : Graph) (π : Program) (c : Certificate) : Checked := do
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
  for (t, p) in (π.main :: π.chiplets).zipIdx do
    if !taken.contains p then
      runs := runs ++ (← program cx c π.numPublicInputs p t)
  ranks cx c runs
  let seatedIn := c.seats.filterMap fun
    | .placed q .. => some q
    | _ => none
  require (seatedIn.all (· < π.chiplets.length + 1))
    (.program (π.chiplets.length + 1) "a table of G sits past the program's tables")

end Heka.Check
