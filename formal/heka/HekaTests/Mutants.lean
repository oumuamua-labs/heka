-- SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
-- SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
-- SPDX-License-Identifier: MIT OR Apache-2.0

module

public import Hekate.Preimage
public import Heka

/-!
# The mutation run

`heka-check` accepts an instance only where its program is the circuit G demands, and
this run shows each of its checks holding that line on real instances. The soundness
theorem, `Heka.Sound.verdict_sound`, holds for every input at once and shows no check
refusing anything. The run shows each check at work instead, refusing the departure it
exists for in its own words, which are the words a user reads when `hkc build` fails.

Each mutant changes an accepted instance in one place, in Π, C or G, and the checker
must refuse it in the words of the check it breaks (`expected`). A refusal in other
words is reported misplaced. A change to the decoded program stands for a change to its
bytes, since the preimage's laws make the two the same. Every check runs under
the bound on the pieces of each cut that `heka-check` takes from the instance's three
files. Seven runs keep the instance and tighten one of the checker's bounds instead,
Π's budget, G's budget or the cap to no terms (`mainWithin`), one lowering's cap to
a term below what it builds (`narrowed`), each loop's cut to a piece below the most
a loop of the main table takes (`pinched`) or, where the main table holds no loop,
the cut of its blocks (`squeezed`) or of its emits (`clipped`) to no piece, and each
must be refused in that bound's words. G with every node marked fixed (`phases`) must
be accepted, because G's run reads no phase and the checker may not read one either.

Some departures come from no mutant of an instance. The suite's programs hold loops inside loops,
a stream of listed elements and fixed columns of G placed on one bit column or as one-hot bits, but
none placed as a word and none read past its node's own row. Tables of G built by hand give those
departures a site and run first, each described by its own doc. Liveness must accept two of them
(`caseLiveness`), in which the passes of loop `O` differ only in how a loop inside it runs, and
refuse each, in the words of a guard that does not mark, once its cuts leave out the run conditions
of the loops inside a loop, which shows that the cut reads them. The checks that read of Π only
the columns their seat pins (`caseChecks`) must accept one case, whose fixed column of G is read
a row past its node's own, and refuse each other case in the words of one check. Some state counts
far past every instance, which the checks must refuse off their classes, within the run's budget.
One runs under a bound of its own, which the cut it tests exceeds and the cut made before it fits.

Every expected phrase is printed by one check alone, and names the check that refused.
Some refusals no run reaches, kept from firing by an earlier check that refuses
the same departure or by the checker's own bookkeeping, whatever its input. Among
them are a pass no class holds (`Env.pointOf`, `columnReads`), a publish on a pass
its scope lacks (`slots`), a class the sweep finds a node live in that its scope
lacks, that the node does not run in or that a read of the node reaches unmarked
(`classLiveness`), a recorded read the copies place on no pass (`copiesClasses`),
a column a seat pins that Π does not fix (`valuesClasses`), a column that holds a fixed
column of G read past its node's row and that its seat leaves unfixed (`steady`),
which the values check refuses first, and an entry with no lowering after G's typing
found one (`nodeFaces`). A live read of a node no table holds, or of a fixed column
G lacks, meets G's own checks first, and a gate on a selector C gives no control bit
meets C's records first. `inBlockClasses` refuses no read past its block, since every
row a read lands on meets an earlier check of the block's bound. The target's own
row meets the first check `inBlockClasses` makes, a row the target's copies run to
meets `carried`, and a row the target's fixed column of G is read on meets `steady`.

`heka-mutants [--seconds SECONDS] INSTANCE...` names each instance by the path its stage,
preimage and certificate share without their extensions, and requires heka-check to accept
the instance before changing it. A mutant the instance has no site for is reported as none.
The run fails with exit code 1 on a case built by hand whose outcome departs, on an accepted
or misplaced mutant, on a mutant no instance has a site for, and on the cases built by hand or
an instance whose checks pass their budget of five minutes, or of the seconds `--seconds` names.

A run that passes has seen each mutant and case refused in the words of the check it departs
from, and the checker accept the one change that breaks nothing within its bounds, both liveness
cases and the case whose fixed column of G is read past its node's row as the checks allow.
-/

@[expose] public section

open Statement Hekate Heka Heka.Check

/-- Reads of the fixed columns a seat of G's table at offsets `o` pins in
Π's main table, at height `h` in `2 ^ n` rows, as `checkSeat` builds them. -/
def seatReadsOf (g : Graph) (π : Program) (o : Certificate.Offsets) (h : Certificate.Height)
    (n : ℕ) (b : Certificate.Body) : List FixedRead :=
  fixedRows (seatFixed π.main o (fixedColumns (Context.of g) π.main o.columns b).length) h n

/-- Root `i` of the table replaced by a zero, which holds on every trace. -/
def zeroRoot (t : Hekate.Table) (i : ℕ) : Option Hekate.Table := do
  guard (i < t.ast.roots.length)
  let arena := t.ast.arena.push (.const 0)
  let roots := t.ast.roots.set i t.ast.arena.size
  pure { t with ast := { arena, roots } }

/-- Polynomial `p` as one more node of the arena: each term its coefficient times its variables,
a cell or the node a symbol names, the node their sum. Gives the arena and the node. -/
def pushPoly (arena : Array (ConstraintExpr GF256)) (p : Poly) :
    Array (ConstraintExpr GF256) × ℕ :=
  let (arena, terms) := p.terms.foldl (init := (arena, ([] : List ℕ))) fun (arena, terms) (m, c) =>
    let (arena, term) := m.foldl (init := (arena.push (.const (Coords.ofNat c)), arena.size))
      fun (arena, product) v =>
        if v % 3 == 2 then (arena.push (.mul product (v / 3)), arena.size)
        else
          let arena := arena.push (.cell ⟨v / 3, v % 3 == 1⟩)
          (arena.push (.mul product (arena.size - 1)), arena.size)
    (arena, terms ++ [term])
  (arena.push (.sum terms), arena.size)

/-- Root 0 of the table replaced by a product of sums of two cells, each
factor doubling its terms, with factors enough to pass `rootCap`. -/
def swollen (t : Hekate.Table) : Option Hekate.Table := do
  let factors := Nat.log2 rootCap + 1
  guard (factors ≤ t.virtualLayout.length && 0 < t.ast.roots.length)
  let arena := (List.range factors).foldl (init := t.ast.arena) fun arena c =>
    let base := arena.size
    let arena := (arena.push (.cell ⟨c, false⟩)).push (.cell ⟨c, true⟩)
    let arena := arena.push (.add base (base + 1))
    if c == 0 then arena else arena.push (.mul (base - 1) (base + 2))
  pure { t with ast := { arena, roots := t.ast.roots.set 0 (arena.size - 1) } }

/-- Root 0 of the table rewritten through `unfoldSteps` + 1 shared nodes,
each the one before it plus sums of cubes of cells that cancel along
the chain, which the comparison meets only after unfolding all of them. -/
def deep (t : Hekate.Table) : Option Hekate.Table := do
  guard (symbolTerms ≤ t.virtualLayout.length)
  let root ← t.ast.roots.head?
  let form ← (Arena.of t.ast rootCap tableBudget symbolTerms).form root
  let cubes (next : Bool) : Poly := Poly.sum ((List.range symbolTerms).map fun c =>
    Poly.cell c next * Poly.cell c next * Poly.cell c next)
  let (a, b) := (cubes false, cubes true)
  let (arena, first) := pushPoly t.ast.arena (form + a)
  let (arena, links) := (List.range unfoldSteps).foldl (init := (arena, [first]))
    fun (arena, links) _ =>
      let (arena, link) := pushPoly arena (Poly.sym (links.headD first) + a + b)
      (arena, link :: links)
  let (arena, top) :=
    pushPoly arena (Poly.sym (links.headD first) + if unfoldSteps % 2 == 0 then a else b)
  pure { t with ast := { arena := arena.push (.sum links), roots := t.ast.roots.set 0 top } }

/-- G with every node marked `fixed`. -/
def unphased (g : Graph) : Graph :=
  { g with tables := g.tables.map fun t =>
    { t with nodes := t.nodes.map fun n => { n with phase := .fixed } } }

/-- G with its first word or element constant one past its type's range. -/
def outside (g : Graph) : Option Graph := do
  let (k, past) ← g.consts.zipIdx.findSome? fun (c, k) =>
    match c with
    | .word w _ => some (k, Graph.Constant.word w (2 ^ w))
    | .field t _ => some (k, Graph.Constant.field t (2 ^ t.bits))
    | _ => none
  pure { g with consts := g.consts.set k past }

/-- G with the last operand of its first builtin of two or more operands a static integer past
every width. -/
def wide (g : Graph) : Option Graph := do
  let (i, k) ← g.tables.zipIdx.findSome? fun (t, i) =>
    t.nodes.zipIdx.findSome? fun (n, k) =>
      match n.op, n.args with
      | .prim _, _ :: _ :: _ => some (i, k)
      | _, _ => none
  let t ← g.tables[i]?
  let n ← t.nodes[k]?
  let args := n.args.set (n.args.length - 1) (.const g.consts.length)
  pure { g with
    consts := g.consts ++ [.int (2 ^ 256)]
    tables := g.tables.set i { t with nodes := t.nodes.set k { n with args } } }

/-- G with its first call inside a loop moved to table top, its results left in the loop. -/
def adrift (g : Graph) : Option Graph := do
  let (i, k) ← g.tables.zipIdx.findSome? fun (t, i) =>
    t.calls.zipIdx.findSome? fun (c, k) => if c.owner.isSome then some (i, k) else none
  let t ← g.tables[i]?
  let c ← t.calls[k]?
  pure { g with
    tables := g.tables.set i { t with calls := t.calls.set k { c with owner := none } } }

/-- G with the first call of its first table that calls made a call of that table itself. -/
def again (g : Graph) : Option Graph := do
  let i ← g.tables.zipIdx.findSome? fun (t, i) => if t.calls.isEmpty then none else some i
  let t ← g.tables[i]?
  let c ← t.calls[0]?
  pure { g with
    tables := g.tables.set i { t with calls := t.calls.set 0 { c with table := i } } }

/-- G with the first state of its first loop that carries one carried twice, every path passing it
twice. -/
def twice (g : Graph) : Option Graph := do
  let (i, k) ← g.tables.zipIdx.findSome? fun (t, i) =>
    t.loops.zipIdx.findSome? fun (L, k) => if L.states.isEmpty then none else some (i, k)
  let t ← g.tables[i]?
  let L ← t.loops[k]?
  let st ← L.states.head?
  let doubled : Graph.Loop := { L with
    states := L.states ++ [st]
    paths := L.paths.map fun p => { p with next := p.next ++ p.next.take 1 } }
  pure { g with tables := g.tables.set i { t with loops := t.loops.set k doubled } }

/-- G with every path of its first loop that runs more than one iteration made to take none. -/
def pathless (g : Graph) : Option Graph := do
  let (i, k) ← g.tables.zipIdx.findSome? fun (t, i) =>
    t.loops.zipIdx.findSome? fun (L, k) => if 0 < L.trip then some (i, k) else none
  let t ← g.tables[i]?
  let L ← t.loops[k]?
  let stuck : Graph.Loop := { L with paths := L.paths.map fun p => { p with selector := .never } }
  pure { g with tables := g.tables.set i { t with loops := t.loops.set k stuck } }

/-- G with its first call that returns something made to run on no row, its results still read. -/
def silent (g : Graph) : Option Graph := do
  let (i, k) ← g.tables.zipIdx.findSome? fun (t, i) =>
    t.calls.zipIdx.findSome? fun (c, k) => if 0 < c.results.2 then some (i, k) else none
  let t ← g.tables[i]?
  let c ← t.calls[k]?
  pure { g with
    tables := g.tables.set i { t with calls := t.calls.set k { c with selector := .never } } }

/-- G with its main table returning its first node. -/
def returns (g : Graph) : Option Graph := do
  let t ← g.tables[0]?
  guard !t.nodes.isEmpty
  pure { g with tables := g.tables.set 0 { t with results := [.node 0] } }

/-- G with its first tape one element shorter. -/
def cut (g : Graph) : Option Graph := do
  let (i, j) ← g.tables.zipIdx.findSome? fun (t, i) =>
    t.tapes.zipIdx.findSome? fun ((_, tape), j) => if 0 < tape.count then some (i, j) else none
  let t ← g.tables[i]?
  let (n, tape) ← t.tapes[j]?
  let shorter : Graph.Table :=
    { t with tapes := t.tapes.set j (n, { tape with count := tape.count - 1 }) }
  pure { g with tables := g.tables.set i shorter }

/-- G with its first node of a word type widened to 65 bits. -/
def broad (g : Graph) : Option Graph := do
  let (i, k) ← g.tables.zipIdx.findSome? fun (t, i) =>
    t.nodes.zipIdx.findSome? fun (node, k) =>
      if node.ty matches .word _ then some (i, k) else none
  let t ← g.tables[i]?
  let node ← t.nodes[k]?
  let widened : Graph.Table := { t with nodes := t.nodes.set k { node with ty := .word 65 } }
  pure { g with tables := g.tables.set i widened }

/-- G with the first node its first effect reads guarded by `never`, which G's run gives no
value. -/
def idle (g : Graph) : Option Graph := do
  let (i, m) ← g.tables.zipIdx.findSome? fun (t, i) =>
    t.effects.findSome? fun e => e.args.findSome? fun
      | .node m => some (i, m)
      | .const _ => none
  let t ← g.tables[i]?
  let guarded : Graph.Table := { t with guards := (m, .never) :: t.guards.filter (·.1 != m) }
  pure { g with tables := g.tables.set i guarded }

/-- G with the second tape of its first table of two or more moved to end on
the first tape's last slot, which both streams then read. -/
def overlap (g : Graph) : Option Graph := do
  let (i, t) ← g.tables.zipIdx.findSome? fun (t, i) =>
    if 2 ≤ t.tapes.length then some (i, t) else none
  let (_, a) ← t.tapes[0]?
  let (m, b) ← t.tapes[1]?
  guard (0 < a.count ∧ 0 < b.count ∧ 0 ≤ a.stride ∧ 0 ≤ b.stride)
  let last := a.base + a.stride.toNat * (a.count - 1)
  let span := b.stride.toNat * (b.count - 1)
  guard (span ≤ last)
  let moved : Graph.Table := { t with tapes := t.tapes.set 1 (m, { b with base := last - span }) }
  pure { g with tables := g.tables.set i moved }

/-- G with the second input of its first table of two or more moved onto the first's slot. -/
def repeated (g : Graph) : Option Graph := do
  let (i, t, inputs) ← g.tables.zipIdx.findSome? fun (t, i) =>
    let inputs := t.nodes.zipIdx.filterMap fun (node, k) =>
      match node.op with
      | .input slot => some (k, slot)
      | _ => none
    if 2 ≤ inputs.length then some (i, t, inputs) else none
  let (_, slot) ← inputs[0]?
  let (k, _) ← inputs[1]?
  let node ← t.nodes[k]?
  let moved : Graph.Table := { t with nodes := t.nodes.set k { node with op := .input slot } }
  pure { g with tables := g.tables.set i moved }

/-- G with its first tape of two or more elements reading its first slot for each of them. -/
def stalled (g : Graph) : Option Graph := do
  let (i, j) ← g.tables.zipIdx.findSome? fun (t, i) =>
    t.tapes.zipIdx.findSome? fun ((_, tape), j) => if 2 ≤ tape.count then some (i, j) else none
  let t ← g.tables[i]?
  let (n, tape) ← t.tapes[j]?
  let still : Graph.Table := { t with tapes := t.tapes.set j (n, { tape with stride := 0 }) }
  pure { g with tables := g.tables.set i still }

/-- G with the first input of its first table that streams off the tape moved
onto the slot the table's first tape reads on its first element. -/
def covered (g : Graph) : Option Graph := do
  let (i, k, slot) ← g.tables.zipIdx.findSome? fun (t, i) => do
    let (_, tape) ← t.tapes.head?
    let k ← t.nodes.findIdx? (·.op matches .input _)
    pure (i, k, tape.base)
  let t ← g.tables[i]?
  let node ← t.nodes[k]?
  let moved : Graph.Table := { t with nodes := t.nodes.set k { node with op := .input slot } }
  pure { g with tables := g.tables.set i moved }

/-- G with the first node at the top of the first table that holds a loop guarded
by a column of bits that loop owns, a column of a loop the node is not in. -/
def astray (g : Graph) : Option Graph := do
  let (i, m, col) ← g.tables.zipIdx.findSome? fun (t, i) => do
    let b := Check.base g i
    let (_, col) ← g.columns.zipIdx.find? fun (c, _) =>
      b.loops ≤ c.owner && c.owner < b.loops + t.loops.length && c.ty == .word 1
    let k ← (List.range t.nodes.length).find? fun k => scope t (b.nodes + k) == none
    pure (i, b.nodes + k, col)
  let t ← g.tables[i]?
  let guarded : Graph.Table :=
    { t with guards := (m, .marked col) :: t.guards.filter (·.1 != m) }
  pure { g with tables := g.tables.set i guarded }

/-- G with the first loop that opens on a node reading a fixed column the loop owns made to open
one node later: that node sits outside the column's loop, where G's run gives it no value. -/
def evicted (g : Graph) : Option Graph := do
  let (i, l) ← g.tables.zipIdx.findSome? fun (t, i) =>
    let b := Check.base g i
    t.loops.zipIdx.findSome? fun (L, l) => do
      let node ← t.nodes[L.nodes.1 - b.nodes]?
      let .column c := node.op | none
      let C ← g.columns[c]?
      guard (C.owner == b.loops + l && 1 < L.nodes.2)
      pure (i, l)
  let t ← g.tables[i]?
  let L ← t.loops[l]?
  let moved : Graph.Table :=
    { t with loops := t.loops.set l { L with nodes := (L.nodes.1 + 1, L.nodes.2 - 1) } }
  pure { g with tables := g.tables.set i moved }

/-- G with the first loop a node of which an effect outside it reads made to
run on no row, the effect still reading a value the loop no longer gives. -/
def skipped (g : Graph) : Option Graph := do
  let (i, l) ← g.tables.zipIdx.findSome? fun (t, i) =>
    let b := Check.base g i
    t.effects.findSome? fun e => e.args.findSome? fun
      | .node m => (scope t m).bind fun l =>
        if e.owner.map (· - b.loops) == some l then none else some (i, l)
      | .const _ => none
  let t ← g.tables[i]?
  let L ← t.loops[l]?
  let stopped : Graph.Table := { t with loops := t.loops.set l { L with rows := .never } }
  pure { g with tables := g.tables.set i stopped }

/-- Main table's first committed face with a word and bits and no `packed`
roots, its top bit column a zero column instead, which Π fixes to zero,
leaving a face of fewer bits than its value, the main table its only seat. -/
def short (c : Certificate) (π : Program) : Option (Certificate × Program) := do
  let .placed 0 o h b :: rest := c.seats | none
  guard (rest.all fun s => !(s matches .placed 0 ..))
  let (i, p) ← b.faces.zipIdx.findSome? fun (p, i) =>
    let packed := b.roots.any fun r => r.kind == .packed && r.demand == .node p.index
    if p.word.isSome && 0 < p.count && !packed then some (i, p) else none
  let top := p.first + p.count - 1
  let body := { b with
    faces := b.faces.set i { p with count := p.count - 1 }
    zeros := b.zeros ++ [(top, 1)] }
  let fixed := π.main.fixed ++ [{ col := o.columns + top, shape := .sparse [] }]
  pure ({ c with seats := .placed 0 o h body :: rest }, { π with main := { π.main with fixed } })

/-- Main table's seat run in no block, every check of its rows left nothing to hold. -/
def unrun (c : Certificate) (π : Program) : Option (Certificate × Program) := do
  let .placed 0 o h b :: rest := c.seats | none
  pure ({ c with seats := .placed 0 o { h with blocks := 0 } b :: rest }, π)

/-- Main table's seat run in blocks of one row, every row past its first outside the block. -/
def tight (c : Certificate) (π : Program) : Option (Certificate × Program) := do
  let .placed 0 o h b :: rest := c.seats | none
  guard (1 < h.block)
  pure ({ c with seats := .placed 0 o { h with block := 1 } b :: rest }, π)

/-- Main table's first builtin kept in no column that a live read names, with no operand that C
commits or that reads a fixed column of G, moved one row on. Its readers read it off its own row,
and it reads its operands off theirs, every such read one the checker refuses in the same words. -/
def drifted (g : Graph) (c : Certificate) (π : Program) (cutBound : ℕ) :
    Option (Certificate × Program) := do
  let .placed 0 o h b :: rest := c.seats | none
  let t ← g.tables[0]?
  let cx := Context.of g
  let base := Check.base g 0
  let n ← numVars h.height
  let env := Env.of cx 0 t base b
    (← (passClasses cx 0 t base b (seatReadsOf g π o h n b) cutBound).toOption)
  let cl ← (classLiveness env).toOption
  let committed (m : ℕ) : Bool := b.faces.any (·.index == m)
  let readsColumn (m : ℕ) : Bool :=
    (t.nodes[m - base.nodes]?).any fun operand => operand.op matches .column _
  let k ← cl.reads.toList.findSome? fun r => do
    let k := r.node - base.nodes
    let node ← t.nodes[k]?
    guard (!committed r.node && node.op matches .prim _)
    guard (node.args.all fun a => match a with
      | .node m => !committed m && !readsColumn m
      | .const _ => true)
    pure k
  let row ← b.rows[k]?
  pure ({ c with seats := .placed 0 o h { b with rows := b.rows.set k (row + 1) } :: rest }, π)

/-- Main table's first loop record giving its run one row more than its passes take. -/
def overrun (c : Certificate) (π : Program) : Option (Certificate × Program) := do
  let .placed 0 o h b :: rest := c.seats | none
  let l ← b.loops.head?
  let body := { b with loops := b.loops.set 0 { l with rows := l.rows + 1 } }
  pure ({ c with seats := .placed 0 o h body :: rest }, π)

/-- Main table's last selector renumbered `2 ^ 40` where a group of its roots reads it. -/
def renumbered (c : Certificate) (π : Program) : Option (Certificate × Program) := do
  let .placed 0 o h b :: rest := c.seats | none
  let (s, column) ← b.gates.getLast?
  guard (b.roots.any fun r => r.gate == .bit s)
  let body := { b with gates := b.gates.set (b.gates.length - 1) (2 ^ 40, column) }
  pure ({ c with seats := .placed 0 o h body :: rest }, π)

/-- Main table's first state of its first loop that carries one moved off
the loop's first row, the main table's nodes counted from G's first. -/
def lifted (g : Graph) (c : Certificate) (π : Program) : Option (Certificate × Program) := do
  let .placed 0 o h b :: rest := c.seats | none
  let t ← g.tables[0]?
  let st ← t.loops.findSome? (·.states.head?)
  guard (st.node < b.rows.length)
  pure ({ c with seats := .placed 0 o h { b with rows := b.rows.set st.node 1 } :: rest }, π)

/-- Main table's first fixed column of G that C places on one bit column with no word, given
that column as its word too, a word of one bit that the column's bits are then no views of. -/
def worded (c : Certificate) (π : Program) : Option (Certificate × Program) := do
  let .placed 0 o h b :: rest := c.seats | none
  let (i, p) ← b.columns.zipIdx.findSome? fun (p, i) =>
    if p.word.isNone && p.count == 1 then some (i, p) else none
  let body := { b with columns := b.columns.set i { p with word := some p.first } }
  pure ({ c with seats := .placed 0 o h body :: rest }, π)

/-- Shape moved by one row, later where it places runs or entries and earlier where it
repeats a pattern or lists each row's value, whose first value then wraps round to its end. -/
def shifted : FixedShape → Option FixedShape
  | .cadence stride count origin values => some (.cadence stride count (origin + 1) values)
  | .sparse entries => some (.sparse (entries.map fun (r, v) => (r + 1, v)))
  | .segments segs@(_ :: _) =>
    some (.segments (segs.map fun s => { s with origin := s.origin + 1 }))
  | .periodic period (v :: vs) => some (.periodic period (vs ++ [v]))
  | .dense (v :: vs) => some (.dense (vs ++ [v]))
  | _ => none

/-- Bounded indicator shape with its last run one stride longer, or one more emit past its last. -/
def extended : FixedShape → Option FixedShape
  | .cadence stride count origin values => some (.cadence stride (count + 1) origin values)
  | .segments segs => do
    let s ← segs.getLast?
    some (.segments (segs.dropLast ++ [{ s with count := s.count + 1 }]))
  | .sparse entries => do
    let r ← (entries.map Prod.fst).max?
    some (.sparse (entries ++ [(r + 1, 1)]))
  | _ => none

/-- Bounded indicator shape as segments that open with its first run twice, emitting twice there. -/
def doubled : FixedShape → Option FixedShape
  | .cadence stride count origin values =>
    let s : CadenceSegment := ⟨stride, count, origin, values⟩
    some (.segments [s, s])
  | .segments (s :: rest) => some (.segments (s :: s :: rest))
  | _ => none

/-- Roots of the main table's seat in groups, each with its first root and its record. -/
def groups (b : Certificate.Body) : List (ℕ × Certificate.Roots) :=
  (b.roots.foldl (init := (([] : List (ℕ × Certificate.Roots)), 0)) fun (gs, at_) r =>
    (gs ++ [(at_, r)], at_ + r.count)).1

/-- Main table's first `tail` group dropped from C and its roots from Π,
the tail's bits held at zero by nothing, the main table its only seat. -/
def loose (c : Certificate) (π : Program) : Option (Certificate × Program) := do
  let .placed 0 o h b :: rest := c.seats | none
  guard (rest.all fun s => !(s matches .placed 0 ..))
  let (at_, r) ← (groups b).find? fun (_, r) => r.kind == .tail
  let body := { b with roots := b.roots.erase r }
  let kept := π.main.ast.roots.take at_ ++ π.main.ast.roots.drop (at_ + r.count)
  let ast := { π.main.ast with roots := kept }
  pure ({ c with seats := .placed 0 o h body :: rest }, { π with main := { π.main with ast } })

/-- Main table's first `:assert` group for an assertion of a builtin of two operands
other than `=`, made a `:assert=` group, its root in Π the two operands' words
summed under its gate, which holds them equal where G asserts the builtin. -/
def equated (g : Graph) (c : Certificate) (π : Program) (cutBound : ℕ) :
    Option (Certificate × Program) := do
  let .placed 0 o h b :: rest := c.seats | none
  let t ← g.tables[0]?
  let operands (d : Certificate.Demand) : Option (Graph.Arg × Graph.Arg) := do
    let .effect e := d | none
    let .node m ← (t.effects[e]?).bind (·.args.head?) | none
    let node ← t.nodes[m]?
    let (.prim name, [x, y]) := (node.op, node.args) | none
    guard (name != "=".toList)
    pure (x, y)
  let (((at_, r), i), x, y) ← (groups b).zipIdx.findSome? fun (group, i) =>
    if group.2.kind == .assert then (operands group.2.demand).map ((group, i), ·) else none
  let body := { b with roots := b.roots.set i { r with kind := .assertEq } }
  let cx := Context.of g
  let base := Check.base g 0
  let n ← numVars h.height
  let env := Env.of cx 0 t base body
    (← (passClasses cx 0 t base body (seatReadsOf g π o h n body) cutBound).toOption)
  let (faces, _) ← (nodePass env o (Arena.of π.main.ast rootCap tableBudget symbolTerms)).toOption
  let equal : Except Refusal (List Poly) := do
    gatedBy env o r.gate [(← argWord env faces x) + (← argWord env faces y)]
  let [root] ← equal.toOption | none
  let (arena, node) := pushPoly π.main.ast.arena root
  let ast := { arena, roots := π.main.ast.roots.set (o.roots + at_) node }
  pure ({ c with seats := .placed 0 o h body :: rest }, { π with main := { π.main with ast } })

/-- First entry group of a node of the main table whose op is the builtin
`name` with a constant or a node divisor, as `constant` asks. -/
def divisionGroup (g : Graph) (b : Certificate.Body) (names : List String) (constant : Bool) :
    Option (ℕ × Certificate.Roots) :=
  (groups b).find? fun (_, r) =>
    match r.kind, r.demand, r.gate with
    | .entry, .node m, .always =>
      match (g.tables.head?).bind (·.nodes[m]?) with
      | some node =>
        let named : Bool := match node.op with
          | .prim name => names.any (·.toList == name)
          | _ => false
        let divisor : Option Graph.Arg := node.args[1]?
        named && (divisor matches some (.const _)) == constant
      | none => false
    | _, _, _ => false

/-- Control bit of the first selector a group of the table other than a pin reads,
shifted one row. A pin's selector only restricts, and the checker holds no pin to rows. -/
def misgated (t : Hekate.Table) (b : Certificate.Body) : Option Hekate.Table := do
  let s ← b.roots.findSome? fun r => match r.kind, r.gate with
    | .pin, _ => none
    | _, .bit s => some s
    | _, _ => none
  let (_, bit) ← b.gates.find? (·.1 == s)
  let f ← t.fixed.find? (·.col == bit)
  let moved ← shifted f.shape
  let fixed := t.fixed.map fun (x : FixedColumn) =>
    if x.col == bit then ({ x with shape := moved } : FixedColumn) else x
  pure { t with fixed }

/-- Control bit of the first selector a group of the main table other than a pin
reads, where it is a cadence emitting once a stride and a class of passes needing
the group holds more than one, its emit on that class's last pass dropped.
The cut then sets that pass in a class of its own and checks the gate there, where
a check of its former class on its first pass alone would miss the departure. -/
def late (g : Graph) (c : Certificate) (π : Program) (cutBound : ℕ) :
    Option (Certificate × Program) := do
  let .placed 0 o h b :: _ := c.seats | none
  let t ← g.tables[0]?
  let cx := Context.of g
  let base := Check.base g 0
  let n ← numVars h.height
  let env := Env.of cx 0 t base b
    (← (passClasses cx 0 t base b (seatReadsOf g π o h n b) cutBound).toOption)
  let (bit, shorter) ← b.roots.findSome? fun r => do
    let .bit s := r.gate | none
    guard (r.kind != .pin)
    let (_, bit) ← b.gates.find? (·.1 == s)
    let f ← π.main.fixed.find? (·.col == bit)
    let .cadence stride count origin values := f.shape | none
    let [off] := indicatorOffsets values | none
    let (_, last) ← ((neededClasses env b r).toOption.getD []).find? fun (row, last) => row < last
    guard (origin + off ≤ last ∧ (last - origin - off) % stride = 0)
    let i := (last - origin - off) / stride
    guard (i < count)
    pure (bit, FixedShape.segments [⟨stride, i, origin, values⟩,
      ⟨stride, count - i - 1, origin + stride * (i + 1), values⟩])
  let fixed := π.main.fixed.map fun (x : FixedColumn) =>
    if x.col == bit then ({ x with shape := shorter } : FixedColumn) else x
  pure (c, { π with main := { π.main with fixed } })

/-- Root of the table's first pin replaced by zero. -/
def unpinned (t : Hekate.Table) (b : Certificate.Body) : Option Hekate.Table := do
  let (at_, _) ← (groups b).find? fun (_, r) => r.kind == .pin
  zeroRoot t at_

/-- Shape pinned on the selector of the main table's first bus endpoint that emits, and that no
gate reads where `free`, replaced by `change` of it, a bounded indicator still fitting the table's
height, as `endpointShape` takes. A gate's control bit is held to its rows before endpoints are. -/
def reselected (c : Certificate) (π : Program) (free : Bool)
    (change : FixedShape → Option FixedShape) : Option Program := do
  let .placed 0 _ h b :: _ := c.seats | none
  let n ← numVars h.height
  let (col, f) ← π.main.buses.findSome? fun (_, spec) => do
    let col ← spec.selector
    guard (!free || !b.gates.any (·.2 == col))
    let f ← π.main.fixed.find? (·.col == col)
    guard (0 < emitCount (emitSegments f.shape))
    pure (col, f)
  let moved ← change f.shape
  guard (OrderedShape n moved)
  let fixed := π.main.fixed.map fun (x : FixedColumn) =>
    if x.col == col then ({ x with shape := moved } : FixedColumn) else x
  pure { π with main := { π.main with fixed } }

/-- First key slot of the program's first bus endpoint dropped. -/
def unkeyed (π : Program) : Option Program := do
  let tables := π.main :: π.chiplets
  let (k, (t, (bus, spec))) ← (tables.zipIdx.findSome? fun (t, k) =>
    (t.buses.head?).map fun e => (k, (t, e)))
  let (_ :: sources) := spec.sources | none
  let cut : Hekate.Table := { t with buses := (bus, { spec with sources }) :: t.buses.drop 1 }
  if k == 0 then some { π with main := cut }
  else some { π with chiplets := π.chiplets.set (k - 1) cut }

/-- Two public slots of the table, of different values, swapped. -/
def swapped (t : Hekate.Table) : Option Hekate.Table := do
  let slots := t.boundaries.zipIdx.filterMap fun (bc, i) =>
    match bc.target with
    | .publicInput j => some (i, j)
    | .constant _ => none
  let (i, a) ← slots.head?
  let (k, b) ← slots.find? fun (_, j) => j != a
  let first ← t.boundaries[i]?
  let other ← t.boundaries[k]?
  let boundaries := (t.boundaries.set i { first with target := .publicInput b }).set k
    { other with target := .publicInput a }
  pure { t with boundaries }

/-- First nonzero constant of the table's arena changed. -/
def bumped (t : Hekate.Table) : Option Hekate.Table := do
  let (k, v) ← t.ast.arena.toList.zipIdx.findSome? fun (e, k) => match e with
    | .const v => if Coords.toNat v != 0 then some (k, v) else none
    | _ => none
  let arena := t.ast.arena.set! k (ConstraintExpr.const (v + 1))
  pure { t with ast := { t.ast with arena } }

/-- First root of the first native's table replaced by zero, one bit of a round left free. -/
def freed (c : Certificate) (π : Program) : Option Program := do
  let p ← c.seats.findSome? fun
    | .native p _ _ => some p
    | _ => none
  guard (p != 0)
  let cut ← (π.chiplets[p - 1]?).bind (zeroRoot · 0)
  pure { π with chiplets := π.chiplets.set (p - 1) cut }

/-- Root `back` from the end of the entry group `divisionGroup` finds, replaced by
zero. In a `Quotient` group, 1 back holds `r < y` and 0 back a quotient of all ones
at `y = 0`, the two roots the division forgery of hkc's witness test breaks. In
a `QuotientBy` group, 0 back holds `r < d`, the root the scaled forgery breaks. -/
def undivided (g : Graph) (t : Hekate.Table) (b : Certificate.Body) (constant : Bool) (back : ℕ) :
    Option Hekate.Table := do
  let (at_, r) ← divisionGroup g b ["quot", "rem", "mod"] constant
  guard (back < r.count)
  zeroRoot t (at_ + r.count - 1 - back)

/-- Table's first virtual word column made one step wider, a type its expander does not give. -/
def widened (t : Hekate.Table) : Option Hekate.Table := do
  let (k, wider) ← t.virtualLayout.zipIdx.findSome? fun (ty, k) =>
    match ty with
    | .b8 => some (k, ColumnType.b16)
    | .b16 => some (k, .b32)
    | .b32 => some (k, .b64)
    | .b64 => some (k, .b128)
    | _ => none
  pure { t with virtualLayout := t.virtualLayout.set k wider }

/-- Table's first fixed column made periodic over one value with a period of `2 ^ 40`,
where hekate's model asks a periodic shape for one value on each row of its period. -/
def inflated (t : Hekate.Table) : Option Hekate.Table := do
  let f ← t.fixed.head?
  pure { t with fixed := t.fixed.set 0 { f with shape := .periodic (2 ^ 40) [1] } }

/-- Table's first expander entry counting `2 ^ 40` columns, past any virtual layout. -/
def stretched (t : Hekate.Table) : Option Hekate.Table := do
  let x ← t.expander
  let e ← x.entries.head?
  let kind : EntryKind := match e.kind with
    | .expandBits _ storage => .expandBits (2 ^ 40) storage
    | .passThrough _ storage => .passThrough (2 ^ 40) storage
    | .controlBits _ => .controlBits (2 ^ 40)
  pure { t with expander := some { x with entries := x.entries.set 0 { e with kind := kind } } }

/-- Each mutant of the program, with its name: none where it has no site. -/
def mutants (g : Graph) (c : Certificate) (π : Program) : List (String × Option Program) :=
  let main : Hekate.Table := π.main
  let body : Option Certificate.Body := match c.seats.head? with
    | some (.placed _ _ _ b) => some b
    | _ => none
  let onMain (t : Option Hekate.Table) : Option Program := t.map fun t => { π with main := t }
  let divided (constant : Bool) (back : ℕ) :=
    onMain (body.bind fun b => undivided g main b constant back)
  let emits (s : FixedShape) : List CadenceSegment := emitSegments s
  [("root", onMain (zeroRoot main 0)), ("gate", onMain (body.bind (misgated main))),
    ("pin", onMain (body.bind (unpinned main))), ("key", unkeyed π),
    ("misemit", reselected c π true shifted),
    ("overcount", reselected c π false fun s =>
      (extended s).filter fun s' => emitCount (emits s') != emitCount (emits s)),
    ("unrisen", reselected c π false fun s =>
      (doubled s).filter fun s' => !Sound.emitsAbove none (emits s')),
    ("public", onMain (swapped main)), ("constant", onMain (bumped main)),
    ("native", freed c π), ("bound", divided false 1), ("ones", divided false 0),
    ("scaled", divided true 0), ("virtual", onMain (widened main)),
    ("swollen", onMain (swollen main)), ("deep", onMain (deep main)),
    ("inflated", onMain (inflated main)), ("stretched", onMain (stretched main))]

/-- Seconds an instance's checks may take where `--seconds` names no other count. -/
def budgetSeconds : ℕ := 300

/-- Phrases naming the check each mutant breaks, worded as that check
words its refusal, one of which the mutant's refusal must hold. -/
def expected : String → List String
  | "root" | "pin" | "constant" | "bound" | "ones" | "scaled" => ["is not what G demands:"]
  | "gate" => ["leaves off", "copies leave"]
  | "late" => ["leaves off"]
  | "key" => ["keys other slots"]
  | "misemit" => ["does not emit on row"]
  | "overcount" => ["times where G's run needs"]
  | "unrisen" | "inflated" => ["does not admit its height"]
  | "public" => ["its public slots are not"]
  | "native" => ["its roots are not the native's"]
  | "virtual" | "stretched" => ["virtual layout"]
  | "outside" => ["is no value of its type"]
  | "wide" => ["no lowering on its types"]
  | "broad" => ["nor a tower element"]
  | "idle" | "silent" | "guarded-stripped" | "selected-stripped" =>
    ["or the call it is a result of, does not mark"]
  | "cut" => ["in some of which its tape streams it nothing"]
  | "listed" => ["elements it streams"]
  | "overlap" => ["two of its streams read tape slot"]
  | "repeated" => ["two of its inputs read tape slot"]
  | "stalled" => ["on each of its"]
  | "covered" => ["which a stream of it reads"]
  | "adrift" => ["another loop than its own"]
  | "again" => ["calls itself"]
  | "astray" => ["'s guard runs on a column of a loop it is not in"]
  | "skipped" => ["is read live on a pass its loop does not run"]
  | "evicted" => ["live outside the column's loop"]
  | "drifted" => ["kept in no column, is read on row"]
  | "drifting" => ["kept in no column, drifts off its own row"]
  | "spanned" | "edged" => ["rows its checks read"]
  | "dropped" | "deferred" | "cleared" | "faded" => ["leaves what it holds on the node's own row"]
  | "overhung" => ["fixed column of G it reads is another block's"]
  | "stacked" => ["reads may take more classes over the blocks"]
  | "worded" => ["neither fixed nor views"]
  | "raised" => ["its publishes run on"]
  | "copied" => ["copies may take more classes over the blocks"]
  | "pinned" => ["may fall into more classes than the checker's"]
  | "unmarked" => ["leave its value off row"]
  | "overflowed" => ["mark a value past its limbs"]
  | "miscounted" => ["bit columns where its value has"]
  | "unviewed" => ["neither fixed nor views"]
  | "unvalued" => ["leaves its value off row"]
  | "unbitten" => ["leaves bit"]
  | "stranded" => ["which lies past its block"]
  | "overstepped" => ["whose next row is past its block"]
  | "squeezed" => ["which may take more classes over the blocks"]
  | "clipped" => ["may cut a box of G's emits into more pieces"]
  | "spilled" => ["is read live on row"]
  | "unfixed" => ["its seat does not fix"]
  | "pathless" => ["takes its iteration"]
  | "twice" => ["as two states"]
  | "returns" => ["returns results"]
  | "short" => ["faces its operands do not have"]
  | "loose" => ["held at zero by no roots"]
  | "equated" => ["no `=` it alone reads"]
  | "unrun" => ["where G's run runs the circuit's body once"]
  | "tight" => ["is read live on row", "is live on row", "where a copy's next row",
      "fixed column of G it reads is another block's", "which lies past its block",
      "whose next row is past its block"]
  | "overrun" => ["record gives its run"]
  | "renumbered" => ["reads a selector C does not place"]
  | "lifted" => ["before its own row"]
  | "swollen" | "crowded" => [": the program's root"]
  | "cramped" => ["faces hold"]
  | "spent" => ["brings G's side"]
  | "narrowed" => ["builds a polynomial"]
  | "pinched" => ["cut may take more pieces than the checker's"]
  | "deep" => ["within the checker's"]
  | _ => []

/-- Prints the outcome of mutant or case `name`, which the checks must
refuse in the words `expected` gives it, and gives whether they did. -/
def printRefusal (name : String) (outcome : Except Refusal Unit) : IO Bool :=
  match outcome with
  | .error r =>
    if (expected name).any fun phrase => (r.text.splitOn phrase).length > 1 then do
      IO.println s!"[:refused :{name} \"{r.text}\"]"
      return true
    else do
      IO.println s!"[:misplaced :{name} \"{r.text}\"]"
      return false
  | .ok () => do
    IO.println s!"[:accepted :{name}]"
    return false

/-- Main table's seats checked as `Heka.Check.program` checks them under bound
`cutBound`, on the arena `within` takes of its AST in place of the checker's. -/
def mainWithin (g : Graph) (π : Program) (c : Certificate) (cutBound : ℕ)
    (within : ConstraintAst GF256 → Arena) : Except Refusal Unit := do
  let cx := Context.of g
  let t := π.main
  let seats := seated cx.graph c 0
  let ends : List Certificate.Offsets :=
    (seats.drop 1).map (·.offsets) ++
      [⟨t.virtualLayout.length, t.ast.roots.length, t.fixed.length, t.boundaries.length,
        t.buses.length⟩]
  let ar := within t.ast
  for (s, next) in seats.zip ends do
    let _ ← checkSeat cx π.numPublicInputs 0 t ar s next cutBound

/-- First node of the main table whose lowering builds a polynomial, lowered under
a cap one term below the most terms that lowering builds, which `nodeFaces` must
refuse before it builds anything, none where no lowering of the table builds one. -/
def narrowed (g : Graph) (π : Program) (c : Certificate) (cutBound : ℕ) :
    Option (Unit → Except Refusal Unit) := do
  let .placed 0 o h b :: _ := c.seats | none
  let t ← g.tables[0]?
  let cx := Context.of g
  let base := Check.base g 0
  let n ← numVars h.height
  let env := Env.of cx 0 t base b
    (← (passClasses cx 0 t base b (seatReadsOf g π o h n b) cutBound).toOption)
  let (faces, _) ← (nodePass env o (Arena.of π.main.ast rootCap tableBudget symbolTerms)).toOption
  let lowered (cap k : ℕ) (node : Graph.Node) := nodeFaces env o cap (faces.extract 0 k) node k
  let built (r : Refusal) : Option ℕ :=
    (((r.text.splitOn "a polynomial of ")[1]?).bind (·.splitOn " " |>.head?)).bind (·.toNat?)
  let (k, node, terms) ← t.nodes.zipIdx.findSome? fun (node, k) =>
    match lowered 0 k node with
    | .error r => (built r).map (k, node, ·)
    | .ok _ => none
  pure fun _ => (lowered (terms - 1) k node).map fun _ => ()

/-- Main table's seats checked with each loop's cut held to a piece below the most classes a loop
of its first seat takes, which the checker must refuse, none where that seat has no loop. -/
def pinched (g : Graph) (π : Program) (c : Certificate) (cutBound : ℕ) :
    Option (Unit → Except Refusal Unit) := do
  let .placed 0 o h b :: _ := c.seats | none
  let t ← g.tables[0]?
  let n ← numVars h.height
  let lcs ← (passClasses (Context.of g) 0 t (Check.base g 0) b (seatReadsOf g π o h n b)
    cutBound).toOption
  let most := (lcs.toList.map (·.classes.length)).foldl max 0
  guard (0 < most)
  pure fun _ => mainWithin g π c (most - 1) (Arena.of · rootCap tableBudget symbolTerms)

/-- Main table's seats checked under a bound of no pieces, where the table holds no loop,
a group of roots other than a pin or a copy under a selector, whose blocks `gated` must
refuse to cut, and no copies under a selector, which `carried` would refuse first. -/
def squeezed (g : Graph) (π : Program) (c : Certificate) : Option (Unit → Except Refusal Unit) := do
  let .placed 0 _ _ b :: _ := c.seats | none
  let t ← g.tables[0]?
  guard (t.loops.isEmpty &&
    b.roots.any (fun r => r.kind != .pin && r.kind != .copy && r.gate matches .bit _) &&
    !b.roots.any fun r => r.kind == .copy && r.gate matches .bit _)
  pure fun _ => mainWithin g π c 0 (Arena.of · rootCap tableBudget symbolTerms)

/-- Main table's seats checked under a bound of no pieces, where the table holds no loop, a call
and no group of roots but pins under a selector, whose emits the checker must refuse to cut. -/
def clipped (g : Graph) (π : Program) (c : Certificate) : Option (Unit → Except Refusal Unit) := do
  let .placed 0 _ _ b :: _ := c.seats | none
  let t ← g.tables[0]?
  guard (t.loops.isEmpty && !t.calls.isEmpty &&
    !b.roots.any fun r => r.kind != .pin && r.gate matches .bit _)
  pure fun _ => mainWithin g π c 0 (Arena.of · rootCap tableBudget symbolTerms)

/-- Every mutant and bound run of an accepted instance by name, checked under bound
`cutBound`, with the checker's verdict on it, `none` where the instance has no site for it. -/
def checked (g : Graph) (π : Program) (c : Certificate) (cutBound : ℕ) :
    List (String × Option (Unit → Except Refusal Unit)) :=
  (mutants g c π).map (fun (name, m) =>
      (name, m.map fun m (_ : Unit) => Check.check g m c cutBound)) ++
    [("crowded", some fun (_ : Unit) => mainWithin g π c cutBound fun ast =>
        { Arena.of ast rootCap 0 symbolTerms with budget := tableBudget }),
      ("cramped", some fun (_ : Unit) =>
        mainWithin g π c cutBound (Arena.of · 0 tableBudget symbolTerms)),
      ("spent", some fun (_ : Unit) => mainWithin g π c cutBound fun ast =>
        { Arena.of ast rootCap tableBudget symbolTerms with budget := 0 }),
      ("narrowed", narrowed g π c cutBound), ("pinched", pinched g π c cutBound),
      ("squeezed", squeezed g π c), ("clipped", clipped g π c)] ++
    ([("outside", outside g), ("wide", wide g), ("broad", broad g), ("idle", idle g),
      ("cut", cut g), ("overlap", overlap g), ("repeated", repeated g), ("stalled", stalled g),
      ("covered", covered g), ("adrift", adrift g), ("again", again g),
      ("silent", silent g), ("astray", astray g), ("evicted", evicted g), ("skipped", skipped g),
      ("pathless", pathless g), ("twice", twice g), ("returns", returns g)].map
        fun (name, m) => (name, m.map fun m (_ : Unit) => Check.check m π c cutBound)) ++
    ([("short", short c π), ("loose", loose c π), ("equated", equated g c π cutBound),
      ("late", late g c π cutBound), ("drifted", drifted g c π cutBound),
      ("unrun", unrun c π), ("tight", tight c π), ("overrun", overrun c π),
      ("renumbered", renumbered c π), ("lifted", lifted g c π), ("worded", worded c π)].map
        fun (name, m) => (name, m.map fun (c', π') (_ : Unit) => Check.check g π' c' cutBound))

/-- Run on the instance whose files share the path `path`, giving the names of its mutants
and of those with a site, `none` where a check fails or the checks outlast `seconds`. -/
def runInstance (path : String) (seconds : ℕ) :
    IO (Option (List String × List String)) := do
  let start ← IO.monoMsNow
  let overdue (next : String) : IO Bool := do
    if (← IO.monoMsNow) - start < seconds * 1000 then
      return false
    IO.eprintln s!"heka-mutants: {path}: the checks passed their budget of {seconds} s before \
      {next}"
    return true
  let read : IO (ByteArray × ByteArray × ByteArray) := do
    return (← IO.FS.readBinFile s!"{path}.stage", ← IO.FS.readBinFile s!"{path}.preimage",
      ← IO.FS.readBinFile s!"{path}.certificate")
  match ← EIO.toBaseIO read with
  | .error e =>
    IO.eprintln s!"heka-mutants: {e}"
    return none
  | .ok (text, bytes, record) =>
    match verdict text bytes record with
    | .accepted g _ π c =>
      let cutBound := text.size + bytes.size + record.size
      let mut sited := #[]
      let mut failed := false
      for (name, outcome) in checked g π c cutBound do
        if ← overdue name then return none
        match outcome with
        | none => IO.println s!"[:none :{name}]"
        | some check =>
          sited := sited.push name
          if !(← printRefusal name (check ())) then failed := true
      if ← overdue "phases" then return none
      match Check.check (unphased g) π c cutBound with
      | .ok () => IO.println "[:accepted :phases]"
      | .error r =>
        IO.println s!"[:refused :phases \"{r.text}\"]"
        failed := true
      return if failed then none else some ((checked g π c cutBound).map (·.1), sited.toList)
    | .refused r =>
      IO.eprintln s!"heka-mutants: {path}: the instance itself is refused: {r.text}"
      return none
    | _ =>
      IO.eprintln s!"heka-mutants: {path}: an input does not decode or project"
      return none

/-- Span of every record of the cases built by hand, which no check reads. -/
def caseSpan : Graph.Span := ⟨0, 0, 0⟩

/-- Word node of a case computing `op` from nodes `args`. -/
def caseNode (op : Graph.Op) (args : List ℕ) : Graph.Node :=
  ⟨op, .word 32, .witness, args.map .node, caseSpan, ⟨.secret, none, caseSpan⟩⟩

/-- Loop of a case over nodes `nodes` inside loop `parent`, on every row, in `runs` runs
of `trip` rows and an exit row each, with one path and no states. -/
def caseLoop (nodes : ℕ × ℕ) (parent : Option ℕ) (trip runs : ℕ) : Graph.Loop :=
  ⟨nodes, parent, .every, trip, runs, caseSpan, [], [⟨.every, []⟩], []⟩

/-- Column of loop `O` marking its even passes. -/
def evenPasses : Graph.Column := ⟨.word 1, 0, .cadence 2 4 0 [1, 0]⟩

/-- Column of loop `T` marking its exits on the even passes of `O`. -/
def evenExits : Graph.Column := ⟨.word 1, 1, .sparse [2, 8, 14, 20] [1, 1, 1, 1]⟩

/-- G of a case with columns `columns` and one table of nodes `nodes` in loops `loops`, under
guards `guards` and streaming tapes `tapes`, whose one effect of kind `kind` takes node `node`
on the rows `selector` marks of loop `owner`, or at table top where `owner` is `none`. -/
def caseGraph (columns : List Graph.Column) (nodes : List Graph.Node) (loops : List Graph.Loop)
    (guards : List (ℕ × Graph.Rows)) (tapes : List (ℕ × Graph.Tape)) (kind : Graph.EffectKind)
    (node : ℕ) (owner : Option ℕ) (selector : Graph.Rows) : Graph :=
  ⟨[], [], columns, [],
    [⟨"cases".toList, .args, false, none, nodes, loops, [],
      [⟨kind, [.node node], owner, selector, nodes.length, caseSpan, none⟩], guards, tapes,
      []⟩]⟩

/-- C's records of a case's table, with its loops `loops`, node `k` on row
`rows[k]` of its scope's pass and the faces `faces` of the nodes it commits. -/
def caseBody (loops : List Certificate.Loop) (rows : List ℕ) (faces : List Certificate.Place) :
    Certificate.Body :=
  ⟨loops, [], rows, faces, [], [], [], [], [], [], [], [], []⟩

/-- Records of loops `O`, `T` and `T2` of the liveness cases, `O` from row 1 in
passes of 5 rows, `T` on the first 3 rows of each pass and `T2` on the last row. -/
def nestedLoops : List Certificate.Loop := [⟨0, 1, 5, 40⟩, ⟨1, 0, 1, 3⟩, ⟨2, 4, 1, 1⟩]

/-- Case whose node `Y` of loop `T` adds the input to itself where `evenPasses` marks, read
by `X` of loop `O` at the exit of `T`, which `P` of loop `T2` reads for the assertion. -/
def guardedCase : Graph × Certificate.Body :=
  (caseGraph [evenPasses]
    [caseNode (.input 0) [], caseNode (.prim "+%".toList) [0, 0],
      caseNode (.prim "+%".toList) [1, 0], caseNode (.prim "+%".toList) [2, 0]]
    [caseLoop (1, 3) none 7 1, caseLoop (1, 1) (some 0) 2 8, caseLoop (3, 1) (some 0) 0 8]
    [(1, .marked 0)] [] .assert 3 (some 2) (.marked 0),
    caseBody nestedLoops [0, 0, 3, 0] [])

/-- Case whose node `Y` of loop `T` runs on the exits `evenExits` marks, as an arm of the select
`S` of `T` that `X` of loop `O` reads, and `P` of loop `T2` reads `X` for the assertion. -/
def selectedCase : Graph × Certificate.Body :=
  (caseGraph [evenPasses, evenExits]
    [caseNode (.input 0) [], caseNode (.prim "+%".toList) [0, 0], caseNode .select [0, 1, 0],
      caseNode (.prim "+%".toList) [2, 0], caseNode (.prim "+%".toList) [3, 0]]
    [caseLoop (1, 4) none 7 1, caseLoop (1, 2) (some 0) 2 8, caseLoop (4, 1) (some 0) 0 8]
    [(1, .marked 1)] [] .assert 4 (some 2) (.marked 0),
    caseBody nestedLoops [0, 0, 0, 3, 0] [])

/-- Bound on each cut in the cases, far past the pieces they take, where a case names no other. -/
def caseBound : ℕ := 1 <<< 16

/-- Case built by hand for the checks of one seat, G and C's records of its one table, with
the fixed columns its seat pins in Π, Π's layout of its columns, the rows of each block, where
`none` takes the most rows its records reach, the blocks the table runs and each cut's bound. -/
structure SeatCase where
  graph : Graph
  body : Certificate.Body
  pins : List FixedColumn := []
  layout : List ColumnType := []
  block : Option ℕ := none
  blocks : ℕ := 1
  bound : ℕ := caseBound

/-- Tape of a case's stream, one slot on each of the `count` iterations of its loop. -/
def caseTape (count : ℕ) : Graph.Tape := ⟨0, 0, 1, count⟩

/-- Case whose node `P` of loop `T` reads the stream `X` of loop `O`, which C commits, three rows
past the one row of each pass of `T` and beyond the rows the checks of a pass of `O` read. -/
def spannedCase : SeatCase :=
  { graph := caseGraph [] [caseNode .stream [], caseNode (.prim "+%".toList) [0, 0]]
      [caseLoop (0, 2) none 1 1, caseLoop (1, 1) (some 0) 0 2] [] [(0, caseTape 2)] .assert 1
      (some 1) .every
    body := caseBody [⟨0, 0, 1, 2⟩, ⟨1, 0, 1, 1⟩] [0, 4] [⟨0, some 0, 1, 32⟩] }

/-- Column of loop `T` of the drifting case marking its
passes between the first and the exit of each run. -/
def middlePasses : Graph.Column := ⟨.word 1, 1, .segments [(1, 2), (5, 2)] [1, 1]⟩

/-- Case whose node `P` of loop `T` reads the stream `X` of loop `O`,
which C keeps in no column, on the passes `middlePasses` marks, on
the row of `X` on the first of them and a row later on the last. -/
def driftingCase : SeatCase :=
  { graph := caseGraph [middlePasses] [caseNode .stream [], caseNode (.prim "+%".toList) [0, 0]]
      [caseLoop (0, 2) none 1 1, caseLoop (1, 1) (some 0) 3 2] [] [(0, caseTape 2)] .assert 1
      (some 1) (.marked 0)
    body := caseBody [⟨0, 0, 4, 8⟩, ⟨1, 0, 1, 4⟩] [1, 0] [] }

/-- Case whose stream `S` of loop `O` holds one element and is read on both passes of `O`. -/
def listedCase : SeatCase :=
  { graph := caseGraph [] [caseNode (.input 0) [], caseNode .stream [0]]
      [caseLoop (1, 1) none 1 1] [] [] .assert 1 (some 0) .every
    body := caseBody [⟨0, 0, 1, 2⟩] [0, 0] [] }

/-- Case whose stream `X` of loop `O` is published on every pass of `O`,
which runs the most iterations a block of hekate's largest table holds. -/
def raisedCase : SeatCase :=
  let passes := 2 ^ maxTableVars
  { graph := caseGraph [] [caseNode .stream []] [caseLoop (0, 1) none (passes - 1) 1] []
      [(0, caseTape passes)] .publish 0 (some 0) .every
    body := caseBody [⟨0, 0, 1, passes⟩] [0] [] }

/-- Fixed column of a case's seat, periodic over `2 ^ 17` rows, past the cases' bound. -/
def widePeriod (col : ℕ) : FixedColumn := ⟨col, .periodic (2 ^ 17) (List.replicate (2 ^ 17) 1)⟩

/-- Case whose input, which C commits, its table's top reads two rows on through copies
under a selector whose control bit holds `widePeriod`, over as many blocks of three rows. -/
def copiedCase : SeatCase :=
  { graph := caseGraph [] [caseNode (.input 0) [], caseNode (.prim "+%".toList) [0, 0]] [] [] []
      .assert 1 none .every
    body := { caseBody [] [0, 2] [⟨0, some 0, 1, 32⟩] with
      roots := [⟨.copy, .node 0, .bit 0, 1⟩], gates := [(0, 40)] }
    pins := [widePeriod 40]
    blocks := 2 ^ 17 }

/-- Case whose node of its table's top that nothing reads sits two rows past
its block of three, where its group of roots under a selector is needed. -/
def strandedCase : SeatCase :=
  { graph := caseGraph [] [caseNode (.input 0) [], caseNode (.prim "+%".toList) [0, 0]] [] [] []
      .assert 0 none .every
    body := { caseBody [] [0, 4] [] with
      roots := [⟨.entry, .node 1, .bit 0, 1⟩], gates := [(0, 40)] }
    pins := [⟨40, .sparse []⟩]
    block := some 3 }

/-- Column of loop `O` of the overstepped case marking its first pass. -/
def firstPass : Graph.Column := ⟨.word 1, 0, .sparse [0] [1]⟩

/-- Case whose loop `O` carries its state `S` from its first pass to its exit in a block
of one row, the transition's next row past the block, `S` read on the first pass alone. -/
def oversteppedCase : SeatCase :=
  { graph := caseGraph [firstPass] [caseNode .state []]
      [⟨(0, 1), none, .every, 1, 1, caseSpan, [⟨0, .const 0⟩], [⟨.every, [.node 0]⟩], []⟩] [] []
      .assert 0 (some 0) (.marked 0)
    body := { caseBody [⟨0, 0, 1, 2⟩] [0] [] with
      roots := [⟨.transition, .step 0 0, .always, 1⟩] }
    block := some 1 }

/-- Column of loop `O` of the values cases, its value on each of the loop's two passes. -/
def passValues : Graph.Column := ⟨.word 32, 0, .dense [1, 2]⟩

/-- G of the values cases, whose node `V` of loop `O` reads `passValues` on both passes. -/
def valuesGraph : Graph :=
  caseGraph [passValues] [caseNode (.column 0) []] [caseLoop (0, 1) none 1 1] [] [] .assert 0
    (some 0) .every

/-- C's records of the values cases, `O` on rows 1 and 2 of a block
of three, placing `passValues` by `columns` and by `hots`. -/
def valuesBody (columns : List Certificate.Place) (hots : List Certificate.Hot) :
    Certificate.Body :=
  { caseBody [⟨0, 1, 1, 2⟩] [0] [] with columns, hots }

/-- One-hot bits of `passValues` from column 40, one for each of its values. -/
def passHots : Certificate.Hot := ⟨0, 40, [(1, 0), (2, 0)]⟩

/-- Values case whose one-hot bits hold `widePeriod`, over as many blocks. -/
def pinnedCase : SeatCase :=
  { graph := valuesGraph
    body := valuesBody [] [passHots]
    pins := [widePeriod 40, widePeriod 41]
    blocks := 2 ^ 17 }

/-- Values case whose one-hot bits are zero on every row. -/
def unmarkedCase : SeatCase :=
  { graph := valuesGraph
    body := valuesBody [] [passHots]
    pins := [⟨40, .sparse []⟩, ⟨41, .sparse []⟩] }

/-- Values case whose seat pins the first of the one-hot bits alone, as a C may leave
the bits of a hot past its clock's offsets out of the columns its records fix. -/
def unfixedCase : SeatCase := { unmarkedCase with pins := [⟨40, .sparse []⟩] }

/-- Values case placing `passValues` with a word column holding its values, in
blocks of two rows, which the column's read on its second pass, row 2, lies past. -/
def spilledCase : SeatCase :=
  { graph := valuesGraph
    body := valuesBody [⟨0, some 40, 41, 0⟩] []
    pins := [⟨40, .sparse [(1, 1), (2, Coords.ofNat 2)]⟩]
    block := some 2 }

/-- Values case whose one-hot bits mark a value of three limbs. -/
def overflowedCase : SeatCase :=
  { graph := valuesGraph
    body := valuesBody [] [⟨0, 40, [(2 ^ 128, 0), (2, 0)]⟩] }

/-- Values case placing `passValues` with a word column and 5 bit columns. -/
def miscountedCase : SeatCase :=
  { graph := valuesGraph
    body := valuesBody [⟨0, some 40, 41, 5⟩] [] }

/-- Values case placing `passValues` with 32 bit columns beside a word column that
Π lays out as a bit, neither fixed nor read off the word through the expander. -/
def unviewedCase : SeatCase :=
  { graph := valuesGraph
    body := valuesBody [⟨0, some 40, 41, 32⟩] []
    layout := List.replicate 40 .b32 ++ [.bit] }

/-- Values case placing `passValues` with a word column that is zero on every row. -/
def unvaluedCase : SeatCase :=
  { graph := valuesGraph
    body := valuesBody [⟨0, some 40, 41, 0⟩] []
    pins := [⟨40, .sparse []⟩] }

/-- Values case placing `passValues` with a word column holding its
values and 32 bit columns of its own that are zero on every row. -/
def unbittenCase : SeatCase :=
  { graph := valuesGraph
    body := valuesBody [⟨0, some 40, 41, 32⟩] []
    pins := ⟨40, .sparse [(1, 1), (2, Coords.ofNat 2)]⟩ ::
      (List.range 32).map fun k => ⟨41 + k, .sparse []⟩ }

/-- Case the checks must accept, whose node `V` of loop `O` reads `passValues` on
the first row of both passes and whose node `P` reads `V` on the second, a row past it. C
places `passValues` with a word column that holds each value on both rows of its pass. -/
def steadyCase : SeatCase :=
  { graph := caseGraph [passValues]
      [caseNode (.column 0) [], caseNode (.prim "+%".toList) [0, 0]] [caseLoop (0, 2) none 1 1] []
      [] .assert 1 (some 0) .every
    body := { caseBody [⟨0, 0, 2, 4⟩] [0, 1] [] with columns := [⟨0, some 40, 41, 0⟩] }
    pins := [⟨40, .dense ([1, 1, 2, 2].map Coords.ofNat)⟩] }

/-- Steady case whose word column holds each value on the first row of its pass alone. -/
def droppedCase : SeatCase :=
  { steadyCase with pins := [⟨40, .sparse [(0, 1), (2, Coords.ofNat 2)]⟩] }

/-- Steady case over two blocks, whose word column drops its
first value on the second row of the second block alone. -/
def deferredCase : SeatCase :=
  { steadyCase with
    blocks := 2
    pins := [⟨40, .dense ([1, 1, 2, 2, 1, 0, 2, 2].map Coords.ofNat)⟩] }

/-- Steady case placing `passValues` with 32 bit columns of its own beside the word column,
whose lowest bit column holds the first value's bit on the first row of its pass alone. -/
def clearedCase : SeatCase :=
  { steadyCase with
    body := { steadyCase.body with columns := [⟨0, some 40, 41, 32⟩] }
    pins := ⟨40, .dense ([1, 1, 2, 2].map Coords.ofNat)⟩ :: ⟨41, .sparse [(0, 1)]⟩ ::
      ⟨42, .sparse [(2, 1), (3, 1)]⟩ :: (List.range 30).map fun k => ⟨43 + k, .sparse []⟩ }

/-- Steady case placing `passValues` by its one-hot bits,
the first of which is set on the first row of its pass alone. -/
def fadedCase : SeatCase :=
  { steadyCase with
    body := { steadyCase.body with columns := [], hots := [passHots] }
    pins := [⟨40, .sparse [(0, 1)]⟩, ⟨41, .sparse [(2, 1), (3, 1)]⟩] }

/-- Steady case in blocks of three rows, which the read
of `V` on its second pass, row 3, lies past. -/
def overhungCase : SeatCase := { steadyCase with block := some 3 }

/-- Steady case over eight blocks under a bound of 24. The cut of
the blocks on the row of `V` may make 16 breaks, which fits, and the cut
of that row and the row `P` reads `V` on may make 32, which does not. -/
def stackedCase : SeatCase :=
  { steadyCase with
    blocks := 8
    pins := [⟨40, .dense ((List.replicate 8 [1, 1, 2, 2]).flatten.map Coords.ofNat)⟩]
    bound := 24 }

/-- Case whose node `P` of loop `T` reads `V` of loop `O`, which reads `passValues`, three rows
past the first of each pass of `O`, the first row the checks of a pass of `O` do not read. -/
def edgedCase : SeatCase :=
  { graph := caseGraph [passValues]
      [caseNode (.column 0) [], caseNode (.prim "+%".toList) [0, 0]]
      [caseLoop (0, 2) none 1 1, caseLoop (1, 1) (some 0) 0 2] [] [] .assert 1 (some 1) .every
    body := { caseBody [⟨0, 0, 1, 2⟩, ⟨1, 0, 1, 1⟩] [0, 3] [] with
      columns := [⟨0, some 40, 41, 0⟩] }
    pins := [⟨40, .dense ([1, 2].map Coords.ofNat)⟩] }

/-- Liveness of the one table of `g` from records `b`, its loops cut by `passClasses`, or, where
`stripped`, by `loopClasses` on scopes holding no run conditions of the loops inside a loop. -/
def caseLiveness (g : Graph) (b : Certificate.Body) (stripped : Bool) : Except Refusal Unit := do
  let cx := Context.of g
  let some table := g.tables.head? | throw (.graph "the case holds no table")
  let base : Base := ⟨0, 0, 0, 0⟩
  let lcs ← if stripped then
      let sc := { Scopes.of table base b with inside := #[], conditioned := #[] }
      (table.loops.zip b.loops).zipIdx.foldlM (init := #[]) fun lcs ((L, l), k) => do
        pure (lcs.push (← loopClasses cx 0 table base sc [] caseBound #[] lcs L l k))
    else passClasses cx 0 table base b [] caseBound
  discard <| classLiveness (Env.of cx 0 table base b lcs)

/-- Checks of the one table of case `c` that read of Π only the columns its seat
pins, in its blocks, its cuts, liveness, fixed columns' values, copies, rows in
the block and gated groups, then its boundaries in a table of Π holding no boundary. -/
def caseChecks (c : SeatCase) : Except Refusal Unit := do
  let cx := Context.of c.graph
  let some table := c.graph.tables.head? | throw (.graph "the case holds no table")
  let base : Base := ⟨0, 0, 0, 0⟩
  let b := c.body
  let block := c.block.getD (((b.loops.map fun (l : Certificate.Loop) => l.start + l.rows) ++
    b.rows.map (· + 1)).foldl max 1)
  let n := Nat.log2 (2 * (block * c.blocks) - 1)
  let h : Certificate.Height := ⟨block, c.blocks, 2 ^ n⟩
  let fixed := fixedRows c.pins h n
  let env := Env.of cx 0 table base b (← passClasses cx 0 table base b fixed c.bound)
  let cl ← classLiveness env
  let origin : Certificate.Offsets := ⟨0, 0, 0, 0, 0⟩
  let t : Table := ⟨c.layout, c.layout, none, { arena := #[], roots := [] }, [], c.pins, []⟩
  valuesClasses env cl t origin h n b fixed c.bound
  copiesClasses env cl t origin h n b fixed c.bound
  inBlockClasses env cl h
  gated env origin h n b fixed c.bound
  boundaries env cl t origin origin 0 b []

/-- Each liveness case accepted and refused in the words `expected` gives it once its cuts are
made without the run conditions of the loops inside a loop, the steady case accepted, each other
case refused in its words, all within `seconds`, printed as the mutants are, `false` on a miss. -/
def runCases (seconds : ℕ) : IO Bool := do
  let start ← IO.monoMsNow
  let mut held := true
  for (name, (g, b)) in [("guarded", guardedCase), ("selected", selectedCase)] do
    match caseLiveness g b false with
    | .ok () => IO.println s!"[:accepted :{name}]"
    | .error r =>
      IO.println s!"[:refused :{name} \"{r.text}\"]"
      held := false
    held := (← printRefusal s!"{name}-stripped" (caseLiveness g b true)) && held
  match caseChecks steadyCase with
  | .ok () => IO.println "[:accepted :steady]"
  | .error r =>
    IO.println s!"[:refused :steady \"{r.text}\"]"
    held := false
  for (name, c) in [("spanned", spannedCase), ("drifting", driftingCase), ("listed", listedCase),
      ("raised", raisedCase), ("copied", copiedCase), ("pinned", pinnedCase),
      ("unmarked", unmarkedCase), ("overflowed", overflowedCase), ("miscounted", miscountedCase),
      ("unviewed", unviewedCase), ("unvalued", unvaluedCase), ("unbitten", unbittenCase),
      ("stranded", strandedCase), ("overstepped", oversteppedCase), ("spilled", spilledCase),
      ("unfixed", unfixedCase), ("dropped", droppedCase), ("deferred", deferredCase),
      ("cleared", clearedCase), ("faded", fadedCase), ("overhung", overhungCase),
      ("stacked", stackedCase), ("edged", edgedCase)] do
    held := (← printRefusal name (caseChecks c)) && held
  if seconds * 1000 ≤ (← IO.monoMsNow) - start then
    IO.eprintln s!"heka-mutants: the cases built by hand passed their budget of {seconds} s"
    held := false
  return held

/-- Run on every instance named, failing on any mutant that none of them has a site for. -/
def main (args : List String) : IO UInt32 := do
  let parsed : Option (ℕ × List String) :=
    match args with
    | "--seconds" :: n :: rest => n.toNat?.map (·, rest)
    | rest => some (budgetSeconds, rest)
  let some (seconds, paths) := parsed
    | IO.eprintln "heka-mutants: --seconds takes a count of seconds"
      return 2
  if paths.isEmpty then
    IO.eprintln "usage: heka-mutants [--seconds SECONDS] INSTANCE..."
    return 2
  let mut names : List String := []
  let mut sited : List String := []
  let mut failed := !(← runCases seconds)
  for path in paths do
    match ← runInstance path seconds with
    | some (all, here) =>
      names := all
      sited := sited ++ here
    | none => failed := true
  for name in names.filter (!sited.contains ·) do
    IO.eprintln s!"heka-mutants: mutant {name} has no site in any instance"
    failed := true
  return if failed then 1 else 0
