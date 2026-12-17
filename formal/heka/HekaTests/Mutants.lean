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
bytes, since the preimage's laws make the two the same. Four runs keep the instance and
tighten one of the checker's bounds instead, Π's budget, G's budget or the cap to no terms
(`mainWithin`) or one lowering's cap to a term below what it builds (`narrowed`), and each
must be refused in that bound's words. G with every node marked fixed (`phases`) must be
accepted, because G's run reads no phase and the checker may not read one either.

`heka-mutants [--seconds SECONDS] INSTANCE...` names each instance by the path its stage, preimage
and certificate share without their extensions, and requires heka-check to accept the instance
before changing it. A mutant the instance has no site for is reported as none. The run fails with
exit code 1 on an accepted or misplaced mutant, on a mutant no instance has a site for, and on
an instance whose checks pass their budget of five minutes, or of the seconds `--seconds` names.

A run that passes has seen every check refuse, in its own words, a change made for
it to a real instance, and the checker accept the one change that breaks nothing within its bounds.
-/

@[expose] public section

open Statement Hekate Heka Heka.Check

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

/-- The main table's first committed face with a word and bits and no `packed` roots, its top bit
column a zero column instead, which Π fixes to zero: a face of fewer bits than its value, the
main table its only seat. -/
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
  let fixed := π.main.fixed ++ [{ col := o.columns + top, shape := .dense [] }]
  pure ({ c with seats := .placed 0 o h body :: rest }, { π with main := { π.main with fixed } })

/-- The main table's seat run in no block, every check of its rows left nothing to hold. -/
def unrun (c : Certificate) (π : Program) : Option (Certificate × Program) := do
  let .placed 0 o h b :: rest := c.seats | none
  pure ({ c with seats := .placed 0 o { h with blocks := 0 } b :: rest }, π)

/-- The main table's seat run in blocks of one row, every row past its first outside the block. -/
def tight (c : Certificate) (π : Program) : Option (Certificate × Program) := do
  let .placed 0 o h b :: rest := c.seats | none
  guard (1 < h.block)
  pure ({ c with seats := .placed 0 o { h with block := 1 } b :: rest }, π)

/-- The main table's first state of its first loop that carries one moved off the loop's first
row, the main table's nodes counted from G's first. -/
def lifted (g : Graph) (c : Certificate) (π : Program) : Option (Certificate × Program) := do
  let .placed 0 o h b :: rest := c.seats | none
  let t ← g.tables[0]?
  let st ← t.loops.findSome? (·.states.head?)
  guard (st.node < b.rows.length)
  pure ({ c with seats := .placed 0 o h { b with rows := b.rows.set st.node 1 } :: rest }, π)

/-- A shape moved one row on. -/
def shifted : FixedShape → Option FixedShape
  | .cadence stride count origin values => some (.cadence stride count (origin + 1) values)
  | .sparse entries => some (.sparse (entries.map fun (r, v) => (r + 1, v)))
  | .segments (s :: rest) => some (.segments ({ s with origin := s.origin + 1 } :: rest))
  | .periodic period (v :: vs) => some (.periodic period (vs ++ [v]))
  | .dense (v :: vs) => some (.dense (vs ++ [v]))
  | _ => none

/-- The roots of the main table's seat in groups, each with its first root and its record. -/
def groups (b : Certificate.Body) : List (ℕ × Certificate.Roots) :=
  (b.roots.foldl (init := (([] : List (ℕ × Certificate.Roots)), 0)) fun (gs, at_) r =>
    (gs ++ [(at_, r)], at_ + r.count)).1

/-- The main table's first `tail` group dropped from C and its roots from Π, the tail's bits held
at zero by nothing, the main table its only seat. -/
def loose (c : Certificate) (π : Program) : Option (Certificate × Program) := do
  let .placed 0 o h b :: rest := c.seats | none
  guard (rest.all fun s => !(s matches .placed 0 ..))
  let (at_, r) ← (groups b).find? fun (_, r) => r.kind == .tail
  let body := { b with roots := b.roots.erase r }
  let kept := π.main.ast.roots.take at_ ++ π.main.ast.roots.drop (at_ + r.count)
  let ast := { π.main.ast with roots := kept }
  pure ({ c with seats := .placed 0 o h body :: rest }, { π with main := { π.main with ast } })

/-- The main table's first `:assert` group for an assertion of a builtin of two operands other
than `=`, made a `:assert=` group, its root in Π the two operands' words summed under its gate:
it holds them equal where G asserts the builtin. -/
def equated (g : Graph) (c : Certificate) (π : Program) : Option (Certificate × Program) := do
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
  let env := Env.of cx 0 t base body (← (iterations cx 0 t base body).toOption)
  let (faces, _) ← (nodePass env o (Arena.of π.main.ast rootCap tableBudget symbolTerms)).toOption
  let equal : Except Refusal (List Poly) := do
    gatedBy env o r.gate [(← argWord env faces x) + (← argWord env faces y)]
  let [root] ← equal.toOption | none
  let (arena, node) := pushPoly π.main.ast.arena root
  let ast := { arena, roots := π.main.ast.roots.set (o.roots + at_) node }
  pure ({ c with seats := .placed 0 o h body :: rest }, { π with main := { π.main with ast } })

/-- The first entry group of a node of the main table whose op is the builtin `name` with a
constant or a node divisor, as `constant` asks. -/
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

/-- The control bit of the first selector a group of the table other than a pin reads,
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

/-- The root of the table's first pin replaced by zero. -/
def unpinned (t : Hekate.Table) (b : Certificate.Body) : Option Hekate.Table := do
  let (at_, _) ← (groups b).find? fun (_, r) => r.kind == .pin
  zeroRoot t at_

/-- The first key slot of the program's first bus endpoint dropped. -/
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

/-- The first nonzero constant of the table's arena changed. -/
def bumped (t : Hekate.Table) : Option Hekate.Table := do
  let (k, v) ← t.ast.arena.toList.zipIdx.findSome? fun (e, k) => match e with
    | .const v => if Coords.toNat v != 0 then some (k, v) else none
    | _ => none
  let arena := t.ast.arena.set! k (ConstraintExpr.const (v + 1))
  pure { t with ast := { t.ast with arena } }

/-- The first root of the first native's table replaced by zero, one bit of a round left free. -/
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

/-- The table's first virtual column of a word type made one step wider, a type its expander does not give. -/
def widened (t : Hekate.Table) : Option Hekate.Table := do
  let (k, wider) ← t.virtualLayout.zipIdx.findSome? fun (ty, k) =>
    match ty with
    | .b8 => some (k, ColumnType.b16)
    | .b16 => some (k, .b32)
    | .b32 => some (k, .b64)
    | .b64 => some (k, .b128)
    | _ => none
  pure { t with virtualLayout := t.virtualLayout.set k wider }

/-- Each mutant of the program, with its name: none where it has no site. -/
def mutants (g : Graph) (c : Certificate) (π : Program) : List (String × Option Program) :=
  let main : Hekate.Table := π.main
  let body : Option Certificate.Body := match c.seats.head? with
    | some (.placed _ _ _ b) => some b
    | _ => none
  let onMain (t : Option Hekate.Table) : Option Program := t.map fun t => { π with main := t }
  let divided (constant : Bool) (back : ℕ) :=
    onMain (body.bind fun b => undivided g main b constant back)
  [("root", onMain (zeroRoot main 0)), ("gate", onMain (body.bind (misgated main))),
    ("pin", onMain (body.bind (unpinned main))), ("key", unkeyed π),
    ("public", onMain (swapped main)), ("constant", onMain (bumped main)),
    ("native", freed c π), ("bound", divided false 1), ("ones", divided false 0),
    ("scaled", divided true 0), ("virtual", onMain (widened main)),
    ("swollen", onMain (swollen main)), ("deep", onMain (deep main))]

/-- The seconds an instance's checks may take where
`--seconds` names no other count. -/
def budgetSeconds : ℕ := 300

/-- The phrases a refusal of each mutant names its place by:
the check the mutant breaks, worded as that check words it. -/
def expected : String → List String
  | "root" | "pin" | "constant" | "bound" | "ones" | "scaled" => ["is not what G demands"]
  | "gate" => ["leaves off", "copies leave"]
  | "key" => ["keys other slots"]
  | "public" => ["public slots"]
  | "native" => ["not the native's"]
  | "virtual" => ["virtual layout"]
  | "outside" => ["no value of its type"]
  | "wide" => ["no lowering on its types"]
  | "broad" => ["nor a tower element"]
  | "idle" | "silent" => ["read live in a frame"]
  | "cut" => ["streams it nothing"]
  | "adrift" => ["another loop than its own"]
  | "again" => ["calls itself"]
  | "pathless" => ["no path of loop"]
  | "twice" => ["as two states"]
  | "returns" => ["returns results"]
  | "short" => ["faces its operands do not have"]
  | "loose" => ["held at zero by no roots"]
  | "equated" => ["no `=` it alone reads"]
  | "unrun" => ["where G's run runs the circuit's body once"]
  | "tight" => ["past its block"]
  | "lifted" => ["before its own row"]
  | "swollen" | "crowded" => ["past the checker's bounds"]
  | "cramped" => ["faces hold"]
  | "spent" => ["brings G's side"]
  | "narrowed" => ["builds a polynomial"]
  | "deep" => ["within the checker's"]
  | _ => []

/-- The main table's seats checked as `Heka.Check.program` checks
them, on the arena `within` takes of its AST in place of the checker's. -/
def mainWithin (g : Graph) (π : Program) (c : Certificate)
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
    let _ ← checkSeat cx π.numPublicInputs 0 t ar s next

/-- The first node of the main table whose lowering builds a polynomial, lowered under
a cap one term below the most terms that lowering builds: `nodeFaces` must refuse
it before it builds anything, none where no lowering of the table builds one. -/
def narrowed (g : Graph) (π : Program) (c : Certificate) : Option (Unit → Except Refusal Unit) := do
  let .placed 0 o _ b :: _ := c.seats | none
  let t ← g.tables[0]?
  let cx := Context.of g
  let base := Check.base g 0
  let env := Env.of cx 0 t base b (← (iterations cx 0 t base b).toOption)
  let (faces, _) ← (nodePass env o (Arena.of π.main.ast rootCap tableBudget symbolTerms)).toOption
  let lowered (cap k : ℕ) (node : Graph.Node) := nodeFaces env o cap (faces.extract 0 k) node k
  let built (r : Refusal) : Option ℕ :=
    (((r.text.splitOn "a polynomial of ")[1]?).bind (·.splitOn " " |>.head?)).bind (·.toNat?)
  let (k, node, terms) ← t.nodes.zipIdx.findSome? fun (node, k) =>
    match lowered 0 k node with
    | .error r => (built r).map (k, node, ·)
    | .ok _ => none
  pure fun _ => (lowered (terms - 1) k node).map fun _ => ()

/-- Every mutant and bound run of an accepted instance by name, with
the checker's verdict on it, `none` where the instance has no site for it. -/
def checked (g : Graph) (π : Program) (c : Certificate) :
    List (String × Option (Unit → Except Refusal Unit)) :=
  (mutants g c π).map (fun (name, m) => (name, m.map fun m (_ : Unit) => Check.check g m c)) ++
    [("crowded", some fun (_ : Unit) => mainWithin g π c fun ast =>
        { Arena.of ast rootCap 0 symbolTerms with budget := tableBudget }),
      ("cramped", some fun (_ : Unit) => mainWithin g π c (Arena.of · 0 tableBudget symbolTerms)),
      ("spent", some fun (_ : Unit) => mainWithin g π c fun ast =>
        { Arena.of ast rootCap tableBudget symbolTerms with budget := 0 }),
      ("narrowed", narrowed g π c)] ++
    ([("outside", outside g), ("wide", wide g), ("broad", broad g), ("idle", idle g),
      ("cut", cut g), ("adrift", adrift g), ("again", again g), ("silent", silent g),
      ("pathless", pathless g), ("twice", twice g), ("returns", returns g)].map
        fun (name, m) => (name, m.map fun m (_ : Unit) => Check.check m π c)) ++
    ([("short", short c π), ("loose", loose c π), ("equated", equated g c π),
      ("unrun", unrun c π), ("tight", tight c π), ("lifted", lifted g c π)].map
        fun (name, m) => (name, m.map fun (c', π') (_ : Unit) => Check.check g π' c'))

/-- The run on the instance whose files share the path
`path`: the names of its mutants and of those with a site,
`none` where a check fails or the checks outlast `seconds`. -/
def runInstance (path : String) (seconds : ℕ) :
    IO (Option (List String × List String)) := do
  let start ← IO.monoMsNow
  let late (next : String) : IO Bool := do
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
      let mut sited := #[]
      let mut failed := false
      for (name, outcome) in checked g π c do
        if ← late name then return none
        match outcome with
        | none => IO.println s!"[:none :{name}]"
        | some check =>
          sited := sited.push name
          match check () with
          | .error r =>
            if (expected name).any fun phrase => (r.text.splitOn phrase).length > 1 then
              IO.println s!"[:refused :{name} \"{r.text}\"]"
            else
              IO.println s!"[:misplaced :{name} \"{r.text}\"]"
              failed := true
          | .ok () =>
            IO.println s!"[:accepted :{name}]"
            failed := true
      if ← late "phases" then return none
      match Check.check (unphased g) π c with
      | .ok () => IO.println "[:accepted :phases]"
      | .error r =>
        IO.println s!"[:refused :phases \"{r.text}\"]"
        failed := true
      return if failed then none else some ((checked g π c).map (·.1), sited.toList)
    | .refused r =>
      IO.eprintln s!"heka-mutants: {path}: the instance itself is refused: {r.text}"
      return none
    | _ =>
      IO.eprintln s!"heka-mutants: {path}: an input does not decode or project"
      return none

/-- The run on every instance named, failing on any mutant
that none of them has a site for. -/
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
  let mut failed := false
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
