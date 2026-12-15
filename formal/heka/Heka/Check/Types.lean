-- SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
-- SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
-- SPDX-License-Identifier: MIT OR Apache-2.0

module

public import Heka.Check.Native

/-!
# The checker: G's typing

G's run reads each value as a type and has none where the value is not of it: a constant outside
its type (`Value.ofConstant`), a static integer past the type it is read at (`Operand.typed`), a
node's value read as another type (`argOf`), a fixed column's value outside its type (`column`).
It also has none for a node nothing writes: a placeholder, a state no loop carries, a call's
result no call returns, an item of a tape a table function's `bind` never lays. None reaching an
effect, a call or a table's results refuses the run, and a builtin refuses operands of the wrong
types outright. The checker's templates read the constants' numbers and the operands' faces
whatever their types, and would hold a trace G's run refuses on every input.

The checker therefore holds G to the run's typing before anything else (`types`), and every later
check takes it: each read is of the type its reader takes it at, from a node the run writes.

- Every constant of G is a value of its type, and every fixed column's values fit its type.
- Every node is of a type whose values the trace holds: a word of 1 to 64 bits, as Heka's words
  are, or a tower element. An integer type the check left open has no value in G's run.
- Every builtin and select has a lowering on its types (`entryOf`), and every selector and guard
  reads a column of bits.
- Each stream's, gather's and commit's items are of the node's type, a node reading a fixed column
  has the column's type, and only the main table streams its tape.
- The main table returns nothing: no caller takes its results, and G's run refuses where one has
  no value.
- Each loop's states are distinct nodes that carry state, each started at a value of its type and
  passed one by every path.
- An assertion reads one bit, a publish reads nodes alone, the cells the boundaries bind, and no
  effect reads a static integer.
- Each call's results are nodes that keep a returned value, every such node one call's. A call to
  a native passes and takes the native's words; a call to a table function passes each of its
  inputs, in slot order, a value of that input's type, and takes its results as its result
  nodes' types.
- No record reads a placeholder or a recurrence's mark.
-/

@[expose] public section

namespace Heka.Check

open Statement Hekate

/-- Whether G's run reads `a` as a value of type `ty` (`argOf`): a node of that type, a constant
of it, or a static integer that fits it. -/
def readsAs (cx : Context) (ty : Graph.Scalar) : Graph.Arg → Bool
  | .node m => (cx.nodes[m]?.map (·.ty == ty)).getD false
  | .const c =>
    match cx.consts[c]? with
    | some (.int n) => (Graph.Value.ofNumber ty n).isSome
    | some k => ((Graph.Value.ofConstant k).map (·.scalar == ty)).getD false
    | none => false

/-- Whether `a` is a node G's run writes no value to: a placeholder or a recurrence's mark. -/
def valueless (cx : Context) : Graph.Arg → Bool
  | .node m => (cx.nodes[m]?.map fun n => n.op matches .placeholder | .recurred).getD false
  | .const _ => false

/-- Whether `a` is a static integer, which G's run passes no effect. -/
def isInt (cx : Context) : Graph.Arg → Bool
  | .node _ => false
  | .const c => cx.consts[c]? matches some (.int _)

/-- Whether `rows` reads a column of bits, as `marks` reads a selector or a guard. -/
def bitRows (cx : Context) : Graph.Rows → Bool
  | .marked c => (cx.columns[c]?.map (·.ty == .word 1)).getD false
  | _ => true

/-- The numbers a fixed column's shape stores, zero on every other row. -/
def shapeValues : Graph.Shape → List ℕ
  | .cadence _ _ _ vs | .segments _ vs | .sparse _ vs | .dense vs => vs

/-- G holds to its run's typing: every constant a value of its type, every fixed column's values
inside its type, every builtin and select a lowering on its types, every other read of the type its
reader takes it at, every selector a bit, every state, result and tape item written by the run, and
no read of a node it writes nothing to. -/
def types (g : Graph) : Checked := do
  let cx := Context.of g
  for (k, i) in g.consts.zipIdx do
    match k with
    | .int _ => pure ()
    | k =>
      require ((match k with | .word w _ => decide (w ≤ 64) | _ => true) &&
          (Graph.Value.ofConstant k).isSome)
        (.graph s!"constant {i} is no value of its type")
  for (col, i) in g.columns.zipIdx do
    require (arithmetic col.ty && (Graph.Value.ofNumber col.ty 0).isSome &&
        (shapeValues col.shape).all fun v => (Graph.Value.ofNumber col.ty v).isSome)
      (.graph s!"fixed column {i} holds a value outside its type")
  for (t, i) in g.tables.zipIdx do
    let refuse := Refusal.record i
    let here := base g i
    let typeOf (m : ℕ) : Option Graph.Scalar := cx.nodes[m]?.map (·.ty)
    let readsAt (s : Option Graph.Scalar) (a : Graph.Arg) : Bool :=
      (s.map (readsAs cx · a)).getD false && !valueless cx a
    let carried := t.loops.flatMap fun L => L.states.map (·.node)
    let returned := t.calls.flatMap fun c => List.range' c.results.1 c.results.2
    require (t.tapes.isEmpty || i == 0)
      (refuse "it streams a tape, which G's run lays for the main table's inputs alone")
    require (t.results.isEmpty || i != 0)
      (refuse "it is the main table and returns results, which no caller takes and G's run \
        refuses where one has no value")
    for (node, k) in t.nodes.zipIdx do
      let m := here.nodes + k
      require (arithmetic node.ty)
        (refuse s!"node {m}'s type is neither a word of 1 to 64 bits nor a tower element")
      require (node.args.all fun a => !valueless cx a)
        (refuse s!"node {m} reads a node G's run writes no value to")
      require ((node.op matches .state) == carried.contains m)
        (refuse s!"node {m} carries state where no loop carries it, or a loop carries it as \
          another node")
      require ((node.op matches .returned _) == returned.contains m)
        (refuse s!"node {m} keeps a returned value where no call returns it, or a call returns \
          into another node")
      match node.op with
      | .prim _ | .select =>
        let some inputs := node.args.mapM (inputOf cx) |
          throw (refuse s!"node {m} reads an argument G does not hold")
        require (entryOf node.op node.ty inputs).isSome
          (refuse s!"node {m} has no lowering on its types")
      | .stream =>
        if !t.tapes.any (·.1 == m) then
          require (node.args.all (readsAs cx node.ty))
            (refuse s!"stream {m} streams an item of another type")
      | .gather =>
        require (match node.args with
            | _ :: items => items.all (readsAs cx node.ty)
            | [] => false)
          (refuse s!"gather {m} gathers an item of another type")
      | .commit =>
        require (match node.args with
            | [a] => readsAs cx node.ty a
            | _ => false)
          (refuse s!"commit {m} commits a value of another type")
      | .column c =>
        require ((cx.columns[c]?.map (·.ty == node.ty)).getD false)
          (refuse s!"node {m} reads fixed column {c} of another type")
      | _ => pure ()
    for (n, rows) in t.guards do
      require (bitRows cx rows) (refuse s!"node {n}'s guard reads no column of bits")
    for (L, l) in t.loops.zipIdx do
      let index := here.loops + l
      require (bitRows cx L.rows) (refuse s!"loop {index}'s rows read no column of bits")
      require (decide (L.states.map (·.node)).Nodup)
        (refuse s!"loop {index} carries one node as two states")
      for st in L.states do
        require (readsAt (typeOf st.node) st.start)
          (refuse s!"loop {index} starts state {st.node} at a value of another type")
      for (p, q) in L.paths.zipIdx do
        require (bitRows cx p.selector && p.next.length == L.states.length)
          (refuse s!"loop {index}'s path {q} reads no column of bits or passes another count of \
            states")
        for (st, a) in L.states.zip p.next do
          require (readsAt (typeOf st.node) a)
            (refuse s!"loop {index}'s path {q} passes state {st.node} a value of another type")
    for (e, k) in t.effects.zipIdx do
      let index := here.effects + k
      require (bitRows cx e.selector && e.args.all fun a => !isInt cx a && !valueless cx a)
        (refuse s!"effect {index} reads no column of bits, a static integer or a node G's run \
          writes no value to")
      if e.kind matches .assert then
        require (match e.args with
            | [a] => readsAs cx (.word 1) a
            | _ => false)
          (refuse s!"effect {index} asserts on no bit")
      if e.kind matches .publish then
        require (e.args.all (· matches .node _))
          (refuse s!"effect {index} makes a constant public, which no cell holds for a boundary")
    for (c, k) in t.calls.zipIdx do
      let index := here.calls + k
      let (first, count) := c.results
      let into := (List.range count).map fun j => typeOf (first + j)
      require (bitRows cx c.selector && c.args.all fun a => !valueless cx a)
        (refuse s!"call {index} reads no column of bits or a node G's run writes no value to")
      let some callee := g.tables[c.table]? | throw (refuse s!"call {index} calls no table of G")
      match callee.native with
      | some name =>
        let some n := nativeOf name |
          throw (refuse s!"call {index} calls a native the checker holds no model of")
        require (c.args.length == n.words && c.args.all (readsAs cx n.word) &&
            count == n.words && into.all (· == some n.word))
          (refuse s!"call {index} passes or takes other words than its native's")
      | none =>
        let inputs := inputsBySlot callee (base g c.table).nodes
        require (inputs.length == c.args.length &&
            (inputs.zip c.args).all fun (n, a) => readsAt (typeOf n) a)
          (refuse s!"call {index} passes its table's inputs another count or other types")
        require (callee.results.length == count &&
            (callee.results.zip into).all fun (a, s) => readsAt s a)
          (refuse s!"call {index} takes its table's results as other types")

end Heka.Check
