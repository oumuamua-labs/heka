-- SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
-- SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
-- SPDX-License-Identifier: MIT OR Apache-2.0

module

public import Hekate.Tower.Compute
public import Statement.Graph.Data
public import Statement.Keccak
public import Statement.Ops

/-!
# The run of G

What G computes, written from the language's documentation, the staging design and the meaning
hkc gives each record of `hkc::eval::stage::Staged`, not from hkc's evaluator.

## Values

A value is a word of a width, the bit at width 1, or an element of a tower level by its tower
coordinates. A builtin's meaning is `Statement.Ops`'s, chosen by the builtin's name and its
operands' kind (`prim`). On tower elements it is computed on coordinates: a sum is their
exclusive or, and a product and an inverse are `Hekate.Tower.Compute`'s, which `toNat_mul8` to
`toNat_mul256` and `toNat_inv8` to `toNat_inv256` prove the level's own. That keeps the run
executable. `as` reads a value's bits as the target type, widening within a kind and keeping the
width across kinds, as the documentation states it.

## Nodes

A table runs on a tape of its inputs, one slot per 128 bits (`layout`), and evaluates its nodes
in order. The run refuses inputs that are not values of the types G's main table reads them at,
an element whose coordinates leave its level among them. A node has no value off the rows its
guard marks, where an operand has none, or where its value is not of its type, and a guard that
reads a column of a loop the row is not in refuses the run. A builtin that refuses the operands it
has refuses the run, read or not, as its check refuses in the circuit; every other refusal comes
from a sink. Each hint takes the next of the run's choices, in the order the run reaches hints,
and refuses the run where that choice is not a value of the hint's type.

## Loops

A loop runs once at table top, or once on each row of its parent that its `rows` marks: its
states from their starts, then `trip` rows, each passing the states by the first path that marks
the row, then the exit row. Its rows count on from its earlier runs, for its columns and streams
alike. The nodes after a loop read each of its nodes at its exit row. Loops that start at one node,
the empty loops staging leaves of dead code among them, run in turn.

## Calls and effects

A call runs its table on the rows its selector marks, when the run reaches its first result, and
a native table answers by its meaning (`native`). An effect runs on the rows its selector marks,
once the nodes below it are evaluated. A call, an assertion and a publish refuse the run where an
operand has no value, an assertion also where its bit is 0, and a call where its table refuses or
leaves a result without a value.

## Publics

The public vector is the public inputs in slot order, then each published value in the order the
run reaches it.
-/

@[expose] public section

namespace Statement.Graph

open Hekate

/-- A tower level's width in bits. -/
def Tower.bits : Tower → ℕ
  | .gf8 => 8
  | .gf16 => 16
  | .gf32 => 32
  | .gf64 => 64
  | .gf128 => 128
  | .gf256 => 256

/-- The level's product on tower coordinates. -/
def Tower.mul : Tower → ℕ → ℕ → ℕ
  | .gf8 => mul8
  | .gf16 => mul16
  | .gf32 => mul32
  | .gf64 => mul64
  | .gf128 => mul128
  | .gf256 => mul256

/-- The level's inverse on the tower coordinates of a nonzero element. -/
def Tower.inv : Tower → ℕ → ℕ
  | .gf8 => inv8
  | .gf16 => inv16
  | .gf32 => inv32
  | .gf64 => inv64
  | .gf128 => inv128
  | .gf256 => inv256

/-- A value of G: a word of a width, the bit at width 1,
or an element of a tower level by its tower coordinates. -/
inductive Value where
  | word (width : ℕ) (bits : BitVec width)
  | field (tower : Tower) (coords : ℕ)

namespace Value

def scalar : Value → Scalar
  | word w _ => .word w
  | field t _ => .field t

/-- The value's bits as a number: a word's bits, an element's tower coordinates. -/
def number : Value → ℕ
  | word _ v => v.toNat
  | field _ c => c

def width : Value → ℕ
  | word w _ => w
  | field t _ => t.bits

/-- Whether the value is one its type holds: a word always,
a tower element where its coordinates fit its level. -/
def fits (v : Value) : Bool := v.number < 2 ^ v.width

def ofBool (b : Bool) : Value := word 1 (BitVec.ofBool b)

/-- The value of type `ty` whose bits read as `n`, where `n` fits the type. -/
def ofNumber : Scalar → ℕ → Option Value
  | .word w, n => if n < 2 ^ w then some (word w (BitVec.ofNat w n)) else none
  | .field t, n => if n < 2 ^ t.bits then some (field t n) else none
  | .int _, _ => none

/-- A constant as a value. A static integer is not one: it stands as an operand of its own. -/
def ofConstant : Constant → Option Value
  | .int _ => none
  | .bool b => some (ofBool b)
  | .word w v => ofNumber (.word w) v
  | .field t v => ofNumber (.field t) v

/-- The constant that spells the value, as G's text writes its constants. -/
def toConstant : Value → Constant
  | word 1 v => .bool (v.getLsbD 0)
  | word w v => .word w v.toNat
  | field t c => .field t c

/-- The slots the value takes in a tape: two for a gf256 element, one for any other. -/
def slots : Value → ℕ
  | field .gf256 _ => 2
  | _ => 1

end Value

/-- An operand of a builtin: a value, or a static integer such as a shift amount or a bound. -/
inductive Operand where
  | value (v : Value)
  | int (n : ℕ)

namespace Operand

/-- The operand as a word of width `w`: a word of that width, or a static integer that fits. -/
def word (w : ℕ) : Operand → Option (BitVec w)
  | value (.word w' v) => if h : w' = w then some (h ▸ v) else none
  | value (.field _ _) => none
  | int n => if n < 2 ^ w then some (BitVec.ofNat w n) else none

/-- The operand's coordinates as an element of level `t`:
one of that level, or a static integer that fits. -/
def element (t : Tower) : Operand → Option ℕ
  | value (.field t' c) => if t' = t then some c else none
  | value (.word _ _) => none
  | int n => if n < 2 ^ t.bits then some n else none

/-- The operand as a value of type `ty`: a value of that type, or a static integer that fits. -/
def typed (ty : Scalar) : Operand → Option Value
  | value v => if v.scalar = ty then some v else none
  | int n => Value.ofNumber ty n

end Operand

/-- The width of the first operand that is a word. -/
def wordWidth : List Operand → Option ℕ
  | [] => none
  | .value (.word w _) :: _ => some w
  | _ :: os => wordWidth os

/-- The level of the first operand that is a tower element. -/
def level : List Operand → Option Tower
  | [] => none
  | .value (.field t _) :: _ => some t
  | _ :: os => level os

def words1 (os : List Operand) (f : (w : ℕ) → BitVec w → Option Value) : Option Value :=
  match os with
  | [a] => do
    let w ← wordWidth os
    let x ← a.word w
    f w x
  | _ => none

def words2 (os : List Operand) (f : (w : ℕ) → BitVec w → BitVec w → Option Value) :
    Option Value :=
  match os with
  | [a, b] => do
    let w ← wordWidth os
    let x ← a.word w
    let y ← b.word w
    f w x y
  | _ => none

/-- A word and a static amount, as a shift or a rotation takes them. -/
def wordAmount (os : List Operand) (f : (w : ℕ) → BitVec w → ℕ → Option Value) :
    Option Value :=
  match os with
  | [a, .int n] => do
    let w ← wordWidth [a]
    let x ← a.word w
    f w x n
  | _ => none

def elements1 (os : List Operand) (f : Tower → ℕ → Option Value) :
    Option Value :=
  match os with
  | [a] => do
    let t ← level os
    let x ← a.element t
    f t x
  | _ => none

def elements2 (os : List Operand) (f : Tower → ℕ → ℕ → Option Value) :
    Option Value :=
  match os with
  | [a, b] => do
    let t ← level os
    let x ← a.element t
    let y ← b.element t
    f t x y
  | _ => none

/-- Whether `name` is one of `names`. -/
def named (name : List Char) (names : List String) : Bool := names.any (·.toList == name)

/-- A builtin on words, by name. -/
def wordPrim (name : List Char) (os : List Operand) : Option Value :=
  if named name ["+%"] then words2 os fun w x y => some (.word w (x + y))
  else if named name ["+", "inc"] then words2 os fun w x y => (addChecked x y).map (.word w)
  else if named name ["-%"] then
    if os.length = 1 then words1 os fun w x => some (.word w (0 - x))
    else words2 os fun w x y => some (.word w (x - y))
  else if named name ["-", "dec"] then
    if os.length = 1 then words1 os fun w x => (negChecked x).map (.word w)
    else words2 os fun w x y => (subChecked x y).map (.word w)
  else if named name ["*%"] then words2 os fun w x y => some (.word w (x * y))
  else if named name ["*"] then words2 os fun w x y => (mulChecked x y).map (.word w)
  else if named name ["quot"] then words2 os fun w x y => some (.word w (quot x y))
  else if named name ["rem", "mod"] then words2 os fun w x y => some (.word w (rem x y))
  else if named name ["<"] then words2 os fun _ x y => some (.ofBool (x.ult y))
  else if named name [">"] then words2 os fun _ x y => some (.ofBool (y.ult x))
  else if named name ["<="] then words2 os fun _ x y => some (.ofBool (x.ule y))
  else if named name [">="] then words2 os fun _ x y => some (.ofBool (y.ule x))
  else if named name ["max"] then words2 os fun w x y => some (.word w (wordMax x y))
  else if named name ["min"] then words2 os fun w x y => some (.word w (wordMin x y))
  else if named name ["="] then words2 os fun _ x y => some (.ofBool (decide (x = y)))
  else if named name ["and", "bit-and"] then words2 os fun w x y => some (.word w (x &&& y))
  else if named name ["or", "bit-or"] then words2 os fun w x y => some (.word w (x ||| y))
  else if named name ["xor", "bit-xor"] then words2 os fun w x y => some (.word w (x ^^^ y))
  else if named name ["not"] then words1 os fun w x => some (.word w (~~~x))
  else if named name ["shl", "bit-shift-left"] then
    wordAmount os fun w x n => some (.word w (x <<< n))
  else if named name ["shr", "bit-shift-right"] then
    wordAmount os fun w x n => some (.word w (x >>> n))
  else if named name ["rotl"] then wordAmount os fun w x n => some (.word w (x.rotateLeft n))
  else if named name ["rotr"] then wordAmount os fun w x n => some (.word w (x.rotateRight n))
  else none

/-- A builtin on tower elements by name, on coordinates.
In characteristic two a sum and a difference are both
the exclusive or; `/` and `inv` refuse zero; `sqrt`
squares `w − 1` times in a level of `w` bits, giving
x^(2^(w−1)) as `Statement.sqrt` defines it. -/
def fieldPrim (name : List Char) (os : List Operand) : Option Value :=
  if named name ["+", "+%", "inc", "xor", "bit-xor", "-", "-%", "dec"] then
    elements2 os fun t x y => some (.field t (x ^^^ y))
  else if named name ["*", "*%"] then elements2 os fun t x y => some (.field t (t.mul x y))
  else if named name ["/"] then
    elements2 os fun t x y => if y = 0 then none else some (.field t (t.mul x (t.inv y)))
  else if named name ["inv"] then
    elements1 os fun t x => if x = 0 then none else some (.field t (t.inv x))
  else if named name ["sqrt"] then
    elements1 os fun t x => some (.field t ((fun y => t.mul y y)^[t.bits - 1] x))
  else if named name ["="] then elements2 os fun _ x y => some (.ofBool (decide (x = y)))
  else none

/-- `bit`: bit `i` of a word, or coordinate `i` of a tower element, `i` inside the value. -/
def bitPrim (os : List Operand) : Option Value :=
  match os with
  | [.value v, .int i] => if i < v.width then some (.ofBool (v.number.testBit i)) else none
  | _ => none

/-- `slice`: bits `start` up to `stop` of the pieces laid end to end, the first lowest, read as
the node's type, which must be `stop − start` bits wide. -/
def slicePrim (ty : Scalar) (os : List Operand) : Option Value :=
  match os.drop (os.length - 2) with
  | [.int start, .int stop] => do
    let pieces ← (os.take (os.length - 2)).mapM fun o =>
      match o with
      | .value v => some v
      | .int _ => none
    if start < stop ∧ stop ≤ (pieces.map Value.width).sum then
      let bits := slice (pieces.map fun v => ⟨v.width, BitVec.ofNat v.width v.number⟩) start
        (stop - start)
      let v ← Value.ofNumber ty bits.toNat
      if v.width = stop - start then some v else none
    else none
  | _ => none

def sameKind : Value → Value → Bool
  | .word .., .word .. => true
  | .field .., .field .. => true
  | _, _ => false

/-- `as`: an integer as the type where it fits, a value widened within its kind, or its bits read
as a type of the other kind and the same width. -/
def asPrim (ty : Scalar) (os : List Operand) : Option Value :=
  match os with
  | [.int n] => Value.ofNumber ty n
  | [.value v] => do
    let r ← Value.ofNumber ty v.number
    if (sameKind v r ∧ v.width ≤ r.width) ∨ (!sameKind v r ∧ v.width = r.width) then some r
    else none
  | _ => none

/-- The value builtin `name` gives on operands `os` at node type `ty`, `none` where it refuses. -/
def prim (name : List Char) (ty : Scalar) (os : List Operand) : Option Value :=
  if name = "bit".toList then bitPrim os
  else if name = "slice".toList then slicePrim ty os
  else if name = "as".toList then asPrim ty os
  else
    match level os with
    | some _ => fieldPrim name os
    | none => wordPrim name os

/-- The value shape `s` holds on row `row` of its loop, zero on each row it gives none
(`heka_rt::shape::Shape`). -/
def Shape.read : Shape → ℕ → ℕ
  | .cadence stride count origin values, row =>
    if origin ≤ row ∧ 0 < stride ∧ (row - origin) / stride < count then
      values.getD ((row - origin) % stride) 0
    else 0
  | .segments runs values, row =>
    match ((runs.zip values).filter fun ((origin, _), _) => origin ≤ row).getLast? with
    | some ((origin, count), value) => if row - origin < count then value else 0
    | none => 0
  | .sparse rows values, row =>
    match (rows.zip values).find? (·.1 = row) with
    | some (_, value) => value
    | none => 0
  | .dense values, row => values.getD row 0

/-- The tape of `vs`, a table's inputs: each value at its first slot, and the second slot of a
gf256 element empty, as a table takes one slot per 128 bits (`hkc::eval::check::ops::input`). -/
def layout (vs : List Value) : List (Option Value) :=
  vs.flatMap fun v => some v :: List.replicate (v.slots - 1) none

/-- What native table `name` returns on `args`, `none` for a name the run gives no meaning. -/
def native (name : List Char) (args : List Operand) : Option (List Value) :=
  if name = "heka_std::keccak::F1600".toList then do
    let lanes ← args.mapM fun a =>
      match a.typed (.word 64) with
      | some (.word 64 b) => some b
      | _ => none
    if lanes.length = 25 then some ((Keccak.permute lanes).map (.word 64)) else none
  else none

/-- A table among G's, with the index of its first node and its first loop among G's. -/
structure Placed where
  table : Table
  node : ℕ
  loop : ℕ

/-- The type of G's node `n`, of table `p`. -/
def Placed.ty (p : Placed) (n : ℕ) : Option Scalar :=
  if p.node ≤ n then (p.table.nodes[n - p.node]?).map (·.ty) else none

/-- The tape table `p` reads when called on `args`: the `k`-th argument as the type of the table's
`k`-th input by slot, at that input's slot. -/
def Placed.bind (p : Placed) (args : List Operand) : Option (List (Option Value)) :=
  let inputs := (p.table.nodes.filterMap fun node =>
    match node.op with
    | .input slot => some (slot, node.ty)
    | _ => none).mergeSort fun a b => a.1 ≤ b.1
  if inputs.length = args.length then
    some ((inputs.zip args).foldl (fun tape ((slot, ty), a) => tape.set slot (a.typed ty))
      (List.replicate ((inputs.map (·.1 + 1)).foldl max 0) none))
  else none

/-- G's tables, each placed after the ones before it. -/
def placed (g : Graph) : Array Placed :=
  (g.tables.foldl (init := ((#[] : Array Placed), 0, 0)) fun (ps, node, loop) t =>
    (ps.push ⟨t, node, loop⟩, node + t.nodes.length, loop + t.loops.length)).1

def loopCount (tables : Array Placed) : ℕ := tables.foldl (fun n p => n + p.table.loops.length) 0

/-- What a run reads: G, its tables placed, and the table it runs with that table's tape. -/
structure Scope where
  graph : Graph
  tables : Array Placed
  table : Placed
  tape : List (Option Value)

/-- What a run holds: the values of its table's nodes, by index from the table's first node; the
runs each of G's loops started in the table; the values published so far; and the choices left
for hints. -/
structure Run where
  values : Array (Option Value)
  runs : Array ℕ
  publics : Array Value
  hints : List Value

namespace Run

def value (r : Run) (p : Placed) (n : ℕ) : Option Value :=
  if p.node ≤ n then (r.values[n - p.node]?).join else none

def write (r : Run) (p : Placed) (n : ℕ) (v : Option Value) : Run :=
  if p.node ≤ n then { r with values := r.values.setIfInBounds (n - p.node) v } else r

def clear (r : Run) (p : Placed) (n count : ℕ) : Run :=
  (List.range' n count).foldl (fun r m => r.write p m none) r

end Run

/-- The operand `a` names: a node's value in `r`, or one of G's constants. -/
def operand (consts : List Constant) (p : Placed) (r : Run) : Arg → Option Operand
  | .node i => (r.value p i).map .value
  | .const i =>
    consts[i]? >>= fun c =>
      match c with
      | .int n => some (.int n)
      | c => (Value.ofConstant c).map .value

/-- The value `a` names, `none` for a static integer. -/
def argValue (consts : List Constant) (p : Placed) (r : Run) (a : Arg) : Option Value :=
  match operand consts p r a with
  | some (.value v) => some v
  | _ => none

/-- The value `a` names as type `ty`: a node's value of that type, or a constant that fits. -/
def argOf (consts : List Constant) (p : Placed) (r : Run) (ty : Scalar) (a : Arg) :
    Option Value :=
  operand consts p r a >>= Operand.typed ty

/-- Fixed column `c` on the row its loop stands on in `inside`, the loops a run is in with their
rows, innermost first. -/
def column (g : Graph) (inside : List (ℕ × ℕ)) (c : ℕ) : Option Value := do
  let col ← g.columns[c]?
  let (_, row) ← inside.find? (·.1 = col.owner)
  Value.ofNumber col.ty (col.shape.read row)

/-- Whether `rows` marks the row `inside` stands on, `none` where it reads a column of a loop
`inside` does not hold. -/
def marks (g : Graph) (inside : List (ℕ × ℕ)) : Rows → Option Bool
  | .every => some true
  | .never => some false
  | .marked c => do
    match ← column g inside c with
    | .word 1 b => some (b.getLsbD 0)
    | _ => none

/-- What a node's operation gives on what the run holds: a value; nothing, where
an operand or a tape slot has none; or a refusal of the operands it has. -/
inductive Computed where
  | value (v : Value)
  | missing
  | refused

/-- What node `node`, G's `n`-th, computes on the row `inside` stands on. A builtin refuses where
it refuses the operands it has. A select reads its condition and the arm it picks, a stream the
item or tape slot of its iteration, and a gather the item its index names (`hkc::eval::term::Op`).
A hint, a state and a call's result are not computed here. -/
def compute (s : Scope) (inside : List (ℕ × ℕ)) (r : Run) (n : ℕ) (node : Node) : Computed :=
  let consts := s.graph.consts
  let value := argOf consts s.table r node.ty
  let found := fun (v : Option Value) =>
    match v with
    | some v => Computed.value v
    | none => .missing
  match node.op with
  | .prim name =>
    match node.args.mapM (operand consts s.table r) with
    | none => .missing
    | some os =>
      match prim name node.ty os with
      | some v => .value v
      | none => .refused
  | .input slot => found (s.tape[slot]?).join
  | .select =>
    found <|
      match node.args with
      | [c, a, b] => do
        match ← argOf consts s.table r (.word 1) c with
        | .word 1 bit => value (if bit.getLsbD 0 then a else b)
        | _ => none
      | _ => none
  | .stream =>
    found <| do
      let (_, k) ← inside.head?
      match s.table.table.tapes.find? (·.1 = n) with
      | some (_, tape) =>
        let slot : ℤ := (tape.base : ℤ) + tape.stride * ((k : ℤ) - tape.first)
        if tape.first ≤ k ∧ k < tape.first + tape.count ∧ 0 ≤ slot then
          (s.tape[slot.toNat]?).join
        else none
      | none => value (← node.args[k]?)
  | .gather =>
    found <|
      match node.args with
      | index :: items => do
        let i ←
          match ← operand consts s.table r index with
          | .value v => some v.number
          | .int m => some m
        value (← items[i]?)
      | [] => none
  | .commit =>
    found <|
      match node.args with
      | [a] => value a
      | _ => none
  | .column c => found (column s.graph inside c)
  | .placeholder | .recurred | .state | .hint | .returned _ => .missing

/-- Evaluates G's node `n`, of the run's table, on the row
`inside` stands on, `none` where its builtin refuses the
operands it has, where its guard reads a column of a loop
the row is not in, or where it is a hint and the next choice
is not a value of its type. It has no value off the rows its
guard marks, where an operand has none, or where its value is
not of its type. A hint takes the next choice, and a state
and a call's result keep what their loop and call wrote. -/
def nodeStep (s : Scope) (inside : List (ℕ × ℕ)) (r : Run) (n : ℕ) : Option Run :=
  match s.table.table.nodes[n - s.table.node]? with
  | none => some r
  | some node =>
    let reached :=
      match s.table.table.guards.find? (·.1 = n) with
      | some (_, rows) => marks s.graph inside rows
      | none => some true
    let typed := fun (v : Option Value) => v.filter (·.scalar == node.ty)
    match reached, node.op with
    | none, _ => none
    | some false, _ => some (r.write s.table n none)
    | some true, .hint =>
      match r.hints with
      | v :: rest =>
        if v.scalar == node.ty && v.fits then
          some { r.write s.table n (some v) with hints := rest }
        else none
      | [] => none
    | some true, .state | some true, .returned _ =>
      some (r.write s.table n (typed (r.value s.table n)))
    | some true, _ =>
      match compute s inside r n node with
      | .value v => some (r.write s.table n (typed (some v)))
      | .missing => some (r.write s.table n none)
      | .refused => none

/-- Runs effect `e` on the row `inside` stands on, where its selector marks it: an assertion
refuses unless its bit is 1, and a publish appends its values. -/
def runEffect (s : Scope) (inside : List (ℕ × ℕ)) (r : Run) (e : Effect) : Option Run := do
  if !(← marks s.graph inside e.selector) then return r
  let vs ← e.args.mapM (argValue s.graph.consts s.table r)
  match e.kind, vs with
  | .assert, [.word 1 b] => if b.getLsbD 0 then some r else none
  | .assert, _ => none
  | .publish, _ => some { r with publics := r.publics ++ vs.toArray }

/-- Runs call `c` on the row `inside` stands on through `call`, which runs its table on its
arguments, and writes each result into its result node as that node's type. They have no value
on a row its selector does not mark. -/
def runCall (s : Scope) (inside : List (ℕ × ℕ)) (c : Call)
    (call : List Operand → Run → Option (List Operand × Run)) (r : Run) : Option Run := do
  let (start, count) := c.results
  if !(← marks s.graph inside c.selector) then return r.clear s.table start count
  let args ← c.args.mapM (operand s.graph.consts s.table r)
  let (results, r) ← call args r
  if results.length = count then
    pure ((results.zipIdx start).foldl
      (fun r (o, n) => r.write s.table n (s.table.ty n >>= o.typed)) r)
  else none

/-- The first of `paths` whose selector marks the row `inside` stands on. -/
def firstPath (g : Graph) (inside : List (ℕ × ℕ)) : List Path → Option Path
  | [] => none
  | p :: ps => do if ← marks g inside p.selector then some p else firstPath g inside ps

/-- Runs loop `l`, the record `L`, once on the row `inside` stands on: its states from their
starts, then `trip` rows of `body`, each passing the states by the first path that marks it, then
the exit row. -/
def runLoop (s : Scope) (inside : List (ℕ × ℕ)) (l : ℕ) (L : Loop)
    (body : List (ℕ × ℕ) → Run → Option Run) (r : Run) : Option Run := do
  let state := fun (r : Run) (st : State) (a : Arg) =>
    s.table.ty st.node >>= fun ty => argOf s.graph.consts s.table r ty a
  let run := r.runs[l]?.getD 0
  let r := { r with runs := r.runs.setIfInBounds l (run + 1) }
  let starts := L.states.map fun st => state r st st.start
  let (r, _) ← (List.range (L.trip + 1)).foldlM (init := (r, starts)) fun (r, states) i => do
    let inside := (l, run * (L.trip + 1) + i) :: inside
    let r := (L.states.zip states).foldl (fun r (st, v) => r.write s.table st.node v) r
    let r ← body inside r
    if i < L.trip then
      let path ← firstPath s.graph inside L.paths
      if path.next.length = L.states.length then
        pure (r, (L.states.zip path.next).map fun (st, a) => state r st a)
      else none
    else pure (r, states)
  pure r

/-- Calls G's table `t` on `args` through `run`, which runs a table on its tape:
a native table answers by its meaning. -/
def callWith (tables : Array Placed) (t : ℕ) (args : List Operand)
    (run : Placed → List (Option Value) → Run → Option (List Operand × Run)) (r : Run) :
    Option (List Operand × Run) := do
  let p ← tables[t]?
  match p.table.native with
  | some name => pure ((← native name args).map .value, r)
  | none => run p (← p.bind args) r

mutual

/-- Runs table `p` of G on `tape` with `fuel` for the calls and loops it holds:
its results, and `r` with the publics and choices after it. -/
def runTable (fuel : ℕ) (g : Graph) (tables : Array Placed) (p : Placed)
    (tape : List (Option Value)) (r : Run) : Option (List Operand × Run) :=
  match fuel with
  | 0 => none
  | fuel + 1 => do
    let fresh : Run :=
      { r with
        values := Array.replicate p.table.nodes.length none
        runs := Array.replicate (loopCount tables) 0 }
    let done ← block fuel ⟨g, tables, p, tape⟩ [] none p.node (p.node + p.table.nodes.length)
      fresh
    let results ← p.table.results.mapM (operand g.consts p done)
    pure (results, { r with publics := done.publics, hints := done.hints })

/-- Evaluates nodes `lo` to `hi` of the run's table on the row `inside` stands on, in loop `owner`
or at table top: each call and effect `owner` holds once the run reaches it, each loop in `owner`
on the rows it runs on, and every other node in order. -/
def block (fuel : ℕ) (s : Scope) (inside : List (ℕ × ℕ)) (owner : Option ℕ) (lo hi : ℕ)
    (r : Run) : Option Run :=
  match fuel with
  | 0 => none
  | fuel + 1 => do
    let p := s.table
    let call := fun (c : Call) =>
      runCall s inside c (callWith s.tables c.table · (runTable fuel s.graph s.tables) ·)
    let loops := (p.table.loops.zipIdx p.loop).filter (·.1.parent == owner)
    let (r, effects, calls, _) ← (List.range' lo (hi - lo)).foldlM
        (init := (r, p.table.effects.filter (·.owner == owner),
          p.table.calls.filter (·.owner == owner), lo))
        fun (r, effects, calls, next) n => do
      let (due, calls) := calls.partition (·.results.1 ≤ n)
      let r ← due.foldlM (fun r c => call c r) r
      let (due, effects) := effects.partition (·.after ≤ n)
      let r ← due.foldlM (runEffect s inside) r
      if n < next then return (r, effects, calls, next)
      let here := loops.filter (·.1.nodes.1 = n)
      let r ← here.foldlM (init := r) fun r (L, l) => do
        if ← marks s.graph inside L.rows then
          runLoop s inside l L (fun inside => block fuel s inside (some l) n (n + L.nodes.2)) r
        else pure (r.clear p n L.nodes.2)
      let next := here.foldl (fun next (L, _) => max next (n + L.nodes.2)) n
      if next = n then pure ((← nodeStep s inside r n), effects, calls, n + 1)
      else pure (r, effects, calls, next)
    let r ← calls.foldlM (fun r c => call c r) r
    effects.foldlM (runEffect s inside) r

end

/-- Whether `tape` holds a value of its reader's type at
each slot table `p` reads: the slot of an input, and each
slot a tape stream reads in one of its iterations. -/
def tapeTyped (p : Placed) (tape : List (Option Value)) : Bool :=
  let holds := fun (ty : Scalar) (slot : ℕ) => (tape[slot]?).join.any (·.scalar == ty)
  p.table.nodes.all (fun node =>
      match node.op with
      | .input slot => holds node.ty slot
      | _ => true) &&
    p.table.tapes.all fun (n, tp) =>
      match p.table.nodes[n - p.node]? with
      | some node =>
        (List.range tp.count).all fun j =>
          let slot : ℤ := (tp.base : ℤ) + tp.stride * j
          !decide (0 ≤ slot) || holds node.ty slot.toNat
      | none => true

/-- The run of G's circuit, its first table, on its inputs
`inputs` and the choices `hints` its hints take in the order
the run reaches them: the public vector where it accepts,
`none` where it refuses. It refuses inputs that are not
values of the types its first table reads them at. -/
def run (g : Graph) (inputs hints : List Value) : Option (List Value) := do
  let tables := g.placed
  let p ← tables[0]?
  let fuel := 2 * (tables.size + loopCount tables) + 2
  let tape := layout inputs
  unless inputs.all Value.fits && tapeTyped p tape do none
  let (_, done) ← runTable fuel g tables p tape ⟨#[], #[], #[], hints⟩
  let slots := p.table.nodes.filterMap fun node =>
    match node.op, node.seed.kind with
    | .input slot, .«public» => some (slot, node.ty)
    | _, _ => none
  let publicInputs ← (slots.mergeSort fun a b => a.1 ≤ b.1).mapM fun (slot, ty) =>
    (tape[slot]?).join.filter (·.scalar == ty)
  pure (publicInputs ++ done.publics.toList)

end Statement.Graph
