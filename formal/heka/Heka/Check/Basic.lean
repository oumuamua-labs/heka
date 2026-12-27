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

A loop's run takes as many iterations as its trip count and one more at its exit, which G's
run counts from 0 to the trip count (`Iteration.counter`). A frame is the block at table top,
or one iteration of a loop in one block, with the row C's schedule puts it on and the loops
and counters it stands in, as G's run counts them (`Iteration`). Every row a check compares
is a row of some frame, and every value G's run gives a node is given in some frame: frames
are where the trace and the run meet. A loop's frames, its exit's included, are its passes,
and the checker reads them a class at a time, a class holding the passes on which everything
a check reads takes one value but the row, which checks bound on its last (`Heka.Check.Passes`).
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

/-- First key in `xs`, 0 for none, from which keys rising by one fill `xs.length` slots. -/
def keyBase {α : Type} (key : α → ℕ) (xs : List α) : ℕ := (xs.head?.map key).getD 0

/-- Entries of `xs` in `size` slots, slot `k` holding the first entry whose `key` is
`base + k`, built once where a check would search `xs` for each node. -/
def keyedBy {α : Type} (key : α → ℕ) (base size : ℕ) (xs : List α) : Array (Option α) :=
  xs.foldr (init := Array.replicate size none) fun x a =>
    if base ≤ key x then a.setIfInBounds (key x - base) (some x) else a

/-- First entry of `xs` whose `key` is `m`, read off the slots `keyed` that `keyedBy` fills
from `base`, and searched for in `xs` where `m` lies outside them. -/
def keyedAt {α : Type} (keyed : Array (Option α)) (key : α → ℕ) (base : ℕ) (xs : List α)
    (m : ℕ) : Option α :=
  match (if base ≤ m then keyed[m - base]? else none) with
  | some found => found
  | none => xs.find? (key · == m)

/-- `keyedBy` fills `size` slots. -/
theorem keyedBy_size {α : Type} (key : α → ℕ) (base size : ℕ) (xs : List α) :
    (keyedBy key base size xs).size = size := by
  induction xs with
  | nil => simp [keyedBy]
  | cons x xs ih =>
    simp only [keyedBy, List.foldr_cons] at ih ⊢
    split <;> simp [ih]

/-- Slot `k` of `keyedBy` holds what searching `xs` for key `base + k` finds. -/
theorem keyedBy_getElem? {α : Type} (key : α → ℕ) (base size : ℕ) (xs : List α) (k : ℕ) :
    (keyedBy key base size xs)[k]? =
      if k < size then some (xs.find? (key · == base + k)) else none := by
  induction xs with
  | nil => simp [keyedBy, Array.getElem?_replicate]
  | cons x xs ih =>
    have hsize := keyedBy_size key base size xs
    simp only [keyedBy] at ih hsize ⊢
    rw [List.foldr_cons]
    split
    · rename_i hle
      rw [Array.getElem?_setIfInBounds, hsize]
      by_cases hx : key x - base = k
      · subst hx
        simp [Nat.add_sub_cancel' hle]
      · simp only [hx, ↓reduceIte]
        rw [ih]
        have hne : (key x == base + k) = false := by
          simp only [beq_eq_false_iff_ne]
          omega
        simp [hne]
    · rename_i hlt
      rw [ih]
      have hne : (key x == base + k) = false := by
        simp only [beq_eq_false_iff_ne]
        omega
      simp [hne]

/-- `keyedAt` finds what searching `xs` finds. -/
theorem keyedAt_eq {α : Type} {keyed : Array (Option α)} {key : α → ℕ} {base size : ℕ}
    {xs : List α} (h : keyed = keyedBy key base size xs) (m : ℕ) :
    keyedAt keyed key base xs m = xs.find? (key · == m) := by
  unfold keyedAt
  split
  · rename_i found hfound
    split at hfound
    · rename_i hle
      rw [h, keyedBy_getElem?] at hfound
      split at hfound
      · rw [Nat.add_sub_cancel' hle] at hfound
        exact (Option.some.inj hfound).symm
      · cases hfound
    · cases hfound
  · rfl

/-- `keyedAt` over the slots `keyedBy` fills finds what searching `xs` finds. -/
@[simp] theorem keyedAt_keyedBy {α : Type} (key : α → ℕ) (base size : ℕ) (xs : List α) (m : ℕ) :
    keyedAt (keyedBy key base size xs) key base xs m = xs.find? (key · == m) :=
  keyedAt_eq rfl m

/-- Items of `xs` filed by `key` in `size` buckets, each mapped by `f` and kept in
list order, built in one pass where a check would filter `xs` once for each key. -/
def bucketsBy {α β : Type} (key : α → Option ℕ) (f : α → β) (size : ℕ) (xs : List α) :
    Array (List β) :=
  xs.foldr (init := Array.replicate size []) fun x a =>
    match key x with
    | some k => a.modify k (f x :: ·)
    | none => a

/-- `bucketsBy` has `size` buckets, the `k`th mapping the items of `xs` that `key` files there. -/
theorem bucketsBy_getElem? {α β : Type} (key : α → Option ℕ) (f : α → β) (size : ℕ)
    (xs : List α) (k : ℕ) :
    (bucketsBy key f size xs)[k]? =
      if k < size then some ((xs.filter (key · == some k)).map f) else none := by
  induction xs with
  | nil => simp [bucketsBy, Array.getElem?_replicate]
  | cons x xs ih =>
    simp only [bucketsBy] at ih ⊢
    rw [List.foldr_cons]
    split
    · rename_i j hj
      rw [Array.getElem?_modify, ih]
      by_cases hjk : j = k
      · subst hjk
        by_cases hs : j < size <;> simp [hj, hs]
      · have hne : (key x == some k) = false := by simp [hj, hjk]
        simp [hjk, hne]
    · rename_i hj
      rw [ih]
      have hne : (key x == some k) = false := by simp [hj]
      simp [hne]

/-- Bucket `k` of `bucketsBy`, below `size`, maps the items of `xs` that `key` files there. -/
theorem bucketsBy_getD {α β : Type} (key : α → Option ℕ) (f : α → β) (size : ℕ) (xs : List α)
    {k : ℕ} (hk : k < size) :
    (bucketsBy key f size xs).getD k [] = (xs.filter (key · == some k)).map f := by
  rw [Array.getD_eq_getD_getElem?, bucketsBy_getElem?]
  simp [hk]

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
  /-- Count of each node's arguments, which the checks read once per demand. -/
  argCounts : Array ℕ
  consts : Array Graph.Constant
  columns : Array Graph.Column
  loops : Array Graph.Loop
  calls : Array Graph.Call
  effects : Array Graph.Effect
  /-- Whether each input of each table is passed by tape, by table and place in slot order. -/
  passed : Array (Array Bool)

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

/-- The index among `table`'s loops of the innermost one holding node `n`. -/
def scope (table : Graph.Table) (n : ℕ) : Option ℕ :=
  let holding := table.loops.zipIdx.filter fun (L, _) =>
    L.nodes.1 ≤ n && n < L.nodes.1 + L.nodes.2
  holding.getLast?.map (·.2)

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

/-- Scopes from `scope` out to table top, `scope` first, with `fuel` steps out,
each loop's parent read off `parents`, which holds the parent of every loop. -/
def outwardIn (parents : Array (Option ℕ)) : ℕ → Option ℕ → List (Option ℕ)
  | _, none => [none]
  | 0, some k => [some k]
  | fuel + 1, some k => some k :: outwardIn parents fuel (parents[k]?).join

end Frames

section Passing

/-- Count of the records of G's table `table` that name each of its nodes, the nodes counted from
`first`, the table's first. A record names a node as an operand of a node, of an effect, of a call
or of a loop's exit, as a state's start, as a value a path passes or as a result of the table. -/
def named (table : Graph.Table) (first : ℕ) : Array ℕ :=
  let operands := table.nodes.flatMap (·.args) ++ table.effects.flatMap (·.args) ++
    table.calls.flatMap (·.args) ++
    table.loops.flatMap (fun L => L.states.map (·.start) ++ L.paths.flatMap (·.next) ++ L.exit) ++
    table.results
  operands.foldl (init := Array.replicate table.nodes.length 0) fun counts a =>
    match a with
    | .node m => if first ≤ m then counts.modify (m - first) (· + 1) else counts
    | .const _ => counts

/-- Stream the circuit's body `main` passes by tape where call `c` of it takes
operand `a`. It is a `stream` node that reads a tape in the loop the call runs
in, a loop at table top, and that no other record of the body names (`named`).
The call is then its one reader, and the callee's input cell can hold its value. -/
def offered (main : Graph.Table) (counts : Array ℕ) (c : Graph.Call) (a : Graph.Arg) :
    Option ℕ :=
  match c.owner, a with
  | some l, .node m =>
    if (main.loops[l]?).any (·.parent.isNone) && scope main m == some l &&
        (main.nodes[m]?).any (·.op matches .stream) && main.tapes.any (·.1 == m) &&
        counts[m]? == some 1 then some m
    else none
  | _, _ => none

/-- Whether each input of each table of G is passed by tape, by table and by the input's
place in slot order. An input of a table function is passed by tape where the table answers
by `args` and is no native, every call of it is a call of the circuit's body, and each of
those calls passes a stream of its own there (`offered`). The stream then takes no column in
the body, and the input's cell holds its value in the block of each pass the call runs on. -/
def passedInputs (g : Graph) : Array (Array Bool) :=
  match g.tables with
  | [] => #[]
  | main :: rest =>
    let counts := named main 0
    let outside := rest.flatMap fun t => t.calls.map (·.table)
    let passed (t : Graph.Table) (u : ℕ) : Array Bool :=
      let sites := main.calls.filter (·.table == u)
      let inputs := (t.nodes.filter fun node => node.op matches .input _).length
      if (t.protocol matches .args) && t.native.isNone && !sites.isEmpty &&
          !outside.contains u then
        ((List.range inputs).map fun j =>
          sites.all fun c => ((c.args[j]?).bind (offered main counts c)).isSome).toArray
      else #[]
    #[#[]] ++ (rest.zipIdx.map fun (t, i) => passed t (i + 1)).toArray

end Passing

def Context.of (g : Graph) : Context where
  graph := g
  nodes := (g.tables.flatMap Graph.Table.nodes).toArray
  argCounts := (g.tables.flatMap Graph.Table.nodes).toArray.map (·.args.length)
  consts := g.consts.toArray
  columns := g.columns.toArray
  loops := (g.tables.flatMap Graph.Table.loops).toArray
  calls := (g.tables.flatMap Graph.Table.calls).toArray
  effects := (g.tables.flatMap Graph.Table.effects).toArray
  passed := passedInputs g

/-- Whether the input of table `u` of G in place `j` of slot order is passed by tape. -/
def Context.passes (cx : Context) (u j : ℕ) : Bool := ((cx.passed[u]?).bind (·[j]?)).getD false

end Heka.Check
