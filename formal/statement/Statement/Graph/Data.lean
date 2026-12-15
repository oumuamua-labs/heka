-- SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
-- SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
-- SPDX-License-Identifier: MIT OR Apache-2.0

module

public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Nat.Notation

/-!
# The staged graph

hkc stages a circuit into one graph G per tuple of statics (`hkc::eval::stage::Staged`): tables of
nodes over the operations of `hkc::eval::term::Op`, loops over rows with their states, paths and
exits, fixed columns with their shapes, calls between tables, effects, guards and strided reads.
The types here hold G record for record as its canonical text writes it
(`Statement.Graph.Text`): every list in the text's order, and every index, of a node, a loop, a
call, a column, a constant or a file, into G's own lists. A node's own index is its place in the
text and is not stored. These types say nothing of what G computes, and a G whose indices miss
or whose values leave their types is still a G here.
-/

@[expose] public section

namespace Statement

namespace Graph

/-- A level of the binary tower, GF(2⁸) to GF(2²⁵⁶). -/
inductive Tower where
  | gf8 | gf16 | gf32 | gf64 | gf128 | gf256
  deriving DecidableEq

/-- The type of a node: a word of a width, the bit at width 1, an element of a tower level, or
an integer whose width variable the check left open. -/
inductive Scalar where
  | word (width : ℕ)
  | field (tower : Tower)
  | int (var : ℕ)
  deriving DecidableEq

/-- When a node's value becomes known: at compile time, per row as a public function of the row,
or to the prover alone. -/
inductive Phase where
  | static | fixed | witness

/-- What a node computes. `input` reads a slot of its table's tape of inputs, `prim` a builtin by
name, `returned` a result of a call by the call's index, and `column` a fixed column by its
index. -/
inductive Op where
  | placeholder
  | input (slot : ℕ)
  | state
  | hint
  | prim (name : List Char)
  | select
  | stream
  | gather
  | commit
  | recurred
  | returned (call : ℕ)
  | column (column : ℕ)

/-- An operand: a node of G, or a constant of G's list of constants. -/
inductive Arg where
  | node (index : ℕ)
  | const (index : ℕ)

/-- A range of a source file: the file's place in G's list of files and two byte offsets. -/
structure Span where
  file : ℕ
  start : ℕ
  stop : ℕ

/-- The kind of value that gave a node its phase. -/
inductive SeedKind where
  | secret | «public» | state | counter | hint | argument | returned

/-- What gave a node its phase: the parameter, loop binding or `hint` its operands come from,
with its name where it has one. -/
structure Seed where
  kind : SeedKind
  name : Option (List Char)
  span : Span

structure Node where
  op : Op
  ty : Scalar
  phase : Phase
  args : List Arg
  span : Span
  seed : Seed

/-- The rows of its loop something runs on: every row, the rows a bit column marks, or none. -/
inductive Rows where
  | every
  | marked (column : ℕ)
  | never

/-- The values a fixed column stores and the rows they sit on, counted from its loop's first row:
`values[(row − origin) mod stride]` on the `stride·count` rows from `origin`, one value on each
segment's rows, one on each listed row, or one on each row, and zero on every other row. A value
is a word's number or a tower element's coordinates. -/
inductive Shape where
  | cadence (stride count origin : ℕ) (values : List ℕ)
  | segments (runs : List (ℕ × ℕ)) (values : List ℕ)
  | sparse (rows : List ℕ) (values : List ℕ)
  | dense (values : List ℕ)

/-- A fixed column over the rows of the loop `owner`. -/
structure Column where
  ty : Scalar
  owner : ℕ
  shape : Shape

/-- A value a loop carries from row to row: its node, and the operand it starts from. -/
structure State where
  node : ℕ
  start : Arg

/-- A `recur` of a loop: the rows it takes and the next value of each state. -/
structure Path where
  selector : Rows
  next : List Arg

/-- A loop over rows: its nodes as start and length, the loop it sits in and the rows of that loop
it runs on, then runs of `trip` rows and an exit row each. `runs` is the count of runs hkc lays
out, which G's run never reads: it counts its runs as it takes them. -/
structure Loop where
  nodes : ℕ × ℕ
  parent : Option ℕ
  rows : Rows
  trip : ℕ
  runs : ℕ
  span : Span
  states : List State
  paths : List Path
  exit : List Arg

/-- A call of the table `table` on the rows of the loop `owner`, or at table top, whose results
are consecutive nodes given as start and length. -/
structure Call where
  table : ℕ
  args : List Arg
  results : ℕ × ℕ
  owner : Option ℕ
  selector : Rows
  span : Span

/-- An effect holds its bit at one or makes its operands public. -/
inductive EffectKind where
  | assert | publish

/-- An effect on the rows of the loop `owner`, or at table top, run in program order after the
nodes below `after`. A publish names the type it publishes by `published`. -/
structure Effect where
  kind : EffectKind
  args : List Arg
  owner : Option ℕ
  selector : Rows
  after : ℕ
  span : Span
  published : Option ℕ

/-- The slots of its table's tape a stream reads in place of element nodes:
`base + stride · (k − first)` on each of `count` iterations from `first`. -/
structure Tape where
  first : ℕ
  base : ℕ
  stride : ℤ
  count : ℕ

/-- How a table's callers reach it: arguments and results, or one paired endpoint. -/
inductive Protocol where
  | args | pair

/-- A table, the circuit's or a table function's, with its records as the text lists them. -/
structure Table where
  name : List Char
  protocol : Protocol
  mounted : Bool
  native : Option (List Char)
  nodes : List Node
  loops : List Loop
  calls : List Call
  effects : List Effect
  guards : List (ℕ × Rows)
  tapes : List (ℕ × Tape)
  results : List Arg

/-- A constant operand: a static integer, a bit, a word of a width, or a tower element by its
coordinates. -/
inductive Constant where
  | int (value : ℕ)
  | bool (value : Bool)
  | word (width value : ℕ)
  | field (tower : Tower) (value : ℕ)

end Graph

/-- The staged graph G: the files its spans name, its constants, its fixed columns with the rows
where terms read each column that is not read on every row, and its tables. -/
structure Graph where
  files : List (List Char)
  consts : List Graph.Constant
  columns : List Graph.Column
  reads : List (ℕ × Graph.Rows)
  tables : List Graph.Table

end Statement
