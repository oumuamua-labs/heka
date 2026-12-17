-- SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
-- SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
-- SPDX-License-Identifier: MIT OR Apache-2.0

module

public import Heka.Check.Roots
public import HekateKeccak.Computes
public import Statement.Keccak

/-!
# Natives

A call to a native is answered by the tables its chiplet adds to the program. hkc
takes those tables from hekate and C cannot vouch for them, which leaves the checker to
hold each to the table its chiplet crate's `formal/` defines at the native's number of
blocks, the table that crate's theorem speaks of. For `heka_std::keccak::F1600` it is
`HekateKeccak.table`, and `HekateKeccak.table_permutes` proves that each block's last row
holds Keccak-f[1600] of its first, the function G's run gives the call (`permute_eq`).

`sameTable` compares the layouts, the expander, the boundaries, the fixed columns and
the endpoints as data. It compares the roots as polynomials in normal form, each up to a nonzero
constant, as the roots check does, over cells alone, because hekate's arena and the model's
order and share their nodes apart. A native the checker holds no model of is refused.
-/

@[expose] public section

namespace Heka.Check

open Statement Hekate

/-- What the checker holds a native to: the tables its chiplet adds for `blocks`
calls, as its crate's model defines them, the bus its callers request on, the rows one
call takes, and the count and type of the words each call passes in and takes back. -/
structure Native where
  tables : ℕ → List Table
  bus : String
  block : ℕ
  words : ℕ
  word : Graph.Scalar

/-- `heka_std::keccak::F1600`: one chiplet for all its calls
(`heka_std::keccak::F1600::defs`), on the bus of `heka_std::keccak::F1600::service`,
25 words of 64 bits in and out (`heka_std::keccak::F1600::ARGS`,
`heka_std::keccak::F1600::RESULTS`), and `heka_std::keccak::F1600::BLOCK` rows a call. -/
def keccak : Native where
  tables blocks := [HekateKeccak.table blocks]
  bus := HekateKeccak.busId
  block := HekateKeccak.blockRows
  words := 25
  word := .word 64

/-- The native G names `name`, among those G's run gives a meaning (`Statement.Graph.native`). -/
def nativeOf (name : List Char) : Option Native :=
  if name = "heka_std::keccak::F1600".toList then some keccak else none

/-- G's meaning of a call to `heka_std::keccak::F1600` is the permutation the chiplet's theorem names. -/
theorem permute_eq : Keccak.permute = HekateKeccak.Permutation.permute := rfl

/-- The table's roots in normal form over its cells alone, none
where a root lies past its arena or the checker's bounds. -/
def rootPolys (u : Table) : Option (List Poly) :=
  let nodes := arena u.ast rootCap tableBudget 0 fun _ => false
  u.ast.roots.mapM fun i => (nodes[i]?).join.map (·.1)

/-- The first of the table's roots with no normal form within the checker's bounds. -/
def pastRoot (u : Table) : ℕ :=
  let nodes := arena u.ast rootCap tableBudget 0 fun _ => false
  (u.ast.roots.findIdx? fun i => (nodes[i]?).join.isNone).getD 0

/-- Table `index` of Π is the native's `ref`: the same layouts, expander,
boundaries, fixed columns and endpoints, and roots that hold on the same traces. -/
def sameTable (index : ℕ) (t ref : Table) : Checked := do
  let refuse := Refusal.program index
  require (t.layout == ref.layout && t.virtualLayout == ref.virtualLayout)
    (refuse "its columns are not the native's")
  require (t.expander == ref.expander) (refuse "its expander is not the native's")
  require (t.boundaries == ref.boundaries) (refuse "its boundaries are not the native's")
  require (t.fixed == ref.fixed) (refuse "its fixed columns are not the native's")
  require (t.buses == ref.buses) (refuse "its endpoints are not the native's")
  let some got := rootPolys t | throw (refuse s!"its root {pastRoot t} lies past the checker's \
    bounds, {rootCap} terms a node and {tableBudget} a table")
  let some want := rootPolys ref | throw (refuse s!"root {pastRoot ref} of the native's model \
    lies past the checker's bounds, {rootCap} terms a node and {tableBudget} a table")
  require (sameRoots want got)
    (refuse s!"its roots are not the native's: {firstApart "the native's model" want got}")

end Heka.Check
