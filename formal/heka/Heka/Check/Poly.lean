-- SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
-- SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
-- SPDX-License-Identifier: MIT OR Apache-2.0

module

public import Hekate.Air.Rows
public import Hekate.Tower.Compute
public import Std.Data.HashMap

/-!
# The checker: polynomials

The checker holds each root of Π to the root G demands, and two roots hold on
the same traces where one is the other times a nonzero constant. It compares
them as polynomials over GF(2²⁵⁶) brought to one normal form, which leaves
hkc free in how it builds, shares and orders the expressions of a root.

A variable is a cell or a symbol. Column `c` read on the current row is variable `3c`, on
the next row `3c + 1`, and node `k` of the table's arena is `3k + 2`, the symbol that stands
for the node's value. A monomial is its variables in increasing order, a power repeating its
variable, and a polynomial is its monomials in strictly increasing order, each with the nonzero
tower coordinates of its coefficient. On coordinates the field's sum is the exclusive or
(`Coords.toNat_add`) and its product hekate's `mul256` (`toNat_mul256`). Two polynomials are equal
up to a nonzero constant where each divided by its first coefficient gives the other (`Poly.monic`).

Each node of the arena has a normal form over the cells and the views of the nodes
below it, and a node two or more readers share, its form at least a given number
of terms, is read as its symbol (`arena`), as hekate's prover compiles a root:
a long form reaches only to the shared nodes below it. A node whose form would
pass a cap, and every node once a table's forms pass a budget, is left without one.
-/

@[expose] public section

namespace Heka.Check

open Hekate

/-- A monomial: its variables in increasing order. -/
abbrev Mono := List ℕ

/-- The lexicographic order of monomials. -/
def Mono.cmp : Mono → Mono → Ordering
  | [], [] => .eq
  | [], _ :: _ => .lt
  | _ :: _, [] => .gt
  | a :: as, b :: bs =>
    match compare a b with
    | .eq => Mono.cmp as bs
    | o => o

/-- A polynomial in normal form: its monomials in strictly increasing
order, each with the nonzero tower coordinates of its coefficient. -/
structure Poly where
  terms : List (Mono × ℕ)
deriving DecidableEq, Inhabited, Repr, Hashable

/-- The product of two coefficients by their coordinates: `mul256`, past its descent through
the tower where a factor is the field's zero or one, whose coordinates are 0 and 1. -/
def coefMul (a b : ℕ) : ℕ :=
  if a == 1 then b
  else if b == 1 then a
  else if a == 0 || b == 0 then 0
  else mul256 a b

namespace Poly

/-- Sorted terms with adjacent terms of one monomial summed and zero terms dropped, onto `done` reversed. -/
def combine (done : List (Mono × ℕ)) : List (Mono × ℕ) → List (Mono × ℕ)
  | [] => done.reverse
  | (m, c) :: rest =>
    match done with
    | (n, d) :: older =>
      if Mono.cmp m n == .eq then
        let e := c ^^^ d
        combine (if e == 0 then older else (n, e) :: older) rest
      else combine (if c == 0 then done else (m, c) :: done) rest
    | [] => combine (if c == 0 then [] else [(m, c)]) rest

/-- The normal form of a sum of terms. -/
def ofTerms (ts : List (Mono × ℕ)) : Poly :=
  ⟨combine [] (ts.mergeSort fun a b => Mono.cmp a.1 b.1 != .gt)⟩

/-- Two normal forms' terms merged in order onto `done` reversed,
one monomial's coefficients summed and a zero sum dropped. -/
def merge (done : List (Mono × ℕ)) : List (Mono × ℕ) → List (Mono × ℕ) → List (Mono × ℕ)
  | [], qs => done.reverseAux qs
  | ps, [] => done.reverseAux ps
  | (m, c) :: ps, (n, d) :: qs =>
    match Mono.cmp m n with
    | .lt => merge ((m, c) :: done) ps ((n, d) :: qs)
    | .gt => merge ((n, d) :: done) ((m, c) :: ps) qs
    | .eq =>
      let e := c ^^^ d
      merge (if e == 0 then done else (m, e) :: done) ps qs

/-- The constant of tower coordinates `v`. -/
def const (v : ℕ) : Poly := ofTerms [([], v)]

/-- Column `col` of the table, read on the current row or the next. -/
def cell (col : ℕ) (next : Bool) : Poly := ⟨[([3 * col + if next then 1 else 0], 1)]⟩

/-- The symbol of node `k` of the table's arena. -/
def sym (k : ℕ) : Poly := ⟨[([3 * k + 2], 1)]⟩

def add (p q : Poly) : Poly := ⟨merge [] p.terms q.terms⟩

/-- The terms of monomial `m` with coefficient `c` times the terms `qs`. -/
def scaled (m : Mono) (c : ℕ) (qs : List (Mono × ℕ)) : List (Mono × ℕ) :=
  qs.map fun t => (m.merge t.1 (· ≤ ·), coefMul c t.2)

/-- The terms of `ps` times those of `qs`, before their normal form. -/
def products (ps qs : List (Mono × ℕ)) : List (Mono × ℕ) :=
  ps.flatMap fun t => scaled t.1 t.2 qs

def mul (p q : Poly) : Poly := ofTerms (products p.terms q.terms)

/-- `p` times the constant of tower coordinates `v`. -/
def scale (v : ℕ) (p : Poly) : Poly := mul (const v) p

/-- The sum of `ps`, their terms brought to normal form at once. -/
def sum (ps : List Poly) : Poly := ofTerms (ps.flatMap (·.terms))

instance : Add Poly := ⟨add⟩
instance : Mul Poly := ⟨mul⟩
instance : Zero Poly := ⟨⟨[]⟩⟩
instance : One Poly := ⟨const 1⟩

/-- Whether every coefficient of `p` is the tower coordinates of a
nonzero element of GF(2²⁵⁶), as every operation here keeps it: the form
in which two polynomials equal as terms are equal as polynomials. -/
def normal (p : Poly) : Bool := p.terms.all fun (_, c) => c != 0 && c < 2 ^ 256

/-- `p` divided by its first coefficient, the one polynomial
of its nonzero multiples that starts with coefficient 1. -/
def monic (p : Poly) : Poly :=
  match p.terms.head? with
  | some (_, 1) => p
  | some (_, c) => scale (inv256 c) p
  | none => p

/-- A total order on normal forms, term by term, which sorts a
group of roots into one order whatever order hkc wrote them in. -/
def cmp : List (Mono × ℕ) → List (Mono × ℕ) → Ordering
  | [], [] => .eq
  | [], _ :: _ => .lt
  | _ :: _, [] => .gt
  | (m, c) :: ps, (n, d) :: qs =>
    match Mono.cmp m n with
    | .eq => if c == d then cmp ps qs else compare c d
    | o => o

/-- The highest node whose symbol a term of `ps` holds. -/
def topSymbol (ps : List Poly) : Option ℕ :=
  ps.foldl (init := none) fun top p =>
    p.terms.foldl (init := top) fun top (m, _) =>
      m.foldl (init := top) fun top v =>
        if v % 3 == 2 then some (max (top.getD 0) (v / 3)) else top

/-- `p` with each power of the symbol of node `k` replaced by that power of `q`. -/
def unfold (k : ℕ) (q p : Poly) : Poly :=
  let v := 3 * k + 2
  sum (p.terms.map fun (m, c) =>
    (List.replicate (m.count v) q).foldl (· * ·) ⟨[(m.filter (· != v), c)]⟩)

/-- The terms `unfold k q p` multiplies out before it sums them: for each term
of `p`, the terms of `q` to the power the term holds node `k`'s symbol. -/
def unfoldTerms (k : ℕ) (q p : Poly) : ℕ :=
  p.terms.foldl (fun n (m, _) => n + q.terms.length ^ m.count (3 * k + 2)) 0

/-- The first `count` terms of `p` as text, a cell of column `k` written
`ck`, `ck'` where it reads the next row, and node `k`'s symbol `nk`. -/
def text (p : Poly) (count : ℕ) : String :=
  let var (v : ℕ) :=
    if v % 3 == 2 then s!"n{v / 3}" else s!"c{v / 3}{if v % 3 == 1 then "'" else ""}"
  let mono (m : Mono) := if m.isEmpty then "1" else " ".intercalate (m.map var)
  let shown := (p.terms.take count).map fun (m, c) =>
    if c == 1 then mono m else s!"{c}·{mono m}"
  let more := if p.terms.length > count then s!" + … ({p.terms.length} terms)" else ""
  if p.terms.isEmpty then "0" else " + ".intercalate shown ++ more

end Poly

/-- The view node `a` gives its readers, from the nodes before it. -/
def viewOf (done : Array (Option (Poly × Poly))) (a : ℕ) : Option Poly :=
  (done[a]?).join.map (·.2)

/-- The normal form of node `e` over the cells and the views of the nodes before it,
`done`, each constant read by its coordinates. A sum or product whose terms would
pass `cap`, or a child out of order or without a form, leaves the node none. -/
def nodePoly (cap : ℕ) (done : Array (Option (Poly × Poly))) :
    ConstraintExpr GF256 → Option Poly
  | .cell c => some (Poly.cell c.col c.nextRow)
  | .const v => some (Poly.const (Coords.toNat v))
  | .add a b => do
    let (p, q) := (← viewOf done a, ← viewOf done b)
    if p.terms.length + q.terms.length ≤ cap then pure (p + q) else none
  | .mul a b => do
    let (p, q) := (← viewOf done a, ← viewOf done b)
    if p.terms.length * q.terms.length ≤ cap then pure (p * q) else none
  | .scale v a => do pure (Poly.scale (Coords.toNat v) (← viewOf done a))
  | .sum cs => do
    let ps ← cs.mapM (viewOf done)
    if (ps.map (·.terms.length)).sum ≤ cap then pure (Poly.sum ps) else none

/-- One node's step of `arena`: its normal form and view pushed
onto the nodes before it, beside the terms their forms hold. -/
def arenaStep (cap budget least : ℕ) (shared : ℕ → Bool)
    (state : Array (Option (Poly × Poly)) × ℕ) (e : ConstraintExpr GF256) :
    Array (Option (Poly × Poly)) × ℕ :=
  let (done, held) := state
  match nodePoly cap done e with
  | some p =>
    if held + p.terms.length ≤ budget then
      let view := if shared done.size && least ≤ p.terms.length then Poly.sym done.size else p
      (done.push (some (p, view)), held + p.terms.length)
    else (done.push none, budget + 1)
  | none => (done.push none, held)

/-- Each node of hekate's constraint arena in arena order: its normal form
(`nodePoly`) and the view its readers take, its symbol where `shared` marks it
and the form holds at least `least` terms. None for a node past `cap`, for every
node reading one, and for every node once the forms hold `budget` terms. -/
def arena (ast : ConstraintAst GF256) (cap budget least : ℕ) (shared : ℕ → Bool) :
    Array (Option (Poly × Poly)) :=
  (ast.arena.foldl (arenaStep cap budget least shared) (#[], 0)).1

/-- The nodes a node of the arena reads. -/
def children : ConstraintExpr GF256 → List ℕ
  | .cell _ | .const _ => []
  | .add a b | .mul a b => [a, b]
  | .scale _ a => [a]
  | .sum cs => cs

/-- How many times the arena's nodes and roots read each node. -/
def nodeReads (ast : ConstraintAst GF256) : Array ℕ :=
  let reads := ast.arena.foldl (init := Array.replicate ast.arena.size 0) fun reads e =>
    (children e).foldl (fun reads c => reads.modify c (· + 1)) reads
  ast.roots.foldl (fun reads r => reads.modify r (· + 1)) reads

/-- A table's arena as the checker reads it: each node's form and view, each node read as its
symbol by its form, the first of several, and the cap and budget the forms were taken within,
which G's side of the table keeps to as well. -/
structure Arena where
  nodes : Array (Option (Poly × Poly))
  symbols : Std.HashMap Poly ℕ
  cap : ℕ
  budget : ℕ

/-- The arena of `ast` within `cap` and `budget`, each node two or more
reads read (`nodeReads`) and of at least `least` terms read as its symbol. -/
def Arena.of (ast : ConstraintAst GF256) (cap budget least : ℕ) : Arena :=
  let reads := nodeReads ast
  let nodes := arena ast cap budget least fun k => 2 ≤ reads.getD k 0
  let symbols := nodes.zipIdx.foldl (init := (∅ : Std.HashMap Poly ℕ)) fun symbols (node, k) =>
    match node with
    | some (form, view) => if view == Poly.sym k then symbols.insertIfNew form k else symbols
    | none => symbols
  ⟨nodes, symbols, cap, budget⟩

/-- The normal form of node `k`. -/
def Arena.form (ar : Arena) (k : ℕ) : Option Poly := (ar.nodes[k]?).join.map (·.1)

/-- `p`, or the symbol of the node whose form it is, where the arena reads one as a symbol. -/
def Arena.symbolOf (ar : Arena) (p : Poly) : Poly :=
  match ar.symbols[p]? with
  | some k => if ar.form k == some p then Poly.sym k else p
  | none => p

end Heka.Check
