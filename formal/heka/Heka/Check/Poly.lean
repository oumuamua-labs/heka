-- SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
-- SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
-- SPDX-License-Identifier: MIT OR Apache-2.0

module

public import Hekate.Air.Rows
public import Hekate.Tower.Compute

/-!
# The checker: polynomials

The checker holds each root of Π to the root G demands, and two roots hold on the same traces
where one is the other times a nonzero constant. It compares them as polynomials over GF(2²⁵⁶) in
the cells they read, brought to one normal form, which leaves hkc free in how it builds, shares
and orders the expressions of a root.

A cell is a variable: column `c` read on the current row is `2c`, on the next row `2c + 1`. A
monomial is its variables in increasing order, a power repeating its variable, and a polynomial is
its monomials in strictly increasing order, each with the nonzero tower coordinates of its
coefficient. On coordinates the field's sum is the exclusive or (`Coords.toNat_add`) and its
product hekate's `mul256` (`toNat_mul256`). Two polynomials are equal up to a nonzero constant
where each divided by its first coefficient gives the other (`Poly.monic`).

The normal form of a product grows with the terms of its factors, and the checker bounds the work
one root costs: a product whose factors' terms multiply past the cap is refused where it is built
(`arena`).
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

/-- A polynomial in normal form: its monomials in strictly increasing order, each with the
nonzero tower coordinates of its coefficient. -/
structure Poly where
  terms : List (Mono × ℕ)
deriving DecidableEq, Inhabited, Repr

/-- The product of two coefficients by their coordinates: `mul256`, past its descent through the
tower where a factor is the field's zero or one, whose coordinates are 0 and 1. -/
def coefMul (a b : ℕ) : ℕ :=
  if a == 1 then b
  else if b == 1 then a
  else if a == 0 || b == 0 then 0
  else mul256 a b

namespace Poly

/-- Sorted terms with adjacent terms of one monomial summed and zero terms dropped, onto `done`
reversed. -/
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

/-- Two normal forms' terms merged in order onto `done` reversed, one monomial's coefficients
summed and a zero sum dropped. -/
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
def cell (col : ℕ) (next : Bool) : Poly := ⟨[([2 * col + if next then 1 else 0], 1)]⟩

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

instance : Add Poly := ⟨add⟩
instance : Mul Poly := ⟨mul⟩
instance : Zero Poly := ⟨⟨[]⟩⟩
instance : One Poly := ⟨const 1⟩

/-- Whether every coefficient of `p` is the tower coordinates of a nonzero element of
GF(2²⁵⁶), as every operation here keeps it: the form in which two polynomials equal as terms are
equal as polynomials. -/
def normal (p : Poly) : Bool := p.terms.all fun (_, c) => c != 0 && c < 2 ^ 256

/-- `p` divided by its first coefficient, the one polynomial of its nonzero multiples that starts
with coefficient 1. -/
def monic (p : Poly) : Poly :=
  match p.terms.head? with
  | some (_, 1) => p
  | some (_, c) => scale (inv256 c) p
  | none => p

/-- A total order on normal forms, term by term, which sorts a group of roots into one order
whatever order hkc wrote them in. -/
def cmp : List (Mono × ℕ) → List (Mono × ℕ) → Ordering
  | [], [] => .eq
  | [], _ :: _ => .lt
  | _ :: _, [] => .gt
  | (m, c) :: ps, (n, d) :: qs =>
    match Mono.cmp m n with
    | .eq => if c == d then cmp ps qs else compare c d
    | o => o

/-- The first `count` terms of `p` as text, a cell `c` of column `k` written `ck`, `ck'` where it
reads the next row. -/
def text (p : Poly) (count : ℕ) : String :=
  let cell (v : ℕ) := s!"c{v / 2}{if v % 2 == 1 then "'" else ""}"
  let mono (m : Mono) := if m.isEmpty then "1" else " ".intercalate (m.map cell)
  let shown := (p.terms.take count).map fun (m, c) =>
    if c == 1 then mono m else s!"{c}·{mono m}"
  let more := if p.terms.length > count then s!" + … ({p.terms.length} terms)" else ""
  if p.terms.isEmpty then "0" else " + ".intercalate shown ++ more

end Poly

/-- The polynomial of node `e`, its children's taken from the nodes before it, `done`: each cell a
variable and each constant read by its coordinates. A product whose factors' terms multiply past
`cap`, or a child out of order, leaves the node without one. -/
def nodePoly (cap : ℕ) (done : Array (Option Poly)) : ConstraintExpr GF256 → Option Poly
  | .cell c => some (Poly.cell c.col c.nextRow)
  | .const v => some (Poly.const (Coords.toNat v))
  | .add a b => do pure ((← (done[a]?).join) + (← (done[b]?).join))
  | .mul a b => do
    let (p, q) := (← (done[a]?).join, ← (done[b]?).join)
    if p.terms.length * q.terms.length ≤ cap then pure (p * q) else none
  | .scale v a => do pure (Poly.scale (Coords.toNat v) (← (done[a]?).join))
  | .sum cs => do pure ((← cs.mapM fun c => (done[c]?).join).foldl (· + ·) 0)

/-- The polynomial of each node of hekate's constraint arena, in arena order (`nodePoly`), none
for a node past the cap and for every node reading it. -/
def arena (ast : ConstraintAst GF256) (cap : ℕ) : Array (Option Poly) :=
  ast.arena.foldl (init := #[]) fun done e => done.push (nodePoly cap done e)

end Heka.Check
