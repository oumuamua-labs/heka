-- SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
-- SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
-- SPDX-License-Identifier: MIT OR Apache-2.0

module

public import Heka.Check.Live
public import Heka.Check.Poly
public import Heka.Prim.Chain
public import Std.Data.HashSet

/-!
# The checker: roots

Every value G's run depends on must be held by the constraints its operation demands, and the
roots of Π are those constraints. The checker holds each group of roots C names to the roots G
demands of that group, built from G and C's placement alone: a template per kind of group, and
per lowering for an entry, following hkc's `eval::prim` and `assembly::roots` formula for formula,
with the chain atoms of `Heka.Prim.Chain`. A group's roots and its template must be equal as
multisets of polynomials in normal form, each up to a nonzero constant (`Heka.Check.Poly`), which
leaves hkc free in the order, sharing and folding of its expressions.

A template reads a value through its faces (`Faces`): a committed value's are its columns as C
places them, an inline value's its lowering's, built on its operands' faces. Where hkc refuses to
lower a node, on faces short of what its lowering reads or on cells other than its kernel commits,
the checker refuses too, since a template over missing faces would constrain nothing.

Both sides read the table's arena (`Arena`). A node two or more readers share, its normal
form at least `symbolTerms` terms, stands there as its symbol, which keeps each normal form
within the shared nodes below it and the work on a table within the size of its arena. A face
equal to a shared node's normal form takes that node's symbol (`viewed`), and where a root
and its template stop at different nodes, the comparison unfolds the highest symbol either
holds into its node's normal form until they agree (`compared`). Every polynomial either
side builds stays within `rootCap` terms, a lowering's and a gather's checked before they
are built (`lowerTerms`, `gatherTerms`), and a group's template, one face's word plus
another's, within twice it. Each side of a seat holds at most `tableBudget` terms, Π its
normal forms and G its faces and entries, and a comparison takes at most `unfoldSteps`
unfoldings. Past any of them the checker refuses the program, naming the bound.
-/

@[expose] public section

namespace Heka.Check

open Statement Hekate

section Faces

/-- The faces readers take of a value on the reader's row: its word, where it has one, and its
bits, lowest first. -/
structure Faces where
  word : Option Poly
  bits : List Poly
deriving Inhabited

/-- hkc's `pack`: each bit times the constant of its place, summed. -/
def pack (bits : List Poly) : Poly :=
  Poly.sum (bits.zipIdx.map fun (b, k) => Poly.scale (2 ^ k) b)

/-- hkc's `word_of`: the faces' word, or their bits packed. -/
def Faces.wordOf (f : Faces) : Poly := f.word.getD (pack f.bits)

/-- The most terms a reader takes of the faces: their word or widest
bit, or the sum their bits pack into where they have no word. -/
def Faces.terms (f : Faces) : ℕ :=
  let packed := if f.word.isSome then 0 else (f.bits.map (·.terms.length)).sum
  (f.word.toList ++ f.bits).foldl (fun w p => max w p.terms.length) packed

/-- The terms the faces keep, their word's and their bits' together. -/
def Faces.held (f : Faces) : ℕ := ((f.word.toList ++ f.bits).map (·.terms.length)).sum

/-- Constant `v` as an operand of `width` bits: its word and each of its bits. -/
def Faces.ofConst (v width : ℕ) : Faces :=
  ⟨some (Poly.const v), (List.range width).map fun k => Poly.const (if v.testBit k then 1 else 0)⟩

/-- Column `c` of the table, counted from its first, on the current row or the next. -/
def column (o : Certificate.Offsets) (c : ℕ) (next : Bool) : Poly :=
  Poly.cell (o.columns + c) next

/-- hkc's `whole`: the value of type `ty` a whole column holds, for a `gf256` the column plus X
times the next, X the element of coordinates 2¹²⁸. -/
def whole (o : Certificate.Offsets) (c : ℕ) (ty : Graph.Scalar) (next : Bool) : Poly :=
  if limbs ty == 2 then column o c next + Poly.scale (2 ^ 128) (column o (c + 1) next)
  else column o c next

/-- The faces a placement gives its value on one row: its whole column and its bit columns. -/
def placed (o : Certificate.Offsets) (p : Certificate.Place) (ty : Graph.Scalar) (next : Bool) :
    Faces :=
  ⟨p.word.map (whole o · ty next), (List.range p.count).map fun k => column o (p.first + k) next⟩

/-- A constant's tower coordinates, as hkc's `Constant::coordinates` gives them. -/
def coordinates : Graph.Constant → ℕ
  | .int n => n
  | .bool b => if b then 1 else 0
  | .word _ v => v
  | .field _ v => v

/-- `2ʷ − 1` below 2¹²⁸, all ones from there: heka-rt's `kernel::mask`. -/
def mask (w : ℕ) : ℕ := if w < 128 then 2 ^ w - 1 else 2 ^ 128 - 1

end Faces

section Lowerings

/-- A move of bits alone: heka-rt's `kernel::Index`. -/
inductive Index where
  | shl (amount : ℕ)
  | shr (amount : ℕ)
  | rotl (amount : ℕ)
  | rotr (amount : ℕ)
  | bit (place : ℕ)
  | low (below : ℕ)
  | slice (start stop total : ℕ)

/-- heka-rt's `kernel::Gate`. -/
inductive GateKind where
  | and
  | or
  | xor

/-- heka-rt's `kernel::Lowering`. -/
inductive Lowering where
  | add (checked : Bool)
  | sub (checked : Bool)
  | negate (checked : Bool)
  | mul (checked : Bool)
  | below (swap flip : Bool)
  | extreme (greatest : Bool)
  | equal
  | gate (kind : GateKind)
  | not
  | index (index : Index)
  | widen (width : ℕ)
  | select
  | fieldAdd
  | fieldMul
  | inverse
  | divide
  | quotient (remainder : Bool)
  | quotientBy (remainder : Bool) (divisor : ℕ)
  | root

/-- An argument as hkc's `prim::entry` reads it: a node of a type, a constant of a type and tower
coordinates, or a static integer. -/
inductive Input where
  | term (ty : Graph.Scalar)
  | constant (ty : Graph.Scalar) (value : ℕ)
  | int (value : ℕ)

def Input.scalar : Input → Option Graph.Scalar
  | .term s | .constant s _ => some s
  | .int _ => none

/-- A node's entry: its lowering, how many leading arguments are its operands, its kernel's width,
each argument's width and its result's type. -/
structure Entry where
  lowering : Lowering
  operands : ℕ
  width : ℕ
  widths : List ℕ
  result : Graph.Scalar

/-- hkc's `fits`: the table's arithmetic holds words of 1 to 64 bits and every field. -/
def arithmetic : Graph.Scalar → Bool
  | .word w => 1 ≤ w && w ≤ 64
  | .field _ => true
  | .int _ => false

/-- hkc's `operand_of`: the first node's type, or the field where a field is among the inputs. -/
def operandOf (inputs : List Input) : Option Graph.Scalar := do
  let first ← inputs.findSome? fun i => match i with
    | .term s => some s
    | _ => none
  let field := inputs.findSome? fun i => match i.scalar with
    | some (.field t) => some (Graph.Scalar.field t)
    | _ => none
  pure (field.getD first)

def intAt (inputs : List Input) (k : ℕ) : Option ℕ :=
  match (inputs[k]? : Option Input) with
  | some (.int v) => some v
  | _ => none

/-- hkc's `divisor`: a division's static integer or constant word divisor. -/
def divisorOf (inputs : List Input) : Option ℕ :=
  match (inputs[1]? : Option Input) with
  | some (.int v) => some v
  | some (.constant (.word _) v) => some (v % 2 ^ 128)
  | _ => none

/-- The builtins of two words that lower by their name alone. -/
def wordPairs : List (String × Lowering) :=
  [("+%", .add false), ("+", .add true), ("inc", .add true), ("-%", .sub false),
    ("-", .sub true), ("dec", .sub true), ("*", .mul true), ("*%", .mul false),
    ("<", .below false false), (">", .below true false), ("<=", .below true true),
    (">=", .below false true), ("max", .extreme true), ("min", .extreme false), ("=", .equal),
    ("and", .gate .and), ("bit-and", .gate .and), ("or", .gate .or), ("bit-or", .gate .or),
    ("xor", .gate .xor), ("bit-xor", .gate .xor)]

/-- The builtins of one word that lower by their name alone. -/
def wordSingles : List (String × Lowering) :=
  [("-%", .negate false), ("-", .negate true), ("not", .not)]

/-- The builtins that move a word's bits by a static amount, as each takes the amount at a width:
a shift's clamped to it, a rotation's modulo it. -/
def wordMoves : List (String × (ℕ → ℕ → Index)) :=
  [("shl", fun n k => .shl (min k n)), ("bit-shift-left", fun n k => .shl (min k n)),
    ("shr", fun n k => .shr (min k n)), ("bit-shift-right", fun n k => .shr (min k n)),
    ("rotl", fun n k => .rotl (k % n)), ("rotr", fun n k => .rotr (k % n))]

/-- The builtins of two tower elements that lower by their name alone. -/
def fieldPairs : List (String × Lowering) :=
  [("+", .fieldAdd), ("-", .fieldAdd), ("+%", .fieldAdd), ("-%", .fieldAdd), ("inc", .fieldAdd),
    ("dec", .fieldAdd), ("xor", .fieldAdd), ("bit-xor", .fieldAdd), ("*", .fieldMul),
    ("*%", .fieldMul), ("/", .divide), ("=", .equal)]

/-- The builtins of one tower element that lower by their name alone. -/
def fieldSingles : List (String × Lowering) := [("inv", .inverse), ("sqrt", .root)]

/-- `quot`, `rem` and `mod` on words of `w` bits: by a static or constant divisor that fits, a
power of two a move of bits and any other a `quotientBy`; by a witness, a `quotient`. -/
def quotientOf (remainder : Bool) (w : ℕ) (inputs : List Input) : Option (Lowering × ℕ) :=
  match divisorOf inputs with
  | some d =>
    if d >>> w != 0 then none
    else if d != 0 && d &&& (d - 1) == 0 then
      some (.index (if remainder then .low (Nat.log2 d) else .shr (Nat.log2 d)), 1)
    else some (.quotientBy remainder d, 1)
  | none => some (.quotient remainder, 2)

/-- `bit` of a value of `n` bits, at a static place inside it. -/
def bitOf (n : ℕ) (inputs : List Input) : Option (Lowering × ℕ) :=
  match intAt inputs 1 with
  | some place => if place < n then some (.index (.bit place), 1) else none
  | none => none

/-- `slice` of pieces of any types, from a static start to a static stop `ty`'s width on. -/
def sliceOf (ty : Graph.Scalar) (inputs : List Input) : Option (Lowering × ℕ) :=
  let count := inputs.length
  let pieces := count - 2
  match intAt inputs pieces, intAt inputs (pieces + 1),
      (inputs.take pieces).mapM Input.scalar with
  | some start, some stop, some scalars =>
    let total := (scalars.map scalarBits).sum
    if 3 ≤ count && start < stop && stop ≤ total && stop - start == scalarBits ty then
      some (.index (.slice start stop total), pieces)
    else none
  | _, _, _ => none

/-- `as` widening a value within its kind. -/
def asOf (ty operand : Graph.Scalar) : Option (Lowering × ℕ) :=
  let widens : Bool := match operand, ty with
    | .word a, .word b => decide (a ≤ b)
    | .field a, .field b => decide (towerBits a ≤ towerBits b)
    | _, _ => false
  if widens then some (.widen (scalarBits ty), 1) else none

/-- hkc's `lowering`: the lowering of builtin `name` on its inputs, with how many leading
arguments are operands, by the operand's kind and count and then the name. Every input of a type
is of the operand's, where hkc's `joins` also lets a bit stand beside a field element: G's run
reads no bit as an element, and refuses the builtin. -/
def loweringOf (name : String) (ty operand : Graph.Scalar) (inputs : List Input) :
    Option (Lowering × ℕ) :=
  let same := inputs.all fun i => (i.scalar.map (· == operand)).getD true
  if name == "slice" then sliceOf ty inputs
  else if !same then none
  else
    match operand, inputs.length with
    | .word w, 2 =>
      if name == "quot" || name == "rem" || name == "mod" then
        quotientOf (name != "quot") w inputs
      else if name == "bit" then bitOf w inputs
      else
        match wordMoves.lookup name with
        | some move => (intAt inputs 1).map fun k => (.index (move w k), 1)
        | none => (wordPairs.lookup name).map (·, 2)
    | .word _, 1 =>
      if name == "as" then asOf ty operand else (wordSingles.lookup name).map (·, 1)
    | .field t, 2 =>
      if name == "bit" then bitOf (towerBits t) inputs
      else (fieldPairs.lookup name).map (·, 2)
    | .field _, 1 =>
      if name == "as" then asOf ty operand else (fieldSingles.lookup name).map (·, 1)
    | _, _ => none

/-- hkc's `select`: `if` on a witness bit whose arms are of the result's type, which G's run reads
them as. -/
def selectOf (ty : Graph.Scalar) (inputs : List Input) : Option (Lowering × ℕ) :=
  let arm (i : Input) := (i.scalar.map (· == ty)).getD true
  match inputs with
  | [.term (.word 1), x, y] => if arm x && arm y then some (.select, 3) else none
  | _ => none

/-- hkc's `prim::entry`: the entry of a node of op `op` and type `ty` on its inputs. A static
integer operand fits the width it is read at, as G's run reads it (`Operand.word`,
`Operand.element`), and a slice's pieces are values. -/
def entryOf (op : Graph.Op) (ty : Graph.Scalar) (inputs : List Input) : Option Entry := do
  guard (inputs.all (fun i => (i.scalar.map arithmetic).getD true) && arithmetic ty)
  let operand ← operandOf inputs
  let (lowering, operands) ← match op with
    | .select => selectOf ty inputs
    | .prim name => loweringOf (String.ofList name) ty operand inputs
    | _ => none
  let typed : Bool := match lowering with
    | .below .. | .equal | .index (.bit _) => ty == .word 1
    | .index (.slice ..) | .widen _ | .select => true
    | _ => ty == operand
  guard typed
  let int := match lowering with
    | .select => ty
    | _ => operand
  let widths := (inputs.take 3).map fun i => (i.scalar.map scalarBits).getD (scalarBits int)
  guard ((inputs.take operands).zipIdx.all fun (i, k) =>
    match i, lowering with
    | .int _, .index (.slice ..) => false
    | .int v, _ => v < 2 ^ widths.getD k 0
    | _, _ => true)
  pure ⟨lowering, operands, scalarBits operand, widths, ty⟩

/-- A group of cells a kernel commits: bits, or one element of a tower level. -/
inductive Cell where
  | bits (count : ℕ)
  | field (tower : Graph.Tower)

def Cell.size : Cell → ℕ
  | .bits count => count
  | .field _ => 1

/-- The cells `schoolbook_mul` reads at width `n`: its first partial product, each stage's sums
but the last's, each stage's carries, and the full product. -/
def productCells (n : ℕ) : List Cell :=
  [.bits n] ++ (List.range (n - 2)).map (fun s => .bits (n + s + 2)) ++
    (List.range (n - 1)).map (fun s => .bits (n + s + 2)) ++ [.bits (2 * n)]

def popcount (d : ℕ) : ℕ := ((List.range 64).filter d.testBit).length

/-- The cell groups a lowering at width `n` commits, in order: `heka_rt::kernel::Kernel::groups`
and `heka_rt::kernel::Kernel::group`. -/
def cellsOf : Lowering → ℕ → List Cell
  | .add _, n | .sub _, n | .negate false, n | .below .., n | .extreme _, n =>
    if 1 < n then [.bits (n - 1)] else []
  | .mul true, n => productCells n
  | .mul false, n =>
    .bits n :: (List.range (n - 2)).flatMap fun s => [.bits (n - s - 1), .bits (n - s - 2)]
  | .equal, n => if 1 < n then [.field (towerOf n), .bits 1] else []
  | .inverse, n | .divide, n | .root, n => [.field (towerOf n)]
  | .quotient _, n =>
    [.bits n, .bits n] ++ productCells n ++
      if 1 < n then [.bits (n - 1), .bits (n - 1), .field (towerOf n), .bits 1] else []
  | .quotientBy _ 0, _ => []
  | .quotientBy _ d, n =>
    [.bits n, .bits n] ++ if 1 < n then List.replicate (popcount d + 1) (.bits (n - 1)) else []
  | _, _ => []

/-- `hkc::eval::prim::Entry::reads`: whether a lowering reads operand `k`'s word, and its bits. -/
def readsOf (l : Lowering) (k : ℕ) (needWord needBits : Bool) : Bool × Bool :=
  match l with
  | .add _ | .sub _ | .negate false | .extreme _ => (needWord, true)
  | .negate true | .equal | .fieldAdd | .fieldMul | .inverse | .divide | .root => (true, false)
  | .quotient _ => if k == 0 then (true, false) else (false, true)
  | .quotientBy true 0 => (needWord, needBits)
  | .quotientBy false 0 => (false, false)
  | .quotientBy _ _ => (true, false)
  | .mul _ | .below .. | .gate .and | .gate .or | .index _ => (false, true)
  | .gate .xor | .not | .widen _ => (needWord, needBits)
  | .select => if k == 0 then (true, false) else (needWord, needBits)

/-- `hkc::eval::prim::Entry::gives`: every lowering gives a word, and all but the field
operations bits. -/
def givesBits : Lowering → Bool
  | .fieldAdd | .fieldMul | .inverse | .divide | .root => false
  | _ => true

/-- `hkc::eval::prim::Entry::result_cell`: the lowerings whose result is their one committed
cell. -/
def resultCell : Lowering → Bool
  | .inverse | .root => true
  | _ => false

/-- `hkc::eval::prim::Entry::checks`: the lowerings that write checks, which hold only where the
op runs. -/
def writesChecks : Lowering → Bool
  | .add true | .sub true | .negate true | .mul true | .inverse | .divide => true
  | _ => false

end Lowerings

section Templates

/-- The rows an entry's checks hold on: every row, none, or those of a control bit. -/
inductive Gating where
  | always
  | never
  | bit (gate : Poly)

/-- What a lowering reads: its operands' faces, its cells, the faces its readers take, and the
gating of its checks. -/
structure Site where
  operands : List Faces
  cells : List Poly
  needWord : Bool
  needBits : Bool
  gating : Gating

/-- What a lowering writes: its holds, its checks and its result's faces. -/
structure Lowered where
  holds : List Poly
  checks : List Poly
  out : Faces
deriving Inhabited

/-- The terms an entry keeps: its holds', its checks' and its result faces'. -/
def Lowered.held (l : Lowered) : ℕ := ((l.holds ++ l.checks).map (·.terms.length)).sum + l.out.held

namespace Site

def op (s : Site) (k : ℕ) : Faces := s.operands.getD k default

def cell (s : Site) (k : ℕ) : Poly := s.cells.getD k 0

/-- `hkc::eval::prim::Site::check`: a check times the gate, dropped where the gate never holds. -/
def check (s : Site) (x : Poly) : List Poly :=
  match s.gating with
  | .always => [x]
  | .never => []
  | .bit g => [g * x]

/-- `hkc::eval::prim::Site::zero_off`: a cell held at zero where its checks are off. -/
def zeroOff (s : Site) (c : Poly) : List Poly :=
  match s.gating with
  | .always => []
  | .never => [c]
  | .bit g => [(1 + g) * c]

/-- `hkc::eval::prim::Site::give`: the result bits, and their word packed, as the readers take
them. -/
def give (s : Site) (bits : List Poly) : Faces :=
  ⟨if s.needWord then some (pack bits) else none, if s.needBits then bits else []⟩

/-- `hkc::eval::prim::Site::give_bit`: a one-bit result, its word and its bit one expression. -/
def giveBit (s : Site) (bit : Poly) : Faces :=
  ⟨if s.needWord then some bit else none, if s.needBits then [bit] else []⟩

end Site

/-- One position of a chain: hekate's `carry_out`, or `borrow_out` for a borrow. -/
def chainStep (borrow : Bool) (x y : Poly) (c : Option Poly) : Poly :=
  if borrow then borrowOut x y c else carryOut x y c

/-- chain's `define`: each cell plus the carry or borrow out of its position. -/
def defineChain (x y cells : List Poly) (borrow : Bool) : List Poly :=
  cells.zipIdx.map fun (cell, k) =>
    cell + chainStep borrow (x.getD k 0) (y.getD k 0) (chainIn (cells.getD · 0) k)

/-- chain's `top`: the carry or borrow out of the top position. -/
def topChain (x y cells : List Poly) (borrow : Bool) : Poly :=
  let last := y.length - 1
  chainStep borrow (x.getD last 0) (y.getD last 0) cells.getLast?

/-- chain's `digits`: each result bit `x_k + y_k + c_{k-1}`, without `x` for a negation. -/
def digits (x : Option (List Poly)) (y cells : List Poly) : List Poly :=
  y.zipIdx.map fun (b, k) => digit ((x.map (·.getD k 0 + b)).getD b) (chainIn (cells.getD · 0) k)

/-- chain's `packed`: the words plus each carry at the place above its own. -/
def chainWord (words cells : List Poly) : Poly :=
  Poly.sum (words ++ cells.zipIdx.map fun (c, k) => Poly.scale (2 ^ (k + 1)) c)

/-- prim's `choose`: `x` where bit `c` is 1, `y` where it is 0. -/
def choose (c x y : Poly) : Poly := y + c * (x + y)

/-- Consecutive runs of `widths` cells, and the cells after them. -/
def splits : List ℕ → List Poly → List (List Poly) × List Poly
  | [], rest => ([], rest)
  | w :: ws, rest =>
    let (parts, left) := splits ws (rest.drop w)
    (rest.take w :: parts, left)

/-- hekate's `schoolbook_mul` of `a` by `b` into `product`, as `Heka.Prim.Mul` transcribes it:
each first partial product cell, then at width 1 the product against it, and above width 1 each
stage's result and carry chain over the stage before. -/
def schoolbook (a b product pp0 : List Poly) (sums carries : List (List Poly)) : List Poly :=
  let n := a.length
  let first := pp0.zipIdx.map fun (c, k) => c + b.getD 0 0 * a.getD k 0
  if b.length == 1 then
    first ++ product.zipIdx.map fun (p, k) => if k < pp0.length then p + pp0.getD k 0 else p
  else
    let stages := (List.range (b.length - 1)).map (· + 1)
    let (roots, _) := stages.foldl (init := (first, pp0)) fun (roots, input) j =>
      let out := if j + 1 == b.length then product else sums.getD (j - 1) []
      let cs := carries.getD (j - 1) []
      let addend (k : ℕ) := if j ≤ k && k - j < n then b.getD j 0 * a.getD (k - j) 0 else 0
      let stage := (List.range (n + j + 1)).flatMap fun k =>
        let carry := chainIn (cs.getD · 0) k
        [out.getD k 0 + digit (input.getD k 0 + addend k) carry,
          cs.getD k 0 + carryOut (input.getD k 0) (addend k) carry]
      (roots ++ stage, out)
    roots

/-- chain's `product`: `schoolbook_mul` over the stage cells leading `cells`, its roots, its `2n`
product cells and the cells after them. -/
def product (x y cells : List Poly) : List Poly × List Poly × List Poly :=
  let n := x.length
  let (sums, rest) := splits ((List.range (n - 2)).map (n + · + 2)) (cells.drop n)
  let (carries, rest) := splits ((List.range (n - 1)).map (n + · + 2)) rest
  let full := rest.take (2 * n)
  (schoolbook x y full (cells.take n) sums carries, full, rest.drop (2 * n))

/-- chain's `stage`: `bit · x` moved up `place` places added into `acc`, each sum cell held to its
total and each carry cell below the top to its carry; the roots and the new running sum. -/
def stage (x : List Poly) (bit : Poly) (place : ℕ) (acc sums carries : List Poly) :
    List Poly × List Poly :=
  let n := acc.length
  let (roots, acc, _) := (sums.zip x).zipIdx.foldl (init := ([], acc, (none : Option Poly)))
    fun (roots, acc, carry) ((sum, operand), p) =>
      let k := place + p
      let term := bit * operand
      let total := acc.getD k 0 + term
      let total := match carry with
        | some c => total + c
        | none => total
      if k + 1 < n then
        let cell := carries.getD p 0
        (roots ++ [sum + total, cell + carryOut (acc.getD k 0) term carry], acc.set k sum,
          some cell)
      else (roots ++ [sum + total], acc.set k sum, carry)
  (roots, acc)

/-- inverse's `zero`: the bit of `diff = 0`, `1 + diff` at width 1, and wider over cells `[t, e]`
the holds `diff·t = 1 + e`, `diff·e = 0` and `t·e = 0`. -/
def zeroTest (diff : Poly) (cells : List Poly) (width : ℕ) : List Poly × Poly :=
  if width == 1 then ([], 1 + diff)
  else
    let (t, e) := (cells.getD 0 0, cells.getD 1 0)
    ([diff * t + 1 + e, diff * e, t * e], e)

/-- The lowering of each kind, as hkc's `eval::prim` writes it. -/
def lower (e : Entry) (s : Site) : Lowered :=
  let (x, y) := (s.op 0, s.op 1)
  let none' : List Poly := []
  match e.lowering with
  | .add checked | .sub checked =>
    let borrow := e.lowering matches .sub _
    { holds := defineChain x.bits y.bits s.cells borrow
      checks := if checked then s.check (topChain x.bits y.bits s.cells borrow) else none'
      out := ⟨if s.needWord then some (chainWord [x.wordOf, y.wordOf] s.cells) else none,
        if s.needBits then digits (some x.bits) y.bits s.cells else []⟩ }
  | .negate true =>
    { holds := none', checks := s.check x.wordOf
      out := ⟨if s.needWord then some 0 else none,
        if s.needBits then List.replicate e.width 0 else []⟩ }
  | .negate false =>
    { holds := defineChain (List.replicate x.bits.length 0) x.bits s.cells true, checks := none'
      out := ⟨if s.needWord then some (chainWord [x.wordOf] s.cells) else none,
        if s.needBits then digits none x.bits s.cells else []⟩ }
  | .mul true =>
    let (holds, full, _) := product x.bits y.bits s.cells
    { holds, checks := (full.drop x.bits.length).flatMap s.check
      out := s.give (full.take x.bits.length) }
  | .mul false =>
    let n := x.bits.length
    let pp0 := s.cells.take n
    let first := (pp0.zip x.bits).map fun (c, a) => c + y.bits.getD 0 0 * a
    let (holds, acc, _) := (List.range (n - 1)).foldl (init := (first, pp0, s.cells.drop n))
      fun (holds, acc, rest) i =>
        let place := i + 1
        if place + 1 < n then
          let sums := rest.take (n - place)
          let carries := (rest.drop (n - place)).take (n - place - 1)
          let (roots, acc) := stage x.bits (y.bits.getD place 0) place acc sums carries
          (holds ++ roots, acc, (rest.drop (n - place)).drop (n - place - 1))
        else
          (holds, acc.set place (acc.getD place 0 + y.bits.getD place 0 * x.bits.getD 0 0), rest)
    { holds, checks := none', out := s.give acc }
  | .below swap flip =>
    let (x, y) := if swap then (y, x) else (x, y)
    let bit := topChain x.bits y.bits s.cells true
    { holds := defineChain x.bits y.bits s.cells true, checks := none'
      out := s.giveBit (if flip then 1 + bit else bit) }
  | .extreme greatest =>
    let less := topChain x.bits y.bits s.cells true
    let (kept, other) := if greatest then (y, x) else (x, y)
    { holds := defineChain x.bits y.bits s.cells true, checks := none'
      out := ⟨if s.needWord then some (choose less kept.wordOf other.wordOf) else none,
        if s.needBits then (kept.bits.zip other.bits).map fun (a, b) => choose less a b
        else []⟩ }
  | .equal =>
    let (holds, bit) := zeroTest (x.wordOf + y.wordOf) s.cells e.width
    { holds, checks := none', out := s.giveBit bit }
  | .inverse =>
    let w := s.cell 0
    { holds := s.zeroOff w, checks := s.check (x.wordOf * w + 1)
      out := ⟨if s.needWord then some w else none, []⟩ }
  | .divide =>
    let w := s.cell 0
    { holds := s.zeroOff w, checks := s.check (y.wordOf * w + 1)
      out := ⟨if s.needWord then some (x.wordOf * w) else none, []⟩ }
  | .root =>
    let r := s.cell 0
    { holds := [r * r + x.wordOf], checks := none'
      out := ⟨if s.needWord then some r else none, []⟩ }
  | .quotient remainder =>
    let n := e.width
    let q := s.cells.take n
    let r := (s.cells.drop n).take n
    let (prod, full, rest) := product q y.bits (s.cells.drop (2 * n))
    let (low, high) := (full.take n, full.drop n)
    let carries := rest.take (n - 1)
    let borrows := (rest.drop (n - 1)).take (n - 1)
    let (tests, zero) := zeroTest y.wordOf (rest.drop (2 * (n - 1))) n
    let below := topChain r y.bits borrows true
    { holds := prod ++ [pack high] ++ defineChain low r carries false ++
        [topChain low r carries false, chainWord [pack low, pack r, x.wordOf] carries] ++
        defineChain r y.bits borrows true ++ tests ++
        [(1 + zero) * (1 + below), zero * (pack q + Poly.const (mask n))]
      checks := none', out := s.give (if remainder then r else q) }
  | .quotientBy remainder 0 =>
    { holds := none', checks := none'
      out := if remainder then ⟨if s.needWord then some x.wordOf else none,
          if s.needBits then x.bits else []⟩
        else s.give (List.replicate e.width 1) }
  | .quotientBy remainder d =>
    let n := e.width
    let q := s.cells.take n
    let r := (s.cells.drop n).take n
    let highest := Nat.log2 d
    let shifted (place : ℕ) := (List.range n).map fun k => if place ≤ k then q.getD (k - place) 0
      else 0
    let places := (List.range (highest + 1)).filter d.testBit
    let (holds, prod, rest) := (places.drop 1).foldl
      (init := ([pack (q.drop (n - highest))], shifted (places.headD 0), s.cells.drop (2 * n)))
      fun (holds, prod, rest) place =>
        let term := shifted place
        let carries := rest.take (n - 1)
        (holds ++ defineChain prod term carries false ++ [topChain prod term carries false],
          digits (some prod) term carries, rest.drop (n - 1))
    let carries := rest.take (n - 1)
    let borrows := rest.drop (n - 1)
    let bound := (List.range n).map fun k => Poly.const (if d.testBit k then 1 else 0)
    { holds := holds ++ defineChain prod r carries false ++
        [topChain prod r carries false, chainWord [pack prod, pack r, x.wordOf] carries] ++
        defineChain r bound borrows true ++ [1 + topChain r bound borrows true]
      checks := none', out := s.give (if remainder then r else q) }
  | .gate .xor =>
    { holds := none', checks := none'
      out := ⟨if s.needWord then some (x.wordOf + y.wordOf) else none,
        if s.needBits then (x.bits.zip y.bits).map fun (a, b) => a + b else []⟩ }
  | .gate .and =>
    { holds := none', checks := none', out := s.give ((x.bits.zip y.bits).map fun (a, b) => a * b) }
  | .gate .or =>
    { holds := none', checks := none'
      out := s.give ((x.bits.zip y.bits).map fun (a, b) => a + b + a * b) }
  | .not =>
    { holds := none', checks := none'
      out := ⟨if s.needWord then some (x.wordOf + Poly.const (mask e.width)) else none,
        if s.needBits then x.bits.map (1 + ·) else []⟩ }
  | .index i =>
    let bits := x.bits
    let n := bits.length
    let moved := match i with
      | .shl k => (List.range n).map fun j => if k ≤ j then bits.getD (j - k) 0 else 0
      | .shr k => (List.range n).map fun j => bits.getD (j + k) 0
      | .rotl k => (List.range n).map fun j => bits.getD ((j + n - k) % n) 0
      | .rotr k => (List.range n).map fun j => bits.getD ((j + k) % n) 0
      | .bit p => [bits.getD p 0]
      | .low b => (List.range n).map fun j => if j < b then bits.getD j 0 else 0
      | .slice a b _ => ((s.operands.flatMap (·.bits)).drop a).take (b - a)
    { holds := none', checks := none', out := s.give moved }
  | .widen width =>
    { holds := none', checks := none'
      out := ⟨if s.needWord then some x.wordOf else none,
        if s.needBits then x.bits ++ List.replicate (width - x.bits.length) 0 else []⟩ }
  | .select =>
    let c := x.wordOf
    let (a, b) := (s.op 1, s.op 2)
    { holds := none', checks := none'
      out := ⟨if s.needWord then some (choose c a.wordOf b.wordOf) else none,
        if s.needBits then (List.range (scalarBits e.result)).map fun k =>
          choose c (a.bits.getD k 0) (b.bits.getD k 0)
        else []⟩ }
  | .fieldAdd =>
    { holds := none', checks := none'
      out := ⟨if s.needWord then some (x.wordOf + y.wordOf) else none, []⟩ }
  | .fieldMul =>
    { holds := none', checks := none'
      out := ⟨if s.needWord then some (x.wordOf * y.wordOf) else none, []⟩ }

/-- The most terms one polynomial inside `lower e s` holds before it is normalized, a sum's
or a product's alike, read off the terms of the faces and the cells it is built from
(`Faces.terms`). `nodeFaces` refuses a lowering past the cap before it builds anything. -/
def lowerTerms (e : Entry) (s : Site) : ℕ :=
  let (x, y) := (s.op 0, s.op 1)
  let bit (f : Faces) := f.bits.foldl (fun w b => max w b.terms.length) 0
  let bits (f : Faces) := (f.bits.map (·.terms.length)).sum
  let sizes := s.cells.map (·.terms.length)
  let (c, cs) := (sizes.foldl max 1, sizes.sum)
  let (n, wide) := (e.width, x.bits.length)
  let chain (a b : ℕ) := (a + c + 1) * (b + c + 1) + c
  let packed (k : ℕ) := if s.needWord then wide * k else k
  match e.lowering with
  | .add _ | .sub _ => max (chain (bit x) (bit y)) (x.terms + y.terms + cs)
  | .below .. => chain (bit x) (bit y) + 1
  | .negate false => max (chain 0 (bit x)) (x.terms + cs)
  | .negate true | .widen _ => x.terms
  | .not => x.terms + 1
  | .root => c * c + x.terms
  | .inverse => max (2 * c) (x.terms * c + 1)
  | .divide => max (2 * c) (max x.terms y.terms * c + 1)
  | .mul _ => max (2 * c * (bit x * bit y + c) + 2 * c) (wide * c + bit x * bit y)
  | .extreme _ => (chain (bit x) (bit y) + 1) * max 1 (max (x.terms + y.terms) (bit x + bit y))
  | .equal => max ((x.terms + y.terms) * c + c + 1) (c * c)
  | .quotient _ =>
    let tested := if n == 1 then y.terms + 1 else c
    let below := chain c (bit y)
    [2 * c * (bit y * c + c) + 2 * c, chain c c, below, 2 * n * c + x.terms + cs,
      y.terms * c + c + 1, c * c, (tested + 1) * (below + 1), tested * (n * c + 1)].foldl max 0
  | .quotientBy _ 0 => max x.terms n
  | .quotientBy _ d =>
    let grown := c * (2 * ((List.range (Nat.log2 d + 1)).filter d.testBit).length + 1)
    [chain grown c, n * grown + n * c + x.terms + cs, chain c 1 + 1].foldl max 0
  | .gate .xor | .fieldAdd => max (x.terms + y.terms) (bit x + bit y)
  | .gate .and => packed (bit x * bit y)
  | .gate .or => packed (bit x + bit y + bit x * bit y)
  | .index (.slice ..) =>
    if s.needWord then (s.operands.map bits).sum else (s.operands.map bit).foldl max 0
  | .index _ => if s.needWord then bits x else bit x
  | .select => (x.terms + 1) * ((s.op 1).terms + (s.op 2).terms)
  | .fieldMul => x.terms * y.terms

end Templates

section Nodes

/-- The most terms one polynomial of a table may hold: a node's normal
form or a sum or product in it, a face, a polynomial a lowering or
a gather builds, a root unfolded. A node past it has no normal form. -/
def rootCap : ℕ := 1 <<< 17

/-- The most terms each side of a seat may hold together:
Π's normal forms, and G's faces and entries. -/
def tableBudget : ℕ := 1 <<< 26

/-- The fewest terms a shared node's normal form holds before its
readers read it as its symbol: a shorter form costs a template no
more than the symbol does, and both sides then expand it alike. -/
def symbolTerms : ℕ := 16

/-- The most symbols the comparison of one group of roots unfolds before it refuses the group. -/
def unfoldSteps : ℕ := 64

/-- An argument as `prim::entry` reads it, a node by its index among G's. -/
def inputOf (cx : Context) : Graph.Arg → Option Input
  | .node m => (cx.nodes[m]?).map (.term ·.ty)
  | .const c => (cx.consts[c]?).map fun
    | .int n => .int n
    | .bool b => .constant (.word 1) (if b then 1 else 0)
    | .word w v => .constant (.word w) v
    | .field t v => .constant (.field t) v

/-- The control bit of selector `s`, on the column C places it on. -/
def control (env : Env) (o : Certificate.Offsets) (s : ℕ) : Except Refusal Poly :=
  match env.gateAt s with
  | some (_, c) => pure (column o c false)
  | none => throw (.record env.index s!"selector {s} has no control bit")

/-- Whether node `k` of the table, counted from its first, runs in no
frame of its scope, read on the first pass of each class of its scope. -/
def runsNowhereClasses (env : Env) (k : ℕ) : Bool :=
  let here := (env.scopes[k]?).getD none
  (frameBoxes env.lcs here).all fun D =>
    !env.runsAt k (passFrame env.lcs env.table.loops.length here (pointAt D (D.map fun _ => 0)))

/-- hkc's `asserted`: an `=` its assertion alone reads and nothing commits, whose operands the
assertion holds equal with no entry of its own. -/
def asserted (env : Env) (m : ℕ) : Bool :=
  let op : Option Graph.Op := (env.nodes[m - env.base.nodes]?).map (·.op)
  let isEqual : Bool := match op with
    | some (.prim name) => name == "=".toList
    | _ => false
  let byAssert := env.table.effects.any fun e =>
    e.kind matches .assert && (e.args.head?.map (isNode m)).getD false
  isEqual && byAssert && readers env.table m == 1 && (env.faceAt m).isNone

/-- The faces of a node reading fixed column `c` of G: the column's placement, or, where C places
neither its word nor its bits, its one-hot bits, the word the sum of each bit times its value and
each bit of the word the sum of the one-hot bits whose value has it (hkc's `marked`). -/
def columnFaces (env : Env) (o : Certificate.Offsets) (c : ℕ) (ty : Graph.Scalar)
    (needWord needBits : Bool) : Faces :=
  let fixed := env.body.columns.find? (·.index == c)
  let empty := (fixed.map fun p => p.word.isNone && p.count == 0).getD true
  match env.body.hots.find? (·.column == c), fixed with
  | some h, _ =>
    if empty then
      let values := h.values.map fun (low, high) => low + high * 2 ^ 128
      let cells := (List.range values.length).map fun j => column o (h.first + j) false
      let marked := values.zip cells
      let word := Poly.sum ((marked.filter (·.1 != 0)).map fun (v, cell) => Poly.scale v cell)
      let bits := (List.range (scalarBits ty)).map fun j =>
        Poly.sum ((marked.filter (·.1.testBit j)).map (·.2))
      ⟨if needWord then some word else none, if needBits then bits else []⟩
    else (fixed.map (placed o · ty false)).getD ⟨none, []⟩
  | none, some p => placed o p ty false
  | none, none => ⟨none, []⟩

/-- The faces an entry reads of its operands: a node's faces, a constant's word and bits at its
width, a static integer's at the width its entry gives it. -/
def operandFaces (env : Env) (faces : Array Faces) (e : Entry) (args : List Graph.Arg) :
    List Faces :=
  (args.take e.operands).zipIdx.map fun (a, k) =>
    match a with
    | .node m => faces.getD (m - env.base.nodes) default
    | .const c =>
      match env.cx.consts[c]? with
      | some (.word w v) => Faces.ofConst v w
      | some (.field t v) => Faces.ofConst v (towerBits t)
      | some (.bool b) => Faces.ofConst (if b then 1 else 0) 1
      | some (.int n) => Faces.ofConst n (e.widths.getD k 0)
      | none => default

/-- `hkc::eval::prim::Entry::check`: the faces a lowering reads whole, its readers' faces among
those it gives, and a slice's pieces exactly its width. -/
def validates (e : Entry) (operands : List Faces) (needWord needBits : Bool) : Bool :=
  let gives := !needBits || givesBits e.lowering
  match e.lowering with
  | .index (.slice _ _ total) =>
    gives && operands.all (!·.bits.isEmpty) && (operands.map (·.bits.length)).sum == total
  | _ =>
    gives && operands.zipIdx.all fun (f, k) =>
      let (word, bits) := readsOf e.lowering k needWord needBits
      let whole := f.bits.length == e.widths.getD k 0
      !(bits && !whole) && !(word && f.word.isNone && !whole)

/-- The cells an entry reads, in its kernel's order: each bit group on C's next cells, and the
field cell on C's field column, or on the node's own word where the result shares it. -/
def cellsFor (env : Env) (o : Certificate.Offsets) (m : ℕ) (e : Entry) (own : Option Poly)
    (shared : Bool) : Except Refusal (List Poly) := do
  let refuse := Refusal.record env.index
  let groups := cellsOf e.lowering e.width
  let wanted := (groups.map fun | .bits c => c | .field _ => 0).sum
  let held := env.cellAt m
  let (first, count) := ((held.map fun p => (p.first, p.count))).getD (0, 0)
  require (count == wanted)
    (refuse s!"node {m}'s entry commits {wanted} bit cells where C places {count}")
  let field := held.bind (·.word)
  require (field.isNone || groups.any (· matches .field _))
    (refuse s!"C places a field cell node {m}'s entry does not commit")
  let (cells, _) ← groups.foldlM (init := (([] : List Poly), first)) fun (cells, cursor) g =>
    match g with
    | .bits c =>
      pure (cells ++ (List.range c).map (fun j => column o (cursor + j) false), cursor + c)
    | .field t =>
      match shared, own, field with
      | true, some w, _ => pure (cells ++ [w], cursor)
      | false, _, some f => pure (cells ++ [whole o f (.field t) false], cursor)
      | _, _, _ => throw (refuse s!"node {m}'s entry commits a field cell C places nowhere")
  pure cells

/-- The rows an entry's checks hold on, read off C's groups for it: a gate C records for its
checks, every row where C records them under no gate, and no row where it records none, which
G's run allows only where the node runs in no frame. -/
def gatingFor (env : Env) (o : Certificate.Offsets) (k : ℕ) (e : Entry)
    (always : Lowered) : Except Refusal Gating := do
  let m := env.base.nodes + k
  if !writesChecks e.lowering then return .always
  let groups := env.body.roots.filter fun r => r.kind == .entry && r.demand == .node m
  match groups.findSome? fun r => match r.gate with
    | .bit s => some s
    | _ => none with
  | some s => pure (.bit (← control env o s))
  | none =>
    if 2 ≤ groups.length || (groups.length == 1 && always.holds.isEmpty) then pure .always
    else
      require (runsNowhereClasses env k)
        (.record env.index s!"node {m}'s checks hold on no row where G's run evaluates it")
      pure .never

/-- hkc's `arg_word`: a node's word face, packed from its bits where it has no word, or a
constant's coordinates. -/
def argWord (env : Env) (faces : Array Faces) : Graph.Arg → Except Refusal Poly
  | .node m =>
    match faces[m - env.base.nodes]? with
    | some f =>
      if f.word.isSome || !f.bits.isEmpty then pure f.wordOf
      else throw (.record env.index s!"node {m} is read and kept in no face")
    | none => throw (.record env.index s!"node {m} is no node of it")
  | .const c =>
    match env.cx.consts[c]? with
    | some k => pure (Poly.const (coordinates k))
    | none => throw (.record env.index s!"constant {c} is none of G's")

/-- hkc's `arg_bit`: bit `j` of a node's bit faces, or of a constant's coordinates. -/
def argBit (env : Env) (faces : Array Faces) (a : Graph.Arg) (j : ℕ) : Except Refusal Poly :=
  match a with
  | .node m =>
    match (faces[m - env.base.nodes]?).bind (·.bits[j]?) with
    | some b => pure b
    | none => throw (.record env.index s!"node {m} has no bit {j} to read")
  | .const c =>
    match env.cx.consts[c]? with
    | some k => pure (Poly.const (if (coordinates k).testBit j then 1 else 0))
    | none => throw (.record env.index s!"constant {c} is none of G's")

/-- hkc's `gather`: the element a one-hot fixed column picks, the first element plus, for each
one-hot bit, the bit times the gap from the first to the element its value names, word by word
or bit by bit. -/
def gatherFaces (env : Env) (o : Certificate.Offsets) (faces : Array Faces) (m : ℕ)
    (node : Graph.Node) (needWord needBits : Bool) : Except Refusal Faces := do
  let refuse := Refusal.record env.index
  let (index, elements) ← match node.args with
    | .node i :: elements => pure (i, elements)
    | _ => throw (refuse s!"gather {m} reads no index")
  let some first := elements.head? | throw (refuse s!"gather {m} gathers nothing")
  let op : Option Graph.Op := (env.nodes[index - env.base.nodes]?).map (·.op)
  let fixed ← match op with
    | some (.column c) => pure c
    | _ => throw (refuse s!"gather {m} is indexed by no fixed column")
  let some h := env.body.hots.find? (·.column == fixed) |
    throw (refuse s!"gather {m}'s index has no one-hot bits")
  let picked ← h.values.zipIdx.mapM fun ((low, high), k) =>
    match (if high == 0 then elements[low]? else none) with
    | some a => pure (column o (h.first + k) false, a)
    | none => throw (refuse s!"gather {m}'s index names no element of it")
  let word ← if needWord then do
      let f ← argWord env faces first
      let terms ← picked.mapM fun (on, a) => do pure (on * ((← argWord env faces a) + f))
      pure (some (Poly.sum (f :: terms)))
    else pure none
  let bits ← if needBits then
      (List.range (scalarBits node.ty)).mapM fun j => do
        let f ← argBit env faces first j
        let terms ← picked.mapM fun (on, a) => do pure (on * ((← argBit env faces a j) + f))
        pure (Poly.sum (f :: terms))
    else pure []
  pure ⟨word, bits⟩

/-- The most terms a gather's word or one of its bits sums before it is normalized:
the first element's, and for each one-hot bit the element's and the first's again. -/
def gatherTerms (env : Env) (faces : Array Faces) (node : Graph.Node) : ℕ :=
  let terms (a : Graph.Arg) : ℕ := match a with
    | .node m => ((faces[m - env.base.nodes]?).map Faces.terms).getD 0
    | .const _ => 1
  match node.args with
  | .node i :: first :: rest =>
    let hots := match (env.nodes[i - env.base.nodes]?).map (·.op) with
      | some (.column c) => ((env.body.hots.find? (·.column == c)).map (·.values.length)).getD 0
      | _ => 0
    terms first + hots * ((first :: rest).foldl (fun w a => max w (terms a)) 0 + terms first)
  | _ => 0

/-- The faces node `m`'s readers take of it, as C records them: its word, its bits, both or
neither. -/
def needsOf (env : Env) (m : ℕ) : Bool × Bool :=
  match ((env.needAt m).map (·.2) : Option Certificate.Faces) with
  | some .word => (true, false)
  | some .bits => (false, true)
  | some .both => (true, true)
  | _ => (false, false)

/-- Node `k`'s faces for its readers and its entry's lowering, on the faces of the nodes before
it: an entry for each builtin and select, `=` its assertion holds aside, whatever phase G marks it
with, which G's run never reads; a gather and a commit give faces a define holds where they are
committed, and write no entry roots; committed faces stand in for any but a fixed column's. -/
def nodeFaces (env : Env) (o : Certificate.Offsets) (cap : ℕ) (faces : Array Faces)
    (node : Graph.Node) (k : ℕ) : Except Refusal (Faces × Option Lowered) := do
  let refuse := Refusal.record env.index
  let m := env.base.nodes + k
  let own := (env.faceAt m).map (placed o · node.ty false)
  let (needWord, needBits) := needsOf env m
  let lowers := node.op matches .prim _ || node.op matches .select
  match node.op with
  | .column c => pure (columnFaces env o c node.ty needWord needBits, none)
  | .gather =>
    let (word, bits) := if own.isSome then (true, false) else (needWord, needBits)
    let summed := gatherTerms env faces node
    require (summed ≤ cap) (refuse s!"gather {m} sums {summed} terms, past the checker's {cap}")
    let out ← gatherFaces env o faces m node word bits
    pure (own.getD out, some ⟨[], [], out⟩)
  | .commit =>
    let some a := node.args.head? | throw (refuse s!"commit {m} commits nothing")
    let out : Faces := ⟨some (← argWord env faces a), []⟩
    pure (own.getD out, some ⟨[], [], out⟩)
  | op =>
    if !lowers || asserted env m then pure (own.getD ⟨none, []⟩, none)
    else
      let some inputs := node.args.mapM (inputOf env.cx) |
        throw (refuse s!"node {m} reads an argument G does not hold")
      let some e := entryOf op node.ty inputs |
        throw (refuse s!"node {m} lowers to no entry its roots could hold")
      let shared := own.isSome && resultCell e.lowering &&
        ((env.cellAt m).bind (·.word)).isNone
      let (needWord, needBits) := if own.isSome then (!shared, false) else (needWord, needBits)
      let operands := operandFaces env faces e node.args
      require (operands.length == e.operands && validates e operands needWord needBits)
        (refuse s!"node {m}'s lowering reads faces its operands do not have")
      let cells ← cellsFor env o m e (own.map (·.wordOf)) shared
      let site (g : Gating) : Site := ⟨operands, cells, needWord, needBits, g⟩
      let built := lowerTerms e (site .always)
      require (built ≤ cap) (refuse s!"node {m}'s lowering builds a polynomial of {built} terms, \
        past the checker's {cap}")
      let gating ← gatingFor env o k e (lower e (site .always))
      let lowered := lower e (site gating)
      let kept := if shared then { lowered with out := ⟨none, []⟩ } else lowered
      pure (own.getD lowered.out, some kept)

/-- The faces read through the arena: each the symbol of the node whose
normal form it is, where the arena reads that node as its symbol. -/
def Faces.through (ar : Arena) (f : Faces) : Faces :=
  ⟨f.word.map ar.symbolOf, f.bits.map ar.symbolOf⟩

/-- Node `m`'s faces read through the arena (`Faces.through`), none
past the arena's cap in what a reader takes of them (`Faces.terms`). -/
def viewed (env : Env) (ar : Arena) (m : ℕ) (f : Faces) : Except Refusal Faces := do
  let f := f.through ar
  let widest := f.terms
  require (widest ≤ ar.cap)
    (.record env.index s!"node {m}'s faces hold {widest} terms, past the checker's {ar.cap}")
  pure f

/-- Every node's faces for its readers, read through the arena (`viewed`), and every entry's
lowering, in node order (`nodeFaces`), none once they hold more terms than the arena's budget. -/
def nodePass (env : Env) (o : Certificate.Offsets) (ar : Arena) :
    Except Refusal (Array Faces × Array (Option Lowered)) := do
  let mut faces : Array Faces := #[]
  let mut entries : Array (Option Lowered) := #[]
  let mut held := 0
  for (node, k) in env.table.nodes.zipIdx do
    let (face, entry) ← nodeFaces env o ar.cap faces node k
    let face ← viewed env ar (env.base.nodes + k) face
    held := held + face.held + (entry.map Lowered.held).getD 0
    require (held ≤ ar.budget) (.record env.index s!"node {env.base.nodes + k} brings G's side \
      to {held} terms, past the checker's {ar.budget}")
    faces := faces.push face
    entries := entries.push entry
  pure (faces, entries)

end Nodes

section Groups

/-- A group's roots under its gate: each times its selector's control bit, or alone on every
row. -/
def gatedBy (env : Env) (o : Certificate.Offsets) (g : Certificate.Gate) (xs : List Poly) :
    Except Refusal (List Poly) :=
  match g with
  | .always => pure xs
  | .bit s => do
    let c ← control env o s
    pure (xs.map (c * ·))
  | _ => throw (.record env.index "a group other than a pin under a pin's gate")

/-- The templates a group may be, every one of which holds what its demand needs: one for each
kind, an assertion's operands equal only for an `=` of two folded into it (`asserted`), and for a
transition the state's next word against the value's, or bit by bit where the value's bits match
the state's. -/
def groupTemplates (env : Env) (o : Certificate.Offsets) (faces : Array Faces)
    (entries : Array (Option Lowered)) (r : Certificate.Roots) :
    Except Refusal (List (List Poly)) := do
  let refuse := Refusal.record env.index
  let base := env.base.nodes
  let ty (m : ℕ) := ((env.nodes[m - base]?).map (·.ty)).getD (.int 0)
  let at_ (m : ℕ) (next : Bool) : Except Refusal Faces :=
    match env.faceAt m with
    | some p => pure (placed o p (ty m) next)
    | none => throw (refuse s!"node {m} is held by roots and placed nowhere")
  let word := argWord env faces
  match r.kind, r.demand with
  | .define, .node m =>
    let some (some low) := entries[m - base]? | throw (refuse s!"node {m} has no entry to define")
    let some w := low.out.word | throw (refuse s!"node {m}'s entry gives no word to define")
    pure [← gatedBy env o r.gate [(← at_ m false).wordOf + w]]
  | .copy, .node m => pure [← gatedBy env o r.gate [(← at_ m true).wordOf + (← at_ m false).wordOf]]
  | .pin, .node m =>
    let off ← match r.gate with
      | .never => pure (1 : Poly)
      | .bit s => pure (1 + (← control env o s))
      | .disjoint s t => pure (1 + (← control env o s) + (← control env o t))
      | .either s t => pure ((1 + (← control env o s)) * (1 + (← control env o t)))
      | .always => throw (refuse s!"node {m} is pinned under no gate")
    pure [[off * (← at_ m false).wordOf]]
  | .packed, .node m =>
    let some p := env.faceAt m | throw (refuse s!"node {m} placed nowhere")
    let some w := p.word | throw (refuse s!"node {m} is packed and has no word column")
    let bits := (List.range p.count).map fun j => column o (p.first + j) false
    pure [[whole o w (ty m) false + pack bits]]
  | .tail, .tail t =>
    let some (first, count) := env.body.tails[t]? | throw (refuse s!"tail {t} is none of C's")
    pure [[pack ((List.range count).map fun j => column o (first + j) false)]]
  | .tie, .element s k =>
    let some a := ((env.args[s - base]?).bind (·[k]?)) |
      throw (refuse s!"stream {s} has no element {k}")
    pure [← gatedBy env o r.gate [(← at_ s false).wordOf + (← word a)]]
  | .seed, .start st =>
    let some start := env.table.loops.findSome? fun L =>
        (L.states.find? (·.node == st)).map (·.start) | throw (refuse s!"node {st} is no state")
    pure [← gatedBy env o r.gate [(← at_ st false).wordOf + (← word start)]]
  | .transition, .step st p =>
    let some next := env.table.loops.findSome? fun L => do
        let si ← L.states.findIdx? (·.node == st)
        let path ← L.paths[p]?
        path.next[si]? | throw (refuse s!"no path {p} passes state {st}")
    let state ← at_ st true
    let words ← gatedBy env o r.gate [state.wordOf + (← word next)]
    let bits ← match next with
      | .node v =>
        match faces[v - base]? with
        | some f =>
          if f.bits.length == state.bits.length && !f.bits.isEmpty then
            gatedBy env o r.gate ((state.bits.zip f.bits).map fun (a, b) => a + b)
          else pure []
        | none => pure []
      | .const _ => pure []
    pure (([words, bits] : List (List Poly)).filter fun xs => !xs.isEmpty)
  | .assert, .effect e =>
    let some a := (env.cx.effects[e]?).bind (·.args.head?) | throw (refuse s!"effect {e} has none")
    pure [← gatedBy env o r.gate [1 + (← word a)]]
  | .assertEq, .effect e =>
    let some (.node m) := (env.cx.effects[e]?).bind (·.args.head?) |
      throw (refuse s!"effect {e} asserts no node")
    let some [x, y] := (env.nodes[m - base]?).map (·.args) |
      throw (refuse s!"effect {e} asserts node {m}, which reads no two operands")
    require (asserted env m)
      (refuse s!"effect {e} asserts node {m}, no `=` it alone reads and C keeps in no column, the \
        one whose operands `:assert=` roots hold equal on its own row")
    pure [← gatedBy env o r.gate [(← word x) + (← word y)]]
  | .port, .port c k =>
    let some call := env.cx.calls[c]? | throw (refuse s!"call {c} is none of G's")
    let some a := call.args[k]? | throw (refuse s!"call {c} has no argument {k}")
    pure [← gatedBy env o r.gate [(← word (.node (call.results.1 + k))) + (← word a)]]
  | _, _ => throw (refuse s!"a group of {spelled (Certificate.kindText r.kind)} roots for \
      {spelled (Certificate.demandText r.demand)}, which no template covers")

/-- Roots in one order whatever order they came in. -/
def sorted (ps : List Poly) : List Poly :=
  ps.mergeSort fun a c => Poly.cmp a.terms c.terms != .gt

/-- Roots each divided by its first coefficient, in one order whatever order they came in. -/
def sortedMonic (ps : List Poly) : List Poly :=
  sorted (ps.map Poly.monic)

/-- Two lists of roots hold on the same traces: both in normal form, and equal as multisets
as they stand or, the costlier test, once each is divided by its first coefficient. -/
def sameRoots (want got : List Poly) : Bool :=
  want.all Poly.normal && got.all Poly.normal &&
    (sorted want == sorted got || sortedMonic want == sortedMonic got)

/-- How two groups of roots compare: the same (`sameRoots`), apart, or past
the checker's bounds, a symbol left to unfold where the bounds allow no more. -/
inductive Compared where
  | same
  | apart
  | past
deriving DecidableEq

/-- The highest symbol `want` and `got` hold, with its node's normal form,
where both groups are in normal form: the next unfolding of their comparison. -/
def unfoldable (ar : Arena) (want got : List Poly) : Option (ℕ × Poly) :=
  if want.all Poly.normal && got.all Poly.normal then
    (Poly.topSymbol (want ++ got)).bind fun k => (ar.form k).map (k, ·)
  else none

/-- How `want` and `got` compare (`Compared`): as they stand, then after each unfolding of
the highest symbol either holds into its node's normal form (`unfoldable`), at most `steps`
of them, each within the arena's cap on the terms it multiplies out (`Poly.unfoldTerms`). -/
def compared (ar : Arena) : ℕ → List Poly → List Poly → Compared
  | 0, want, got =>
    if sameRoots want got then .same
    else if (unfoldable ar want got).isSome then .past
    else .apart
  | steps + 1, want, got =>
    if sameRoots want got then .same
    else
      match unfoldable ar want got with
      | none => .apart
      | some (k, q) =>
        if (want ++ got).all (Poly.unfoldTerms k q · ≤ ar.cap) then
          compared ar steps (want.map (Poly.unfold k q)) (got.map (Poly.unfold k q))
        else .past

/-- First root of `got` not in `want`, and the one `whose` demands in its place, for a refusal. -/
def firstApart (whose : String) (want got : List Poly) : String :=
  match ((sortedMonic got).zip (sortedMonic want)).find? fun (g, w) => g != w with
  | some (g, w) => s!"the program holds {g.text 4} where {whose} demands {w.text 4}"
  | none => s!"the program holds {got.length} roots where {whose} demands {want.length}"

/-- The refusal of group `what`, whose roots `got` are none of `wants`: at the
checker's bounds where a comparison stopped at them, else at the first root apart. -/
def groupApart (ar : Arena) (what : String) (count : ℕ) (wants : List (List Poly))
    (got : List Poly) : String :=
  let apart := firstApart "G" (wants.headD []) got
  if wants.any fun w => w.length == count && compared ar unfoldSteps w got == .past then
    s!"{what} is not what G demands within the checker's {unfoldSteps} unfoldings of \
      {ar.cap} terms a root: {apart}"
  else s!"{what} is not what G demands: {apart}"

/-- The source virtual column `v` of the table reads: itself whole without an expander. -/
def sourceOf (t : Table) (v : ℕ) : Option Source :=
  match t.expander with
  | some x => x.sources[v]?
  | none => some (.whole v)

/-- The source each virtual column of the table reads, in column order, where the table
has an expander: `sourceOf`'s list as an array, built once for a table's many reads. -/
def expanded (t : Table) : Option (Array Source) := t.expander.map (·.sources.toArray)

/-- `sourceOf`, read off `expanded`: a column without an expander reads itself whole. -/
def sourceIn (sources : Option (Array Source)) (v : ℕ) : Option Source :=
  match sources with
  | some xs => xs[v]?
  | none => some (.whole v)

/-- The virtual column of the table that reads `s`. -/
def virtualOf (t : Table) (s : Source) : Option ℕ :=
  match t.expander with
  | some x => x.sources.findIdx? (· == s)
  | none =>
    match s with
    | .whole c => some c
    | .bit .. => none

/-- Whether a fixed shape holds zero on every row. -/
def zeroShape : FixedShape → Bool
  | .periodic _ vs | .dense vs | .cadence _ _ _ vs => vs.all (Coords.toNat · == 0)
  | .sparse es => es.all fun e => Coords.toNat e.2 == 0
  | .segments ss => ss.all (·.values.all (Coords.toNat · == 0))
  | .custom bits => bits.all (!·)
  | .lastRow | .firstRow => false

/-- Every committed value's faces are its value, the premise of `Heka.Face`: never a node
reading a fixed column, whose readers read the column's cells on their own row, where
`copiesClasses` checks them against the node's row; no bits or every bit of the value; a word read
alone on a column as wide as the value; and a word with bits either tied to them by
`packed` roots, or read off the very column whose low bits they are, the column's bits
above them held at zero by tail roots or zero columns, a word on a bit tied to a bit face by
`packed` roots alone. A bit face sits on a bit column, which the placement's types hold. -/
def facesHold (env : Env) (t : Table) (o : Certificate.Offsets) : Checked := do
  let refuse := Refusal.record env.index
  let b := env.body
  let sources := expanded t
  let held (v : ℕ) := (b.tails ++ b.zeros).any fun (first, count) => first ≤ v && v < first + count
  for p in b.faces do
    let m := p.index
    let some node := env.nodes[m - env.base.nodes]? | throw (refuse s!"node {m} is none")
    let n := scalarBits node.ty
    require (!(node.op matches .column _))
      (refuse s!"node {m} reads a fixed column, whose cells its readers read, and C commits it")
    require (p.count == 0 || p.count == n)
      (refuse s!"node {m} has {p.count} bit faces where its value has {n} bits")
    let packed := b.roots.any fun r => r.kind == .packed && r.demand == .node m
    match p.word with
    | none => pure ()
    | some w =>
      if limbs node.ty == 2 then
        require (p.count == 0 || packed) (refuse s!"node {m}'s word and bits are tied by nothing")
      else
        match sourceIn sources (o.columns + w) with
        | some (.bit ..) =>
          require (n == 1) (refuse s!"node {m}'s word of {n} bits sits on a bit")
          require (p.count == 0 || packed)
            (refuse s!"node {m}'s word on a bit and its bit face are tied by nothing")
        | some (.whole phys) =>
          let storage := ((t.layout[phys]?).map ColumnType.width).getD 0
          if p.count == 0 then
            require (storage == n)
              (refuse s!"node {m}'s word sits on a column of {storage} bits, its value {n}")
          else if !packed then
            let views := (List.range p.count).all fun k =>
              sourceIn sources (o.columns + p.first + k) == some (.bit phys k)
            require views
              (refuse s!"node {m}'s bits are not its word column's and no roots tie them")
            for k in List.range' p.count (storage - p.count) do
              match virtualOf t (.bit phys k) with
              | some v =>
                require (o.columns ≤ v && held (v - o.columns))
                  (refuse s!"bit {k} of node {m}'s word column is held at zero by nothing")
              | none => throw (refuse s!"bit {k} of node {m}'s word column is read by no column")
        | none => throw (refuse s!"node {m}'s word column is past the table's")
  for (first, count) in b.zeros do
    for j in List.range count do
      match t.pin (o.columns + first + j) with
      | some shape => require (zeroShape shape) (refuse s!"zero column {first + j} is not zero")
      | none => throw (refuse s!"zero column {first + j} is not fixed")

/-- Every group G's run needs is among C's, checked a class at a time. Each tail needs its
roots, which `facesHold` takes as holding its bits at zero, and each committed entry that
has a word and runs on some class needs a define. A transition is needed from each class of
the passes before a class a state is live in, and an assertion where its selector marks a class.
A live committed stream needs a tie on each element it reads, one pass of its live classes at
a time, as its elements are one to a pass, except an element that is an input C commits nowhere,
whose one cell is the stream's on that pass, as no other stream row reads it (`tape`). -/
def demandedClasses (env : Env) (cl : ClassLiveness) (entries : Array (Option Lowered)) :
    Checked := do
  let refuse := Refusal.record env.index
  let b := env.body
  let fuel := env.table.loops.length
  let held : Std.HashSet (Certificate.Kind × Certificate.Demand) :=
    Std.HashSet.ofList (b.roots.map fun r => (r.kind, r.demand))
  let has (kind : Certificate.Kind) (d : Certificate.Demand) := held.contains (kind, d)
  for (_, t) in b.tails.zipIdx do
    require (has .tail (.tail t)) (refuse s!"tail {t} is held at zero by no roots")
  for (e, k) in entries.zipIdx do
    let m := env.base.nodes + k
    match e with
    | some low =>
      let committed := (env.faceAt m).isSome
      if committed && low.out.word.isSome && !runsNowhereClasses env k then
        require (has .define (.node m)) (refuse s!"node {m} is committed and nothing defines it")
    | none => pure ()
  for (L, l) in env.table.loops.zipIdx do
    let classes := frameBoxes env.lcs (some l)
    for st in L.states do
      let k := st.node - env.base.nodes
      for (D, c) in classes.zipIdx do
        if !isLive cl.live k c then continue
        let some Q := D.getLast? | continue
        let some J := Q.inter ⟨1, 1, L.trip⟩ | continue
        let before := D.dropLast ++ [⟨J.first - 1, J.step, J.count⟩]
        for (C, _) in env.meeting (some l) before do
          let some B := boxInter before C | continue
          let prev := passFrame env.lcs fuel (some l) (pointAt B (B.map fun _ => 0))
          let some p := firstPath env.cx.graph prev.inside L.paths | continue
          require (has .transition (.step st.node p))
            (refuse s!"state {st.node} is live and path {p} passes it with no transition")
  for (e, i) in env.table.effects.zipIdx do
    let index := env.base.effects + i
    if e.kind matches .assert then
      let marked ← env.markedBoxes (e.owner.map (· - env.base.loops)) e.selector
        s!"effect {index}"
      if !marked.isEmpty then
        require (has .assert (.effect index) || has .assertEq (.effect index))
          (refuse s!"effect {index} asserts on rows no group of roots holds")
  let streamed (node : Graph.Node) (s : ℕ) : Bool :=
    node.op matches .stream && !env.table.tapes.any (·.1 == env.base.nodes + s)
  for (node, s) in env.table.nodes.zipIdx do
    let m := env.base.nodes + s
    if streamed node s && (env.faceAt m).isSome then
      let some l := (env.scopes[s]?).getD none | throw (refuse s!"stream {m} is in no loop")
      for (D, c) in (frameBoxes env.lcs (some l)).zipIdx do
        let first := passFrame env.lcs fuel (some l) (pointAt D (D.map fun _ => 0))
        if !(env.runsAt s first && isLive cl.live s c) then continue
        for y in points D do
          let k := (passFrame env.lcs fuel (some l) y).index
          let alone : Bool := match ((env.args[s]?).getD #[])[k]? with
            | some (.node a) =>
              ((env.nodes[a - env.base.nodes]?).map (·.op matches .input _)).getD false &&
                (env.faceAt a).isNone
            | _ => false
          if !alone then
            require (has .tie (.element m k))
              (refuse s!"stream {m} holds element {k} on a row no tie holds")

/-- Rank of each group of `roots` among the entry groups before it that name its node,
and the count of entry groups naming each of the `size` nodes from `base`, in one scan of
the groups. A group naming a node outside them is ranked by searching the groups before it. -/
def entryRanks (base size : ℕ) (roots : List Certificate.Roots) : Array ℕ × Array ℕ :=
  go 0 roots #[] (Array.replicate size 0)
where
  go (i : ℕ) : List Certificate.Roots → Array ℕ → Array ℕ → Array ℕ × Array ℕ
    | [], ranks, counts => (ranks, counts)
    | r :: rest, ranks, counts =>
      match r.kind, r.demand with
      | .entry, .node m =>
        if base ≤ m ∧ m - base < size then
          go (i + 1) rest (ranks.push ((counts[m - base]?).getD 0))
            (counts.modify (m - base) (· + 1))
        else
          go (i + 1) rest (ranks.push ((roots.take i).filter fun s =>
            s.kind == .entry && s.demand == .node m).length) counts
      | _, _ => go (i + 1) rest (ranks.push 0) counts

/-- Every group of roots C names for the table is a template of its demand, as G and
C's placement build it, on the roots of Π it names, read through the arena; every
entry's roots are among them, every group G's run needs is there (`demandedClasses`),
and every committed value's faces are its value (`facesHold`). -/
def roots (env : Env) (cl : ClassLiveness) (t : Table) (o : Certificate.Offsets) (ar : Arena) :
    Checked := do
  let refuse := Refusal.record env.index
  let (faces, entries) ← nodePass env o ar
  let expected : Array (List (List Poly)) := entries.map fun e => match e with
    | some low => ([low.holds, low.checks] : List (List Poly)).filter fun xs => !xs.isEmpty
    | none => []
  let ranked := entryRanks env.base.nodes expected.size env.body.roots
  let programRoots := t.ast.roots.toArray
  let mut at_ := o.roots
  for (r, i) in env.body.roots.zipIdx do
    let what := s!"its group of {spelled (Certificate.kindText r.kind)} roots for \
      {spelled (Certificate.demandText r.demand)}"
    let wants ← match r.kind, r.demand with
      | .entry, .node m =>
        match (expected[m - env.base.nodes]?).bind (·[(ranked.1[i]?).getD 0]?) with
        | some w => pure [w]
        | none => throw (refuse s!"{what} is more than its entry writes")
      | _, _ => groupTemplates env o faces entries r
    let got ← (List.range r.count).mapM fun k =>
      match programRoots[at_ + k]? with
      | some node =>
        match ar.form node with
        | some p => pure p
        | none => throw (refuse s!"{what}: the program's root {at_ + k} lies past the checker's \
            bounds, {ar.cap} terms a node and {ar.budget} a table")
      | none => throw (refuse s!"{what} runs past the program's roots")
    if !wants.any fun w => w.length == r.count && compared ar unfoldSteps w got == .same then
      throw (refuse (groupApart ar what r.count wants got))
    at_ := at_ + r.count
  for (groups, k) in expected.zipIdx do
    let m := env.base.nodes + k
    let held := (ranked.2[k]?).getD 0
    require (held == groups.length)
      (refuse s!"node {m}'s entry writes {groups.length} groups of roots and C names {held}")
  demandedClasses env cl entries
  facesHold env t o

end Groups

end Heka.Check
