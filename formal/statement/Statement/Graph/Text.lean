-- SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
-- SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
-- SPDX-License-Identifier: MIT OR Apache-2.0

module

public import Mathlib.Data.Nat.Digits.Defs
public import Statement.Graph.Data

/-!
# The canonical text of G

hkc prints G as Heka data, one record per line (`hkc::eval::stage::text`), and that text is the G
a checker reads: the bytes a reviewer reads are the bytes checked. `Graph.encode` writes the text
and `Graph.decode` reads it back. The text is a strict subset of Heka data in which every value
has one spelling: `[:version 1]` first, then the files and the constants, the columns, the reads,
and each table with its nodes, loops, calls, effects, guards, tapes and results, every record on a
line of its own with single spaces between its parts.

Numbers are decimal without leading zeros, except a field constant's coordinates, which are
lowercase hexadecimal after `0x`, as Heka prints a field element. A name is a run of printable
ASCII characters that delimit nothing, and a file label a run inside quotes with neither a quote
nor a backslash: the decoder refuses anything else rather than read an escape.

The reader (`Text.graph`) expects exactly what the encoder writes and refuses at the first
character that departs from it; besides the characters, a node's index must be its place in the
text, a results record must hold an operand, a gf256 column value's low half must be below 2¹²⁸,
and a gf256 constant whose high half is zero must be written flat. `Graph.decode` accepts what the
reader reads only where encoding it gives back the text, which makes every accepted text the
encoding of its graph by construction.
-/

@[expose] public section

namespace Statement.Graph

namespace Text

/-- The characters that end a token. -/
def isDelim (c : Char) : Bool :=
  c == ' ' || c == '\n' || c == '[' || c == ']' || c == '(' || c == ')' || c == '"'

def isTokenChar (c : Char) : Bool := 33 ≤ c.toNat && c.toNat ≤ 126 && !isDelim c

def isLabelChar (c : Char) : Bool := 32 ≤ c.toNat && c.toNat ≤ 126 && c != '"' && c != '\\'

def decDigit (d : ℕ) : Char := Char.ofNat (48 + d)

def hexDigit (d : ℕ) : Char := if d < 10 then Char.ofNat (48 + d) else Char.ofNat (87 + d)

def decValue (c : Char) : Option ℕ := if '0' ≤ c ∧ c ≤ '9' then some (c.toNat - 48) else none

def hexValue (c : Char) : Option ℕ :=
  if '0' ≤ c ∧ c ≤ '9' then some (c.toNat - 48)
  else if 'a' ≤ c ∧ c ≤ 'f' then some (c.toNat - 87)
  else none

/-- A natural in base `base`, most significant digit first, without leading zeros. -/
def digitsText (digit : ℕ → Char) (base n : ℕ) : List Char :=
  if n = 0 then ['0'] else ((Nat.digits base n).map digit).reverse

def decText (n : ℕ) : List Char := digitsText decDigit 10 n

def hexText (n : ℕ) : List Char := '0' :: 'x' :: digitsText hexDigit 16 n

def intText (z : ℤ) : List Char := if z < 0 then '-' :: decText z.natAbs else decText z.natAbs

/-- The natural a run of digits spells in base `base`, refusing a leading zero. -/
def ofDigits? (value : Char → Option ℕ) (base : ℕ) (t : List Char) : Option ℕ :=
  if t = ['0'] then some 0
  else if t = [] ∨ t.head? = some '0' then none
  else (t.mapM value).map fun ds => Nat.ofDigits base ds.reverse

def ofDec? (t : List Char) : Option ℕ := ofDigits? decValue 10 t

def ofHex? (t : List Char) : Option ℕ :=
  if t.take 2 = ['0', 'x'] then ofDigits? hexValue 16 (t.drop 2) else none

/-- The integer a decimal token spells, a minus sign before a nonzero magnitude. -/
def ofInt? (t : List Char) : Option ℤ :=
  if t.head? = some '-' then
    (ofDec? t.tail).bind fun n => if n = 0 then none else some (-(n : ℤ))
  else (ofDec? t).map Int.ofNat

/-- A parser reads a value off the head of its input and returns the rest of the input. -/
abbrev Parser (α : Type) := List Char → Option (α × List Char)

/-- The longest run of token characters at the head of the input, refused where empty. -/
def token : Parser (List Char) := fun s =>
  match s.takeWhile isTokenChar with
  | [] => none
  | t => some (t, s.dropWhile isTokenChar)

def char (c : Char) : Parser Unit := fun s =>
  match s with
  | d :: s => if d = c then some ((), s) else none
  | [] => none

def lit (l : List Char) : Parser Unit := fun s =>
  if l.isPrefixOf s then some ((), s.drop l.length) else none

def nat : Parser ℕ := fun s => do
  let (t, s) ← token s
  let n ← ofDec? t
  pure (n, s)

def int : Parser ℤ := fun s => do
  let (t, s) ← token s
  let z ← ofInt? t
  pure (z, s)

def hex : Parser ℕ := fun s => do
  let (t, s) ← token s
  let n ← ofHex? t
  pure (n, s)

def optText : Option ℕ → List Char
  | none => "nil".toList
  | some n => decText n

def optNat : Parser (Option ℕ) := fun s => do
  let (t, s) ← token s
  if t = "nil".toList then pure (none, s)
  else do
    let n ← ofDec? t
    pure (some n, s)

def optNameText : Option (List Char) → List Char
  | none => "nil".toList
  | some t => t

def optName : Parser (Option (List Char)) := fun s => do
  let (t, s) ← token s
  if t = "nil".toList then pure (none, s) else pure (some t, s)

def labelText (t : List Char) : List Char := '"' :: t ++ ['"']

def label : Parser (List Char) := fun s =>
  if s.head? = some '"' then
    let rest := s.tail.dropWhile isLabelChar
    if rest.head? = some '"' then some (s.tail.takeWhile isLabelChar, rest.tail) else none
  else none

/-- Items `print` writes, one space apart. -/
def sepText {α : Type} (print : α → List Char) : List α → List Char
  | [] => []
  | a :: as => print a ++ as.flatMap fun b => ' ' :: print b

/-- Items `p` reads, one space apart, at most one for each
character of `fuel`. -/
def sepBy {α : Type} (p : Parser α) : List Char → Parser (List α)
  | [] => fun _ => none
  | _ :: fuel => fun s => do
    let (a, s) ← p s
    if s.head? = some ' ' then do
      let (as, s) ← sepBy p fuel s.tail
      pure (a :: as, s)
    else pure ([a], s)

def vectorText {α : Type} (print : α → List Char) (as : List α) : List Char :=
  '[' :: sepText print as ++ [']']

def vector {α : Type} (p : Parser α) : Parser (List α) := fun s =>
  if s.take 2 = ['[', ']'] then some ([], s.drop 2)
  else if s.head? = some '[' then do
    let (as, s) ← sepBy p s.tail s.tail
    let ((), s) ← char ']' s
    pure (as, s)
  else none

def pairText (p : ℕ × ℕ) : List Char := '[' :: decText p.1 ++ ' ' :: decText p.2 ++ [']']

def pair : Parser (ℕ × ℕ) := fun s => do
  let ((), s) ← char '[' s
  let (a, s) ← nat s
  let ((), s) ← char ' ' s
  let (b, s) ← nat s
  let ((), s) ← char ']' s
  pure ((a, b), s)

def spanText (span : Span) : List Char :=
  '[' :: decText span.file ++ ' ' :: decText span.start ++ ' ' :: decText span.stop ++ [']']

def span : Parser Span := fun s => do
  let ((), s) ← char '[' s
  let (file, s) ← nat s
  let ((), s) ← char ' ' s
  let (start, s) ← nat s
  let ((), s) ← char ' ' s
  let (stop, s) ← nat s
  let ((), s) ← char ']' s
  pure ({ file, start, stop }, s)

/-- A form `(head n)` around a natural. -/
def appText (head : List Char) (n : ℕ) : List Char := '(' :: head ++ ' ' :: decText n ++ [')']

/-- The head and the natural of a form `(head n)`. -/
def app : Parser (List Char × ℕ) := fun s => do
  let ((), s) ← char '(' s
  let (head, s) ← token s
  let ((), s) ← char ' ' s
  let (n, s) ← nat s
  let ((), s) ← char ')' s
  pure ((head, n), s)

def towerText : Tower → List Char
  | .gf8 => "gf8".toList
  | .gf16 => "gf16".toList
  | .gf32 => "gf32".toList
  | .gf64 => "gf64".toList
  | .gf128 => "gf128".toList
  | .gf256 => "gf256".toList

def wordText : ℕ → List Char
  | 1 => "bit".toList
  | 8 => "u8".toList
  | 16 => "u16".toList
  | 32 => "u32".toList
  | 64 => "u64".toList
  | w => appText ['u'] w

def scalarText : Scalar → List Char
  | .word w => wordText w
  | .field t => towerText t
  | .int v => appText "integer".toList v

def scalarOf? (t : List Char) : Option Scalar :=
  if t = "bit".toList then some (.word 1)
  else if t = "u8".toList then some (.word 8)
  else if t = "u16".toList then some (.word 16)
  else if t = "u32".toList then some (.word 32)
  else if t = "u64".toList then some (.word 64)
  else if t = "gf8".toList then some (.field .gf8)
  else if t = "gf16".toList then some (.field .gf16)
  else if t = "gf32".toList then some (.field .gf32)
  else if t = "gf64".toList then some (.field .gf64)
  else if t = "gf128".toList then some (.field .gf128)
  else if t = "gf256".toList then some (.field .gf256)
  else none

def scalar : Parser Scalar := fun s =>
  if s.head? = some '(' then do
    let ((head, n), s) ← app s
    if head = ['u'] then
      if n = 1 ∨ n = 8 ∨ n = 16 ∨ n = 32 ∨ n = 64 then none else pure (.word n, s)
    else if head = "integer".toList then pure (.int n, s)
    else none
  else do
    let (t, s) ← token s
    let ty ← scalarOf? t
    pure (ty, s)

def opText : Op → List Char
  | .placeholder => "placeholder".toList
  | .input n => appText "input".toList n
  | .state => "state".toList
  | .hint => "hint".toList
  | .prim name => "(prim ".toList ++ name ++ [')']
  | .select => "select".toList
  | .stream => "stream".toList
  | .gather => "gather".toList
  | .commit => "commit".toList
  | .recurred => "recurred".toList
  | .returned n => appText "returned".toList n
  | .column n => appText "column".toList n

def opOf? (t : List Char) : Option Op :=
  if t = "placeholder".toList then some .placeholder
  else if t = "state".toList then some .state
  else if t = "hint".toList then some .hint
  else if t = "select".toList then some .select
  else if t = "stream".toList then some .stream
  else if t = "gather".toList then some .gather
  else if t = "commit".toList then some .commit
  else if t = "recurred".toList then some .recurred
  else none

def op : Parser Op := fun s =>
  if "(prim ".toList.isPrefixOf s then do
    let (name, s) ← token (s.drop 6)
    let ((), s) ← char ')' s
    pure (.prim name, s)
  else if s.head? = some '(' then do
    let ((head, n), s) ← app s
    if head = "input".toList then pure (.input n, s)
    else if head = "returned".toList then pure (.returned n, s)
    else if head = "column".toList then pure (.column n, s)
    else none
  else do
    let (t, s) ← token s
    let o ← opOf? t
    pure (o, s)

def phaseText : Phase → List Char
  | .static => ":static".toList
  | .fixed => ":fixed".toList
  | .witness => ":witness".toList

def phase : Parser Phase := fun s => do
  let (t, s) ← token s
  if t = ":static".toList then pure (.static, s)
  else if t = ":fixed".toList then pure (.fixed, s)
  else if t = ":witness".toList then pure (.witness, s)
  else none

def seedKindText : SeedKind → List Char
  | .secret => ":secret".toList
  | .«public» => ":public".toList
  | .state => ":state".toList
  | .counter => ":counter".toList
  | .hint => ":hint".toList
  | .argument => ":argument".toList
  | .returned => ":returned".toList

def seedKind : Parser SeedKind := fun s => do
  let (t, s) ← token s
  if t = ":secret".toList then pure (.secret, s)
  else if t = ":public".toList then pure (.«public», s)
  else if t = ":state".toList then pure (.state, s)
  else if t = ":counter".toList then pure (.counter, s)
  else if t = ":hint".toList then pure (.hint, s)
  else if t = ":argument".toList then pure (.argument, s)
  else if t = ":returned".toList then pure (.returned, s)
  else none

def rowsText : Rows → List Char
  | .every => ":every".toList
  | .marked c => appText "marked".toList c
  | .never => ":never".toList

def rows : Parser Rows := fun s =>
  if s.head? = some '(' then do
    let ((head, n), s) ← app s
    if head = "marked".toList then pure (.marked n, s) else none
  else do
    let (t, s) ← token s
    if t = ":every".toList then pure (.every, s)
    else if t = ":never".toList then pure (.never, s)
    else none

def argText : Arg → List Char
  | .node n => decText n
  | .const n => appText ['c'] n

def arg : Parser Arg := fun s =>
  if s.head? = some '(' then do
    let ((head, n), s) ← app s
    if head = ['c'] then pure (.const n, s) else none
  else do
    let (n, s) ← nat s
    pure (.node n, s)

def argsText (args : List Arg) : List Char := vectorText argText args

def args : Parser (List Arg) := vector arg

def halfText (n : ℕ) : List Char := "(as gf128 ".toList ++ hexText n ++ [')']

/-- A tower element's coordinates and the closing parenthesis: flat in hexadecimal, or for a gf256
element past 2¹²⁸ its two gf128 halves, low first. -/
def elementText (t : Tower) (v : ℕ) : List Char :=
  if t = .gf256 ∧ 2 ^ 128 ≤ v then
    '[' :: halfText (v % 2 ^ 128) ++ ' ' :: halfText (v / 2 ^ 128) ++ "])".toList
  else hexText v ++ [')']

def constText : Constant → List Char
  | .int n => decText n
  | .bool b => if b then "true".toList else "false".toList
  | .word w v => "(as ".toList ++ wordText w ++ ' ' :: decText v ++ [')']
  | .field t v => "(as ".toList ++ towerText t ++ ' ' :: elementText t v

/-- A gf128 constant `(as gf128 0x…)`, as a half of a gf256 one. -/
def half : Parser ℕ := fun s => do
  let ((), s) ← lit "(as gf128 ".toList s
  let (n, s) ← hex s
  let ((), s) ← char ')' s
  pure (n, s)

/-- A tower element after `(as gfK `: flat, or for gf256 past 2¹²⁸ its two gf128 halves. -/
def element (t : Tower) : Parser ℕ := fun s =>
  if t = .gf256 ∧ s.head? = some '[' then do
    let (low, s) ← half s.tail
    let ((), s) ← char ' ' s
    let (high, s) ← half s
    let ((), s) ← lit "])".toList s
    if low < 2 ^ 128 ∧ high ≠ 0 then pure (high * 2 ^ 128 + low, s) else none
  else do
    let (v, s) ← hex s
    let ((), s) ← char ')' s
    if t = .gf256 ∧ 2 ^ 128 ≤ v then none else pure (v, s)

def constant : Parser Constant := fun s =>
  if s.head? = some '(' then do
    let ((), s) ← lit "(as ".toList s
    let (ty, s) ← scalar s
    let ((), s) ← char ' ' s
    match ty with
    | .word w => do
      let (v, s) ← nat s
      let ((), s) ← char ')' s
      pure (.word w v, s)
    | .field t => do
      let (v, s) ← element t s
      pure (.field t v, s)
    | .int _ => none
  else do
    let (t, s) ← token s
    if t = "true".toList then pure (.bool true, s)
    else if t = "false".toList then pure (.bool false, s)
    else do
      let n ← ofDec? t
      pure (.int n, s)

/-- A column value: its tower coordinates in decimal, as two 128-bit halves, low first, in a
gf256 column. -/
def valueText (wide : Bool) (v : ℕ) : List Char :=
  if wide then pairText (v % 2 ^ 128, v / 2 ^ 128) else decText v

def value (wide : Bool) : Parser ℕ := fun s =>
  if wide then do
    let ((low, high), s) ← pair s
    if low < 2 ^ 128 then pure (high * 2 ^ 128 + low, s) else none
  else nat s

def shapeText (wide : Bool) : Shape → List Char
  | .cadence stride count origin values =>
    '(' :: "cadence".toList ++ ' ' :: decText stride ++ ' ' :: decText count ++
      ' ' :: decText origin ++ ' ' :: vectorText (valueText wide) values ++ [')']
  | .segments runs values =>
    '(' :: "segments".toList ++ ' ' :: vectorText pairText runs ++
      ' ' :: vectorText (valueText wide) values ++ [')']
  | .sparse rows values =>
    '(' :: "sparse".toList ++ ' ' :: vectorText decText rows ++
      ' ' :: vectorText (valueText wide) values ++ [')']
  | .dense values => '(' :: "dense".toList ++ ' ' :: vectorText (valueText wide) values ++ [')']

def shape (wide : Bool) : Parser Shape := fun s => do
  let ((), s) ← char '(' s
  let (head, s) ← token s
  let ((), s) ← char ' ' s
  if head = "cadence".toList then do
    let (stride, s) ← nat s
    let ((), s) ← char ' ' s
    let (count, s) ← nat s
    let ((), s) ← char ' ' s
    let (origin, s) ← nat s
    let ((), s) ← char ' ' s
    let (values, s) ← vector (value wide) s
    let ((), s) ← char ')' s
    pure (.cadence stride count origin values, s)
  else if head = "segments".toList then do
    let (runs, s) ← vector pair s
    let ((), s) ← char ' ' s
    let (values, s) ← vector (value wide) s
    let ((), s) ← char ')' s
    pure (.segments runs values, s)
  else if head = "sparse".toList then do
    let (rows, s) ← vector nat s
    let ((), s) ← char ' ' s
    let (values, s) ← vector (value wide) s
    let ((), s) ← char ')' s
    pure (.sparse rows values, s)
  else if head = "dense".toList then do
    let (values, s) ← vector (value wide) s
    let ((), s) ← char ')' s
    pure (.dense values, s)
  else none

def isWide (ty : Scalar) : Bool := ty == .field .gf256

def columnText (column : Column) : List Char :=
  "[:column ".toList ++ scalarText column.ty ++ ' ' :: decText column.owner ++
    ' ' :: shapeText (isWide column.ty) column.shape ++ "]\n".toList

def column : Parser Column := fun s => do
  let ((), s) ← lit "[:column ".toList s
  let (ty, s) ← scalar s
  let ((), s) ← char ' ' s
  let (owner, s) ← nat s
  let ((), s) ← char ' ' s
  let (shape, s) ← shape (isWide ty) s
  let ((), s) ← lit "]\n".toList s
  pure ({ ty, owner, shape }, s)

def readText (read : ℕ × Rows) : List Char :=
  "[:reads ".toList ++ decText read.1 ++ ' ' :: rowsText read.2 ++ "]\n".toList

def read : Parser (ℕ × Rows) := fun s => do
  let ((), s) ← lit "[:reads ".toList s
  let (column, s) ← nat s
  let ((), s) ← char ' ' s
  let (r, s) ← rows s
  let ((), s) ← lit "]\n".toList s
  pure ((column, r), s)

def seedText (seed : Seed) : List Char :=
  '[' :: seedKindText seed.kind ++ ' ' :: optNameText seed.name ++ ' ' :: spanText seed.span ++
    [']']

def seed : Parser Seed := fun s => do
  let ((), s) ← char '[' s
  let (kind, s) ← seedKind s
  let ((), s) ← char ' ' s
  let (name, s) ← optName s
  let ((), s) ← char ' ' s
  let (span, s) ← span s
  let ((), s) ← char ']' s
  pure ({ kind, name, span }, s)

/-- The line of the node with index `index`. -/
def nodeText (index : ℕ) (node : Node) : List Char :=
  '[' :: decText index ++ ' ' :: opText node.op ++ ' ' :: scalarText node.ty ++
    ' ' :: phaseText node.phase ++ ' ' :: argsText node.args ++ ' ' :: spanText node.span ++
    ' ' :: seedText node.seed ++ "]\n".toList

/-- The line of a node, refused unless its index is `index`. -/
def node (index : ℕ) : Parser Node := fun s => do
  let ((), s) ← char '[' s
  let (i, s) ← nat s
  if i ≠ index then none
  else do
    let ((), s) ← char ' ' s
    let (op, s) ← op s
    let ((), s) ← char ' ' s
    let (ty, s) ← scalar s
    let ((), s) ← char ' ' s
    let (phase, s) ← phase s
    let ((), s) ← char ' ' s
    let (args, s) ← args s
    let ((), s) ← char ' ' s
    let (span, s) ← span s
    let ((), s) ← char ' ' s
    let (seed, s) ← seed s
    let ((), s) ← lit "]\n".toList s
    pure ({ op, ty, phase, args, span, seed }, s)

def stateText (state : State) : List Char :=
  '[' :: decText state.node ++ ' ' :: argText state.start ++ [']']

def state : Parser State := fun s => do
  let ((), s) ← char '[' s
  let (node, s) ← nat s
  let ((), s) ← char ' ' s
  let (start, s) ← arg s
  let ((), s) ← char ']' s
  pure ({ node, start }, s)

def pathText (path : Path) : List Char :=
  '[' :: rowsText path.selector ++ ' ' :: argsText path.next ++ [']']

def path : Parser Path := fun s => do
  let ((), s) ← char '[' s
  let (selector, s) ← rows s
  let ((), s) ← char ' ' s
  let (next, s) ← args s
  let ((), s) ← char ']' s
  pure ({ selector, next }, s)

def loopText (loop : Loop) : List Char :=
  "[:loop ".toList ++ pairText loop.nodes ++ ' ' :: optText loop.parent ++
    ' ' :: rowsText loop.rows ++ ' ' :: decText loop.trip ++ ' ' :: decText loop.runs ++
    ' ' :: spanText loop.span ++ ' ' :: vectorText stateText loop.states ++
    ' ' :: vectorText pathText loop.paths ++ ' ' :: argsText loop.exit ++ "]\n".toList

def loop : Parser Loop := fun s => do
  let ((), s) ← lit "[:loop ".toList s
  let (nodes, s) ← pair s
  let ((), s) ← char ' ' s
  let (parent, s) ← optNat s
  let ((), s) ← char ' ' s
  let (r, s) ← rows s
  let ((), s) ← char ' ' s
  let (trip, s) ← nat s
  let ((), s) ← char ' ' s
  let (runs, s) ← nat s
  let ((), s) ← char ' ' s
  let (span, s) ← span s
  let ((), s) ← char ' ' s
  let (states, s) ← vector state s
  let ((), s) ← char ' ' s
  let (paths, s) ← vector path s
  let ((), s) ← char ' ' s
  let (exit, s) ← args s
  let ((), s) ← lit "]\n".toList s
  pure ({ nodes, parent, rows := r, trip, runs, span, states, paths, exit }, s)

def callText (call : Call) : List Char :=
  "[:call ".toList ++ decText call.table ++ ' ' :: argsText call.args ++
    ' ' :: pairText call.results ++ ' ' :: optText call.owner ++ ' ' :: rowsText call.selector ++
    ' ' :: spanText call.span ++ "]\n".toList

def call : Parser Call := fun s => do
  let ((), s) ← lit "[:call ".toList s
  let (table, s) ← nat s
  let ((), s) ← char ' ' s
  let (args, s) ← args s
  let ((), s) ← char ' ' s
  let (results, s) ← pair s
  let ((), s) ← char ' ' s
  let (owner, s) ← optNat s
  let ((), s) ← char ' ' s
  let (selector, s) ← rows s
  let ((), s) ← char ' ' s
  let (span, s) ← span s
  let ((), s) ← lit "]\n".toList s
  pure ({ table, args, results, owner, selector, span }, s)

def effectKindText : EffectKind → List Char
  | .assert => ":assert".toList
  | .publish => ":publish".toList

def effectKind : Parser EffectKind := fun s => do
  let (t, s) ← token s
  if t = ":assert".toList then pure (.assert, s)
  else if t = ":publish".toList then pure (.publish, s)
  else none

def effectText (effect : Effect) : List Char :=
  "[:effect ".toList ++ effectKindText effect.kind ++ ' ' :: argsText effect.args ++
    ' ' :: optText effect.owner ++ ' ' :: rowsText effect.selector ++
    ' ' :: decText effect.after ++ ' ' :: spanText effect.span ++
    ' ' :: optText effect.published ++ "]\n".toList

def effect : Parser Effect := fun s => do
  let ((), s) ← lit "[:effect ".toList s
  let (kind, s) ← effectKind s
  let ((), s) ← char ' ' s
  let (args, s) ← args s
  let ((), s) ← char ' ' s
  let (owner, s) ← optNat s
  let ((), s) ← char ' ' s
  let (selector, s) ← rows s
  let ((), s) ← char ' ' s
  let (after, s) ← nat s
  let ((), s) ← char ' ' s
  let (span, s) ← span s
  let ((), s) ← char ' ' s
  let (published, s) ← optNat s
  let ((), s) ← lit "]\n".toList s
  pure ({ kind, args, owner, selector, after, span, published }, s)

def guardText (guard : ℕ × Rows) : List Char :=
  "[:guard ".toList ++ decText guard.1 ++ ' ' :: rowsText guard.2 ++ "]\n".toList

def guard : Parser (ℕ × Rows) := fun s => do
  let ((), s) ← lit "[:guard ".toList s
  let (node, s) ← nat s
  let ((), s) ← char ' ' s
  let (r, s) ← rows s
  let ((), s) ← lit "]\n".toList s
  pure ((node, r), s)

def tapeText (tape : ℕ × Tape) : List Char :=
  "[:tape ".toList ++ decText tape.1 ++ ' ' :: decText tape.2.first ++
    ' ' :: decText tape.2.base ++ ' ' :: intText tape.2.stride ++ ' ' :: decText tape.2.count ++
    "]\n".toList

def tape : Parser (ℕ × Tape) := fun s => do
  let ((), s) ← lit "[:tape ".toList s
  let (node, s) ← nat s
  let ((), s) ← char ' ' s
  let (first, s) ← nat s
  let ((), s) ← char ' ' s
  let (base, s) ← nat s
  let ((), s) ← char ' ' s
  let (stride, s) ← int s
  let ((), s) ← char ' ' s
  let (count, s) ← nat s
  let ((), s) ← lit "]\n".toList s
  pure ((node, { first, base, stride, count }), s)

def resultsText : List Arg → List Char
  | [] => []
  | args => "[:results ".toList ++ argsText args ++ "]\n".toList

/-- The results record, refused where it holds no operand. -/
def results : Parser (List Arg) := fun s => do
  let ((), s) ← lit "[:results ".toList s
  let (args, s) ← args s
  let ((), s) ← lit "]\n".toList s
  if args = [] then none else pure (args, s)

def protocolText : Protocol → List Char
  | .args => ":args".toList
  | .pair => ":pair".toList

def protocol : Parser Protocol := fun s => do
  let (t, s) ← token s
  if t = ":args".toList then pure (.args, s)
  else if t = ":pair".toList then pure (.pair, s)
  else none

def headText (table : Table) : List Char :=
  "[:table ".toList ++ table.name ++ ' ' :: protocolText table.protocol ++
    (if table.mounted then " :mount".toList else []) ++
    (match table.native with
      | some path => " :native ".toList ++ path
      | none => []) ++ "]\n".toList

/-- A table's line: its name, protocol, mount and native path. -/
def head : Parser (List Char × Protocol × Bool × Option (List Char)) := fun s => do
  let ((), s) ← lit "[:table ".toList s
  let (name, s) ← token s
  let ((), s) ← char ' ' s
  let (protocol, s) ← protocol s
  let mounted :=
    " :mount".toList.isPrefixOf s &&
      decide ((s.drop 7).head? = some ' ' ∨ (s.drop 7).head? = some ']')
  let s := if mounted then s.drop 7 else s
  let (native, s) ←
    if " :native ".toList.isPrefixOf s then do
      let (path, s) ← token (s.drop 9)
      pure (some path, s)
    else pure (none, s)
  let ((), s) ← lit "]\n".toList s
  pure ((name, protocol, mounted, native), s)

/-- Lines that begin with `tag`, each read by `p`, at most `fuel` of them. -/
def lines {α : Type} (tag : List Char) (p : Parser α) : ℕ → Parser (List α)
  | 0 => fun s => some ([], s)
  | fuel + 1 => fun s =>
    if tag.isPrefixOf s then do
      let (a, s) ← p s
      let (as, s) ← lines tag p fuel s
      pure (a :: as, s)
    else some ([], s)

def isNodeLine : List Char → Bool
  | '[' :: c :: _ => c.isDigit
  | _ => false

def nodesText : ℕ → List Node → List Char
  | _, [] => []
  | first, node :: nodes => nodeText first node ++ nodesText (first + 1) nodes

/-- Node lines from index `first` on, at most `fuel` of them. -/
def nodes : ℕ → ℕ → Parser (List Node)
  | 0, _ => fun s => some ([], s)
  | fuel + 1, first => fun s =>
    if isNodeLine s then do
      let (n, s) ← node first s
      let (ns, s) ← nodes fuel (first + 1) s
      pure (n :: ns, s)
    else some ([], s)

/-- A table whose first node has index `first`. -/
def tableText (first : ℕ) (table : Table) : List Char :=
  headText table ++ nodesText first table.nodes ++ table.loops.flatMap loopText ++
    table.calls.flatMap callText ++ table.effects.flatMap effectText ++
    table.guards.flatMap guardText ++ table.tapes.flatMap tapeText ++ resultsText table.results

def table (first : ℕ) : Parser Table := fun s => do
  let ((name, protocol, mounted, native), s) ← head s
  let (nodes, s) ← nodes s.length first s
  let (loops, s) ← lines "[:loop ".toList loop s.length s
  let (calls, s) ← lines "[:call ".toList call s.length s
  let (effects, s) ← lines "[:effect ".toList effect s.length s
  let (guards, s) ← lines "[:guard ".toList guard s.length s
  let (tapes, s) ← lines "[:tape ".toList tape s.length s
  let (results, s) ←
    if "[:results ".toList.isPrefixOf s then results s else pure ([], s)
  pure ({ name, protocol, mounted, native, nodes, loops, calls, effects, guards, tapes, results },
    s)

def tablesText : ℕ → List Table → List Char
  | _, [] => []
  | first, table :: tables =>
    tableText first table ++ tablesText (first + table.nodes.length) tables

/-- Tables from node index `first` on, at most `fuel` of them. -/
def tables : ℕ → ℕ → Parser (List Table)
  | 0, _ => fun s => some ([], s)
  | fuel + 1, first => fun s =>
    if "[:table ".toList.isPrefixOf s then do
      let (t, s) ← table first s
      let (ts, s) ← tables fuel (first + t.nodes.length) s
      pure (t :: ts, s)
    else some ([], s)

/-- G read off the whole text, refused at the first character the reader does not expect. -/
def graph (s : List Char) : Option Graph := do
  let ((), s) ← lit "[:version 1]\n".toList s
  let ((), s) ← lit "[:files ".toList s
  let (files, s) ← vector label s
  let ((), s) ← lit "]\n".toList s
  let ((), s) ← lit "[:consts ".toList s
  let (consts, s) ← vector constant s
  let ((), s) ← lit "]\n".toList s
  let (columns, s) ← lines "[:column ".toList column s.length s
  let (reads, s) ← lines "[:reads ".toList read s.length s
  let (tables, s) ← tables s.length 0 s
  if s = [] then pure { files, consts, columns, reads, tables } else none

end Text

open Text in
/-- The canonical text of G. -/
def encode (g : Graph) : List Char :=
  "[:version 1]\n".toList ++ "[:files ".toList ++ vectorText labelText g.files ++ "]\n".toList ++
    "[:consts ".toList ++ vectorText constText g.consts ++ "]\n".toList ++
    g.columns.flatMap columnText ++ g.reads.flatMap readText ++ Text.tablesText 0 g.tables

/-- G from its canonical text: what the reader reads, accepted only where its encoding is the text
it was read from. The check makes the text canonical by construction, and the reader's own
refusals stop most departures at their first character. -/
def decode (s : List Char) : Option Graph :=
  match Text.graph s with
  | some g => if encode g = s then some g else none
  | none => none

end Statement.Graph
