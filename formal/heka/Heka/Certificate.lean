-- SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
-- SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
-- SPDX-License-Identifier: MIT OR Apache-2.0

module

public import Heka.Text

/-!
# The certificate's text

The checker must read the certificate C exactly as hkc wrote it, and one text must spell each
certificate. C says how the program Π meets the circuit the staged graph G demands: where each
table of G sits in Π, the rows the schedule gives its loops, calls and nodes, the columns each
value and each entry takes, and the demand of G each group of roots serves. hkc writes C beside G
and Π (`hkc::eval::assembly::certificate`). C is untrusted, and a wrong C makes the checker
refuse, never accept.

C is canonical Heka data in G's conventions (`Statement.Graph.Text`). It opens with
`[:version 1]`, then holds one block per table of G in G's order: a line placing the table, and for
a table hkc builds, its records in sections of one tag each, one record per line. Every field is a
natural, `nil` or a keyword, which is why the text can spell every certificate.

`Certificate.decode` accepts a text only where encoding what it read gives the text back, as
`Graph.decode` does, which makes every accepted text the encoding of its certificate
(`encode_decode`). The reader also reads back every certificate the encoder writes
(`decode_encode`), record by record, with the lemmas of `Heka.Text`. A section ends where the next
line opens with a later section's tag or a table's, which is why each section's lemma asks that the
rest open with one of those (`Begins`). Holding C to G and Π is then the checker's job, on the
certificate read here.
-/

@[expose] public section

namespace Heka

namespace Certificate

/-- The faces readers take of a node they read inline: its word, its bits, both or neither. -/
inductive Faces where
  | word
  | bits
  | both
  | neither
deriving DecidableEq, Repr

/-- The rows a group of roots holds on: every row, none, or the rows of one selector. A pin's
gate is the rows its value lives on, those of one selector or of either of two, pinned off them by
the product of the two or, where they never meet, by their sum. -/
inductive Gate where
  | always
  | never
  | bit (selector : ℕ)
  | either (first second : ℕ)
  | disjoint (first second : ℕ)
deriving DecidableEq, Repr

/-- What a group of roots does for the demand it serves, one kind per writer of hkc's roots. -/
inductive Kind where
  | entry
  | define
  | copy
  | pin
  | packed
  | tail
  | tie
  | transition
  | seed
  | assert
  | assertEq
  | port
deriving DecidableEq, Repr, Hashable

/-- The demand of G a group of roots serves: a node; a state stepping along a path of its loop,
counted among the loop's paths; a state on its loop's opening row; an assertion; a result of a
`:pair` call; an element of a stream; or spare bits, counted among their table's. -/
inductive Demand where
  | node (node : ℕ)
  | step (state path : ℕ)
  | start (state : ℕ)
  | effect (effect : ℕ)
  | port (call result : ℕ)
  | element (stream element : ℕ)
  | tail (tail : ℕ)
deriving DecidableEq, Repr, Hashable

/-- `count` consecutive roots of a table, serving `demand` under `gate`. -/
structure Roots where
  kind : Kind
  demand : Demand
  gate : Gate
  count : ℕ
deriving DecidableEq, Repr

/-- The columns of the value, cells or fixed column `index` names: its whole column, if it has
one, and the first of its `count` bit columns. -/
structure Place where
  index : ℕ
  word : Option ℕ
  first : ℕ
  count : ℕ
deriving DecidableEq, Repr

/-- Loop `index` of G: its first row in its scope's block, the rows one iteration takes and the
rows one run takes, its exit row included. -/
structure Loop where
  index : ℕ
  start : ℕ
  block : ℕ
  rows : ℕ
deriving DecidableEq, Repr

/-- Call `index` of G: its row in its scope's block, its first rank on each service of its callee
and the count of ranks it takes there. -/
structure Call where
  index : ℕ
  row : ℕ
  first : ℕ
  count : ℕ
deriving DecidableEq, Repr

/-- The one-hot bits of fixed column `column` from `first`, each marking the value at its place,
low limb of its tower coordinates first. -/
structure Hot where
  column : ℕ
  first : ℕ
  values : List (ℕ × ℕ)
deriving DecidableEq, Repr

/-- The clock bits of loop `loop` from `first`, each marking the iteration at its offset. -/
structure Clock where
  loop : ℕ
  first : ℕ
  offsets : List ℕ
deriving DecidableEq, Repr

/-- Side of one of the two readers of one tape slot. -/
inductive Role where
  /-- Reader whose cell the tape takes the slot's value from. -/
  | holder
  /-- Reader whose cell Π's bus holds equal to the holder's. -/
  | follower
deriving DecidableEq, Repr

/-- Endpoint of Π that binds reader `node` of G's tape, a stream or an input, on tape
slots another reader reads too, as their holder or follower. A stream emits on `count`
passes of its loop, from pass `first` in steps of `step`, and an input once. -/
structure Bind where
  node : ℕ
  role : Role
  first : ℕ
  step : ℕ
  count : ℕ
deriving DecidableEq, Repr

/-- Records of a table hkc builds, by section: its schedule, its placement,
each selector's control bit, the first and count of its tails and zeros, its
groups of roots in root order, and its binds of tape slots in endpoint order. -/
structure Body where
  loops : List Loop
  calls : List Call
  rows : List ℕ
  faces : List Place
  needs : List (ℕ × Faces)
  cells : List Place
  columns : List Place
  hots : List Hot
  clocks : List Clock
  gates : List (ℕ × ℕ)
  tails : List (ℕ × ℕ)
  zeros : List (ℕ × ℕ)
  roots : List Roots
  binds : List Bind
deriving DecidableEq, Repr

/-- `blocks` blocks of `block` rows, padded to `height` rows. -/
structure Height where
  block : ℕ
  blocks : ℕ
  height : ℕ
deriving DecidableEq, Repr

/-- Where a table's columns, roots, fixed columns, boundaries and endpoints start in the table of
Π it sits in. -/
structure Offsets where
  columns : ℕ
  roots : ℕ
  fixed : ℕ
  boundaries : ℕ
  endpoints : ℕ
deriving DecidableEq, Repr

/-- Where a table of G sits in Π: in no table, as the `count` chiplets from table `table` a native
attaches, or in table `table` from `offsets`, with its records. -/
inductive Seat where
  | unplaced
  | native (table count : ℕ) (height : Height)
  | placed (table : ℕ) (offsets : Offsets) (height : Height) (body : Body)
deriving DecidableEq, Repr

end Certificate

/-- C: where each table of G sits in Π, in G's order. -/
structure Certificate where
  seats : List Certificate.Seat
deriving DecidableEq, Repr

namespace Certificate

open Statement.Graph.Text (Parser token char lit nat optNat optText decText vector vectorText pair
  pairText appText lines)

/-- The tag `[:name ` a record opens with. -/
def tag (name : List Char) : List Char := '[' :: ':' :: name ++ [' ']

def facesText : Faces → List Char
  | .word => ":word".toList
  | .bits => ":bits".toList
  | .both => ":both".toList
  | .neither => ":none".toList

def faces : Parser Faces := fun s => do
  let (t, s) ← token s
  if t = ":word".toList then pure (.word, s)
  else if t = ":bits".toList then pure (.bits, s)
  else if t = ":both".toList then pure (.both, s)
  else if t = ":none".toList then pure (.neither, s)
  else none

def roleText : Role → List Char
  | .holder => ":holder".toList
  | .follower => ":follower".toList

def role : Parser Role := fun s => do
  let (t, s) ← token s
  if t = ":holder".toList then pure (.holder, s)
  else if t = ":follower".toList then pure (.follower, s)
  else none

def kindText : Kind → List Char
  | .entry => ":entry".toList
  | .define => ":define".toList
  | .copy => ":copy".toList
  | .pin => ":pin".toList
  | .packed => ":packed".toList
  | .tail => ":tail".toList
  | .tie => ":tie".toList
  | .transition => ":transition".toList
  | .seed => ":seed".toList
  | .assert => ":assert".toList
  | .assertEq => ":assert=".toList
  | .port => ":port".toList

/-- The kind a keyword names. -/
def kindOf? (t : List Char) : Option Kind :=
  [Kind.entry, .define, .copy, .pin, .packed, .tail, .tie, .transition, .seed, .assert, .assertEq,
    .port].find? fun k => kindText k = t

def kind : Parser Kind := fun s => do
  let (t, s) ← token s
  let k ← kindOf? t
  pure (k, s)

/-- A form `(head a b)` around two naturals. -/
def app2Text (head : List Char) (a b : ℕ) : List Char :=
  '(' :: head ++ ' ' :: decText a ++ ' ' :: decText b ++ [')']

/-- The head and the naturals of a form `(head a)` or `(head a b)`. -/
def form : Parser (List Char × ℕ × Option ℕ) := fun s => do
  let ((), s) ← char '(' s
  let (head, s) ← token s
  let ((), s) ← char ' ' s
  let (a, s) ← nat s
  match s with
  | ')' :: s => pure ((head, a, none), s)
  | ' ' :: s => do
    let (b, s) ← nat s
    let ((), s) ← char ')' s
    pure ((head, a, some b), s)
  | _ => none

def demandText : Demand → List Char
  | .node n => appText "node".toList n
  | .step state path => app2Text "step".toList state path
  | .start state => appText "start".toList state
  | .effect e => appText "effect".toList e
  | .port call result => app2Text "port".toList call result
  | .element stream element => app2Text "element".toList stream element
  | .tail k => appText "tail".toList k

/-- The demand a form names. -/
def demandOf? : List Char × ℕ × Option ℕ → Option Demand
  | (head, a, none) =>
    if head = "node".toList then some (.node a)
    else if head = "start".toList then some (.start a)
    else if head = "effect".toList then some (.effect a)
    else if head = "tail".toList then some (.tail a)
    else none
  | (head, a, some b) =>
    if head = "step".toList then some (.step a b)
    else if head = "port".toList then some (.port a b)
    else if head = "element".toList then some (.element a b)
    else none

def demand : Parser Demand := fun s => do
  let (f, s) ← form s
  let d ← demandOf? f
  pure (d, s)

def gateText : Gate → List Char
  | .always => ":always".toList
  | .never => ":never".toList
  | .bit selector => appText "bit".toList selector
  | .either first second => app2Text "either".toList first second
  | .disjoint first second => app2Text "disjoint".toList first second

/-- The gate a form names. -/
def gateOf? : List Char × ℕ × Option ℕ → Option Gate
  | (head, a, none) => if head = "bit".toList then some (.bit a) else none
  | (head, a, some b) =>
    if head = "either".toList then some (.either a b)
    else if head = "disjoint".toList then some (.disjoint a b)
    else none

def gate : Parser Gate := fun s =>
  if s.head? = some '(' then do
    let (f, s) ← form s
    let g ← gateOf? f
    pure (g, s)
  else do
    let (t, s) ← token s
    if t = ":always".toList then pure (.always, s)
    else if t = ":never".toList then pure (.never, s)
    else none

def rootsText (r : Roots) : List Char :=
  tag "roots".toList ++ kindText r.kind ++ ' ' :: demandText r.demand ++ ' ' :: gateText r.gate ++
    ' ' :: decText r.count ++ "]\n".toList

def roots : Parser Roots := fun s => do
  let ((), s) ← lit (tag "roots".toList) s
  let (kind, s) ← kind s
  let ((), s) ← char ' ' s
  let (demand, s) ← demand s
  let ((), s) ← char ' ' s
  let (gate, s) ← gate s
  let ((), s) ← char ' ' s
  let (count, s) ← nat s
  let ((), s) ← lit "]\n".toList s
  pure ({ kind, demand, gate, count }, s)

def placeText (name : List Char) (p : Place) : List Char :=
  tag name ++ decText p.index ++ ' ' :: optText p.word ++ ' ' :: decText p.first ++
    ' ' :: decText p.count ++ "]\n".toList

def place (name : List Char) : Parser Place := fun s => do
  let ((), s) ← lit (tag name) s
  let (index, s) ← nat s
  let ((), s) ← char ' ' s
  let (word, s) ← optNat s
  let ((), s) ← char ' ' s
  let (first, s) ← nat s
  let ((), s) ← char ' ' s
  let (count, s) ← nat s
  let ((), s) ← lit "]\n".toList s
  pure ({ index, word, first, count }, s)

/-- A record of two naturals. -/
def twoText (name : List Char) (p : ℕ × ℕ) : List Char :=
  tag name ++ decText p.1 ++ ' ' :: decText p.2 ++ "]\n".toList

def two (name : List Char) : Parser (ℕ × ℕ) := fun s => do
  let ((), s) ← lit (tag name) s
  let (a, s) ← nat s
  let ((), s) ← char ' ' s
  let (b, s) ← nat s
  let ((), s) ← lit "]\n".toList s
  pure ((a, b), s)

def loopLineText (l : Loop) : List Char :=
  tag "loop".toList ++ decText l.index ++ ' ' :: decText l.start ++ ' ' :: decText l.block ++
    ' ' :: decText l.rows ++ "]\n".toList

def loopLine : Parser Loop := fun s => do
  let ((), s) ← lit (tag "loop".toList) s
  let (index, s) ← nat s
  let ((), s) ← char ' ' s
  let (start, s) ← nat s
  let ((), s) ← char ' ' s
  let (block, s) ← nat s
  let ((), s) ← char ' ' s
  let (rows, s) ← nat s
  let ((), s) ← lit "]\n".toList s
  pure ({ index, start, block, rows }, s)

def callLineText (c : Call) : List Char :=
  tag "call".toList ++ decText c.index ++ ' ' :: decText c.row ++ ' ' :: decText c.first ++
    ' ' :: decText c.count ++ "]\n".toList

def callLine : Parser Call := fun s => do
  let ((), s) ← lit (tag "call".toList) s
  let (index, s) ← nat s
  let ((), s) ← char ' ' s
  let (row, s) ← nat s
  let ((), s) ← char ' ' s
  let (first, s) ← nat s
  let ((), s) ← char ' ' s
  let (count, s) ← nat s
  let ((), s) ← lit "]\n".toList s
  pure ({ index, row, first, count }, s)

def needText (n : ℕ × Faces) : List Char :=
  tag "need".toList ++ decText n.1 ++ ' ' :: facesText n.2 ++ "]\n".toList

def need : Parser (ℕ × Faces) := fun s => do
  let ((), s) ← lit (tag "need".toList) s
  let (node, s) ← nat s
  let ((), s) ← char ' ' s
  let (f, s) ← faces s
  let ((), s) ← lit "]\n".toList s
  pure ((node, f), s)

def hotText (h : Hot) : List Char :=
  tag "hot".toList ++ decText h.column ++ ' ' :: decText h.first ++
    ' ' :: vectorText pairText h.values ++ "]\n".toList

def hot : Parser Hot := fun s => do
  let ((), s) ← lit (tag "hot".toList) s
  let (column, s) ← nat s
  let ((), s) ← char ' ' s
  let (first, s) ← nat s
  let ((), s) ← char ' ' s
  let (values, s) ← vector pair s
  let ((), s) ← lit "]\n".toList s
  pure ({ column, first, values }, s)

def clockText (c : Clock) : List Char :=
  tag "clock".toList ++ decText c.loop ++ ' ' :: decText c.first ++
    ' ' :: vectorText decText c.offsets ++ "]\n".toList

def clock : Parser Clock := fun s => do
  let ((), s) ← lit (tag "clock".toList) s
  let (loop, s) ← nat s
  let ((), s) ← char ' ' s
  let (first, s) ← nat s
  let ((), s) ← char ' ' s
  let (offsets, s) ← vector nat s
  let ((), s) ← lit "]\n".toList s
  pure ({ loop, first, offsets }, s)

def bindText (d : Bind) : List Char :=
  tag "bind".toList ++ decText d.node ++ ' ' :: roleText d.role ++ ' ' :: decText d.first ++
    ' ' :: decText d.step ++ ' ' :: decText d.count ++ "]\n".toList

def bind : Parser Bind := fun s => do
  let ((), s) ← lit (tag "bind".toList) s
  let (node, s) ← nat s
  let ((), s) ← char ' ' s
  let (role, s) ← role s
  let ((), s) ← char ' ' s
  let (first, s) ← nat s
  let ((), s) ← char ' ' s
  let (step, s) ← nat s
  let ((), s) ← char ' ' s
  let (count, s) ← nat s
  let ((), s) ← lit "]\n".toList s
  pure ({ node, role, first, step, count }, s)

def bodyText (b : Body) : List Char :=
  b.loops.flatMap loopLineText ++ b.calls.flatMap callLineText ++
    tag "rows".toList ++ vectorText decText b.rows ++ "]\n".toList ++
    b.faces.flatMap (placeText "face".toList) ++ b.needs.flatMap needText ++
    b.cells.flatMap (placeText "cells".toList) ++ b.columns.flatMap (placeText "column".toList) ++
    b.hots.flatMap hotText ++ b.clocks.flatMap clockText ++
    b.gates.flatMap (twoText "gate".toList) ++ b.tails.flatMap (twoText "tail".toList) ++
    b.zeros.flatMap (twoText "zero".toList) ++ b.roots.flatMap rootsText ++
    b.binds.flatMap bindText

def body : Parser Body := fun s => do
  let (loops, s) ← lines (tag "loop".toList) loopLine s.length s
  let (calls, s) ← lines (tag "call".toList) callLine s.length s
  let ((), s) ← lit (tag "rows".toList) s
  let (rows, s) ← vector nat s
  let ((), s) ← lit "]\n".toList s
  let (faces, s) ← lines (tag "face".toList) (place "face".toList) s.length s
  let (needs, s) ← lines (tag "need".toList) need s.length s
  let (cells, s) ← lines (tag "cells".toList) (place "cells".toList) s.length s
  let (columns, s) ← lines (tag "column".toList) (place "column".toList) s.length s
  let (hots, s) ← lines (tag "hot".toList) hot s.length s
  let (clocks, s) ← lines (tag "clock".toList) clock s.length s
  let (gates, s) ← lines (tag "gate".toList) (two "gate".toList) s.length s
  let (tails, s) ← lines (tag "tail".toList) (two "tail".toList) s.length s
  let (zeros, s) ← lines (tag "zero".toList) (two "zero".toList) s.length s
  let (roots, s) ← lines (tag "roots".toList) roots s.length s
  let (binds, s) ← lines (tag "bind".toList) bind s.length s
  pure (⟨loops, calls, rows, faces, needs, cells, columns, hots, clocks, gates, tails, zeros,
    roots, binds⟩, s)

def heightText (h : Height) : List Char :=
  decText h.block ++ ' ' :: decText h.blocks ++ ' ' :: decText h.height

def height : Parser Height := fun s => do
  let (block, s) ← nat s
  let ((), s) ← char ' ' s
  let (blocks, s) ← nat s
  let ((), s) ← char ' ' s
  let (height, s) ← nat s
  pure ({ block, blocks, height }, s)

def offsetsText (o : Offsets) : List Char :=
  '[' :: decText o.columns ++ ' ' :: decText o.roots ++ ' ' :: decText o.fixed ++
    ' ' :: decText o.boundaries ++ ' ' :: decText o.endpoints ++ [']']

def offsets : Parser Offsets := fun s => do
  let ((), s) ← char '[' s
  let (columns, s) ← nat s
  let ((), s) ← char ' ' s
  let (roots, s) ← nat s
  let ((), s) ← char ' ' s
  let (fixed, s) ← nat s
  let ((), s) ← char ' ' s
  let (boundaries, s) ← nat s
  let ((), s) ← char ' ' s
  let (endpoints, s) ← nat s
  let ((), s) ← char ']' s
  pure ({ columns, roots, fixed, boundaries, endpoints }, s)

/-- The line placing table `index` of G, and for a table hkc builds the records after it. -/
def seatText (index : ℕ) : Seat → List Char
  | .unplaced => tag "table".toList ++ decText index ++ ' ' :: optText none ++ "]\n".toList
  | .native table count h =>
    tag "native".toList ++ decText index ++ ' ' :: decText table ++ ' ' :: decText count ++
      ' ' :: heightText h ++ "]\n".toList
  | .placed table o h b =>
    tag "table".toList ++ decText index ++ ' ' :: optText (some table) ++ ' ' :: offsetsText o ++
      ' ' :: heightText h ++ "]\n".toList ++ bodyText b

/-- The seat of table `index` of G, refused unless its line names `index`. -/
def seat (index : ℕ) : Parser Seat := fun s =>
  if (tag "native".toList).isPrefixOf s then do
    let ((), s) ← lit (tag "native".toList) s
    let (i, s) ← nat s
    if i ≠ index then none
    else do
      let ((), s) ← char ' ' s
      let (table, s) ← nat s
      let ((), s) ← char ' ' s
      let (count, s) ← nat s
      let ((), s) ← char ' ' s
      let (h, s) ← height s
      let ((), s) ← lit "]\n".toList s
      pure (.native table count h, s)
  else do
    let ((), s) ← lit (tag "table".toList) s
    let (i, s) ← nat s
    if i ≠ index then none
    else do
      let ((), s) ← char ' ' s
      let (table, s) ← optNat s
      match table with
      | none => do
        let ((), s) ← lit "]\n".toList s
        pure (.unplaced, s)
      | some table => do
        let ((), s) ← char ' ' s
        let (o, s) ← offsets s
        let ((), s) ← char ' ' s
        let (h, s) ← height s
        let ((), s) ← lit "]\n".toList s
        let (b, s) ← body s
        pure (.placed table o h b, s)

def seatsText : ℕ → List Seat → List Char
  | _, [] => []
  | index, seat :: seats => seatText index seat ++ seatsText (index + 1) seats

/-- Seats of the tables of G from index `index` on, at most `fuel` of them. -/
def seatLines : ℕ → ℕ → Parser (List Seat)
  | 0, _ => fun s => some ([], s)
  | fuel + 1, index => fun s =>
    if (tag "table".toList).isPrefixOf s || (tag "native".toList).isPrefixOf s then do
      let (st, s) ← seat index s
      let (sts, s) ← seatLines fuel (index + 1) s
      pure (st :: sts, s)
    else some ([], s)

/-- C read off the whole text, refused at the first character the reader does not expect. -/
def certificate (s : List Char) : Option Certificate := do
  let ((), s) ← lit "[:version 1]\n".toList s
  let (sts, s) ← seatLines s.length 0 s
  if s = [] then pure { seats := sts } else none

end Certificate

/-- The canonical text of C. -/
def Certificate.encode (c : Certificate) : List Char :=
  "[:version 1]\n".toList ++ Certificate.seatsText 0 c.seats

/-- C from its canonical text: what the reader reads, accepted only where its encoding is the text
it was read from. -/
def Certificate.decode (s : List Char) : Option Certificate :=
  match Certificate.certificate s with
  | some c => if c.encode = s then some c else none
  | none => none

namespace Certificate

open Statement.Graph.Text (Parser token char lit nat optNat optText decText vector vectorText pair
  pairText appText lines)

/-- Rewrites the head step of a parse with `h` and runs the parse on into what follows. -/
local macro "step " h:term : tactic => `(tactic| (rw [$h:term]; simp only [some_bind_eq]))

section Atoms

theorem tag_ne_nil (name : List Char) : tag name ≠ [] := by
  simp [tag]

theorem faces_append (f : Faces) {rest : List Char} (hr : Stop rest) :
    faces (facesText f ++ rest) = some (f, rest) := by
  unfold faces
  rw [token_append (t := facesText f) (by cases f <;> decide) hr]
  cases f <;> simp +decide [facesText]

theorem role_append (r : Role) {rest : List Char} (hr : Stop rest) :
    role (roleText r ++ rest) = some (r, rest) := by
  unfold role
  rw [token_append (t := roleText r) (by cases r <;> decide) hr]
  cases r <;> simp +decide [roleText]

theorem kindOf?_kindText (k : Kind) : kindOf? (kindText k) = some k := by
  cases k <;> decide

theorem kind_append (k : Kind) {rest : List Char} (hr : Stop rest) :
    kind (kindText k ++ rest) = some (k, rest) := by
  simp [kind, token_append (t := kindText k) (by cases k <;> decide) hr, kindOf?_kindText]

theorem form_app (head : List Char) (hh : IsToken head) (a : ℕ) (rest : List Char) :
    form (appText head a ++ rest) = some ((head, a, none), rest) := by
  simp [form, appText, char_cons, token_append hh stop_space, nat_append a stop_paren]

theorem form_app2 (head : List Char) (hh : IsToken head) (a b : ℕ) (rest : List Char) :
    form (app2Text head a b ++ rest) = some ((head, a, some b), rest) := by
  simp [form, app2Text, char_cons, token_append hh stop_space, nat_append a stop_space,
    nat_append b stop_paren]

theorem demand_append (d : Demand) (rest : List Char) :
    demand (demandText d ++ rest) = some (d, rest) := by
  cases d <;> simp +decide [demand, demandText, form_app, form_app2, demandOf?]

theorem head?_app2Text (head : List Char) (a b : ℕ) (rest : List Char) :
    (app2Text head a b ++ rest).head? = some '(' := by
  simp [app2Text]

theorem gate_append (g : Gate) {rest : List Char} (hr : Stop rest) :
    gate (gateText g ++ rest) = some (g, rest) := by
  unfold gate
  cases g with
  | always =>
    rw [head?_append_of_ne_nil (by decide) rest, ite_eq_right (by decide),
      token_append (t := gateText .always) (by decide) hr]
    simp +decide [gateText]
  | never =>
    rw [head?_append_of_ne_nil (by decide) rest, ite_eq_right (by decide),
      token_append (t := gateText .never) (by decide) hr]
    simp +decide [gateText]
  | bit selector =>
    rw [show gateText (.bit selector) = appText "bit".toList selector from rfl, head?_appText,
      ite_eq_left rfl, form_app _ (by decide) selector rest]
    simp [gateOf?]
  | either first second =>
    rw [show gateText (.either first second) = app2Text "either".toList first second from rfl,
      head?_app2Text, ite_eq_left rfl, form_app2 _ (by decide) first second rest]
    simp +decide [gateOf?]
  | disjoint first second =>
    rw [show gateText (.disjoint first second) = app2Text "disjoint".toList first second from rfl,
      head?_app2Text, ite_eq_left rfl, form_app2 _ (by decide) first second rest]
    simp +decide [gateOf?]

theorem decText_first (n : ℕ) : ∃ c s, decText n = c :: s ∧ c ≠ ']' := by
  obtain ⟨c, s, hcs, hc⟩ := decText_cons n
  exact ⟨c, s, hcs, fun h => by rw [h] at hc; exact absurd hc (by decide)⟩

theorem numbers_append (ns : List ℕ) (rest : List Char) :
    vector nat (vectorText decText ns ++ rest) = some (ns, rest) :=
  vector_append (ok := fun _ => True) (fun n _ _ hr => nat_append n hr)
    (fun n _ => decText_first n) ns (fun _ _ => trivial) rest

theorem pairs_append (ps : List (ℕ × ℕ)) (rest : List Char) :
    vector pair (vectorText pairText ps ++ rest) = some (ps, rest) :=
  vector_append (ok := fun _ => True) (fun p _ _ _ => pair_append p _)
    (fun _ _ => ⟨'[', _, rfl, by decide⟩) ps (fun _ _ => trivial) rest

end Atoms

section Records

theorem roots_append (r : Roots) (rest : List Char) :
    roots (rootsText r ++ rest) = some (r, rest) := by
  unfold roots rootsText
  simp only [List.append_assoc, List.cons_append]
  step lit_append; step kind_append _ stop_space; step char_cons; step demand_append
  step char_cons; step gate_append _ stop_space; step char_cons
  step nat_append _ (stop_endline rest); step lit_append
  rfl

theorem place_append (name : List Char) (p : Place) (rest : List Char) :
    place name (placeText name p ++ rest) = some (p, rest) := by
  unfold place placeText
  simp only [List.append_assoc, List.cons_append]
  step lit_append; step nat_append _ stop_space; step char_cons
  step optNat_append _ stop_space; step char_cons; step nat_append _ stop_space; step char_cons
  step nat_append _ (stop_endline rest); step lit_append
  rfl

theorem two_append (name : List Char) (p : ℕ × ℕ) (rest : List Char) :
    two name (twoText name p ++ rest) = some (p, rest) := by
  unfold two twoText
  simp only [List.append_assoc, List.cons_append]
  step lit_append; step nat_append _ stop_space; step char_cons
  step nat_append _ (stop_endline rest); step lit_append
  rfl

theorem loopLine_append (l : Loop) (rest : List Char) :
    loopLine (loopLineText l ++ rest) = some (l, rest) := by
  unfold loopLine loopLineText
  simp only [List.append_assoc, List.cons_append]
  step lit_append; step nat_append _ stop_space; step char_cons; step nat_append _ stop_space
  step char_cons; step nat_append _ stop_space; step char_cons
  step nat_append _ (stop_endline rest); step lit_append
  rfl

theorem callLine_append (c : Call) (rest : List Char) :
    callLine (callLineText c ++ rest) = some (c, rest) := by
  unfold callLine callLineText
  simp only [List.append_assoc, List.cons_append]
  step lit_append; step nat_append _ stop_space; step char_cons; step nat_append _ stop_space
  step char_cons; step nat_append _ stop_space; step char_cons
  step nat_append _ (stop_endline rest); step lit_append
  rfl

theorem need_append (n : ℕ × Faces) (rest : List Char) :
    need (needText n ++ rest) = some (n, rest) := by
  unfold need needText
  simp only [List.append_assoc, List.cons_append]
  step lit_append; step nat_append _ stop_space; step char_cons
  step faces_append _ (stop_endline rest); step lit_append
  rfl

theorem hot_append (h : Hot) (rest : List Char) : hot (hotText h ++ rest) = some (h, rest) := by
  unfold hot hotText
  simp only [List.append_assoc, List.cons_append]
  step lit_append; step nat_append _ stop_space; step char_cons; step nat_append _ stop_space
  step char_cons; step pairs_append; step lit_append
  rfl

theorem clock_append (c : Clock) (rest : List Char) :
    clock (clockText c ++ rest) = some (c, rest) := by
  unfold clock clockText
  simp only [List.append_assoc, List.cons_append]
  step lit_append; step nat_append _ stop_space; step char_cons; step nat_append _ stop_space
  step char_cons; step numbers_append; step lit_append
  rfl

theorem bind_append (d : Bind) (rest : List Char) :
    bind (bindText d ++ rest) = some (d, rest) := by
  unfold bind bindText
  simp only [List.append_assoc, List.cons_append]
  step lit_append; step nat_append _ stop_space; step char_cons
  step role_append _ stop_space; step char_cons; step nat_append _ stop_space; step char_cons
  step nat_append _ stop_space; step char_cons
  step nat_append _ (stop_endline rest); step lit_append
  rfl

theorem height_append (h : Height) {rest : List Char} (hr : Stop rest) :
    height (heightText h ++ rest) = some (h, rest) := by
  unfold height heightText
  simp only [List.append_assoc, List.cons_append]
  step nat_append _ stop_space; step char_cons; step nat_append _ stop_space; step char_cons
  step nat_append _ hr
  rfl

theorem offsets_append (o : Offsets) (rest : List Char) :
    offsets (offsetsText o ++ rest) = some (o, rest) := by
  unfold offsets offsetsText
  simp only [List.append_assoc, List.cons_append, List.nil_append]
  step char_cons; step nat_append _ stop_space; step char_cons; step nat_append _ stop_space
  step char_cons; step nat_append _ stop_space; step char_cons; step nat_append _ stop_space
  step char_cons; step nat_append _ stop_close; step char_cons
  rfl

theorem roots_prefix (r : Roots) : tag "roots".toList <+: rootsText r := by
  unfold rootsText
  exact List.prefix_append _ _

theorem place_prefix (name : List Char) (p : Place) : tag name <+: placeText name p := by
  unfold placeText
  simp only [List.append_assoc]
  exact List.prefix_append _ _

theorem two_prefix (name : List Char) (p : ℕ × ℕ) : tag name <+: twoText name p := by
  unfold twoText
  simp only [List.append_assoc]
  exact List.prefix_append _ _

theorem loopLine_prefix (l : Loop) : tag "loop".toList <+: loopLineText l := by
  unfold loopLineText
  exact List.prefix_append _ _

theorem callLine_prefix (c : Call) : tag "call".toList <+: callLineText c := by
  unfold callLineText
  exact List.prefix_append _ _

theorem need_prefix (n : ℕ × Faces) : tag "need".toList <+: needText n := by
  unfold needText
  exact List.prefix_append _ _

theorem hot_prefix (h : Hot) : tag "hot".toList <+: hotText h := by
  unfold hotText
  exact List.prefix_append _ _

theorem clock_prefix (c : Clock) : tag "clock".toList <+: clockText c := by
  unfold clockText
  exact List.prefix_append _ _

theorem bind_prefix (d : Bind) : tag "bind".toList <+: bindText d := by
  unfold bindText
  exact List.prefix_append _ _

end Records

section Tables

/-- The tags a seat's line opens with. -/
def seatTags : List (List Char) := [tag "table".toList, tag "native".toList]

theorem body_append (b : Body) (rest : List Char) (hr : Begins seatTags rest) :
    body (bodyText b ++ rest) = some (b, rest) := by
  obtain ⟨lps, cls, rws, fcs, nds, cls', cols, hts, clks, gts, tls, zrs, rts, bds⟩ := b
  have b14 := begins_flatMap bind_prefix bds hr
  have b13 := begins_flatMap roots_prefix rts b14
  have b12 := begins_flatMap (two_prefix "zero".toList) zrs b13
  have b11 := begins_flatMap (two_prefix "tail".toList) tls b12
  have b10 := begins_flatMap (two_prefix "gate".toList) gts b11
  have b9 := begins_flatMap clock_prefix clks b10
  have b8 := begins_flatMap hot_prefix hts b9
  have b7 := begins_flatMap (place_prefix "column".toList) cols b8
  have b6 := begins_flatMap (place_prefix "cells".toList) cls' b7
  have b5 := begins_flatMap need_prefix nds b6
  have b4 := begins_flatMap (place_prefix "face".toList) fcs b5
  have b3 : Begins [tag "rows".toList]
      (tag "rows".toList ++ (vectorText decText rws ++ ("]\n".toList ++
        (fcs.flatMap (placeText "face".toList) ++ (nds.flatMap needText ++
        (cls'.flatMap (placeText "cells".toList) ++ (cols.flatMap (placeText "column".toList) ++
        (hts.flatMap hotText ++ (clks.flatMap clockText ++ (gts.flatMap (twoText "gate".toList) ++
        (tls.flatMap (twoText "tail".toList) ++ (zrs.flatMap (twoText "zero".toList) ++
        (rts.flatMap rootsText ++ (bds.flatMap bindText ++ rest)))))))))))))) :=
    Or.inr ⟨_, List.mem_singleton_self _, List.prefix_append _ _⟩
  have b2 := begins_flatMap callLine_prefix cls b3
  unfold body bodyText
  simp only [List.append_assoc]
  step lines_full loopLine_append loopLine_prefix (tag_ne_nil _) lps
    (not_prefix_of_begins b2 (tag_ne_nil _) (by decide))
  step lines_full callLine_append callLine_prefix (tag_ne_nil _) cls
    (not_prefix_of_begins b3 (tag_ne_nil _) (by decide))
  step lit_append
  step numbers_append
  step lit_append
  step lines_full (place_append "face".toList) (place_prefix _) (tag_ne_nil _) fcs
    (not_prefix_of_begins b5 (tag_ne_nil _) (by decide))
  step lines_full need_append need_prefix (tag_ne_nil _) nds
    (not_prefix_of_begins b6 (tag_ne_nil _) (by decide))
  step lines_full (place_append "cells".toList) (place_prefix _) (tag_ne_nil _) cls'
    (not_prefix_of_begins b7 (tag_ne_nil _) (by decide))
  step lines_full (place_append "column".toList) (place_prefix _) (tag_ne_nil _) cols
    (not_prefix_of_begins b8 (tag_ne_nil _) (by decide))
  step lines_full hot_append hot_prefix (tag_ne_nil _) hts
    (not_prefix_of_begins b9 (tag_ne_nil _) (by decide))
  step lines_full clock_append clock_prefix (tag_ne_nil _) clks
    (not_prefix_of_begins b10 (tag_ne_nil _) (by decide))
  step lines_full (two_append "gate".toList) (two_prefix _) (tag_ne_nil _) gts
    (not_prefix_of_begins b11 (tag_ne_nil _) (by decide))
  step lines_full (two_append "tail".toList) (two_prefix _) (tag_ne_nil _) tls
    (not_prefix_of_begins b12 (tag_ne_nil _) (by decide))
  step lines_full (two_append "zero".toList) (two_prefix _) (tag_ne_nil _) zrs
    (not_prefix_of_begins b13 (tag_ne_nil _) (by decide))
  step lines_full roots_append roots_prefix (tag_ne_nil _) rts
    (not_prefix_of_begins b14 (tag_ne_nil _) (by decide))
  step lines_full bind_append bind_prefix (tag_ne_nil _) bds
    (not_prefix_of_begins hr (tag_ne_nil _) (by decide))
  rfl

theorem seat_prefix (index : ℕ) (st : Seat) : ∃ t ∈ seatTags, t <+: seatText index st := by
  cases st with
  | unplaced =>
    exact ⟨_, List.mem_cons_self,
      by simp only [seatText, List.append_assoc]; exact List.prefix_append _ _⟩
  | native =>
    exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self,
      by simp only [seatText, List.append_assoc]; exact List.prefix_append _ _⟩
  | placed =>
    exact ⟨_, List.mem_cons_self,
      by simp only [seatText, List.append_assoc]; exact List.prefix_append _ _⟩

theorem seatText_ne_nil (index : ℕ) (st : Seat) : seatText index st ≠ [] := by
  cases st <;> simp [seatText, tag]

/-- A seat's line opens with one of the tags `seatLines` reads a seat at. -/
theorem seat_opens (index : ℕ) (st : Seat) (rest : List Char) :
    ((tag "table".toList).isPrefixOf (seatText index st ++ rest) ||
      (tag "native".toList).isPrefixOf (seatText index st ++ rest)) = true := by
  simp only [Bool.or_eq_true, List.isPrefixOf_iff_prefix]
  cases st with
  | unplaced =>
    exact Or.inl (by simp only [seatText, List.append_assoc]; exact List.prefix_append _ _)
  | native =>
    exact Or.inr (by simp only [seatText, List.append_assoc]; exact List.prefix_append _ _)
  | placed =>
    exact Or.inl (by simp only [seatText, List.append_assoc]; exact List.prefix_append _ _)

theorem not_native_of_table {s : List Char} (h : tag "table".toList <+: s) :
    (tag "native".toList).isPrefixOf s = false :=
  Bool.eq_false_iff.mpr fun hn =>
    not_prefix_of_begins (tags := [tag "table".toList])
      (Or.inr ⟨_, List.mem_singleton_self _, h⟩) (tag_ne_nil _) (by decide)
      (List.isPrefixOf_iff_prefix.mp hn)

theorem seat_append (index : ℕ) (st : Seat) (rest : List Char) (hr : Begins seatTags rest) :
    seat index (seatText index st ++ rest) = some (st, rest) := by
  cases st with
  | unplaced =>
    unfold seat seatText
    simp only [List.append_assoc, List.cons_append]
    rw [ite_eq_right (by rw [not_native_of_table (List.prefix_append _ _)]; decide)]
    step lit_append
    step nat_append _ stop_space
    simp only [ne_eq, not_true_eq_false, ↓reduceIte]
    step char_cons
    step optNat_append _ (stop_endline rest)
    step lit_append
    rfl
  | native table count h =>
    unfold seat seatText
    simp only [List.append_assoc, List.cons_append]
    rw [ite_eq_left (List.isPrefixOf_iff_prefix.mpr (List.prefix_append _ _))]
    step lit_append
    step nat_append _ stop_space
    simp only [ne_eq, not_true_eq_false, ↓reduceIte]
    step char_cons; step nat_append _ stop_space; step char_cons; step nat_append _ stop_space
    step char_cons; step height_append _ (stop_endline rest); step lit_append
    rfl
  | placed table o h b =>
    unfold seat seatText
    simp only [List.append_assoc, List.cons_append]
    rw [ite_eq_right (by rw [not_native_of_table (List.prefix_append _ _)]; decide)]
    step lit_append
    step nat_append _ stop_space
    simp only [ne_eq, not_true_eq_false, ↓reduceIte]
    step char_cons
    step optNat_append _ stop_space
    step char_cons; step offsets_append; step char_cons
    step height_append _ (stop_endline _); step lit_append
    step body_append b rest hr
    rfl

theorem begins_seats : ∀ (index : ℕ) (sts : List Seat), Begins seatTags (seatsText index sts)
  | _, [] => Or.inl rfl
  | index, st :: sts => by
    obtain ⟨t, ht, hp⟩ := seat_prefix index st
    exact Or.inr ⟨t, ht, by simp only [seatsText]; exact hp.trans (List.prefix_append _ _)⟩

theorem length_le_seatsText : ∀ (index : ℕ) (sts : List Seat),
    sts.length ≤ (seatsText index sts).length
  | _, [] => le_refl _
  | index, st :: sts => by
    have h1 := List.length_pos_of_ne_nil (seatText_ne_nil index st)
    have ih := length_le_seatsText (index + 1) sts
    simp only [seatsText, List.length_append, List.length_cons]
    omega

theorem seatLines_fuel : ∀ (sts : List Seat) (fuel index : ℕ), sts.length ≤ fuel →
    seatLines fuel index (seatsText index sts) = some (sts, [])
  | [], 0, _, _ => rfl
  | [], fuel + 1, _, _ => by simp [seatLines, seatsText, tag]
  | _ :: _, 0, _, hlen => by simp at hlen
  | st :: sts, fuel + 1, index, hlen => by
    simp only [seatsText, seatLines, seat_opens, ↓reduceIte]
    step seat_append index st _ (begins_seats _ sts)
    step seatLines_fuel sts fuel (index + 1) (by simp at hlen; omega)
    rfl

theorem certificate_encode (c : Certificate) : certificate c.encode = some c := by
  obtain ⟨sts⟩ := c
  unfold certificate Certificate.encode
  step lit_append
  step seatLines_fuel sts _ 0 (length_le_seatsText 0 sts)
  rfl

end Tables

end Certificate

/-- Every text `decode` accepts is the encoding of the certificate it decodes to. -/
theorem Certificate.encode_decode {s : List Char} {c : Certificate}
    (h : Certificate.decode s = some c) : c.encode = s := by
  unfold Certificate.decode at h
  split at h
  · split at h
    · rename_i heq
      cases h
      exact heq
    · cases h
  · cases h

/-- Every certificate decodes from its encoding. -/
theorem Certificate.decode_encode (c : Certificate) :
    Certificate.decode c.encode = some c := by
  simp [Certificate.decode, Certificate.certificate_encode c]

end Heka
