-- SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
-- SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
-- SPDX-License-Identifier: MIT OR Apache-2.0

module

public import Heka.Departure

/-!
# `stage-run`

`hkc test --stage-run` holds hkc's evaluator to G's run on every vector it tests, and `stage-run`
is that run as a program. It reads from its standard input G's canonical text, an empty line, and
one tape per line: two vectors one space apart, the circuit's input leaves in order and the values
its hints take in the order the run reaches them, each a constant spelled as G's text spells it.
It prints one line per tape, `[:accept [...]]` with the public vector or `[:refuse]`. An input of
any other form is an error on stderr with exit code 2, before any tape runs.
-/

@[expose] public section

open Statement Statement.Graph Statement.Graph.Text Heka

/-- The input cut at its first empty line: G's text through
its last line end, `read` its start reversed, and the tapes. -/
def cut (read : List Char) : List Char → Option (List Char × List Char)
  | '\n' :: '\n' :: rest => some (('\n' :: read).reverse, rest)
  | c :: rest => cut (c :: read) rest
  | [] => none

/-- The inputs and the hint choices a line spells: two vectors of
constants one space apart, each constant a value of its own type. -/
def tapeOf (line : List Char) : Except String (List Value × List Value) :=
  match vector constant line with
  | some (inputs, ' ' :: rest) =>
    match vector constant rest with
    | some (hints, []) =>
      match inputs.mapM Value.ofConstant, hints.mapM Value.ofConstant with
      | some is, some hs => .ok (is, hs)
      | _, _ => .error "a constant is a static integer, or a value its type does not hold"
    | _ => .error "expected the hint choices, one vector of constants, to end the line"
  | _ => .error "expected the inputs, one vector of constants, then a space"

/-- The tapes after G's text, one per line, each line ended. -/
def readTapes (tapes : List Char) : Except String (List (List Value × List Value)) :=
  let pieces := (String.ofList tapes).splitOn "\n"
  if pieces.getLast? = some "" then
    (pieces.dropLast.zipIdx 1).mapM fun (line, k) =>
      match tapeOf line.toList with
      | .ok vs => .ok vs
      | .error e => .error s!"tape {k}: {e}"
  else .error "the last tape ends without a line end"

/-- The line `stage-run` prints for a run's outcome. -/
def outcome : Option (List Value) → String
  | some publics =>
    String.ofList ("[:accept ".toList ++ vectorText constText (publics.map Value.toConstant) ++
      [']'])
  | none => "[:refuse]"

def main (args : List String) : IO UInt32 := do
  match args with
  | [] =>
    let input ← (← IO.getStdin).readToEnd
    match cut [] input.toList with
    | none =>
      IO.eprintln "stage-run: expected G's text, an empty line, then one tape per line"
      return 2
    | some (text, tapes) =>
      match Graph.decode text, readTapes tapes with
      | some g, .ok runs =>
        for (inputs, hints) in runs do
          IO.println (outcome (g.run inputs hints))
        return 0
      | none, _ =>
        IO.eprintln s!"stage-run: G's text before the empty line {stageFault text}"
        return 2
      | _, .error e =>
        IO.eprintln s!"stage-run: {e}"
        return 2
  | _ =>
    IO.eprintln "usage: stage-run < INPUT"
    return 2
