-- SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
-- SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
-- SPDX-License-Identifier: MIT OR Apache-2.0

module

public import Heka.Verdict

/-!
# `heka-check`

A proof verifies against the program its id pins, and a circuit is right when that program
enforces what the staged graph G says the circuit computes. Judging this starts from the evidence
`hkc build` writes beside each instance: G's canonical text, the preimage, which is the bytes the
program id is the hash of, and the certificate C, which says how the two meet. None of them is
trusted, and the first refusal is of an input that is not what it claims to be.

`heka-check STAGE PREIMAGE CERTIFICATE` reads the three files and decides `Heka.verdict` on their
bytes: it decodes G, the preimage and C, projects the program `Sat` judges, and holds each claim
of C to G and the program with `Heka.Check.check`. On an accepted instance it prints the tables,
roots and main table columns it read and the checks it passed, and exits 0. That acceptance gives
`Heka.Sound.verdict_sound`: every trace the program satisfies holds a run of G that publishes the
trace's public vector.

A file that does not decode or project, or an instance the checker refuses, is a refusal, with
exit code 1; a missing argument or a file that cannot be read is an error, with exit code 2.
-/

@[expose] public section

open Statement Statement.Graph Hekate Heka

/-- Every root of the preimage's tables: the main table's, then each chiplet's. -/
def roots (s : Preimage.Stream) : ℕ :=
  (s.main :: s.chiplets).foldl (fun n d => n + d.ast.roots.length) 0

/-- Why a text file's bytes do not decode: they are not
UTF-8, or `fault` says what the text is not. -/
def textFault (bytes : ByteArray) (fault : List Char → String) : String :=
  match String.fromUTF8? bytes with
  | none => "is not UTF-8"
  | some s => fault s.toList

def main (args : List String) : IO UInt32 := do
  match args with
  | [stage, preimage, certificate] =>
    let read : IO (ByteArray × ByteArray × ByteArray) := do
      return (← IO.FS.readBinFile stage, ← IO.FS.readBinFile preimage,
        ← IO.FS.readBinFile certificate)
    match ← EIO.toBaseIO read with
    | .error e =>
      IO.eprintln s!"heka-check: {e}"
      return 2
    | .ok (text, bytes, record) =>
      match verdict text bytes record with
      | .accepted _ s π _ =>
        IO.println s!"[:decoded {π.chiplets.length + 1} tables {roots s} roots \
          {π.main.virtualLayout.length} columns]"
        IO.println "[:checked :structure :rows :boundaries :buses :roots :natives]"
        return 0
      | .undecoded .stage =>
        IO.eprintln s!"heka-check: {stage} {textFault text stageFault}"
        return 1
      | .undecoded .preimage =>
        IO.eprintln s!"heka-check: {preimage} is not a stream hekate's program id hashes"
        return 1
      | .undecoded .certificate =>
        IO.eprintln s!"heka-check: {certificate} {textFault record certificateFault}"
        return 1
      | .unprojected =>
        IO.eprintln s!"heka-check: {preimage} declares a main table of other than its \
          expander's columns, or a bus id that is not UTF-8"
        return 1
      | .refused refusal =>
        IO.eprintln s!"heka-check: refused: {refusal.text}"
        return 1
  | _ =>
    IO.eprintln "usage: heka-check STAGE PREIMAGE CERTIFICATE"
    return 2
