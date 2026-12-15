-- SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
-- SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
-- SPDX-License-Identifier: MIT OR Apache-2.0

module

public import Statement

/-!
# Where a text departs from its canonical form

heka-check and stage-run accept a text only as the canonical text of what it spells, and a
refusal says where the text departs from that form: it does not parse, or it parses and differs
from the encoding of what it spells at a line (`departure`, `stageFault`).
-/

@[expose] public section

namespace Heka

open Statement Statement.Graph

/-- The first line, counted from 1, on which `text` and
`canonical` differ, or where the shorter of the two ends. -/
def departure (text canonical : List Char) : ℕ :=
  let lines := (String.ofList text).splitOn "\n"
  let wanted := (String.ofList canonical).splitOn "\n"
  ((lines.zip wanted).findIdx? fun (a, b) => a != b).getD (min lines.length wanted.length) + 1

/-- Why `s`, read as a staged graph's text, does not decode:
it does not parse, or it departs from its canonical text. -/
def stageFault (s : List Char) : String :=
  match Text.graph s with
  | none => "does not parse as a staged graph"
  | some g => s!"parses, and departs from its canonical text at line {departure s g.encode}"

end Heka
