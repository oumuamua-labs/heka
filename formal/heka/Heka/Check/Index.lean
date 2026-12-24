-- SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
-- SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
-- SPDX-License-Identifier: MIT OR Apache-2.0

module

public import Heka.Check.Passes
public import Std.Data.HashMap

/-!
# Classes by index

Several checks ask which classes of a loop meet a box of passes, such as the box a read is made
on or the passes before a class. They ask about as often as the loop has classes, and a scan of
every class for each answer would cost the square of their count. Each loop's pass classes sit
in an array and in a map from box to index, beside the tree of its cut (`ClassIndex`). A check
reaches a class by its index, by its box, or by the box it meets (`CutTree.meeting`), and counts
the passes of chosen classes before a pass on the same tree (`Env.ranksOf`), each without a scan.
-/

@[expose] public section

namespace Heka.Check

/-- Pass classes of a loop by index, by box and as the tree of its cut. -/
structure ClassIndex where
  boxes : Array (List Progression)
  ranks : Std.HashMap (List Progression) ℕ
  depth : ℕ
  tree : CutTree depth

/-- Index of the pass classes of loop `lc`. -/
def ClassIndex.of (lc : LoopClasses) : ClassIndex :=
  let boxes := (lc.classes.filter PassClass.member).map PassClass.box
  ⟨boxes.toArray, Std.HashMap.ofList boxes.zipIdx, lc.dims.length, lc.tree⟩

end Heka.Check
