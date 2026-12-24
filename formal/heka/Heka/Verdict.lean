-- SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
-- SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
-- SPDX-License-Identifier: MIT OR Apache-2.0

module

public import Hekate.Preimage
public import Heka.Check
public import Heka.Departure
public import Statement

/-!
# heka-check's verdict

The end theorems speak of `Heka.Check.check`, and `heka-check` reads three files. `verdict` is
the decision it reaches from their bytes alone, which ties the binary to the theorems. It decodes
G with `Statement.Graph.decode`, the preimage with `Hekate.Preimage.decode` at 32 bytes per field
element, the width of the `Block256` programs hkc builds, and C with `Heka.Certificate.decode`.
It projects Π with `Stream.program`, which refuses a bus id that is not UTF-8 and a main
table whose written column count differs from its expander's, and accepts where the checker
accepts G, Π and C, run with the bytes of the three files as its bound on the pieces of
every cut. An accepted verdict names exactly what the decoders read and the checker
accepted (`verdict_accepted`), and `Heka.Sound.verdict_sound` proves what that acceptance gives.
-/

@[expose] public section

namespace Heka

open Statement Statement.Graph Hekate

/-- A file's bytes as the decoders read them. -/
def bytesOf (b : ByteArray) : List (Fin 256) :=
  b.toList.map fun x => ⟨x.toNat % 256, Nat.mod_lt _ (by decide)⟩

/-- The input of heka-check that does not decode. -/
inductive Input where
  | stage
  | preimage
  | certificate

/-- What heka-check decides on an instance's three files. -/
inductive Verdict where
  | accepted (g : Graph) (s : Preimage.Stream) (π : Program) (c : Certificate)
  | undecoded (input : Input)
  | unprojected
  | refused (r : Check.Refusal)

/-- heka-check's decision on the bytes of a staged graph, a
preimage and a certificate, in the order it reads them. -/
def verdict (stage preimage certificate : ByteArray) : Verdict :=
  match (String.fromUTF8? stage).bind (Graph.decode ·.toList),
      Preimage.decode 32 (by decide) (bytesOf preimage),
      (String.fromUTF8? certificate).bind (Certificate.decode ·.toList) with
  | none, _, _ => .undecoded .stage
  | some _, none, _ => .undecoded .preimage
  | some _, some _, none => .undecoded .certificate
  | some g, some s, some c =>
    match s.program with
    | none => .unprojected
    | some π =>
      match Check.check g π c (stage.size + preimage.size + certificate.size) with
      | .ok () => .accepted g s π c
      | .error r => .refused r

/-- Why `s`, read as a certificate's text, does not decode:
it does not parse, or it departs from its canonical text. -/
def certificateFault (s : List Char) : String :=
  match Certificate.certificate s with
  | none => "does not parse as a certificate"
  | some c => s!"parses, and departs from its canonical text at line {departure s c.encode}"

/-- Where the verdict accepts, the files decode to G, the stream, its program
Π and C, and the checker, bounded by the files' bytes, accepts G, Π and C. -/
theorem verdict_accepted {stage preimage certificate : ByteArray} {g : Graph}
    {s : Preimage.Stream} {π : Program} {c : Certificate}
    (h : verdict stage preimage certificate = .accepted g s π c) :
    (String.fromUTF8? stage).bind (Graph.decode ·.toList) = some g ∧
      Preimage.decode 32 (by decide) (bytesOf preimage) = some s ∧ s.program = some π ∧
      (String.fromUTF8? certificate).bind (Certificate.decode ·.toList) = some c ∧
      Check.check g π c (stage.size + preimage.size + certificate.size) = .ok () := by
  unfold verdict at h
  split at h
  · cases h
  · cases h
  · cases h
  · rename_i g' s' c' hg hs hc
    split at h
    · cases h
    · rename_i π' hπ
      split at h
      · rename_i hok
        cases h
        exact ⟨hg, hs, hπ, hc, hok⟩
      · cases h

end Heka
