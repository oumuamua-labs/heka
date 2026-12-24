-- SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
-- SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
-- SPDX-License-Identifier: MIT OR Apache-2.0

module

public import Heka.Sound.Theorems
public import Heka.Verdict

/-!
# What heka-check's acceptance gives

`hkc build` pins an id only where `heka-check` exits 0, and it exits 0 on an accepted verdict
alone. Such a verdict reads G, the preimage's program Π and C with the statement's and hekate's
decoders, and every trace Π satisfies at heights the verifier admits holds a run of G that
publishes the trace's public vector (`verdict_sound`). The gate freezes this statement with the
two end statements, which leaves the binary's claim fixed while the checker changes under proof.
-/

@[expose] public section

namespace Heka.Sound

open Statement Hekate

/-- Where heka-check accepts three files, they decode to G,
a stream, its program Π and C, and every trace Π satisfies
holds a run of G that publishes the trace's public vector. -/
theorem verdict_sound {stage preimage certificate : ByteArray} {g : Graph}
    {s : Preimage.Stream} {π : Program} {c : Certificate}
    (h : verdict stage preimage certificate = .accepted g s π c) :
    (String.fromUTF8? stage).bind (Graph.decode ·.toList) = some g ∧
      Preimage.decode 32 (by decide) (bytesOf preimage) = some s ∧ s.program = some π ∧
      (String.fromUTF8? certificate).bind (Certificate.decode ·.toList) = some c ∧
      ∀ hs x T, Sat π hs x T →
        ∃ inputs hints, (g.run inputs hints).map (·.flatMap publicLimbs) = some x := by
  obtain ⟨hg, hpre, hπ, hc, hok⟩ := verdict_accepted h
  exact ⟨hg, hpre, hπ, hc, fun hs x T hsat => relational _ g π c hok hs x T hsat⟩

end Heka.Sound
