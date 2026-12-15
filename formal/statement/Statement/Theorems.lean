-- SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
-- SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
-- SPDX-License-Identifier: MIT OR Apache-2.0

module

public import Hekate.Air.Sat
public import Statement.Graph.Run

/-!
# The end statements

A proof of a Heka circuit is worth what an accepted trace says about the staged graph G. These
statements say it for any checker of G, the program Π and a certificate, the checker being a
parameter. Wherever the checker accepts, every trace Π satisfies at heights the verifier admits
must hold a run of G that accepts and publishes the trace's public vector. For a G with no hint,
that run makes no choice (`Deterministic`). For any G, the run may take choices for its hints
(`Relational`). `Relational` gives `Deterministic` for any checker, since G's run reads a choice
only at a hint, and `Deterministic` stays as the plainer statement for a program without hints.

The public vector holds field elements, and the run publishes values. `publicLimbs` joins the two
the way the checker's boundaries bind them: a value whole by its tower coordinates, and a `gf256`
element as its low and high halves. The statements leave the run's inputs open, each a value of its
type, since the trace holds a run and which inputs it ran on is the prover's to know.
-/

@[expose] public section

namespace Statement

open Hekate

/-- The field elements a value takes in the public vector, one per limb as the checker's
boundaries bind them: a `gf256` element's low and high halves, any other value whole, each by its
tower coordinates. -/
def publicLimbs : Graph.Value → List GF256
  | .field .gf256 c => [Coords.ofNat (c % 2 ^ 128), Coords.ofNat (c / 2 ^ 128)]
  | v => [Coords.ofNat v.number]

/-- G takes no hint, the one value a program leaves to the prover's choice. -/
def Hintless (g : Graph) : Prop := ∀ t ∈ g.tables, ∀ n ∈ t.nodes, n.op ≠ .hint

/-- The deterministic statement, of a checker `check` of G, Π and a certificate: wherever it
accepts a G with no hint, every trace Π satisfies at heights the verifier admits holds a run of G,
on inputs and with no choice, that accepts and publishes the trace's public vector. -/
def Deterministic {Cert : Type} (check : Graph → Program → Cert → Prop) : Prop :=
  ∀ g π c, Hintless g → check g π c →
    ∀ h x T, Sat π h x T → ∃ inputs, (g.run inputs []).map (·.flatMap publicLimbs) = some x

/-- The relational statement: wherever `check` accepts any G, every trace Π satisfies at heights
the verifier admits holds a run of G, on inputs and with choices for its hints, that accepts and
publishes the trace's public vector. -/
def Relational {Cert : Type} (check : Graph → Program → Cert → Prop) : Prop :=
  ∀ g π c, check g π c →
    ∀ h x T, Sat π h x T →
      ∃ inputs hints, (g.run inputs hints).map (·.flatMap publicLimbs) = some x

end Statement
