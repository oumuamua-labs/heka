-- SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
-- SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
-- SPDX-License-Identifier: MIT OR Apache-2.0

module

public import Heka.Sound.Hints
public import Heka.Sound.MainTape
public import Heka.Sound.Runs

/-!
# The end theorems

heka's checker is sound in both forms `Statement.Theorems` states. Wherever it accepts G, Π and C,
every trace Π satisfies holds a run of G that publishes the trace's public vector (`relational`).
Where G also has no hint, that run takes no choice (`deterministic`). Both follow from one run of
G, which we build from the trace (`main_run`).

The inputs of the run come from the main table's seat. Its trace holds a tape laid out
from some list of inputs, each a value of the type the main table reads it at, as the run
requires, and the tape's public inputs, split into limbs, are the values of their cells
(`Held.Seat.main_tape`). The same tape gives each callee the values the main table's calls
pass it by tape (`Held.PassedHeld`), which the run of those calls reads. The boundaries
bind the public vector to cells (`Held.Seat.boundaries_pub`), and these are the inputs'
cells followed by the cells of the publishes (`slots_split`). The main table runs at
the fuel G's run starts with, and the values it publishes, split into limbs, are the values
of the publishes' cells (`Held.Seat.top_published`). G's run returns its public inputs
followed by its publishes (`run_eq`, `publicInputs_map`). Their limbs are therefore
the values of all the bound cells in order, which is the trace's public vector. Where G has
no hint, the run leaves its list of choices as it found it, and it took none (`run_keeps`).
-/

@[expose] public section

namespace Heka.Sound

open Statement Hekate Heka.Check

variable {cutBound : ℕ}

/-- The public inputs G's run reads, in slot order with their types, are the checker's
`publicInputs` of the table. -/
theorem publicInputs_map (env : Env) :
    ((env.table.nodes.filterMap fun node =>
        match node.op, node.seed.kind with
        | .input slot, .«public» => some (slot, node.ty)
        | _, _ => none).mergeSort fun a b => a.1 ≤ b.1) =
      (publicInputs env).map fun x =>
        (x.1, ((env.table.nodes[x.2]?).map (·.ty)).getD (.int 0)) := by
  unfold publicInputs
  rw [List.map_mergeSort (r := fun (a c : ℕ × ℕ) => decide (a.1 ≤ c.1))
    (s := fun (a c : ℕ × Graph.Scalar) => decide (a.1 ≤ c.1)) (fun a _ b _ => rfl)]
  congr 1
  have key : ∀ (N : List Graph.Node) (j : ℕ), (∀ k (hk : k < N.length),
      ((env.table.nodes[j + k]?).map (·.ty)).getD (.int 0) = N[k].ty) →
      N.filterMap (fun node => match node.op, node.seed.kind with
        | .input slot, .«public» => some (slot, node.ty)
        | _, _ => none) =
      ((N.zipIdx j).filterMap fun (x : Graph.Node × ℕ) => match x.1.op, x.1.seed.kind with
        | .input slot, .«public» => some (slot, x.2)
        | _, _ => none).map fun x =>
          (x.1, ((env.table.nodes[x.2]?).map (·.ty)).getD (.int 0)) := by
    intro N
    induction N with
    | nil => intro j _; rfl
    | cons node N ih =>
      intro j hlook
      have h0 := hlook 0 (by simp)
      simp only [Nat.add_zero, List.getElem_cons_zero] at h0
      have ih' := ih (j + 1) fun k hk => by
        have := hlook (k + 1) (by simpa using hk)
        simpa [Nat.add_assoc, Nat.add_comm 1 k] using this
      rw [List.zipIdx_cons, List.filterMap_cons, List.filterMap_cons]
      cases hop : node.op <;> cases hk : node.seed.kind <;> simp [ih', h0]
  exact key env.table.nodes 0 fun k hk => by simp [List.getElem?_eq_getElem hk]

/-- Where `inputs` fit and type the tape, the main table runs
on that tape and publishes `X`, and the tape's public inputs
read `vals`, G's run on `inputs` returns `vals` then `X`. -/
theorem run_eq {g : Graph} {pl : Graph.Placed} (hpl : g.placed[0]? = some pl)
    {inputs cs : List Graph.Value} {results : List Graph.Operand} {X : Array Graph.Value}
    (hin : (inputs.all Graph.Value.fits && Graph.tapeTyped pl (Graph.layout inputs)) = true)
    (hrun : Graph.runTable (2 * (g.placed.size + Graph.loopCount g.placed) + 2) g g.placed pl
      (Graph.layout inputs) ⟨#[], #[], #[], cs⟩ = some (results, ⟨#[], #[], X, []⟩))
    {vals : List Graph.Value}
    (hvals : ((pl.table.nodes.filterMap fun node =>
        match node.op, node.seed.kind with
        | .input slot, .«public» => some (slot, node.ty)
        | _, _ => none).mergeSort fun a b => a.1 ≤ b.1).mapM (fun x =>
      ((Graph.layout inputs)[x.1]?).join.filter (·.scalar == x.2)) = some vals) :
    g.run inputs cs = some (vals ++ X.toList) := by
  unfold Graph.run
  simp only [hpl, Option.bind_eq_bind, Option.bind_some, hin, ↓reduceIte, Option.pure_def, hrun]
  rw [Option.bind_eq_some_iff]
  exact ⟨vals, hvals, rfl⟩

/-- On a program `check` accepts, every trace Π satisfies holds a run of G that publishes the
trace's public vector. Where G has no hint, the run takes no choice. -/
theorem main_run {g : Graph} {π : Program} {c : Certificate}
    (hcheck : check g π c cutBound = .ok ()) {hs : Heights} {x : List GF256}
    {T : ℕ → ℕ → ℕ → GF256} (hsat : Sat π hs x T) :
    ∃ inputs cs, (g.run inputs cs).map (·.flatMap publicLimbs) = some x ∧
      (Hintless g → cs = []) := by
  obtain ⟨hfuel, -, hseats, -, -, -, ⟨hgt, body, hhead, hb1⟩, -, -⟩ := check_ok hcheck
  have h0lt : 0 < g.tables.length := by
    rw [← hseats]
    cases hcs : c.seats with
    | nil => rw [hcs] at hhead; cases hhead
    | cons => simp
  have hs0 : c.seats[0]? = some (.placed 0 ⟨0, 0, 0, 0, 0⟩ hgt body) := by
    rw [← List.head?_eq_getElem?]
    exact hhead
  obtain ⟨i0, hi0, he0⟩ := seated_of_seat hs0 (List.getElem?_eq_getElem h0lt)
  have hblk0 : 0 < (seated g c 0)[i0].height.blocks := by rw [he0, hb1]; omega
  obtain ⟨H, hS, -⟩ := Held.seat_exists hcheck hsat hi0 hblk0
  have hidx0 : H.env.index = 0 := by rw [hS.index_eq, he0]
  have hpl := placed_getElem? g h0lt
  have htab : H.env.table = g.tables[0] := by rw [hS.table_eq, he0]
  obtain ⟨inputs, htape, hpassed, hfit, htyped, vals, hvals, hincells⟩ :=
    hS.main_tape hcheck hsat hidx0
  have hbase : H.env.base.nodes = (base g 0).nodes := by rw [hS.base_eq, he0]
  have hinputs : (inputs.all Graph.Value.fits &&
      Graph.tapeTyped ⟨g.tables[0], (base g 0).nodes, (base g 0).loops⟩
        (Graph.layout inputs)) = true := by
    rw [hfit, htyped _ htab.symm hbase.symm, Bool.and_self]
  obtain ⟨cells, hslots, hpub, hrows⟩ := hS.boundaries_pub hsat hidx0
  obtain ⟨inParts, entries, pubParts, hsplit, hin, hwalk, hcells⟩ :=
    slots_split hS.facts.context hS.facts.classesOk hS.facts.loopsLen
      (congrArg Env.classIndex hS.facts.envOf) hslots
  obtain ⟨cs, X, hrun, hX⟩ := hS.top_published hcheck hsat hidx0 hpl htape hpassed
    (fueled_main hfuel) ⟨#[], #[], #[], []⟩ hwalk
  obtain ⟨results, hrun0⟩ := hrun []
  simp only [List.append_nil] at hrun0
  have hvals' : ((g.tables[0].nodes.filterMap fun node =>
        match node.op, node.seed.kind with
        | .input slot, .«public» => some (slot, node.ty)
        | _, _ => none).mergeSort fun a b => a.1 ≤ b.1).mapM (fun x =>
      ((Graph.layout inputs)[x.1]?).join.filter (·.scalar == x.2)) = some vals := by
    rw [← htab]
    have hv := hvals
    rw [← publicInputs_map H.env] at hv
    exact hv
  have hrunEq := run_eq hpl hinputs hrun0 hvals'
  refine ⟨inputs, cs, ?_, fun hg => ?_⟩
  · rw [hrunEq, Option.map_some, List.flatMap_append, hincells inParts hin fun x hx =>
      hrows x (by rw [hsplit]; exact List.mem_append_left _ hx)]
    simp only [Array.empty_append]
    rw [hX pubParts hcells, hpub, hsplit]
    simp [Held.cellValues]
  · have := (run_keeps hg _).1 _ _ _ _ _ ⟨0, hpl⟩ hrun0
    simpa using this.symm

/-- heka's checker is sound in the relational form, whatever bound it runs with. -/
theorem relational (cutBound : ℕ) : Relational fun g π c => check g π c cutBound = .ok () := by
  intro g π c hacc hs x T hsat
  obtain ⟨inputs, cs, hrun, -⟩ := main_run hacc hsat
  exact ⟨inputs, cs, hrun⟩

/-- heka's checker is sound in the deterministic form,
for a G with no hint, whatever bound it runs with. -/
theorem deterministic (cutBound : ℕ) :
    Deterministic fun g π c => check g π c cutBound = .ok () := by
  intro g π c hg hacc hs x T hsat
  obtain ⟨inputs, cs, hrun, hcs⟩ := main_run hacc hsat
  rw [hcs hg] at hrun
  exact ⟨inputs, hrun⟩

end Heka.Sound
