-- SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
-- SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
-- SPDX-License-Identifier: MIT OR Apache-2.0

module

public import Heka.Run

/-!
# G's run, one node at a time

The node step compares G's run with the trace one node at a time, and it needs exactly what the
run writes for one node. A node its guard leaves off the row is written no value (`nodeStep_off`).
A node reached (`Reached`) that `compute` evaluates is written the value `compute` gives, where it
has the node's type (`nodeStep_value`). It is written nothing where an operand has no value
(`nodeStep_missing`), and the run refuses where its builtin refuses (`nodeStep_refused`). `compute`
gives each operation's value from its operands (`compute_prim` to `compute_stream_tape`), and only
a builtin refuses (`compute_refused`). A hint takes the next choice (`nodeStep_hint`), and a state
and a call's result keep what their loop and call wrote (`nodeStep_kept`). A write changes the
node's value alone (`value_write`).
-/

@[expose] public section

namespace Heka.Sound

open Statement Statement.Graph Hekate

theorem value_write {r : Run} {p : Graph.Placed} {n m : ℕ} {v : Option Value} (hn : p.node ≤ n)
    (hsize : n - p.node < r.values.size) :
    (r.write p n v).value p m = if m = n then v else r.value p m := by
  unfold Run.write Run.value
  simp only [hn, ↓reduceIte]
  split
  · rename_i hm
    rw [Array.getElem?_setIfInBounds]
    split
    · rename_i heq
      have : m = n := by omega
      simp [this]
    · rename_i hne
      have : m ≠ n := by omega
      simp [this]
  · rename_i hm
    have : m ≠ n := by omega
    simp [this]

/-- Node `n` is reached on the row `inside` stands on: no guard of it, or its guard marks the
row. -/
def Reached (s : Scope) (inside : List (ℕ × ℕ)) (n : ℕ) : Prop :=
  ∀ g, s.table.table.guards.find? (·.1 = n) = some g → marks s.graph inside g.2 = some true

theorem nodeStep_off {s : Scope} {inside : List (ℕ × ℕ)} {r : Run} {n : ℕ} {node : Node}
    (hnode : s.table.table.nodes[n - s.table.node]? = some node) {rows : Rows}
    (hg : s.table.table.guards.find? (·.1 = n) = some (n, rows))
    (hoff : marks s.graph inside rows = some false) :
    nodeStep s inside r n = some (r.write s.table n none) := by
  unfold nodeStep
  simp only [hnode, hg, hoff]

/-- The step of a node reached that `compute` evaluates, none of a hint, a state and a call's
result: what `compute` gives decides it. -/
theorem nodeStep_computed {s : Scope} {inside : List (ℕ × ℕ)} {r : Run} {n : ℕ} {node : Node}
    (hnode : s.table.table.nodes[n - s.table.node]? = some node) (hreach : Reached s inside n)
    (hhint : node.op ≠ .hint) (hstate : node.op ≠ .state) (hret : ∀ i, node.op ≠ .returned i) :
    nodeStep s inside r n = match compute s inside r n node with
      | .value v => some (r.write s.table n ((some v).filter (·.scalar == node.ty)))
      | .missing => some (r.write s.table n none)
      | .refused => none := by
  unfold nodeStep
  simp only [hnode]
  generalize hop : node.op = op at hhint hstate hret ⊢
  cases hg : s.table.table.guards.find? (·.1 = n) with
  | none =>
    cases op <;> first
      | exact absurd rfl hhint
      | exact absurd rfl hstate
      | exact absurd rfl (hret _)
      | rfl
  | some g =>
    obtain ⟨a, rows⟩ := g
    have hm := hreach _ hg
    simp only at hm
    cases op <;> first
      | exact absurd rfl hhint
      | exact absurd rfl hstate
      | exact absurd rfl (hret _)
      | (simp only [hm]; rfl)

theorem nodeStep_value {s : Scope} {inside : List (ℕ × ℕ)} {r : Run} {n : ℕ} {node : Node}
    (hnode : s.table.table.nodes[n - s.table.node]? = some node) (hreach : Reached s inside n)
    (hhint : node.op ≠ .hint) (hstate : node.op ≠ .state) (hret : ∀ i, node.op ≠ .returned i)
    {v : Value} (hc : compute s inside r n node = .value v) (hty : v.scalar = node.ty) :
    nodeStep s inside r n = some (r.write s.table n (some v)) := by
  have ht : (some v).filter (·.scalar == node.ty) = some v := by
    simp [hty]
  rw [nodeStep_computed hnode hreach hhint hstate hret, hc]
  simp only [ht]

theorem nodeStep_missing {s : Scope} {inside : List (ℕ × ℕ)} {r : Run} {n : ℕ} {node : Node}
    (hnode : s.table.table.nodes[n - s.table.node]? = some node) (hreach : Reached s inside n)
    (hhint : node.op ≠ .hint) (hstate : node.op ≠ .state) (hret : ∀ i, node.op ≠ .returned i)
    (hc : compute s inside r n node = .missing) :
    nodeStep s inside r n = some (r.write s.table n none) := by
  rw [nodeStep_computed hnode hreach hhint hstate hret, hc]

theorem nodeStep_refused {s : Scope} {inside : List (ℕ × ℕ)} {r : Run} {n : ℕ} {node : Node}
    (hnode : s.table.table.nodes[n - s.table.node]? = some node) (hreach : Reached s inside n)
    (hhint : node.op ≠ .hint) (hstate : node.op ≠ .state) (hret : ∀ i, node.op ≠ .returned i)
    (hc : compute s inside r n node = .refused) : nodeStep s inside r n = none := by
  rw [nodeStep_computed hnode hreach hhint hstate hret, hc]

theorem nodeStep_hint {s : Scope} {inside : List (ℕ × ℕ)} {r : Run} {n : ℕ} {node : Node}
    (hnode : s.table.table.nodes[n - s.table.node]? = some node) (hreach : Reached s inside n)
    (hop : node.op = .hint) {v : Value} {rest : List Value} (hh : r.hints = v :: rest)
    (hty : v.scalar = node.ty) (hfit : v.fits = true) :
    nodeStep s inside r n = some { r.write s.table n (some v) with hints := rest } := by
  have hok : (v.scalar == node.ty && v.fits) = true := by simp [hty, hfit]
  unfold nodeStep
  simp only [hnode, hop, hh, hok, ↓reduceIte]
  cases hg : s.table.table.guards.find? (·.1 = n) with
  | none => rfl
  | some g =>
    obtain ⟨a, rows⟩ := g
    have hm := hreach _ hg
    simp only at hm
    simp only [hm]

theorem nodeStep_kept {s : Scope} {inside : List (ℕ × ℕ)} {r : Run} {n : ℕ} {node : Node}
    (hnode : s.table.table.nodes[n - s.table.node]? = some node) (hreach : Reached s inside n)
    (hop : node.op = .state ∨ ∃ i, node.op = .returned i) :
    nodeStep s inside r n =
      some (r.write s.table n ((r.value s.table n).filter (·.scalar == node.ty))) := by
  unfold nodeStep
  simp only [hnode]
  rcases hop with hop | ⟨i, hop⟩ <;> simp only [hop] <;>
  cases hg : s.table.table.guards.find? (·.1 = n) with
  | none => rfl
  | some g =>
    obtain ⟨a, rows⟩ := g
    have hm := hreach _ hg
    simp only at hm
    simp only [hm]

theorem compute_prim {s : Scope} {inside : List (ℕ × ℕ)} {r : Run} {n : ℕ} {node : Node}
    {name : List Char} (hop : node.op = .prim name) {os : List Operand}
    (hos : node.args.mapM (operand s.graph.consts s.table r) = some os) {out : Value}
    (hprim : prim name node.ty os = some out) : compute s inside r n node = .value out := by
  unfold compute
  simp only [hop, hos, hprim]

theorem compute_select {s : Scope} {inside : List (ℕ × ℕ)} {r : Run} {n : ℕ} {node : Node}
    (hop : node.op = .select) {c a b : Arg} (hargs : node.args = [c, a, b]) {cb : BitVec 1}
    (hc : argOf s.graph.consts s.table r (.word 1) c = some (.word 1 cb)) {v : Value}
    (hv : argOf s.graph.consts s.table r node.ty (if cb.getLsbD 0 then a else b) = some v) :
    compute s inside r n node = .value v := by
  unfold compute
  simp only [hop, hargs, hc, bind, Option.bind_some, hv]

theorem compute_input {s : Scope} {inside : List (ℕ × ℕ)} {r : Run} {n : ℕ} {node : Node}
    {slot : ℕ} (hop : node.op = .input slot) {v : Value} (hv : (s.tape[slot]?).join = some v) :
    compute s inside r n node = .value v := by
  unfold compute
  simp only [hop, hv]

theorem compute_commit {s : Scope} {inside : List (ℕ × ℕ)} {r : Run} {n : ℕ} {node : Node}
    (hop : node.op = .commit) {a : Arg} (hargs : node.args = [a]) {v : Value}
    (hv : argOf s.graph.consts s.table r node.ty a = some v) :
    compute s inside r n node = .value v := by
  unfold compute
  simp only [hop, hargs, hv]

theorem compute_column {s : Scope} {inside : List (ℕ × ℕ)} {r : Run} {n : ℕ} {node : Node}
    {c : ℕ} (hop : node.op = .column c) {v : Value} (hv : column s.graph inside c = some v) :
    compute s inside r n node = .value v := by
  unfold compute
  simp only [hop, hv]

theorem compute_gather {s : Scope} {inside : List (ℕ × ℕ)} {r : Run} {n : ℕ} {node : Node}
    (hop : node.op = .gather) {i : ℕ} {items : List Arg} (hargs : node.args = .node i :: items)
    {u : Value} (hu : r.value s.table i = some u) {a : Arg} (ha : items[u.number]? = some a)
    {v : Value} (hv : argOf s.graph.consts s.table r node.ty a = some v) :
    compute s inside r n node = .value v := by
  unfold compute
  simp only [hop, hargs, operand, hu, Option.map_some, bind, Option.bind_some, ha, hv]

theorem compute_stream_args {s : Scope} {inside : List (ℕ × ℕ)} {r : Run} {n : ℕ}
    {node : Node} (hop : node.op = .stream) {l k : ℕ} (hhead : inside.head? = some (l, k))
    (hnt : s.table.table.tapes.find? (·.1 = n) = none) {a : Arg} (ha : node.args[k]? = some a)
    {v : Value} (hv : argOf s.graph.consts s.table r node.ty a = some v) :
    compute s inside r n node = .value v := by
  unfold compute
  simp only [hop, hhead, bind, Option.bind_some, hnt, ha, hv]

theorem compute_stream_tape {s : Scope} {inside : List (ℕ × ℕ)} {r : Run} {n : ℕ}
    {node : Node} (hop : node.op = .stream) {l k : ℕ} (hhead : inside.head? = some (l, k))
    {m : ℕ} {tp : Tape} (ht : s.table.table.tapes.find? (·.1 = n) = some (m, tp))
    (hin : tp.first ≤ k ∧ k < tp.first + tp.count ∧
      0 ≤ (tp.base : ℤ) + tp.stride * ((k : ℤ) - tp.first))
    {v : Value}
    (hv : (s.tape[((tp.base : ℤ) + tp.stride * ((k : ℤ) - tp.first)).toNat]?).join = some v) :
    compute s inside r n node = .value v := by
  unfold compute
  simp only [hop, hhead, bind, Option.bind_some, ht, hin, and_self, ↓reduceIte, hv]

/-- `compute` refuses a builtin alone, on the operands it has. -/
theorem compute_refused {s : Scope} {inside : List (ℕ × ℕ)} {r : Run} {n : ℕ} {node : Node}
    (h : compute s inside r n node = .refused) :
    ∃ name os, node.op = .prim name ∧ node.args.mapM (operand s.graph.consts s.table r) = some os ∧
      prim name node.ty os = none := by
  unfold compute at h
  cases hop : node.op <;> simp only [hop] at h
  case prim name =>
    split at h
    · cases h
    · rename_i os hos
      split at h
      · cases h
      · rename_i hnone
        exact ⟨name, os, rfl, hos, hnone⟩
  all_goals first | cases h | (split at h <;> cases h)

end Heka.Sound
