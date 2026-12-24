-- SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
-- SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
-- SPDX-License-Identifier: MIT OR Apache-2.0

module

public import Heka.Sound.Accept
public import Heka.Sound.Tree

/-!
# Pass classes, accepted

heka-check computes the pass classes of each loop once (`passClasses`), and every proof
about a check made per class starts from what that computation accepted. `loop_at` states
what was accepted for one loop against its parent, following the loop's parents through
the fold that builds the classes. The loop's counters extend its parent's, the loop
runs in the boxes of its parent its `rows` marks, its cut holds its parent's reads
and every read a check makes on its passes, and its classes are the boxes of that cut.

`columnReads_ok` gives the reads a column read at a loop's global index adds to the cut,
from which `column_stable` shows that the column takes one value on each class. Such
a read compares the pass's counters, read in mixed radix, with each of its breakpoints,
and a threshold of this kind splits a box in lexicographic order (`mixed_lex`).
-/

@[expose] public section

namespace Heka.Sound

open Statement Hekate Heka.Check

variable {fixed : List FixedRead}
variable {cutBound : ℕ}

section Radix

/-- Index point of box `ns` read in mixed radix (`radix`) lies below the product of the counts. -/
theorem mixed_lt : ∀ {ns x : List ℕ}, x ∈ ipoints ns →
    (List.zipWith (· * ·) (radix ns) x).sum < ns.prod
  | [], x, hx => by
    simp only [ipoints, List.mem_singleton] at hx
    subst hx
    simp [radix]
  | n :: ns, _, hx => by
    obtain ⟨s, hs, x', hx', rfl⟩ := mem_ipoints_cons.mp hx
    have hlt := mixed_lt hx'
    simp only [radix, List.zipWith_cons_cons, List.sum_cons, List.prod_cons]
    have hle := Nat.mul_le_mul_left ns.prod (show s + 1 ≤ n by omega)
    rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm ns.prod n] at hle
    omega

/-- Index points of box `ns` read in mixed radix compare as they do in lexicographic order. -/
theorem mixed_lex : ∀ {ns x y : List ℕ}, x ∈ ipoints ns → y ∈ ipoints ns →
    ((List.zipWith (· * ·) (radix ns) x).sum < (List.zipWith (· * ·) (radix ns) y).sum ↔
      lexLt x y = true)
  | [], x, y, hx, hy => by
    simp only [ipoints, List.mem_singleton] at hx hy
    subst hx hy
    simp [lexLt]
  | n :: ns, _, _, hx, hy => by
    obtain ⟨a, ha, x', hx', rfl⟩ := mem_ipoints_cons.mp hx
    obtain ⟨c, hc, y', hy', rfl⟩ := mem_ipoints_cons.mp hy
    have hx'' := mixed_lt hx'
    have hy'' := mixed_lt hy'
    have ih := mixed_lex hx' hy'
    simp only [radix, List.zipWith_cons_cons, List.sum_cons, lexLt, Bool.or_eq_true,
      decide_eq_true_eq, Bool.and_eq_true, beq_iff_eq]
    rcases Nat.lt_trichotomy a c with hac | rfl | hac
    · have hle := Nat.mul_le_mul_left ns.prod (show a + 1 ≤ c by omega)
      rw [Nat.mul_add, Nat.mul_one] at hle
      exact ⟨fun _ => .inl hac, fun _ => by omega⟩
    · constructor
      · intro h
        exact .inr ⟨rfl, ih.mp (by omega)⟩
      · rintro (h | ⟨-, h⟩)
        · omega
        · have := ih.mpr h
          omega
    · have hle := Nat.mul_le_mul_left ns.prod (show c + 1 ≤ a by omega)
      rw [Nat.mul_add, Nat.mul_one] at hle
      constructor
      · intro h
        omega
      · rintro (h | ⟨h, -⟩) <;> omega

end Radix

section Chains

/-- Parent of each loop of `lcs` comes before it. -/
def ParentsBefore (lcs : Array LoopClasses) : Prop :=
  ∀ j (hj : j < lcs.size) q, lcs[j].parent = some q → q < j

/-- Parent of a loop comes before it in `lcs` where every parent does (`ParentsBefore`). -/
theorem parent_lt {lcs : Array LoopClasses} (hp : ParentsBefore lcs) {j : ℕ} {lc : LoopClasses}
    (hlc : lcs[j]? = some lc) {q : ℕ} (hq : lc.parent = some q) : q < j := by
  obtain ⟨hj, hget⟩ := Array.getElem?_eq_some_iff.mp hlc
  exact hp j hj q (by rw [hget]; exact hq)

/-- Map defined out along the parents of `lcs`, each loop's value from its entry
and its parent's value, takes one value at loop `p` for any fuel past `p`. -/
theorem chain_fuel {β : Type} {lcs : Array LoopClasses} (hp : ParentsBefore lcs)
    (F : ℕ → Option ℕ → β) (step : LoopClasses → β → β) (miss : β)
    (htop : ∀ f₁ f₂, F f₁ none = F f₂ none)
    (hstep : ∀ fuel k lc, lcs[k]? = some lc → F (fuel + 1) (some k) = step lc (F fuel lc.parent))
    (hmiss : ∀ fuel k, lcs[k]? = none → F (fuel + 1) (some k) = miss) :
    ∀ p f₁ f₂, p < f₁ → p < f₂ → F f₁ (some p) = F f₂ (some p) := by
  intro p
  induction p using Nat.strong_induction_on with
  | _ p ih =>
    intro f₁ f₂ h₁ h₂
    obtain ⟨f₁, rfl⟩ : ∃ f, f₁ = f + 1 := ⟨f₁ - 1, by omega⟩
    obtain ⟨f₂, rfl⟩ : ∃ f, f₂ = f + 1 := ⟨f₂ - 1, by omega⟩
    cases hlc : lcs[p]? with
    | none => rw [hmiss f₁ p hlc, hmiss f₂ p hlc]
    | some lc =>
      rw [hstep f₁ p lc hlc, hstep f₂ p lc hlc]
      cases hq : lc.parent with
      | none => rw [htop]
      | some q =>
        have hqp := parent_lt hp hlc hq
        rw [ih q hqp f₁ f₂ (by omega) (by omega)]

/-- Prefix of an array below `k` holds the array's entries below `k`. -/
theorem extract_get {α : Type} (lcs : Array α) {k j : ℕ} (hj : j < k) :
    (lcs.extract 0 k)[j]? = lcs[j]? := by
  rw [Array.getElem?_extract]
  by_cases h : j < lcs.size
  · simp [hj, h]
  · simp [h]

/-- `enclosing` from a loop below `k` gives the same on
the prefix of `lcs` below `k`, parents coming first. -/
theorem enclosing_pre {lcs : Array LoopClasses} (hp : ParentsBefore lcs) (idx k : ℕ) :
    ∀ fuel p, p < k → enclosing (lcs.extract 0 k) idx fuel (some p) =
      enclosing lcs idx fuel (some p)
  | 0, _, _ => rfl
  | fuel + 1, p, hpk => by
    simp only [enclosing, extract_get lcs hpk]
    cases hlc : lcs[p]? with
    | none => rfl
    | some lc =>
      simp only [Option.bind_eq_bind, Option.bind_some]
      split
      · rfl
      · cases hq : lc.parent with
        | none => cases fuel <;> rfl
        | some q => exact enclosing_pre hp idx k fuel q (by have := parent_lt hp hlc hq; omega)

/-- `passInside` from a loop below `k` gives the same on
the prefix of `lcs` below `k`, parents coming first. -/
theorem passInside_pre {lcs : Array LoopClasses} (hp : ParentsBefore lcs) (x : List ℕ) (k : ℕ) :
    ∀ fuel p, p < k → passInside (lcs.extract 0 k) x fuel (some p) =
      passInside lcs x fuel (some p)
  | 0, _, _ => rfl
  | fuel + 1, p, hpk => by
    simp only [passInside, extract_get lcs hpk]
    cases hlc : lcs[p]? with
    | none => rfl
    | some lc =>
      simp only
      cases hq : lc.parent with
      | none => cases fuel <;> rfl
      | some q => rw [passInside_pre hp x k fuel q (by have := parent_lt hp hlc hq; omega)]

/-- `rowForm` of a loop below `k` is the same on
the prefix of `lcs` below `k`, parents coming first. -/
theorem rowForm_pre {lcs : Array LoopClasses} (hp : ParentsBefore lcs) (k : ℕ) :
    ∀ fuel p, p < k → rowForm (lcs.extract 0 k) fuel (some p) = rowForm lcs fuel (some p)
  | 0, _, _ => rfl
  | fuel + 1, p, hpk => by
    simp only [rowForm, extract_get lcs hpk]
    cases hlc : lcs[p]? with
    | none => rfl
    | some lc =>
      simp only
      cases hq : lc.parent with
      | none => cases fuel <;> rfl
      | some q => rw [rowForm_pre hp k fuel q (by have := parent_lt hp hlc hq; omega)]

/-- Row form of loop `k` is its parent's with the loop's
first row added and its pass's rows as one more step. -/
theorem rowForm_at {lcs : Array LoopClasses} (hp : ParentsBefore lcs) {k : ℕ} (hk : k < lcs.size)
    {N : ℕ} (hN : k < N) :
    rowForm lcs N (some k) = ((rowForm lcs N lcs[k].parent).1 + lcs[k].start,
      (rowForm lcs N lcs[k].parent).2 ++ [lcs[k].block]) := by
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  simp only [rowForm, Array.getElem?_eq_getElem hk]
  cases hq : lcs[k].parent with
  | none => simp [rowForm]
  | some q =>
    have hqk := hp k hk q hq
    rw [chain_fuel hp (rowForm lcs) (fun lc r => (r.1 + lc.start, r.2 ++ [lc.block])) (0, [])
      (fun f₁ f₂ => by cases f₁ <;> cases f₂ <;> rfl) (fun _ _ lc hlc => by simp [rowForm, hlc])
      (fun _ _ hlc => by simp [rowForm, hlc]) q M (M + 1) (by omega) (by omega)]

/-- Search of the loops a pass stands in for loop `idx` of G
finds the loop `enclosing` names, at its global index there. -/
theorem find_passInside (lcs : Array LoopClasses) (x : List ℕ) (idx : ℕ) :
    ∀ fuel o, (passInside lcs x fuel o).find? (fun e => decide (e.1 = idx)) =
      (enclosing lcs idx fuel o).map fun lc => (idx, lc.global x)
  | _, none => by simp [passInside, enclosing]
  | 0, some _ => by simp [passInside, enclosing]
  | fuel + 1, some k => by
    simp only [passInside, enclosing]
    cases hlc : lcs[k]? with
    | none => simp
    | some lc =>
      simp only [Option.bind_eq_bind, Option.bind_some, List.find?_cons]
      by_cases hi : lc.index = idx
      · simp [hi]
      · simp only [hi, decide_false, beq_iff_eq, ite_false]
        exact find_passInside lcs x idx fuel lc.parent

end Chains

section Fold

/-- Fold that pushes the value `g` gives each element onto what came
before, accepted: the values in order, each given the ones before it. -/
theorem foldlM_push {α β ε : Type} (g : Array β → α → Except ε β) :
    ∀ (l : List α) (init res : Array β),
      l.foldlM (fun acc x => do pure (acc.push (← g acc x))) init = .ok res →
      ∃ ext : List β, res = init ++ ext.toArray ∧ ext.length = l.length ∧
        ∀ i (hi : i < l.length) (he : i < ext.length),
          g (init ++ (ext.take i).toArray) l[i] = .ok ext[i]
  | [], init, res, h => by
    simp only [List.foldlM_nil, pure, Except.pure, Except.ok.injEq] at h
    subst h
    exact ⟨[], by simp, rfl, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
  | x :: l, init, res, h => by
    rw [List.foldlM_cons] at h
    obtain ⟨acc, hacc, h⟩ := bind_ok.mp h
    obtain ⟨v, hv, hacc⟩ := bind_ok.mp hacc
    simp only [pure, Except.pure, Except.ok.injEq] at hacc
    subst hacc
    obtain ⟨ext, rfl, hlen, hext⟩ := foldlM_push g l (init.push v) res h
    refine ⟨v :: ext, by simp, by simp [hlen], fun i hi he => ?_⟩
    cases i with
    | zero => simpa using hv
    | succ i =>
      have := hext i (by simpa using hi) (by simpa using he)
      simpa using this

end Fold

section Accepted

/-- Filter whose body refuses where its test has no answer, accepted:
every element has an answer, and the result is the filter. -/
theorem filterMapM_test {α ε : Type} (body : α → Except ε (Option α)) (f : α → Option Bool)
    (hnone : ∀ x, f x = none → ∀ y, body x ≠ .ok y)
    (htrue : ∀ x, f x = some true → body x = .ok (some x))
    (hfalse : ∀ x, f x = some false → body x = .ok none) :
    ∀ {l res : List α}, l.filterMapM body = .ok res →
      res = l.filter (fun x => f x == some true) ∧ ∀ x ∈ l, f x ≠ none
  | [], res, h => by
    simp only [List.filterMapM_nil, pure, Except.pure, Except.ok.injEq] at h
    exact ⟨h.symm, fun x hx => absurd hx List.not_mem_nil⟩
  | x :: l, res, h => by
    rw [List.filterMapM_cons] at h
    obtain ⟨v, hv, h⟩ := bind_ok.mp h
    cases hf : f x with
    | none => exact absurd hv (hnone x hf v)
    | some b =>
      cases b with
      | true =>
        rw [htrue x hf, Except.ok.injEq] at hv
        subst hv
        obtain ⟨rest, hrest, h⟩ := bind_ok.mp h
        simp only [pure, Except.pure, Except.ok.injEq] at h
        obtain ⟨hres, hall⟩ := filterMapM_test body f hnone htrue hfalse hrest
        refine ⟨by rw [← h, hres]; simp [hf], fun y hy => ?_⟩
        rcases List.mem_cons.mp hy with rfl | hy
        · simp [hf]
        · exact hall y hy
      | false =>
        rw [hfalse x hf, Except.ok.injEq] at hv
        subst hv
        obtain ⟨hres, hall⟩ := filterMapM_test body f hnone htrue hfalse h
        refine ⟨by rw [hres]; simp [hf], fun y hy => ?_⟩
        rcases List.mem_cons.mp hy with rfl | hy
        · simp [hf]
        · exact hall y hy

/-- Where `mapM` accepts, each element gives one of the results. -/
theorem mapM_each {α β ε : Type} (f : α → Except ε β) :
    ∀ {l : List α} {res : List β}, l.mapM f = .ok res → ∀ x ∈ l, ∃ y ∈ res, f x = .ok y
  | [], _, _, x, hx => absurd hx List.not_mem_nil
  | a :: l, res, h, x, hx => by
    rw [List.mapM_cons] at h
    obtain ⟨y, hy, h⟩ := bind_ok.mp h
    obtain ⟨ys, hys, h⟩ := bind_ok.mp h
    simp only [pure, Except.pure, Except.ok.injEq] at h
    subst h
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨y, List.mem_cons_self, hy⟩
    · obtain ⟨z, hz, hfz⟩ := mapM_each f hys x hx
      exact ⟨z, List.mem_cons_of_mem _ hz, hfz⟩

/-- Each result `filterMapM` gives comes from one element. -/
theorem filterMapM_mem {α β ε : Type} (f : α → Except ε (Option β)) :
    ∀ {l : List α} {res : List β}, l.filterMapM f = .ok res →
      ∀ y ∈ res, ∃ x ∈ l, f x = .ok (some y)
  | [], res, h, y, hy => by
    simp only [List.filterMapM_nil, pure, Except.pure, Except.ok.injEq] at h
    subst h
    exact absurd hy List.not_mem_nil
  | a :: l, res, h, y, hy => by
    rw [List.filterMapM_cons] at h
    obtain ⟨v, hv, h⟩ := bind_ok.mp h
    cases v with
    | none =>
      obtain ⟨x, hx, hfx⟩ := filterMapM_mem f h y hy
      exact ⟨x, List.mem_cons_of_mem _ hx, hfx⟩
    | some w =>
      obtain ⟨rest, hrest, h⟩ := bind_ok.mp h
      simp only [pure, Except.pure, Except.ok.injEq] at h
      subst h
      rcases List.mem_cons.mp hy with rfl | hy
      · exact ⟨a, List.mem_cons_self, hv⟩
      · obtain ⟨x, hx, hfx⟩ := filterMapM_mem f hrest y hy
        exact ⟨x, List.mem_cons_of_mem _ hx, hfx⟩

/-- `columnReads` of a loop reads neither the reads, the classes nor the tree it carries. -/
theorem columnReads_with (index : ℕ) (lc : LoopClasses) (reads : List BoxRead)
    (classes : List PassClass) (bs : List ℕ) (period : ℕ) :
    columnReads index { lc with reads, classes, tree := cutTree lc.dims reads, tree_eq := rfl }
      bs period = columnReads index lc bs period :=
  rfl

/-- `endsRead` of a loop reads neither the reads, the classes nor the tree it carries. -/
theorem endsRead_with (lc : LoopClasses) (reads : List BoxRead) (classes : List PassClass) :
    endsRead { lc with reads, classes, tree := cutTree lc.dims reads, tree_eq := rfl } =
      endsRead lc :=
  rfl

/-- `outerTree` gives the tree of the cut of the loop around, built from its counts and reads. -/
theorem outerTree_eq : ∀ up : Option LoopClasses,
    outerTree up = cutTree ((up.map (·.dims)).getD []) ((up.map (·.reads)).getD [])
  | some P => P.tree_eq
  | none => rfl

/-- Marks G reads on each pass of loop `k` of the table: its children's `rows`,
its paths' selectors, the guards of the nodes it holds and the selectors of
the calls they return from, and the selectors of the effects and calls it runs. -/
def marksOn (cx : Context) (table : Graph.Table) (base : Base) (k : ℕ) : List Graph.Rows :=
  let here (o : Option ℕ) : Bool := o == some (base.loops + k)
  (table.loops.filter (here ·.parent)).map (·.rows) ++
    ((table.loops[k]?).map fun L => L.paths.map (·.selector)).getD [] ++
    (table.guards.filter fun g => scope table g.1 == some k).map (·.2) ++
    (List.range table.nodes.length).filterMap (fun m =>
      if scope table (base.nodes + m) == some k then
        match ((table.nodes[m]?).map (·.op) : Option Graph.Op) with
        | some (.returned i) => (cx.calls[i]?).map (·.selector)
        | _ => none
      else none) ++
    (table.effects.filter (here ·.owner)).map (·.selector) ++
    (table.calls.filter (here ·.owner)).map (·.selector)

/-- Count of rows from a pass's first that holds every row
the checks read on a pass of loop `k`, and the row after each. -/
def passSpan (table : Graph.Table) (base : Base) (b : Certificate.Body) (k : ℕ)
    (l : Certificate.Loop) : ℕ :=
  let here (o : Option ℕ) : Bool := o == some (base.loops + k)
  let nodes := (b.rows.zipIdx.filter fun (_, m) => scope table (base.nodes + m) == some k).map
    (·.1)
  let calls := ((table.calls.zip b.calls).filter (here ·.1.owner)).map (·.2.row)
  let runs := ((table.loops.zip b.loops).filter (here ·.1.parent)).map fun (_, m) =>
    m.start + m.rows
  (l.block :: nodes ++ calls ++ runs).foldl max 0 + 2

/-- Breakpoints at the index of each element of `stream` the roots of
`b` tie, and past it, which keep that element alone on its class. -/
def tieBreaks (b : Certificate.Body) (stream : ℕ) : List ℕ :=
  b.roots.flatMap fun r =>
    match r.demand with
    | .element s k => if s == stream then [k, k + 1] else []
    | _ => []

/-- `Scopes.of` reads each node's op and argument count off the table. -/
@[simp] theorem Scopes.ops_of (table : Graph.Table) (base : Base) (b : Certificate.Body)
    (m : ℕ) :
    (Scopes.of table base b).ops[m]? =
      (table.nodes[m]?).map fun node => (node.op, node.args.length) := by
  simp only [Scopes.of, Array.getElem?_map, List.getElem?_toArray]

/-- Owner or parent `o`, counted from a table's first loop `first`,
is the table's loop `k` exactly where `o` is `first + k`. -/
theorem rel_beq (first k : ℕ) (o : Option ℕ) :
    ((o.bind fun p => if first ≤ p then some (p - first) else none) == some k) =
      (o == some (first + k)) := by
  cases o with
  | none => rfl
  | some p =>
    by_cases hp : first ≤ p
    · simp only [Option.bind_some, hp, ↓reduceIte, Option.some_beq_some]
      apply Bool.eq_iff_iff.mpr
      simp only [beq_iff_eq]
      omega
    · simp only [Option.bind_some, hp, ↓reduceIte, Option.some_beq_some]
      apply Bool.eq_iff_iff.mpr
      simp only [reduceCtorEq, false_iff, beq_iff_eq]
      omega

/-- Nodes `Scopes.of` files under loop `k` are those in its scope, in order. -/
theorem Scopes.loopNodes_of (table : Graph.Table) (base : Base) (b : Certificate.Body) {k : ℕ}
    (hk : k < table.loops.length) :
    (Scopes.of table base b).loopNodes.getD k [] =
      (List.range table.nodes.length).filter fun m => scope table (base.nodes + m) == some k := by
  simp only [Scopes.of]
  rw [bucketsBy_getD _ _ _ _ hk, List.map_id_fun, id_eq]
  apply List.filter_congr
  intro m hm
  simp [List.mem_range.mp hm]

/-- Breakpoints `Scopes.of` files under node `m` are those `tieBreaks` gives its elements. -/
theorem Scopes.ties_of (table : Graph.Table) (base : Base) (b : Certificate.Body) {m : ℕ}
    (hm : m < table.nodes.length) :
    ((Scopes.of table base b).ties.getD m []).flatten = tieBreaks b (base.nodes + m) := by
  simp only [Scopes.of]
  rw [bucketsBy_getD _ _ _ _ hm]
  unfold tieBreaks
  induction b.roots with
  | nil => rfl
  | cons r rs ih =>
    rw [List.flatMap_cons, ← ih, List.filter_cons]
    rcases hd : r.demand with _ | _ | _ | _ | _ | ⟨s, e⟩
    all_goals simp
    by_cases hs : base.nodes ≤ s
    · by_cases he : s = base.nodes + m
      · subst he
        simp [hd]
      · have : s - base.nodes ≠ m := by omega
        simp [hs, this, he]
    · have : s ≠ base.nodes + m := by omega
      simp [hs, this]

/-- `loopMarks` on the table's scopes are the marks `marksOn` reads. -/
theorem loopMarks_of (cx : Context) (table : Graph.Table) (base : Base) (b : Certificate.Body)
    {k : ℕ} (hk : k < table.loops.length) :
    loopMarks cx (Scopes.of table base b) k = marksOn cx table base k := by
  unfold loopMarks marksOn
  rw [Scopes.loopNodes_of table base b hk, List.filterMap_filter]
  simp only [Scopes.ops_of, Option.map_map, Function.comp_def]
  simp only [Scopes.of]
  rw [bucketsBy_getD _ _ _ _ hk, bucketsBy_getD _ _ _ _ hk, bucketsBy_getD _ _ _ _ hk,
    bucketsBy_getD _ _ _ _ hk]
  simp only [rel_beq, Array.getD_eq_getD_getElem?, Array.getElem?_map, List.getElem?_toArray]
  rfl

/-- `loopSpan` on the table's scopes is `passSpan`. -/
theorem loopSpan_of (table : Graph.Table) (base : Base) (b : Certificate.Body) {k : ℕ}
    (hk : k < table.loops.length) (l : Certificate.Loop) :
    loopSpan (Scopes.of table base b) k l = passSpan table base b k l := by
  unfold loopSpan passSpan
  simp only [Scopes.of]
  rw [bucketsBy_getD _ _ _ _ hk, bucketsBy_getD _ _ _ _ hk, bucketsBy_getD _ _ _ _ hk]
  have hnode : ∀ m, ((List.range table.nodes.length).toArray.map
      (fun m => scope table (base.nodes + m)))[m]?.getD (scope table (base.nodes + m)) =
      scope table (base.nodes + m) := by
    intro m
    by_cases hm : m < table.nodes.length <;> simp [hm]
  simp only [hnode, rel_beq]

/-- Each group of reads `innerReads` gives is a `columnReads`
of its loop or moves along no more than that loop's counters. -/
theorem innerReads_cases {index k : ℕ} {here : LoopClasses} {first : Array LoopClasses}
    {owner : ℕ} {breaks : List ℕ} {period : ℕ} {gs : List (List BoxRead)}
    (h : innerReads index k here first owner breaks period = .ok gs) :
    ∀ rs ∈ gs, (∃ bs, columnReads index here bs 1 = .ok rs) ∨
      ∀ r ∈ rs, r.steps.length ≤ here.dims.length := by
  unfold innerReads at h
  split at h
  · obtain ⟨thresholds, hth, h⟩ := bind_ok.mp h
    split at h
    · dsimp only at h
      split at h
      · simp only [pure, Except.pure, Except.ok.injEq] at h
        subst h
        intro rs hrs
        rcases List.mem_singleton.mp hrs with rfl
        exact .inl ⟨_, hth⟩
      · simp only [pure, Except.pure, Except.ok.injEq] at h
        subst h
        intro rs hrs
        rcases List.mem_cons.mp hrs with rfl | hrs
        · exact .inl ⟨_, hth⟩
        · rcases List.mem_singleton.mp hrs with rfl
          refine .inr fun r hr => ?_
          obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hr
          simp only [List.length_append, List.length_replicate, List.length_singleton]
          exact List.mem_range.mp hi
    · simp only [pure, Except.pure, Except.ok.injEq] at h
      subst h
      intro rs hrs
      rcases List.mem_singleton.mp hrs with rfl
      exact .inl ⟨_, hth⟩
  · simp only [pure, Except.pure, Except.ok.injEq] at h
    subst h
    intro rs hrs
    cases hrs

/-- Each group of reads `innerColumnReads` gives is a `columnReads` of its loop
or of a loop it stands in, or moves along no more than its loop's counters. -/
theorem innerColumnReads_cases {cx : Context} {index k : ℕ} {here : LoopClasses}
    {lcs first : Array LoopClasses} {fuel : ℕ} {inside : List ℕ} {c : ℕ}
    {gs : List (List BoxRead)}
    (h : innerColumnReads cx index k here lcs first fuel inside c = .ok gs) :
    ∀ rs ∈ gs, (∃ (o : LoopClasses) (bs : List ℕ) (period : ℕ),
        (o = here ∨ ∃ idx, idx ≠ here.index ∧ enclosing lcs idx fuel here.parent = some o) ∧
        columnReads index o bs period = .ok rs) ∨
      ∀ r ∈ rs, r.steps.length ≤ here.dims.length := by
  unfold innerColumnReads at h
  split at h
  · rename_i col _
    split at h
    · rename_i o ho
      obtain ⟨rs0, hrs0, h⟩ := bind_ok.mp h
      simp only [pure, Except.pure, Except.ok.injEq] at h
      subst h
      intro rs hrs
      rcases List.mem_singleton.mp hrs with rfl
      refine .inl ⟨o, _, _, ?_, hrs0⟩
      split at ho
      · exact .inl (Option.some.inj ho).symm
      · rename_i hne
        exact .inr ⟨col.owner, fun he => hne (beq_iff_eq.mpr he), ho⟩
    · split at h
      · intro rs hrs
        rcases innerReads_cases h rs hrs with ⟨bs, hbs⟩ | hst
        · exact .inl ⟨here, bs, 1, .inl rfl, hbs⟩
        · exact .inr hst
      · simp only [pure, Except.pure, Except.ok.injEq] at h
        subst h
        intro rs hrs
        cases hrs
  · simp only [pure, Except.pure, Except.ok.injEq] at h
    subst h
    intro rs hrs
    cases hrs

/-- Once `loopClasses` accepts, the loop's parent is an earlier loop and the loop runs in
the boxes of its parent its `rows` marks. Its cut reads the ends of its runs and every column,
stream and fixed column of Π read on its passes, and its classes are the boxes of that cut. -/
theorem loopClasses_ok {cx : Context} {index : ℕ} {table : Graph.Table} {base : Base}
    {b : Certificate.Body} {first pre : Array LoopClasses} {L : Graph.Loop}
    {l : Certificate.Loop} {k : ℕ} {lc : LoopClasses} (hk : k < table.loops.length)
    (h : loopClasses cx index table base (Scopes.of table base b) fixed cutBound first pre L l k =
      .ok lc) :
    ∃ (parent : Option ℕ) (runsIn : List (List Progression)) (here : LoopClasses)
      (rowsReads nodeReads : List (List BoxRead)) (reads : List BoxRead),
      parent = L.parent.map (· - base.loops) ∧
      (∀ p, L.parent = some p → base.loops ≤ p ∧ p - base.loops < k) ∧
      runsIn = ((match (parent.bind (pre[·]?) : Option LoopClasses) with
          | some P => (P.classes.filter PassClass.member).map PassClass.box
          | none => [[]]).filter fun D =>
        Graph.marks cx.graph (passInside pre (pointAt D (D.map fun _ => 0))
          table.loops.length parent) L.rows == some true) ∧
      (∀ D ∈ (match (parent.bind (pre[·]?) : Option LoopClasses) with
          | some P => (P.classes.filter PassClass.member).map PassClass.box
          | none => [[]]),
        Graph.marks cx.graph (passInside pre (pointAt D (D.map fun _ => 0))
          table.loops.length parent) L.rows ≠ none) ∧
      here = ⟨l.index, parent, L.trip, l.start, l.block, passSpan table base b k l,
        ((parent.bind (pre[·]?)).map (·.dims)).getD [] ++ [L.trip + 1], runsIn,
        RankIndex.of (((parent.bind (pre[·]?)).map (·.dims)).getD []).length
          (outerTree (parent.bind (pre[·]?))) runsIn,
        ((parent.bind (pre[·]?)).map (·.reads)).getD [], [], [],
        cutTree (((parent.bind (pre[·]?)).map (·.dims)).getD [] ++ [L.trip + 1]) [], rfl⟩ ∧
      (∀ c col o, cx.columns[c]? = some col →
        (if col.owner == l.index then some here
          else enclosing pre col.owner table.loops.length parent) = some o →
        ((∃ rows ∈ marksOn cx table base k, rows = .marked c) ∨
          ∃ m, scope table (base.nodes + m) = some k ∧
            (table.nodes[m]?).map (·.op) = some (.column c)) →
        ∃ rs ∈ rowsReads,
          columnReads index o (shapeBreaks col.shape) (shapePeriod col.shape) = .ok rs) ∧
      (∀ m node, scope table (base.nodes + m) = some k → table.nodes[m]? = some node →
        node.op = .stream → ∃ rs ∈ nodeReads, columnReads index here
          ((((table.tapes.find? (·.1 == base.nodes + m)).map (tapeBreaks ·.2)).getD
            (List.range (node.args.length + 1))) ++ tieBreaks b (base.nodes + m)) 1 = .ok rs) ∧
      (∀ rs ∈ rowsReads ++ nodeReads, rs = [] ∨
        (∃ (o : LoopClasses) (bs : List ℕ) (period : ℕ),
          (o = here ∨
            ∃ idx, idx ≠ l.index ∧ enclosing pre idx table.loops.length parent = some o) ∧
          columnReads index o bs period = .ok rs) ∨
        ∀ r ∈ rs, r.steps.length ≤ here.dims.length) ∧
      reads = here.outer ++ rowsReads.flatten ++ (endsRead here :: nodeReads.flatten ++
        fixedReads (passSpan table base b k l)
          ((rowForm pre table.loops.length parent).1 + l.start,
            (rowForm pre table.loops.length parent).2 ++ [l.block]) here.dims fixed) ∧
      lc = { here with
        reads
        classes := (cutBox here.dims reads).map fun B =>
          ⟨B, here.runs.has ((pointAt B (B.map fun _ => 0)).take
            (((parent.bind (pre[·]?)).map (·.dims)).getD []).length)⟩
        tree := cutTree here.dims reads
        tree_eq := rfl } := by
  unfold loopClasses at h
  simp only [loopMarks_of cx table base b hk, loopSpan_of table base b hk,
    Scopes.loopNodes_of table base b hk, Scopes.ops_of, Option.map_map, Function.comp_def] at h
  obtain ⟨⟨⟩, hreq0, h⟩ := bind_ok.mp h
  rw [require_ok] at hreq0
  have hpar : ∀ p, L.parent = some p → base.loops ≤ p ∧ p - base.loops < k := by
    intro p hp
    rw [hp] at hreq0
    simpa using hreq0
  obtain ⟨runsIn, hruns, h⟩ := bind_ok.mp h
  obtain ⟨hfilter, hnone⟩ := filterMapM_test _
    (fun D => Graph.marks cx.graph (passInside pre (pointAt D (D.map fun _ => 0))
      table.loops.length (L.parent.map (· - base.loops))) L.rows)
    (by
      intro x hx y
      rw [hx]
      simp [throw, throwThe, MonadExceptOf.throw])
    (by
      intro x hx
      rw [hx]
      rfl)
    (by
      intro x hx
      rw [hx]
      rfl) hruns
  obtain ⟨rowsReads, hrows, h⟩ := bind_ok.mp h
  obtain ⟨nodeReads, hnodes, h⟩ := bind_ok.mp h
  obtain ⟨ofColumns, hcolumns, h⟩ := bind_ok.mp h
  obtain ⟨ofStreams, hstreams', h⟩ := bind_ok.mp h
  split at h
  rotate_left
  · simp [throw, throwThe, MonadExceptOf.throw] at h
  rename_i boxes hboxes
  simp only [pure, Except.pure, Except.ok.injEq] at h
  rw [(cutBoxWithin_eq _ _ _ hboxes).1] at h
  refine ⟨_, runsIn, _, rowsReads, nodeReads ++ ofColumns.flatten ++ ofStreams.flatten, _, rfl,
    hpar, hfilter, hnone, rfl, ?_, ?_, ?_, rfl, h.symm⟩
  · intro c col o hcol ho hc
    obtain ⟨rs, hrs, hM'⟩ := mapM_each _ hrows c (by
      rw [mem_dedupSorted, List.mem_mergeSort, List.mem_append]
      rcases hc with ⟨rows, hm, rfl⟩ | ⟨m, hsc, hop⟩
      · exact .inl (List.mem_filterMap.mpr ⟨_, hm, rfl⟩)
      · obtain ⟨node, hnode, hnop⟩ := Option.map_eq_some_iff.mp hop
        have hm : m < table.nodes.length := (List.getElem?_eq_some_iff.mp hnode).1
        refine .inr (List.mem_filterMap.mpr
          ⟨m, List.mem_filter.mpr ⟨List.mem_range.mpr hm, by simp [hsc]⟩, ?_⟩)
        simp only [hnode, Option.map_some, hnop])
    refine ⟨rs, hrs, ?_⟩
    simp only [hcol] at hM'
    rw [ho] at hM'
    exact hM'
  · intro m node hsc hnode hop
    have hm : m < table.nodes.length := (List.getElem?_eq_some_iff.mp hnode).1
    obtain ⟨rs, hrs, hM'⟩ := mapM_each _ hnodes m
      (List.mem_filter.mpr ⟨List.mem_range.mpr hm, by simp [hsc]⟩)
    refine ⟨rs, List.mem_append_left _ (List.mem_append_left _ hrs), ?_⟩
    simp only [hnode, Option.map_some, hop] at hM'
    rw [Scopes.ties_of table base b hm] at hM'
    exact hM'
  · have hown : ∀ (col : Graph.Column) (o here : LoopClasses),
        (if col.owner == l.index then some here
          else enclosing pre col.owner table.loops.length (L.parent.map (· - base.loops))) =
          some o →
        o = here ∨ ∃ idx, idx ≠ l.index ∧
          enclosing pre idx table.loops.length (L.parent.map (· - base.loops)) = some o := by
      intro col o here ho
      split at ho
      · exact .inl (Option.some.inj ho).symm
      · rename_i hne
        exact .inr ⟨col.owner, fun he => hne (beq_iff_eq.mpr he), ho⟩
    intro rs hrs
    rcases List.mem_append.mp hrs with hrs | hrs
    · obtain ⟨c, -, hM'⟩ := mapM_ok_mem hrows rs hrs
      split at hM'
      · rename_i col _
        split at hM'
        · rename_i o ho
          exact .inr (.inl ⟨o, _, _, hown col o _ ho, hM'⟩)
        · simp only [pure, Except.pure, Except.ok.injEq] at hM'
          exact .inl hM'.symm
      · simp only [pure, Except.pure, Except.ok.injEq] at hM'
        exact .inl hM'.symm
    rcases List.mem_append.mp hrs with hrs | hrs
    · rcases List.mem_append.mp hrs with hrs | hrs
      · obtain ⟨m, -, hM'⟩ := mapM_ok_mem hnodes rs hrs
        split at hM'
        · exact .inr (.inl ⟨_, _, _, .inl rfl, hM'⟩)
        · simp only [pure, Except.pure, Except.ok.injEq] at hM'
          exact .inl hM'.symm
      · obtain ⟨cg, hcg, hrscg⟩ := List.mem_flatten.mp hrs
        obtain ⟨c, -, hc⟩ := mapM_ok_mem hcolumns cg hcg
        rcases innerColumnReads_cases hc rs hrscg with ⟨o, bs, p, ho, hcr⟩ | hst
        · exact .inr (.inl ⟨o, bs, p, ho, hcr⟩)
        · exact .inr (.inr hst)
    · obtain ⟨sg, hsg, hrssg⟩ := List.mem_flatten.mp hrs
      obtain ⟨s, -, hs⟩ := mapM_ok_mem hstreams' sg hsg
      rcases innerReads_cases hs rs hrssg with ⟨bs, hbs⟩ | hst
      · exact .inr (.inl ⟨_, bs, 1, .inl rfl, hbs⟩)
      · exact .inr (.inr hst)

/-- Where `passClasses` accepts, it gives one entry per loop, each
the classes `loopClasses` gives it from the entries before it. -/
theorem passClasses_at {cx : Context} {index : ℕ} {table : Graph.Table} {base : Base}
    {b : Certificate.Body} {lcs : Array LoopClasses}
    (h : passClasses cx index table base b fixed cutBound = .ok lcs)
    (hlen : b.loops.length = table.loops.length) :
    lcs.size = table.loops.length ∧ ∃ first : Array LoopClasses,
      ∀ k (hk : k < table.loops.length) (hl : k < lcs.size),
        loopClasses cx index table base (Scopes.of table base b) fixed cutBound first
          (lcs.extract 0 k) table.loops[k] (b.loops[k]'(hlen ▸ hk)) k = .ok lcs[k] := by
  have hcut : ∀ (first lcs : Array LoopClasses),
      (table.loops.zip b.loops).zipIdx.foldlM (init := #[]) (fun lcs ((L, l), k) => do
        pure (lcs.push (← loopClasses cx index table base (Scopes.of table base b) fixed
          cutBound first lcs L l k))) = .ok lcs →
      lcs.size = table.loops.length ∧ ∀ k (hk : k < table.loops.length) (hl : k < lcs.size),
        loopClasses cx index table base (Scopes.of table base b) fixed cutBound first
          (lcs.extract 0 k) table.loops[k] (b.loops[k]'(hlen ▸ hk)) k = .ok lcs[k] := by
    intro first lcs h
    obtain ⟨ext, rfl, hext, hall⟩ := foldlM_push
      (fun lcs (x : (Graph.Loop × Certificate.Loop) × ℕ) =>
        loopClasses cx index table base (Scopes.of table base b) fixed cutBound first lcs x.1.1
          x.1.2 x.2) _ _ _ h
    have hz : (table.loops.zip b.loops).zipIdx.length = table.loops.length := by simp [hlen]
    refine ⟨by simp [hext, hz], fun k hk hl => ?_⟩
    have := hall k (by rw [hz]; exact hk) (by rw [hext, hz]; exact hk)
    simp only [List.getElem_zipIdx, List.getElem_zip, Nat.zero_add] at this
    have hpre : (#[] ++ ext.toArray).extract 0 k = (ext.take k).toArray := by
      rw [Array.empty_append]
      exact List.take_toArray ..
    rw [hpre]
    simpa using this
  unfold passClasses at h
  dsimp only at h
  obtain ⟨first, hfirst, h⟩ := bind_ok.mp h
  split at h
  · obtain ⟨hsize, hat⟩ := hcut first lcs h
    exact ⟨hsize, first, hat⟩
  · simp only [pure, Except.pure, Except.ok.injEq] at h
    subst h
    obtain ⟨hsize, hat⟩ := hcut #[] _ hfirst
    exact ⟨hsize, #[], hat⟩

/-- Rows each loop `passClasses` gives holds for the checks of its passes are `passSpan`'s. -/
theorem span_at {cx : Context} {index : ℕ} {table : Graph.Table} {base : Base}
    {b : Certificate.Body} {lcs : Array LoopClasses}
    (h : passClasses cx index table base b fixed cutBound = .ok lcs)
    (hlen : b.loops.length = table.loops.length) {k : ℕ} (hk : k < table.loops.length)
    (hkl : k < lcs.size) :
    lcs[k].span = passSpan table base b k (b.loops[k]'(hlen ▸ hk)) := by
  obtain ⟨-, _, hat⟩ := passClasses_at h hlen
  obtain ⟨_, _, _, _, _, _, -, -, -, -, hhere, -, -, -, -, hlc⟩ :=
    loopClasses_ok hk (hat k hk hkl)
  rw [hlc, hhere]

/-- Where `passClasses` accepts, each loop's parent comes before it. -/
theorem passClasses_parents {cx : Context} {index : ℕ} {table : Graph.Table} {base : Base}
    {b : Certificate.Body} {lcs : Array LoopClasses}
    (h : passClasses cx index table base b fixed cutBound = .ok lcs)
    (hlen : b.loops.length = table.loops.length) : ParentsBefore lcs := by
  obtain ⟨hsize, _, hat⟩ := passClasses_at h hlen
  intro j hj q hq
  obtain ⟨parent, _, here, _, _, _, hparent, hpar, -, -, hhere, -, -, -, -, hlc⟩ :=
    loopClasses_ok (by omega) (hat j (by omega) hj)
  rw [hlc, hhere] at hq
  simp only at hq
  subst hparent
  obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.mp hq
  exact (hpar p hp).2

/-- Box of each class `passClasses` gives a loop is a box of the loop's cut. -/
theorem classes_cut {cx : Context} {index : ℕ} {table : Graph.Table} {base : Base}
    {b : Certificate.Body} {lcs : Array LoopClasses}
    (h : passClasses cx index table base b fixed cutBound = .ok lcs)
    (hlen : b.loops.length = table.loops.length) {p : ℕ} (hp : p < lcs.size) :
    ∀ C ∈ lcs[p].classes, C.box ∈ cutBox lcs[p].dims lcs[p].reads := by
  obtain ⟨hsize, _, hat⟩ := passClasses_at h hlen
  obtain ⟨parent, runsIn, here, rowsReads, nodeReads, reads, -, -, -, -, -, -, -, -, -, hlc⟩ :=
    loopClasses_ok (by omega) (hat p (by omega) hp)
  intro C hC
  rw [hlc] at hC ⊢
  obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hC
  exact hB

/-- Classes `passClasses` gives loop `k`, read against its parent's. Its counters are
its parent's and its own, and it runs in the boxes of its parent its `rows` marks.
Its cut reads its parent's reads and everything a check reads on its passes, and its
classes are the boxes of its cut, pass classes where they lie in one of those boxes. -/
theorem loop_at {cx : Context} {index : ℕ} {table : Graph.Table} {base : Base}
    {b : Certificate.Body} {lcs : Array LoopClasses}
    (h : passClasses cx index table base b fixed cutBound = .ok lcs)
    (hlen : b.loops.length = table.loops.length) {k : ℕ} (hk : k < table.loops.length)
    (hkl : k < lcs.size) :
    lcs[k].index = (b.loops[k]'(hlen ▸ hk)).index ∧ lcs[k].trip = table.loops[k].trip ∧
      lcs[k].start = (b.loops[k]'(hlen ▸ hk)).start ∧
      lcs[k].block = (b.loops[k]'(hlen ▸ hk)).block ∧
      lcs[k].parent = table.loops[k].parent.map (· - base.loops) ∧
      (∀ p, table.loops[k].parent = some p → base.loops ≤ p ∧ p - base.loops < k) ∧
      (lcs[k].parent = none → lcs[k].dims = [lcs[k].trip + 1] ∧ lcs[k].outer = []) ∧
      (∀ p, lcs[k].parent = some p → ∃ hp : p < lcs.size,
        lcs[k].dims = lcs[p].dims ++ [lcs[k].trip + 1] ∧ lcs[k].outer = lcs[p].reads) ∧
      lcs[k].runsIn = (frameBoxes lcs lcs[k].parent).filter (fun D =>
        Graph.marks cx.graph (passInside lcs (pointAt D (D.map fun _ => 0))
          table.loops.length lcs[k].parent) table.loops[k].rows == some true) ∧
      (∀ D ∈ frameBoxes lcs lcs[k].parent,
        Graph.marks cx.graph (passInside lcs (pointAt D (D.map fun _ => 0))
          table.loops.length lcs[k].parent) table.loops[k].rows ≠ none) ∧
      (∃ rowsReads nodeReads : List (List BoxRead),
        lcs[k].reads = lcs[k].outer ++ rowsReads.flatten ++ (endsRead lcs[k] ::
          nodeReads.flatten ++ fixedReads (passSpan table base b k
            (b.loops[k]'(hlen ▸ hk))) (rowForm lcs table.loops.length (some k)) lcs[k].dims fixed) ∧
        (∀ c col o, cx.columns[c]? = some col →
          enclosing lcs col.owner table.loops.length (some k) = some o →
          ((∃ rows ∈ marksOn cx table base k, rows = .marked c) ∨
            ∃ m, scope table (base.nodes + m) = some k ∧
              (table.nodes[m]?).map (·.op) = some (.column c)) →
          ∃ rs ∈ rowsReads,
            columnReads index o (shapeBreaks col.shape) (shapePeriod col.shape) = .ok rs) ∧
        (∀ m node, scope table (base.nodes + m) = some k → table.nodes[m]? = some node →
          node.op = .stream → ∃ rs ∈ nodeReads, columnReads index lcs[k]
            ((((table.tapes.find? (·.1 == base.nodes + m)).map (tapeBreaks ·.2)).getD
              (List.range (node.args.length + 1))) ++ tieBreaks b (base.nodes + m)) 1 = .ok rs) ∧
        ∀ rs ∈ rowsReads ++ nodeReads, rs = [] ∨ (∃ (idx : ℕ) (o : LoopClasses) (bs : List ℕ)
          (period : ℕ), enclosing lcs idx table.loops.length (some k) = some o ∧
            columnReads index o bs period = .ok rs) ∨
          ∀ r ∈ rs, r.steps.length ≤ lcs[k].dims.length) ∧
      lcs[k].classes = (cutBox lcs[k].dims lcs[k].reads).map fun B =>
        ⟨B, lcs[k].runsIn.any fun D =>
          holds D ((pointAt B (B.map fun _ => 0)).take (lcs[k].dims.length - 1))⟩ := by
  have hpb := passClasses_parents h hlen
  obtain ⟨-, _, hat⟩ := passClasses_at h hlen
  have hencl := fun idx => chain_fuel hpb (enclosing lcs idx)
    (fun lc r => if lc.index == idx then some lc else r) none (fun _ _ => by simp [enclosing])
    (fun _ _ lc hlc => by simp [enclosing, hlc]) (fun _ _ hlc => by simp [enclosing, hlc])
  have hform := chain_fuel hpb (rowForm lcs) (fun lc r => (r.1 + lc.start, r.2 ++ [lc.block]))
    (0, []) (fun f₁ f₂ => by cases f₁ <;> cases f₂ <;> rfl)
    (fun _ _ lc hlc => by simp [rowForm, hlc]) (fun _ _ hlc => by simp [rowForm, hlc])
  obtain ⟨parent, runsIn, here, rowsReads, nodeReads, reads, hparent, hpar, hruns, hnone, hhere,
    hcols, hstreams, hconv, hreads, hlc⟩ := loopClasses_ok hk (hat k hk hkl)
  subst hparent
  have hfuel : table.loops.length = (table.loops.length - 1) + 1 := by omega
  have hpk : ∀ p, table.loops[k].parent.map (· - base.loops) = some p → p < k := by
    intro p hp
    obtain ⟨g, hg, rfl⟩ := Option.map_eq_some_iff.mp hp
    exact (hpar g hg).2
  have hself' : ∀ idx, idx = (b.loops[k]'(hlen ▸ hk)).index →
      enclosing lcs idx table.loops.length (some k) = some lcs[k] := by
    intro idx hidx
    conv_lhs => rw [hfuel]
    simp only [enclosing, Array.getElem?_eq_getElem hkl, Option.bind_eq_bind, Option.bind_some]
    rw [ite_eq_left]
    rw [hlc, hhere, hidx]
    simp
  have hself := hself' _ rfl
  have hup : ∀ idx, idx ≠ (b.loops[k]'(hlen ▸ hk)).index →
      enclosing lcs idx table.loops.length (some k) = enclosing (lcs.extract 0 k) idx
        table.loops.length (table.loops[k].parent.map (· - base.loops)) := by
    intro idx hne
    conv_lhs => rw [hfuel]
    simp only [enclosing, Array.getElem?_eq_getElem hkl, Option.bind_eq_bind, Option.bind_some]
    rw [hlc, hhere]
    simp only
    rw [ite_eq_right (fun hidx => hne (beq_iff_eq.mp hidx).symm)]
    cases hq : table.loops[k].parent.map (· - base.loops) with
    | none => simp [enclosing]
    | some p =>
      have hp := hpk p hq
      rw [enclosing_pre hpb _ k _ p hp,
        hencl _ p table.loops.length (table.loops.length - 1) (by omega) (by omega)]
  have hrowform : rowForm lcs table.loops.length (some k) =
      ((rowForm (lcs.extract 0 k) table.loops.length
          (table.loops[k].parent.map (· - base.loops))).1 + (b.loops[k]'(hlen ▸ hk)).start,
        (rowForm (lcs.extract 0 k) table.loops.length
          (table.loops[k].parent.map (· - base.loops))).2 ++ [(b.loops[k]'(hlen ▸ hk)).block]) := by
    conv_lhs => rw [hfuel]
    simp only [rowForm, Array.getElem?_eq_getElem hkl]
    rw [hlc, hhere]
    simp only
    cases hq : table.loops[k].parent.map (· - base.loops) with
    | none => simp [rowForm]
    | some p =>
      have hp := hpk p hq
      rw [rowForm_pre hpb k _ p hp,
        hform p table.loops.length (table.loops.length - 1) (by omega) (by omega)]
  have hlook : (table.loops[k].parent.map (· - base.loops)).bind ((lcs.extract 0 k)[·]?) =
      (table.loops[k].parent.map (· - base.loops)).bind (lcs[·]?) := by
    cases hq : table.loops[k].parent.map (· - base.loops) with
    | none => rfl
    | some p => simp [extract_get lcs (hpk p hq)]
  have hins : ∀ x, passInside (lcs.extract 0 k) x table.loops.length
      (table.loops[k].parent.map (· - base.loops)) =
      passInside lcs x table.loops.length (table.loops[k].parent.map (· - base.loops)) := by
    intro x
    cases hq : table.loops[k].parent.map (· - base.loops) with
    | none => cases table.loops.length <;> rfl
    | some p => exact passInside_pre hpb x k _ p (hpk p hq)
  have hboxes : (match ((table.loops[k].parent.map (· - base.loops)).bind
      ((lcs.extract 0 k)[·]?) : Option LoopClasses) with
      | some P => (P.classes.filter PassClass.member).map PassClass.box
      | none => [[]]) = frameBoxes lcs (table.loops[k].parent.map (· - base.loops)) := by
    rw [hlook]
    cases hq : table.loops[k].parent.map (· - base.loops) with
    | none => rfl
    | some p =>
      have hpl : p < lcs.size := by
        have := hpk p hq
        omega
      simp [frameBoxes, Array.getElem?_eq_getElem hpl]
  refine ⟨by rw [hlc, hhere], by rw [hlc, hhere], by rw [hlc, hhere], by rw [hlc, hhere],
    by rw [hlc, hhere], hpar, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hnil
    rw [hlc, hhere] at hnil ⊢
    simp only at hnil ⊢
    rw [hnil]
    simp
  · intro p hp
    rw [hlc, hhere] at hp ⊢
    simp only at hp ⊢
    have hpl : p < lcs.size := by
      have := hpk p hp
      omega
    refine ⟨hpl, ?_, ?_⟩ <;>
      simp [hp, extract_get lcs (hpk p hp), Array.getElem?_eq_getElem hpl]
  · rw [hlc, hhere]
    simp only
    rw [hruns, hboxes]
    congr 1
    funext D
    rw [hins]
  · rw [hlc, hhere]
    simp only
    rw [← hboxes]
    intro D hD
    rw [← hins]
    exact hnone D hD
  · refine ⟨rowsReads, nodeReads, ?_, fun c col o hcol ho => ?_,
      fun m node hsc hnode hop => ?_, fun rs hrs => ?_⟩
    · rw [hlc, endsRead_with, hrowform]
      exact hreads
    · by_cases hown : col.owner = (b.loops[k]'(hlen ▸ hk)).index
      · rw [hown, hself] at ho
        obtain rfl := Option.some.inj ho
        rw [hlc, columnReads_with]
        exact hcols c col here hcol (ite_eq_left (beq_iff_eq.mpr hown))
      · exact hcols c col o hcol (by
          rw [ite_eq_right (fun h' => hown (beq_iff_eq.mp h')), ← hup _ hown]
          exact ho)
    · rw [hlc, columnReads_with]
      exact hstreams m node hsc hnode hop
    · rcases hconv rs hrs with hnil | ⟨o, bs, p, rfl | ⟨idx, hne, ho⟩, hcr⟩ | hst
      · exact .inl hnil
      · exact .inr (.inl ⟨_, lcs[k], bs, p, hself, by rw [hlc, columnReads_with]; exact hcr⟩)
      · exact .inr (.inl ⟨idx, o, bs, p, by rw [hup idx hne]; exact ho, hcr⟩)
      · refine .inr (.inr fun r hr => ?_)
        rw [hlc]
        exact hst r hr
  · have hsub : ∀ D ∈ runsIn, D ∈ cutBox
        ((((table.loops[k].parent.map (· - base.loops)).bind ((lcs.extract 0 k)[·]?)).map
          (·.dims)).getD [])
        ((((table.loops[k].parent.map (· - base.loops)).bind ((lcs.extract 0 k)[·]?)).map
          (·.reads)).getD []) := by
      intro D hD
      rw [hruns] at hD
      have hD' := (List.mem_filter.mp hD).1
      rw [hboxes] at hD'
      rw [hlook]
      cases hq : table.loops[k].parent.map (· - base.loops) with
      | none =>
        rw [hq] at hD'
        simp only [frameBoxes, List.mem_singleton] at hD'
        subst hD'
        simp [cutBox]
      | some p =>
        rw [hq] at hD'
        have hpl : p < lcs.size := by
          have := hpk p hq
          omega
        simp only [frameBoxes, Array.getElem?_eq_getElem hpl, Option.map_some, Option.getD_some,
          List.mem_map, List.mem_filter] at hD'
        obtain ⟨C, ⟨hC, -⟩, rfl⟩ := hD'
        simpa [Array.getElem?_eq_getElem hpl] using classes_cut h hlen hpl C hC
    rw [hlc, hhere]
    simp only
    simp only [outerTree_eq, RankIndex.has_of hsub]
    simp

/-- Every loop `passClasses` gives has at least one counter. -/
theorem dims_pos {cx : Context} {index : ℕ} {table : Graph.Table} {base : Base}
    {b : Certificate.Body} {lcs : Array LoopClasses}
    (h : passClasses cx index table base b fixed cutBound = .ok lcs)
    (hlen : b.loops.length = table.loops.length) {a : ℕ} (ha : a < lcs.size) :
    0 < lcs[a].dims.length := by
  obtain ⟨-, -, -, -, -, -, htop, hpar, -⟩ :=
    loop_at h hlen (by have := (passClasses_at h hlen).1; omega) ha
  cases hq : lcs[a].parent with
  | none => rw [(htop hq).1]; simp
  | some q =>
    obtain ⟨_, hdims, -⟩ := hpar q hq
    rw [hdims]
    simp

/-- Classes of each loop `passClasses` builds are the boxes of its cut, in order. -/
theorem classes_boxes {cx : Context} {index : ℕ} {table : Graph.Table} {base : Base}
    {b : Certificate.Body} {lcs : Array LoopClasses}
    (h : passClasses cx index table base b fixed cutBound = .ok lcs)
    (hlen : b.loops.length = table.loops.length) {p : ℕ} (hp : p < lcs.size) :
    lcs[p].classes.map PassClass.box = cutBox lcs[p].dims lcs[p].reads := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hcls⟩ :=
    loop_at h hlen (by have := (passClasses_at h hlen).1; omega) hp
  rw [hcls, List.map_map]
  exact List.map_id' _

/-- Rank index each loop `passClasses` builds of the boxes it runs in ranks them, boxes of its
parent's cut, among the points of that cut, over the counters `pd` its own extend. -/
theorem runs_at {cx : Context} {index : ℕ} {table : Graph.Table} {base : Base}
    {b : Certificate.Body} {lcs : Array LoopClasses}
    (h : passClasses cx index table base b fixed cutBound = .ok lcs)
    (hlen : b.loops.length = table.loops.length) {k : ℕ} (hk : k < lcs.size) :
    ∃ pd, lcs[k].dims = pd ++ [lcs[k].trip + 1] ∧
      lcs[k].runs = RankIndex.of pd.length (cutTree pd lcs[k].outer) lcs[k].runsIn ∧
      ∀ D ∈ lcs[k].runsIn, D ∈ cutBox pd lcs[k].outer := by
  obtain ⟨hsize, _, hat⟩ := passClasses_at h hlen
  have hkt : k < table.loops.length := by omega
  obtain ⟨parent, runsIn, here, rowsReads, nodeReads, reads, -, -, -, -, hhere, -, -, -, -, hlc⟩ :=
    loopClasses_ok hkt (hat k hkt hk)
  obtain ⟨-, -, -, -, -, -, htop, hpar, hruns, -⟩ := loop_at h hlen hkt hk
  have hdims : lcs[k].dims = ((parent.bind ((lcs.extract 0 k)[·]?)).map (·.dims)).getD [] ++
      [lcs[k].trip + 1] := by
    rw [hlc, hhere]
  refine ⟨_, hdims, by rw [hlc, hhere]; exact congrArg (RankIndex.of _ · _) (outerTree_eq _),
    fun D hD => ?_⟩
  rw [hruns] at hD
  have hD' := (List.mem_filter.mp hD).1
  cases hq : lcs[k].parent with
  | none =>
    rw [hq] at hD'
    simp only [frameBoxes, List.mem_singleton] at hD'
    subst hD'
    obtain ⟨hd, ho⟩ := htop hq
    rw [hd] at hdims
    rw [ho, List.append_cancel_right (hdims.symm.trans (List.nil_append _).symm)]
    simp [cutBox]
  | some p =>
    rw [hq] at hD'
    obtain ⟨hp, hd, ho⟩ := hpar p hq
    rw [hd] at hdims
    simp only [frameBoxes, Array.getElem?_eq_getElem hp, Option.map_some, Option.getD_some,
      List.mem_map, List.mem_filter] at hD'
    obtain ⟨C, ⟨hC, -⟩, rfl⟩ := hD'
    rw [ho, ← List.append_cancel_right hdims]
    exact classes_cut h hlen hp C hC

/-- Rank index of the boxes a loop runs in finds a point of its
parent's counters exactly where one of those boxes holds it. -/
theorem runs_has {cx : Context} {index : ℕ} {table : Graph.Table} {base : Base}
    {b : Certificate.Body} {lcs : Array LoopClasses}
    (h : passClasses cx index table base b fixed cutBound = .ok lcs)
    (hlen : b.loops.length = table.loops.length) {k : ℕ} (hk : k < lcs.size) (z : List ℕ) :
    lcs[k].runs.has z = lcs[k].runsIn.any (holds · z) := by
  obtain ⟨pd, -, hruns, hsub⟩ := runs_at h hlen hk
  rw [hruns, RankIndex.has_of hsub]

end Accepted

section Reads

/-- `radix ns` gives one place value per count of `ns`. -/
theorem length_radix : ∀ ns : List ℕ, (radix ns).length = ns.length
  | [] => rfl
  | _ :: ns => by simp [radix, length_radix ns]

/-- Once `columnReads` accepts, its reads are one holding a threshold at the pass of each
breakpoint's rank below the passes' count, the column's period on the owner's counter
and that period carried through the runs on each counter outside it, each read one row
wide, comparing no neighboring passes and stepping on the owner's counters alone. -/
theorem columnReads_ok {index : ℕ} {o : LoopClasses} {breaks : List ℕ} {period : ℕ}
    {rs : List BoxRead} (h : columnReads index o breaks period = .ok rs) :
    (∀ b ∈ breaks, b < o.total → ∃ p, o.runs.select (b / (o.trip + 1)) = some p ∧
      ∃ ts h, (⟨ts, h, 1, 0, radix o.dims, 1, []⟩ : BoxRead) ∈ rs ∧
        (List.zipWith (· * ·) (radix o.dims) (p ++ [b % (o.trip + 1)])).sum ∈ ts) ∧
    (1 < period → (⟨#[], .nil, period, 0,
      List.replicate (o.dims.length - 1) 0 ++ [1], 1, []⟩ : BoxRead) ∈ rs) ∧
    (1 < cycle (o.trip + 1) period → ∀ i < o.dims.length - 1,
      (⟨#[], .nil, (cutSteps o.outer (o.dims.take (o.dims.length - 1))).getD i 0 *
        cycle (o.trip + 1) period, 0, List.replicate i 0 ++ [1], 1, []⟩ : BoxRead) ∈ rs) ∧
    (∀ r ∈ rs, r.steps.length ≤ o.dims.length - 1 + 1 ∧ r.window = 1 ∧ r.differs = []) := by
  unfold columnReads at h
  simp only at h
  obtain ⟨thresholds, hth, h⟩ := bind_ok.mp h
  simp only [pure, Except.pure, Except.ok.injEq] at h
  subst h
  refine ⟨fun b hb hlt => ?_, fun hP => ?_, fun hR i hi => ?_, fun r hr => ?_⟩
  · obtain ⟨v, hv, hin⟩ := filterMapM_ok hth b hb
    simp only [show ¬ o.total ≤ b by omega, ↓reduceIte] at hv
    cases hp : o.runs.select (b / (o.trip + 1)) with
    | none =>
      rw [hp] at hv
      simp [throw, throwThe, MonadExceptOf.throw] at hv
    | some p =>
      rw [hp] at hv
      simp only [pure, Except.pure, Except.ok.injEq] at hv
      exact ⟨p, rfl, _, _, List.mem_cons_self, mem_rising.mpr (hin _ hv.symm)⟩
  · simp only [show ¬ period ≤ 1 by omega, ↓reduceIte]
    exact List.mem_cons_of_mem _ (List.mem_append_left _ List.mem_cons_self)
  · simp only [show ¬ cycle (o.trip + 1) period ≤ 1 by omega, ↓reduceIte]
    refine List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_map.mpr
      ⟨((cutSteps o.outer (o.dims.take (o.dims.length - 1))).getD i 0, i), ?_, rfl⟩))
    have hlen : i < (cutSteps o.outer (o.dims.take (o.dims.length - 1))).length := by
      simp only [cutSteps, List.length_map, List.length_range, List.length_take]
      omega
    rw [List.mem_zipIdx_iff_getElem?, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen,
      Option.getD_some]
  · rcases List.mem_cons.mp hr with hr | hr
    · subst hr
      refine ⟨?_, rfl, rfl⟩
      simp only [length_radix]
      omega
    rcases List.mem_append.mp hr with hr | hr
    · split at hr
      · cases hr
      · simp only [List.mem_singleton] at hr
        subst hr
        simp
    · split at hr
      · cases hr
      · obtain ⟨⟨s, i⟩, hsi, rfl⟩ := List.mem_map.mp hr
        rw [List.mem_zipIdx_iff_getElem?] at hsi
        have hi : i < o.dims.length - 1 := by
          have := (List.getElem?_eq_some_iff.mp hsi).1
          simpa [cutSteps] using this
        refine ⟨?_, rfl, rfl⟩
        simp only [List.length_append, List.length_replicate, List.length_singleton]
        omega

end Reads

end Heka.Sound
