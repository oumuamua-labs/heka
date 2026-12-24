-- SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
-- SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
-- SPDX-License-Identifier: MIT OR Apache-2.0

module

public import Heka.Sound.Block
public import Heka.Sound.Nodes
public import Heka.Sound.Passes.Frames

/-!
# The loop simulation

A block reaches its child loops, and its simulation needs each loop's run to agree with the trace.
G's `runLoop` runs a loop once in a frame of its parent. It counts the run, opens the states at
their starts, and runs `trip + 1` iterations. Each iteration writes the states and runs the loop's
block in its own frame. Before the exit, it passes the states on by the first path that marks it.
Where the loop's rows do not mark the parent frame, G clears the loop's nodes instead.

The simulation follows the iterations one at a time (`iter_step`), over where they stand after
each (`Sim.Iterated`). It gives the loop step that `block_sim` takes (`loop_sim`) from three
facts:

- the child's block in each of its frames (`BlockSpec`);
- the starts the states open with (`Sim.StartStep`);
- the values the paths pass (`Sim.PassStep`).

The frames match G's run. The loop's iterations stand at `run * (trip + 1) + i` in the parent
frame's run, each nested inside it (`frames_at`), and a node of the loop is read after the loop
through its exit. A parent frame the rows do not mark holds no exit, and no node of the loop is
read in it.
-/

@[expose] public section

namespace Heka.Sound

open Statement Hekate Heka.Check

variable {cutBound : ℕ}

/-- One iteration of G's `runLoop`, as its fold runs it. -/
def iterStep (s : Graph.Scope) (inside : List (ℕ × ℕ)) (l : ℕ) (L : Graph.Loop)
    (body : List (ℕ × ℕ) → Graph.Run → Option Graph.Run) (run : ℕ)
    (x : Graph.Run × List (Option Graph.Value)) (i : ℕ) :
    Option (Graph.Run × List (Option Graph.Value)) :=
  match x with
  | (r, states) => do
    let state := fun (r : Graph.Run) (st : Graph.State) (a : Graph.Arg) =>
      s.table.ty st.node >>= fun ty => Graph.argOf s.graph.consts s.table r ty a
    let inside := (l, run * (L.trip + 1) + i) :: inside
    let r := (L.states.zip states).foldl (fun r (st, v) => r.write s.table st.node v) r
    let r ← body inside r
    if i < L.trip then
      let path ← Graph.firstPath s.graph inside L.paths
      if path.next.length = L.states.length then
        pure (r, (L.states.zip path.next).map fun (st, a) => state r st a)
      else none
    else pure (r, states)

theorem runLoop_eq (s : Graph.Scope) (inside : List (ℕ × ℕ)) (l : ℕ) (L : Graph.Loop)
    (body : List (ℕ × ℕ) → Graph.Run → Option Graph.Run) (r : Graph.Run) :
    Graph.runLoop s inside l L body r = (do
      let run := r.runs[l]?.getD 0
      let r := { r with runs := r.runs.setIfInBounds l (run + 1) }
      let starts := L.states.map fun st =>
        s.table.ty st.node >>= fun ty => Graph.argOf s.graph.consts s.table r ty st.start
      let (r, _) ← (List.range (L.trip + 1)).foldlM (iterStep s inside l L body run) (r, starts)
      pure r) := by
  rw [Graph.runLoop]
  rfl

/-- `runLoop` succeeds where its fold of iterations does, from the counted run and its starts. -/
theorem runLoop_some (s : Graph.Scope) (inside : List (ℕ × ℕ)) (l : ℕ) (L : Graph.Loop)
    (body : List (ℕ × ℕ) → Graph.Run → Option Graph.Run) (r : Graph.Run) (run : ℕ)
    (hrun : (r.runs[l]?).getD 0 = run) (st : Graph.Run × List (Option Graph.Value))
    (h : (List.range (L.trip + 1)).foldlM (iterStep s inside l L body run)
      ({ r with runs := r.runs.setIfInBounds l (run + 1) },
        L.states.map fun x => s.table.ty x.node >>= fun ty =>
          Graph.argOf s.graph.consts s.table { r with runs := r.runs.setIfInBounds l (run + 1) }
            ty x.start) = some st) :
    Graph.runLoop s inside l L body r = some st.1 := by
  rw [runLoop_eq]
  simp only [hrun, h]
  rfl

theorem write_values_size (r : Graph.Run) (p : Graph.Placed) (n : ℕ) (v : Option Graph.Value) :
    (r.write p n v).values.size = r.values.size := by
  unfold Graph.Run.write
  split <;> simp

/-- `clear` empties the nodes it names and keeps every other value. -/
theorem clear_value (p : Graph.Placed) :
    ∀ (count : ℕ) (r : Graph.Run) (n m : ℕ), p.node ≤ n →
      n + count ≤ p.node + r.values.size →
      (r.clear p n count).value p m = if n ≤ m ∧ m < n + count then none else r.value p m
  | 0, r, n, m, _, _ => by simp [Graph.Run.clear]
  | c + 1, r, n, m, hn, hc => by
    have h1 : (r.clear p n (c + 1)) = ((r.write p n none).clear p (n + 1) c) := by
      unfold Graph.Run.clear
      rw [List.range'_succ, List.foldl_cons]
    rw [h1, clear_value p c (r.write p n none) (n + 1) m (by omega)
      (by rw [write_values_size]; omega), value_write hn (by omega)]
    by_cases hm : m = n
    · subst hm
      simp
    · by_cases hr : n + 1 ≤ m ∧ m < n + 1 + c
      · simp only [hr, and_self, ↓reduceIte]
        simp only [show n ≤ m ∧ m < n + (c + 1) by omega, and_self, ↓reduceIte]
      · simp only [hr, ↓reduceIte, hm]
        simp only [show ¬ (n ≤ m ∧ m < n + (c + 1)) by omega, ↓reduceIte]

theorem clear_size (p : Graph.Placed) :
    ∀ (count : ℕ) (r : Graph.Run) (n : ℕ), (r.clear p n count).values.size = r.values.size
  | 0, r, n => by simp [Graph.Run.clear]
  | c + 1, r, n => by
    have h1 : (r.clear p n (c + 1)) = ((r.write p n none).clear p (n + 1) c) := by
      unfold Graph.Run.clear
      rw [List.range'_succ, List.foldl_cons]
    rw [h1, clear_size p c, write_values_size]

theorem clear_hints (p : Graph.Placed) (H : List Graph.Value) :
    ∀ (c : ℕ) (r : Graph.Run) (n : ℕ),
      ({ r with hints := H } : Graph.Run).clear p n c = { r.clear p n c with hints := H }
  | 0, r, n => rfl
  | c + 1, r, n => by
    have h1 : ∀ r' : Graph.Run,
        r'.clear p n (c + 1) = (r'.write p n none).clear p (n + 1) c := by
      intro r'
      unfold Graph.Run.clear
      rw [List.range'_succ, List.foldl_cons]
    rw [h1, h1]
    have : ({ r with hints := H } : Graph.Run).write p n none =
        { r.write p n none with hints := H } := by
      unfold Graph.Run.write
      split <;> rfl
    rw [this, clear_hints p H c]

theorem clear_runs (p : Graph.Placed) : ∀ (c : ℕ) (r : Graph.Run) (n : ℕ),
    (r.clear p n c).runs = r.runs ∧ (r.clear p n c).publics = r.publics
  | 0, r, n => ⟨rfl, rfl⟩
  | c + 1, r, n => by
    have h1 : r.clear p n (c + 1) = (r.write p n none).clear p (n + 1) c := by
      unfold Graph.Run.clear
      rw [List.range'_succ, List.foldl_cons]
    rw [h1]
    obtain ⟨a, b⟩ := clear_runs p c (r.write p n none) (n + 1)
    exact ⟨a.trans (Sim.write_runs _ _ _ _), b.trans (Sim.write_publics _ _ _ _)⟩

/-- Writes of distinct nodes, in turn: each written node holds its value, every other its own. -/
theorem writes_value (p : Graph.Placed) :
    ∀ (xs : List (Graph.State × Option Graph.Value)) (r : Graph.Run) (m : ℕ),
      (∀ x ∈ xs, p.node ≤ x.1.node ∧ x.1.node - p.node < r.values.size) →
      (xs.map (·.1.node)).Nodup →
      (xs.foldl (fun r (st, v) => r.write p st.node v) r).value p m =
        match xs.find? (·.1.node == m) with
        | some x => x.2
        | none => r.value p m
  | [], r, m, _, _ => by simp
  | x :: xs, r, m, hin, hnd => by
    rw [List.foldl_cons]
    rw [List.map_cons, List.nodup_cons] at hnd
    have hin' : ∀ y ∈ xs, p.node ≤ y.1.node ∧
        y.1.node - p.node < (r.write p x.1.node x.2).values.size := by
      intro y hy
      rw [write_values_size]
      exact hin y (by simp [hy])
    rw [writes_value p xs (r.write p x.1.node x.2) m hin' hnd.2]
    obtain ⟨hx1, hx2⟩ := hin x (by simp)
    rw [List.find?_cons]
    by_cases hm : x.1.node = m
    · subst hm
      have hnone : xs.find? (·.1.node == x.1.node) = none := by
        rw [List.find?_eq_none]
        intro y hy hyx
        simp only [beq_iff_eq] at hyx
        exact hnd.1 (List.mem_map.mpr ⟨y, hy, hyx⟩)
      rw [hnone]
      simp [value_write hx1 hx2]
    · have : (x.1.node == m) = false := by simpa using hm
      rw [this]
      cases xs.find? (·.1.node == m) with
      | some y => rfl
      | none => rw [value_write hx1 hx2]; simp [Ne.symm hm]

theorem writes_size (p : Graph.Placed) :
    ∀ (xs : List (Graph.State × Option Graph.Value)) (r : Graph.Run),
      (xs.foldl (fun r (st, v) => r.write p st.node v) r).values.size = r.values.size
  | [], r => rfl
  | x :: xs, r => by rw [List.foldl_cons, writes_size p xs, write_values_size]

theorem writes_runs (p : Graph.Placed) :
    ∀ (xs : List (Graph.State × Option Graph.Value)) (r : Graph.Run),
      (xs.foldl (fun r (st, v) => r.write p st.node v) r).runs = r.runs ∧
      (xs.foldl (fun r (st, v) => r.write p st.node v) r).publics = r.publics
  | [], r => ⟨rfl, rfl⟩
  | x :: xs, r => by
    rw [List.foldl_cons]
    obtain ⟨h1, h2⟩ := writes_runs p xs (r.write p x.1.node x.2)
    refine ⟨h1.trans ?_, h2.trans ?_⟩ <;> unfold Graph.Run.write <;> split <;> rfl

theorem writes_hints (p : Graph.Placed) (H : List Graph.Value) :
    ∀ (xs : List (Graph.State × Option Graph.Value)) (r : Graph.Run),
      xs.foldl (fun r (st, v) => r.write p st.node v) { r with hints := H } =
        { xs.foldl (fun r (st, v) => r.write p st.node v) r with hints := H }
  | [], r => rfl
  | (st, v) :: xs, r => by
    simp only [List.foldl_cons]
    have : ({ r with hints := H } : Graph.Run).write p st.node v =
        { r.write p st.node v with hints := H } := by
      unfold Graph.Run.write
      split <;> rfl
    rw [this, writes_hints p H xs]

theorem find_zip {α : Type} : ∀ (xs : List Graph.State) (ys : List α) (si : ℕ)
    (h : si < xs.length) (hy : si < ys.length), (xs.map (·.node)).Nodup →
      (xs.zip ys).find? (·.1.node == xs[si].node) = some (xs[si], ys[si])
  | [], _, si, h, _, _ => by simp at h
  | x :: xs, [], si, _, hy, _ => by simp at hy
  | x :: xs, y :: ys, si, h, hy, hnd => by
    rw [List.map_cons, List.nodup_cons] at hnd
    cases si with
    | zero => simp
    | succ si =>
      have hsi : si < xs.length := by simpa using h
      have hsy : si < ys.length := by simpa using hy
      simp only [List.zip_cons_cons, List.find?_cons, List.getElem_cons_succ]
      have hne : (x.node == xs[si].node) = false := by
        rw [beq_eq_false_iff_ne]
        intro heq
        exact hnd.1 (heq ▸ List.mem_map_of_mem (List.getElem_mem hsi))
      rw [hne]
      exact find_zip xs ys si hsi hsy hnd.2

theorem zip_nodes {α : Type} : ∀ (states : List Graph.State) (sts : List α),
    sts.length = states.length → (states.zip sts).map (·.1.node) = states.map (·.node)
  | [], _, _ => by simp
  | _ :: _, [], h => by simp at h
  | st :: states, _ :: sts, h => by
    simp only [List.zip_cons_cons, List.map_cons, List.cons.injEq, true_and]
    exact zip_nodes states sts (by simpa using h)

/-- After the state writes, a state's node holds its new value. -/
theorem writes_state (p : Graph.Placed) (states : List Graph.State)
    (sts : List (Option Graph.Value)) (r : Graph.Run) (hlen : sts.length = states.length)
    (hnd : (states.map (·.node)).Nodup)
    (hin : ∀ st ∈ states, p.node ≤ st.node ∧ st.node - p.node < r.values.size)
    (si : ℕ) (h : si < states.length) :
    ((states.zip sts).foldl (fun r (st, v) => r.write p st.node v) r).value p states[si].node =
      sts[si]'(by omega) := by
  rw [writes_value p (states.zip sts) r _
    (fun x hx => hin x.1 (List.of_mem_zip hx).1)
    (by rw [zip_nodes states sts hlen]; exact hnd),
    find_zip states sts si h (by omega) hnd]

/-- After the state writes, a node no state holds keeps its value. -/
theorem writes_other (p : Graph.Placed) (states : List Graph.State)
    (sts : List (Option Graph.Value)) (r : Graph.Run) (hlen : sts.length = states.length)
    (hnd : (states.map (·.node)).Nodup)
    (hin : ∀ st ∈ states, p.node ≤ st.node ∧ st.node - p.node < r.values.size)
    (m : ℕ) (hm : ∀ st ∈ states, st.node ≠ m) :
    ((states.zip sts).foldl (fun r (st, v) => r.write p st.node v) r).value p m =
      r.value p m := by
  rw [writes_value p (states.zip sts) r _
    (fun x hx => hin x.1 (List.of_mem_zip hx).1)
    (by rw [zip_nodes states sts hlen]; exact hnd)]
  have : (states.zip sts).find? (·.1.node == m) = none := by
    rw [List.find?_eq_none]
    intro x hx hxm
    simp only [beq_iff_eq] at hxm
    exact hm x.1 (List.of_mem_zip hx).1 hxm
  rw [this]

/-- A parent frame of loop `e` stands in its parent list at its own position. -/
theorem parents_at {env : Env} {sc : Option ℕ} {q e : ℕ} {it : Iteration}
    (hpe : parentOf env.table env.base e = sc) (hit : env.frames.at sc q = some it) :
    ∃ hq : q < (parentsOf env e).length, (parentsOf env e)[q] = (sc.map fun _ => q, it) := by
  unfold parentsOf
  rw [hpe]
  cases sc with
  | none =>
    obtain ⟨rfl, rfl⟩ := at_top hit
    exact ⟨by simp, by simp⟩
  | some p =>
    simp only [Frames.at, Option.bind_eq_some_iff] at hit
    obtain ⟨arr, harr, hq⟩ := hit
    simp only [harr, Option.map_some, Option.getD_some, Option.map_some]
    have hql : q < arr.size := (Array.getElem?_eq_some_iff.mp hq).1
    refine ⟨by simp [hql], ?_⟩
    simp only [List.getElem_mapIdx, Array.getElem_toList]
    rw [Array.getElem?_eq_getElem hql, Option.some.injEq] at hq
    rw [hq]

/-- Where the checker's `firstPath` finds a path, G's finds one of the paths. -/
theorem firstPath_some {g : Graph} {inside : List (ℕ × ℕ)} :
    ∀ (ps : List Graph.Path), (Check.firstPath g inside ps).isSome →
      ∃ path ∈ ps, Graph.firstPath g inside ps = some path
  | [], h => by simp [Check.firstPath] at h
  | p :: ps, h => by
    simp only [Check.firstPath, Option.bind_eq_bind] at h
    simp only [Graph.firstPath, Option.bind_eq_bind]
    cases hm : Graph.marks g inside p.selector with
    | none => rw [hm] at h; simp at h
    | some m =>
      rw [hm] at h
      cases m with
      | true => exact ⟨p, by simp, by simp⟩
      | false =>
        simp only [Option.bind_some, Bool.false_eq_true, ↓reduceIte, Option.isSome_map] at h
        obtain ⟨path, hp, hg⟩ := firstPath_some ps h
        exact ⟨path, by simp [hp], by simp [hg]⟩

/-- Where G's `firstPath` finds a path, the checker's finds its index. -/
theorem firstPath_index {g : Graph} {inside : List (ℕ × ℕ)} :
    ∀ {ps : List Graph.Path} {path : Graph.Path}, Graph.firstPath g inside ps = some path →
      ∃ q, Check.firstPath g inside ps = some q ∧ ps[q]? = some path
  | [], _, h => by simp [Graph.firstPath] at h
  | p :: ps, path, h => by
    simp only [Graph.firstPath, Option.bind_eq_bind] at h
    simp only [Check.firstPath, Option.bind_eq_bind]
    cases hm : Graph.marks g inside p.selector with
    | none => rw [hm] at h; simp at h
    | some m =>
      rw [hm] at h
      cases m with
      | true =>
        simp only [Option.bind_some, ↓reduceIte, Option.some.injEq] at h
        subst h
        exact ⟨0, by simp, rfl⟩
      | false =>
        simp only [Option.bind_some, Bool.false_eq_true, ↓reduceIte] at h
        obtain ⟨q, hq, hpq⟩ := firstPath_index h
        exact ⟨q + 1, by simp [hq], by simpa using hpq⟩

/-- Once `Env.paths` accepts on the pass classes of a table's loops, every
frame of a loop before its exit has a path that G's `firstPath` finds. -/
theorem paths_frames {cx : Context} {index : ℕ} {table : Graph.Table} {base : Base}
    {b : Certificate.Body} {fixed : List FixedRead} {lcs : Array LoopClasses}
    (hcx : cx = Context.of cx.graph)
    (hp : passClasses cx index table base b fixed cutBound = .ok lcs)
    (hlen : b.loops.length = table.loops.length)
    (h : (Env.of cx index table base b lcs).paths = .ok ()) :
    PathsTake (Env.of cx index table base b lcs) := by
  have hf : iterations cx index table base b = .ok (Env.of cx index table base b lcs).frames :=
    iterations_eq (env := Env.of cx index table base b lcs) hcx hp hlen
  intro l L hL q it hit hc
  change table.loops[l]? = some L at hL
  change (Check.firstPath cx.graph it.inside L.paths).isSome
  have hlt : l < table.loops.length := (List.getElem?_eq_some_iff.mp hL).1
  have hLl : table.loops[l] = L := (List.getElem?_eq_some_iff.mp hL).2
  obtain ⟨hl, D, hD, y, hy, -, rfl⟩ := frame_class hcx hf hp hlen hit
  obtain ⟨C, hC, hm, rfl⟩ := frameBoxes_mem hl D hD
  have hy0 := first_mem (classes_cut hp hlen hl C hC)
  obtain ⟨-, htrip, -⟩ := loop_at hp hlen hlt hl
  rw [← hLl, pass_counter hp hlen hl hlt hD hy] at hc
  have hc0 : (pointAt C.box (C.box.map fun _ => 0)).getD (C.box.length - 1) 0 < L.trip := by
    rw [← hLl, ← htrip]
    exact ((ends_stable hp hlen hl hD hy hy0).2).mp (htrip ▸ hc)
  unfold Env.paths at h
  simp only at h
  obtain ⟨⟨⟩, hfor, -⟩ := bind_ok.mp h
  have hx := forIn_each (by yields) hfor (L, l) (List.mem_zipIdx_iff_getElem?.mpr hL)
  simp only at hx
  obtain ⟨⟨⟩, hloop, -⟩ := bind_ok.mp hx
  have hy' := forIn_each (by yields) hloop C.box hD
  simp only [hc0, ↓reduceIte] at hy'
  obtain ⟨⟨⟩, hreq, -⟩ := bind_ok.mp hy'
  rw [require_ok] at hreq
  simp only [passFrame]
  rw [firstPath_congr cx.graph L.paths fun p hpL => marks_stable hcx hp hlen hl ?_ hC hm hy hy0]
  · exact hreq
  · simp only [marksOn, List.mem_append]
    refine .inl (.inl (.inl (.inl (.inr ?_))))
    rw [hL]
    exact List.mem_map.mpr ⟨p, hpL, rfl⟩

namespace Sim

variable (sim : Sim)

/-- The value G's `runLoop` gives state `st` from argument `a` in run `r`. -/
def stateValue (r : Graph.Run) (st : Graph.State) (a : Graph.Arg) : Option Graph.Value :=
  sim.pl.ty st.node >>= fun ty => Graph.argOf sim.g.consts sim.pl r ty a

/-- The starts a run of child loop `e` of scope `sc` opens with in frame `q`, where the run agrees
before the loop: each state live at the run's first iteration good there. -/
def StartStep (sc : Option ℕ) (q : ℕ) (it : Iteration) : Prop :=
  ∀ e L, sim.loops[e]? = some L → parentOf sim.env.table sim.env.base e = sc →
    Graph.marks sim.g it.inside L.rows = some true →
    ∀ r, sim.Agrees r sc q (L.nodes.1 - sim.env.base.nodes) →
      ∀ si (h : si < L.states.length),
        sim.cl.Live sim.env (L.states[si].node - sim.env.base.nodes)
          (runsAt sim.env e q * (L.trip + 1)) →
        ∃ v, sim.stateValue r L.states[si] L.states[si].start = some v ∧
          sim.good (L.states[si].node - sim.env.base.nodes) (runsAt sim.env e q * (L.trip + 1)) v

/-- The values a path passes a loop's states at the end of an iteration before the exit, where the
run agrees past the loop's nodes: each state live in the next iteration good there. -/
def PassStep : Prop :=
  ∀ e L p it path, sim.loops[e]? = some L → sim.env.frames.at (some e) p = some it →
    it.counter L < L.trip → Graph.firstPath sim.g it.inside L.paths = some path →
    ∀ r, sim.Agrees r (some e) p (L.nodes.1 + L.nodes.2 - sim.env.base.nodes) →
      ∀ si (h1 : si < L.states.length) (h2 : si < path.next.length),
        sim.cl.Live sim.env (L.states[si].node - sim.env.base.nodes) (p + 1) →
        ∃ v, sim.stateValue r L.states[si] path.next[si] = some v ∧
          sim.good (L.states[si].node - sim.env.base.nodes) (p + 1) v

/-- Where the iterations of a run of loop `e`, opening at frame `p0` from run `r₀`, stand after `i`
of them, in state `(r, states)`: the values outside the loop kept, the counters below `e` at frame
`p0 + i`, every other counter kept, each state's next value of its type and good where live, the
last iteration's block agreeing past the loop's nodes, and the publics appended since `r₀` the
publishes `walk` at fuel `f` lists of each iteration's block in turn. -/
structure Iterated (spec : PublishSpec) (f : ℕ) (e : ℕ) (L : Graph.Loop) (p0 : ℕ)
    (r₀ : Graph.Run) (i : ℕ)
    (st : Graph.Run × List (Option Graph.Value)) : Prop where
  outside : ∀ m, (m < L.nodes.1 ∨ L.nodes.1 + L.nodes.2 ≤ m) →
    st.1.value sim.pl m = r₀.value sim.pl m
  typed : sim.Typed st.1
  sized : sim.Sized st.1
  below : ∀ d, sim.Below (some e) d → sim.Reached d →
    (st.1.runs[sim.env.base.loops + d]?).getD 0 =
      runsAt sim.env d (firstFrames sim.env (some e) (p0 + i) d)
  others : ∀ l, (∀ d, l = sim.env.base.loops + d → ¬ sim.Below (some e) d) →
    st.1.runs[l]? = r₀.runs[l]?
  runsSize : st.1.runs.size = r₀.runs.size
  len : st.2.length = L.states.length
  stTyped : ∀ si (h : si < L.states.length) v, st.2[si]? = some (some v) →
    v.scalar = sim.ty (L.states[si].node - sim.env.base.nodes) ∧ Fits v
  stGood : i ≤ L.trip → ∀ si (h : si < L.states.length),
    sim.cl.Live sim.env (L.states[si].node - sim.env.base.nodes) (p0 + i) →
      ∃ v, st.2[si]? = some (some v) ∧
        sim.good (L.states[si].node - sim.env.base.nodes) (p0 + i) v
  last : 0 < i → sim.Agrees st.1 (some e) (p0 + i - 1)
    (L.nodes.1 + L.nodes.2 - sim.env.base.nodes)
  publics : ∃ (ws : List Walk) (X : Array Graph.Value),
    (List.range' p0 i).foldlM (fun out p => (out ++ ·) <$>
      walk sim.env f (some e) p L.nodes.1 (L.nodes.1 + L.nodes.2)) [] = .ok ws ∧
    Listed spec ws X ∧ st.1.publics = r₀.publics ++ X

variable {sim : Sim}

/-- Every value a typed run holds fits. -/
theorem run_fits (wf : sim.WF) {r : Graph.Run} (ht : sim.Typed r) {m : ℕ} {u : Graph.Value}
    (h : r.value sim.pl m = some u) : Fits u := by
  have hm : sim.pl.node ≤ m := by
    unfold Graph.Run.value at h
    split at h
    · assumption
    · cases h
  rw [wf.node] at hm
  have := ht (m - sim.env.base.nodes) u (by rw [Nat.add_sub_cancel' hm]; exact h)
  exact this.2

theorem stateValue_typed (wf : sim.WF) {r : Graph.Run} (ht : sim.Typed r) {st : Graph.State}
    {a : Graph.Arg} {v : Graph.Value} (hn : sim.env.base.nodes ≤ st.node)
    (h : sim.stateValue r st a = some v) :
    v.scalar = sim.ty (st.node - sim.env.base.nodes) ∧ Fits v := by
  unfold stateValue at h
  simp only [Graph.Placed.ty, wf.node, hn, ↓reduceIte, wf.table, Option.bind_eq_bind] at h
  cases hk : sim.env.table.nodes[st.node - sim.env.base.nodes]? with
  | none => rw [hk] at h; simp at h
  | some node =>
    rw [hk] at h
    simp only [Option.map_some, Option.bind_some] at h
    refine ⟨?_, argOf_fits (wf.arith node (List.mem_of_getElem? hk))
      (fun m u _ hu => run_fits wf ht hu) h⟩
    obtain ⟨o, -, ho⟩ := argOf_operand h
    simp only [ty, hk, Option.map_some, Option.getD_some]
    exact typed_scalar ho

theorem lo_some {e : ℕ} {L : Graph.Loop} (hL : sim.loops[e]? = some L) :
    sim.lo (some e) = L.nodes.1 := by
  simp [lo, hL]

theorem hi_some {e : ℕ} {L : Graph.Loop} (hL : sim.loops[e]? = some L) :
    sim.hi (some e) = L.nodes.1 + L.nodes.2 := by
  simp [hi, hL]

theorem statesOf_some {e : ℕ} {L : Graph.Loop} (hL : sim.loops[e]? = some L) :
    sim.statesOf (some e) = L.states := by
  simp [statesOf, hL]

/-- A node a loop does not run has its scope off the loop's chain. -/
theorem not_under {e : ℕ} {L : Graph.Loop} (wf : sim.WF) (hL : sim.loops[e]? = some L)
    {k : ℕ} (hk : k < sim.env.table.nodes.length)
    (hout : sim.env.base.nodes + k < L.nodes.1 ∨
      L.nodes.1 + L.nodes.2 ≤ sim.env.base.nodes + k) :
    some e ∉ outward sim.env.table sim.env.base sim.env.table.loops.length (sim.scopeOf k) := by
  rw [wf.scopes k hk]
  intro hm
  cases hs : Check.scope sim.env.table (sim.env.base.nodes + k) with
  | none => rw [hs] at hm; simp [outward] at hm
  | some s =>
    rw [hs] at hm
    obtain ⟨E, hE, hrun⟩ := runs_of_scope wf.forest hs hm
    rw [show sim.env.table.loops[e]? = some L from hL] at hE
    cases hE
    unfold Runs at hrun
    omega

/-- A node a loop runs has its scope's chain through the loop. -/
theorem under {e : ℕ} {L : Graph.Loop} (wf : sim.WF) (hL : sim.loops[e]? = some L)
    {k : ℕ} (hk : k < sim.env.table.nodes.length)
    (hin : L.nodes.1 ≤ sim.env.base.nodes + k ∧
      sim.env.base.nodes + k < L.nodes.1 + L.nodes.2) :
    ∃ pre, outward sim.env.table sim.env.base sim.env.table.loops.length (sim.scopeOf k) =
      pre ++ outward sim.env.table sim.env.base sim.env.table.loops.length (some e) ∧
      ∀ y ∈ pre, ∃ j, y = some j ∧ e < j := by
  rw [wf.scopes k hk]
  obtain ⟨s, hs, hm⟩ := scope_under wf.forest hL hin
  rw [hs]
  have hsl : s < sim.env.table.loops.length := by
    obtain ⟨S, hS, -, -⟩ := scope_some hs
    exact (List.getElem?_eq_some_iff.mp hS).1
  exact mem_outward wf.forest.earlier s hsl hm

/-- One iteration of a run of loop `e`: the states written, the loop's block run in its frame, the
states passed on by the path the iteration takes. It takes a fixed list of choices, and the
iterations stand after one more. -/
theorem iter_step (wf : sim.WF) {f : ℕ} {e : ℕ} {L : Graph.Loop} (hL : sim.loops[e]? = some L)
    {inside : List (ℕ × ℕ)} {run p0 : ℕ} (hp0 : p0 = run * (L.trip + 1))
    (hframe : ∀ j, j ≤ L.trip → ∃ itj, sim.env.frames.at (some e) (p0 + j) = some itj ∧
      itj.inside = (sim.env.base.loops + e, p0 + j) :: inside)
    {r₀ : Graph.Run} (hbig : sim.env.base.loops + sim.loops.length ≤ r₀.runs.size)
    (hentry : ∀ j, j ≤ L.trip → ∀ r',
      (∀ m, m < L.nodes.1 → r'.value sim.pl m = r₀.value sim.pl m) →
      sim.Agrees r' (some e) (p0 + j) (L.nodes.1 - sim.env.base.nodes))
    {spec : PublishSpec}
    (hbody : ∀ p it', sim.env.frames.at (some e) p = some it' →
      sim.BlockSpec spec f (some e) p it')
    (hpass : sim.PassStep) {i : ℕ} (hi : i < L.trip + 1)
    {st : Graph.Run × List (Option Graph.Value)} (hI : sim.Iterated spec f e L p0 r₀ i st) :
    ∃ cs st', (∀ rest, iterStep sim.scope inside (sim.env.base.loops + e) L
        (fun inside => Graph.block f sim.scope inside (some (sim.env.base.loops + e)) L.nodes.1
          (L.nodes.1 + L.nodes.2)) run ({ st.1 with hints := cs ++ rest }, st.2) i =
        some ({ st'.1 with hints := rest }, st'.2)) ∧
      sim.Iterated spec f e L p0 r₀ (i + 1) st' := by
  obtain ⟨ri, sts⟩ := st
  obtain ⟨itj, hitj, hin⟩ := hframe i (by omega)
  have hL' : sim.env.table.loops[e]? = some L := hL
  have hnd := wf.statesNodup e L hL'
  have hrange := wf.statesRange e L hL'
  have hloL := wf.loopsIn e L hL'
  have hlen : sts.length = L.states.length := hI.len
  have hstin : ∀ x ∈ L.states,
      sim.pl.node ≤ x.node ∧ x.node - sim.pl.node < ri.values.size := by
    intro x hx
    have := hrange x hx
    have hsz := hI.sized
    simp only [Sized] at hsz
    rw [wf.node, hsz]
    omega
  set rs := (L.states.zip sts).foldl (fun r (st, v) => r.write sim.pl st.node v) ri with hrsdef
  have hrs_state := writes_state sim.pl L.states sts ri hlen hnd hstin
  have hrs_other := writes_other sim.pl L.states sts ri hlen hnd hstin
  have hrs_runs := writes_runs sim.pl (L.states.zip sts) ri
  have hrs_size : rs.values.size = ri.values.size := writes_size sim.pl _ ri
  have hrs_below : ∀ m, m < L.nodes.1 → rs.value sim.pl m = r₀.value sim.pl m := by
    intro m hm
    rw [hrs_other m (fun x hx heq => by have := hrange x hx; omega)]
    exact hI.outside m (.inl hm)
  have hrs_out : ∀ m, (m < L.nodes.1 ∨ L.nodes.1 + L.nodes.2 ≤ m) →
      rs.value sim.pl m = ri.value sim.pl m := by
    intro m hm
    exact hrs_other m (fun x hx heq => by have := hrange x hx; omega)
  have hrs_typed : sim.Typed rs := by
    intro k v hv
    by_cases hs : ∃ si, ∃ hsi : si < L.states.length,
        L.states[si].node = sim.env.base.nodes + k
    · obtain ⟨si, hsi, hsk⟩ := hs
      rw [← hsk, hrs_state si hsi] at hv
      have := hI.stTyped si hsi v
        (by rw [List.getElem?_eq_getElem (by simp only; omega)]; exact congrArg some hv)
      rw [hsk, Nat.add_sub_cancel_left] at this
      exact this
    · rw [hrs_other _ (fun x hx heq => hs ?_)] at hv
      · exact hI.typed k v hv
      · obtain ⟨si, hsi, rfl⟩ := List.getElem_of_mem hx
        exact ⟨si, hsi, heq⟩
  have hrs_sized : sim.Sized rs := by
    simp only [Sized]
    rw [hrs_size]
    exact hI.sized
  have hgood : ∀ x ∈ sim.statesOf (some e), sim.lo (some e) ≤ x.node →
      sim.GoodAt rs (p0 + i) x.node := by
    intro x hx _ hl
    rw [statesOf_some hL] at hx
    obtain ⟨si, hsi, rfl⟩ := List.getElem_of_mem hx
    obtain ⟨v, hv, hg⟩ := hI.stGood (by omega) si hsi hl
    refine ⟨v, ?_, hg⟩
    rw [hrs_state si hsi]
    rw [List.getElem?_eq_getElem (by simp only; omega), Option.some.injEq] at hv
    exact hv
  have hcnt : ∀ e' L', sim.loops[e']? = some L' →
      parentOf sim.env.table sim.env.base e' = some e →
      ∀ d, (d = e' ∨ sim.Below (some e') d) → sim.Reached d →
        (rs.runs[sim.env.base.loops + d]?).getD 0 =
          runsAt sim.env d (firstFrames sim.env (some e) (p0 + i) d) := by
    intro e' L' hL'' hpe' d hd hrd
    have hdl : d < sim.loops.length := by
      rcases hd with rfl | ⟨hdl, -, -⟩
      · exact (List.getElem?_eq_some_iff.mp hL'').1
      · exact hdl
    rw [hrs_runs.1]
    exact hI.below d (below_of_child wf hpe' hdl hd) hrd
  obtain ⟨cs, rb, hrun, ha', ht', hs', hc', hro', hrs', hv', hp'⟩ :=
    hbody (p0 + i) itj hitj rs (by rw [lo_some hL]; exact hentry i (by omega) rs hrs_below)
      hrs_typed hrs_sized hgood hcnt (by rw [hrs_runs.1, hI.runsSize]; exact hbig)
  rw [hi_some hL] at ha'
  have hrun' : ∀ rest, Graph.block f sim.scope itj.inside (some (sim.env.base.loops + e))
      L.nodes.1 (L.nodes.1 + L.nodes.2) { rs with hints := cs ++ rest } =
      some { rb with hints := rest } := by
    intro rest
    have := hrun rest
    rwa [lo_some hL, hi_some hL,
      show sim.owner (some e) = some (sim.env.base.loops + e) by simp [owner, Nat.add_comm]]
      at this
  have hinside : (sim.env.base.loops + e, run * (L.trip + 1) + i) :: inside = itj.inside := by
    rw [hin, hp0]
  have hidx : itj.counter L = i := by
    simp only [Iteration.counter, Iteration.index, hin, List.head?_cons, Option.map_some,
      Option.getD_some]
    rw [hp0, Nat.mul_comm, Nat.mul_add_mod]
    exact Nat.mod_eq_of_lt hi
  have hbelow : ∀ d, sim.Below (some e) d → sim.Reached d →
      (rb.runs[sim.env.base.loops + d]?).getD 0 =
        runsAt sim.env d (firstFrames sim.env (some e) (p0 + (i + 1)) d) := by
    intro d hd hrd
    obtain ⟨hdl, hmem, hne⟩ := hd
    have hdl' : d < sim.env.table.loops.length := hdl
    obtain ⟨c, hc, hpc⟩ := child_on_chain wf.forest d hdl' (some e) hmem hne
    have hcl : c < sim.env.table.loops.length := by
      have := le_of_mem_outward wf.forest.earlier d hdl' c hc
      omega
    obtain ⟨C, hC⟩ : ∃ C, sim.loops[c]? = some C := ⟨_, List.getElem?_eq_getElem hcl⟩
    have hdc : d = c ∨ sim.Below (some c) d := by
      by_cases h : d = c
      · exact .inl h
      · exact .inr ⟨hdl, hc, by simpa using Ne.symm h⟩
    rw [← Nat.add_assoc]
    exact hc' c C hC hpc d hdc hrd
  have hothers : ∀ l, (∀ d, l = sim.env.base.loops + d → ¬ sim.Below (some e) d) →
      rb.runs[l]? = r₀.runs[l]? := by
    intro l hl
    rw [hro' l hl, hrs_runs.1]
    exact hI.others l hl
  have hrsize : rb.runs.size = r₀.runs.size := by
    rw [hrs', hrs_runs.1]
    exact hI.runsSize
  have houtside : ∀ m, (m < L.nodes.1 ∨ L.nodes.1 + L.nodes.2 ≤ m) →
      rb.value sim.pl m = r₀.value sim.pl m := by
    intro m hm
    rw [hv' m (by rw [lo_some hL, hi_some hL]; exact hm), hrs_out m hm]
    exact hI.outside m hm
  have hpub : ∃ (ws : List Walk) (X : Array Graph.Value),
      (List.range' p0 (i + 1)).foldlM (fun out p => (out ++ ·) <$>
        walk sim.env f (some e) p L.nodes.1 (L.nodes.1 + L.nodes.2)) [] = .ok ws ∧
      Listed spec ws X ∧ rb.publics = r₀.publics ++ X := by
    obtain ⟨X, wsI, hX, hwI, hlX⟩ := hp'
    obtain ⟨ws, Y, hfw, hlY, hY⟩ := hI.publics
    rw [lo_some hL, hi_some hL] at hwI
    refine ⟨ws ++ wsI, Y ++ X, ?_, hlY.append hlX,
      by rw [hX, hrs_runs.2, hY, Array.append_assoc]⟩
    rw [List.range'_concat, List.foldlM_append, hfw, Nat.one_mul]
    show List.foldlM (fun (out : List Walk) p => (out ++ ·) <$>
      walk sim.env f (some e) p L.nodes.1 (L.nodes.1 + L.nodes.2)) ws [p0 + i] = _
    rw [List.foldlM_cons, hwI]
    rfl
  have hlast : sim.Agrees rb (some e) (p0 + (i + 1) - 1)
      (L.nodes.1 + L.nodes.2 - sim.env.base.nodes) := by
    rw [show p0 + (i + 1) - 1 = p0 + i by omega]
    exact ha'
  by_cases hmid : i < L.trip
  · have hc : itj.counter L < L.trip := hidx ▸ hmid
    have hps := wf.paths _ _ hL' _ _ hitj hc
    rw [wf.graph] at hps
    obtain ⟨path, hpm, hpath⟩ := firstPath_some L.paths hps
    have hplen := wf.pathLen e L hL' path hpm
    refine ⟨cs, (rb, (L.states.zip path.next).map fun (st, a) => sim.stateValue rb st a),
      fun rest => ?_, ?_⟩
    · unfold iterStep
      simp only [show sim.scope.table = sim.pl from rfl, show sim.scope.graph = sim.g from rfl]
      rw [writes_hints, ← hrsdef, hinside, hrun' rest, Option.bind_eq_bind, Option.bind_some]
      simp only [hmid, ↓reduceIte, hpath, Option.bind_eq_bind, Option.bind_some, hplen]
      rfl
    · refine ⟨houtside, ht', hs', hbelow, hothers, hrsize, by simp [hplen],
        fun si hsi v hv => ?_, fun hle si hsi hl => ?_, fun _ => hlast, hpub⟩
      · have hsi' : si < path.next.length := by omega
        have hz : (L.states.zip path.next)[si]? = some (L.states[si], path.next[si]) := by
          rw [List.getElem?_eq_getElem (by simp; omega)]
          simp
        simp only [List.getElem?_map, hz, Option.map_some, Option.some.injEq] at hv
        exact stateValue_typed wf ht' (by have := hrange _ (List.getElem_mem hsi); omega) hv
      · have hsi' : si < path.next.length := by omega
        obtain ⟨v, hv, hg⟩ := hpass e L (p0 + i) itj path hL hitj hc hpath rb ha' si hsi hsi'
          (by rw [show p0 + i + 1 = p0 + (i + 1) by omega]; exact hl)
        refine ⟨v, ?_, by rw [show p0 + (i + 1) = p0 + i + 1 by omega]; exact hg⟩
        have hz : (L.states.zip path.next)[si]? = some (L.states[si], path.next[si]) := by
          rw [List.getElem?_eq_getElem (by simp; omega)]
          simp
        simp [List.getElem?_map, hz, hv]
  · refine ⟨cs, (rb, sts), fun rest => ?_, ?_⟩
    · unfold iterStep
      simp only [show sim.scope.table = sim.pl from rfl, show sim.scope.graph = sim.g from rfl]
      rw [writes_hints, ← hrsdef, hinside, hrun' rest, Option.bind_eq_bind, Option.bind_some]
      simp only [hmid, ↓reduceIte]
      rfl
    · exact ⟨houtside, ht', hs', hbelow, hothers, hrsize, hlen, hI.stTyped,
        fun hle => absurd hle (by omega), fun _ => hlast, hpub⟩

/-- G's run of each child loop of scope `sc` in frame `q`, from the child's block in each of its
frames, the starts and the passes. -/
theorem loop_sim (wf : sim.WF) {spec : PublishSpec} {f : ℕ} {sc : Option ℕ} {q : ℕ}
    {it : Iteration} (hit : sim.env.frames.at sc q = some it)
    (hbody : ∀ e L, sim.loops[e]? = some L → parentOf sim.env.table sim.env.base e = sc →
      ∀ p it', sim.env.frames.at (some e) p = some it' → sim.BlockSpec spec f (some e) p it')
    (hstart : sim.StartStep sc q it) (hpass : sim.PassStep) :
    sim.LoopStep spec f sc q it := by
  intro e L hL hpe hreach r ha ht hs hc hbig
  have hE := wf.forest.earlier
  have hL' : sim.env.table.loops[e]? = some L := hL
  have he : e < sim.env.table.loops.length := (List.getElem?_eq_some_iff.mp hL').1
  have hLe : sim.env.table.loops[e] = L := (List.getElem?_eq_some_iff.mp hL').2
  have hin := wf.loopsIn e L hL'
  have hrange := wf.statesRange e L hL'
  have hnode := wf.node
  have hbig' : sim.env.base.loops + sim.env.table.loops.length ≤ r.runs.size := hbig
  obtain ⟨hq, hpq⟩ := parents_at hpe hit
  have hqd : (sc.map fun _ => q).getD 0 = q := by
    cases sc with
    | none => simp [(at_top hit).1]
    | some _ => rfl
  have hrun0 : (r.runs[sim.env.base.loops + e]?).getD 0 = runsAt sim.env e q := by
    have := hc e (.inl rfl) hreach
    rwa [← hpe, firstFrames_child hE he] at this
  have hfirst : ∀ q', firstOf sim.env q' (some e) = (L.trip + 1) * runsAt sim.env e q' := by
    intro q'
    simp [firstOf, hL']
  have hsucc : runsAt sim.env e (q + 1) = runsAt sim.env e q +
      if Graph.marks sim.env.cx.graph it.inside L.rows = some true then 1 else 0 := by
    have h := runsBefore_succ (g := sim.env.cx.graph) (L := L) hq
    rw [hpq] at h
    unfold runsAt
    rw [hL']
    exact h
  have hfr := frames_at wf.iters wf.loopsLen he (q := q) hq
  simp only [hpq, hLe, wf.loopIndex] at hfr
  have hdownk : ∀ k, k < sim.env.table.nodes.length → L.nodes.1 ≤ sim.env.base.nodes + k →
      sim.env.base.nodes + k < L.nodes.1 + L.nodes.2 →
      sim.locate sc q k = (sim.env.frames.exitAt e q).bind
        fun x => sim.locate (some e) x k := by
    intro k hk h1 h2
    have h := locate_down hE he (f := sim.env.frames) (under wf hL hk ⟨h1, h2⟩) q
    rw [hpe] at h
    exact h
  have hbelow0 : ∀ d, sim.Below (some e) d → sim.Reached d →
      (r.runs[sim.env.base.loops + d]?).getD 0 =
        runsAt sim.env d
          (firstFrames sim.env (some e) ((L.trip + 1) * runsAt sim.env e q) d) := by
    intro d hd hrd
    obtain ⟨hdl, hmem, hne⟩ := hd
    have hde : d ≠ e := fun h => hne (by rw [h])
    rw [hc d (.inr ⟨hdl, hmem, hne⟩) hrd, ← hpe, firstFrames_down hE he hdl hde hmem q, hfirst]
  rcases hfr with ⟨hm, hexit, hits⟩ | ⟨hm, hexit⟩
  · have hm' : Graph.marks sim.g it.inside L.rows = some true := by rw [← wf.graph]; exact hm
    have hs1 : runsAt sim.env e (q + 1) = runsAt sim.env e q + 1 := by
      rw [hsucc, hm]
      rfl
    set r₁ : Graph.Run :=
      { r with runs := r.runs.setIfInBounds (sim.env.base.loops + e) (runsAt sim.env e q + 1) }
      with hr₁
    have hbig₁ : sim.env.base.loops + sim.loops.length ≤ r₁.runs.size := by
      rw [hr₁, Array.size_setIfInBounds]
      exact hbig
    have hframe : ∀ j, j ≤ L.trip → ∃ itj,
        sim.env.frames.at (some e) (runsAt sim.env e q * (L.trip + 1) + j) = some itj ∧
        itj.inside =
          (sim.env.base.loops + e, runsAt sim.env e q * (L.trip + 1) + j) :: it.inside :=
      fun j hj => ⟨_, hits j hj, rfl⟩
    have hentry : ∀ j, j ≤ L.trip → ∀ r',
        (∀ m, m < L.nodes.1 → r'.value sim.pl m = r₁.value sim.pl m) →
        sim.Agrees r' (some e) (runsAt sim.env e q * (L.trip + 1) + j)
          (L.nodes.1 - sim.env.base.nodes) := by
      intro j hj r' hr' k hk p hlocp hlive
      have hkn : k < sim.env.table.nodes.length := by omega
      have hup := locate_up hE he (hits j hj) (not_under wf hL hkn (.inl (by omega)))
      dsimp only at hup
      rw [hpe, hqd] at hup
      have hloc : sim.locate sc q k = some p := by
        unfold Sim.locate
        rw [← hup]
        exact hlocp
      obtain ⟨v, hv, hty, hg⟩ := ha k hk p hloc hlive
      exact ⟨v, by rw [hr' _ (by omega)]; exact hv, hty, hg⟩
    have hI0 : sim.Iterated spec f e L (runsAt sim.env e q * (L.trip + 1)) r₁ 0
        (r₁, L.states.map fun x => sim.stateValue r₁ x x.start) := by
      refine ⟨fun m _ => rfl, ht, hs, fun d hd hrd => ?_, fun l _ => rfl, rfl, by simp,
        fun si hsi v hv => ?_, fun _ si hsi hlive => ?_, fun h => absurd h (by omega),
        ⟨[], #[], by simp [pure, Except.pure], .nil, by simp⟩⟩
      · have hde : d ≠ e := fun h => hd.2.2 (by rw [h])
        show (r₁.runs[sim.env.base.loops + d]?).getD 0 = _
        rw [hr₁, Array.getElem?_setIfInBounds_ne (by omega), hbelow0 d hd hrd, Nat.mul_comm]
        rfl
      · simp only [List.getElem?_map, List.getElem?_eq_getElem hsi, Option.map_some,
          Option.some.injEq] at hv
        exact stateValue_typed wf ht (by have := hrange _ (List.getElem_mem hsi); omega) hv
      · obtain ⟨v, hv, hg⟩ := hstart e L hL hpe hm' r₁ ha si hsi
          (by rw [Nat.add_zero] at hlive; exact hlive)
        refine ⟨v, ?_, by rw [Nat.add_zero]; exact hg⟩
        simp [List.getElem?_map, List.getElem?_eq_getElem hsi, hv]
    obtain ⟨cs, st, hfold⟩ := foldlM_chosen
      (f := iterStep sim.scope it.inside (sim.env.base.loops + e) L
        (fun inside => Graph.block f sim.scope inside (some (sim.env.base.loops + e)) L.nodes.1
          (L.nodes.1 + L.nodes.2)) (runsAt sim.env e q))
      (fun (st : Graph.Run × List (Option Graph.Value)) hs => ({ st.1 with hints := hs }, st.2))
      (sim.Iterated spec f e L (runsAt sim.env e q * (L.trip + 1)) r₁)
      (List.range (L.trip + 1)) 0
      (fun i hi st hst => by
        rw [List.length_range] at hi
        rw [List.getElem_range]
        have hst' : sim.Iterated spec f e L (runsAt sim.env e q * (L.trip + 1)) r₁ i st := by
          simpa using hst
        obtain ⟨cs, st', h1, h2⟩ := iter_step wf hL rfl hframe hbig₁ hentry
          (hbody e L hL hpe) hpass hi hst'
        exact ⟨cs, st', fun rest => ⟨h1 rest, by simpa using h2⟩⟩)
      (r₁, L.states.map fun x => sim.stateValue r₁ x x.start) hI0
    have hF := (hfold []).2
    simp only [Nat.zero_add, List.length_range] at hF
    refine ⟨cs, st.1, fun rest => ?_, ?_, hF.typed, hF.sized, ?_, fun l hl => ?_, ?_,
      fun m hm => hF.outside m hm, ?_⟩
    · simp only [hm', Option.bind_eq_bind, Option.bind_some, ↓reduceIte]
      exact runLoop_some sim.scope it.inside (sim.env.base.loops + e) L _
        { r with hints := cs ++ rest } (runsAt sim.env e q) hrun0
        ({ st.1 with hints := rest }, st.2) (hfold rest).1
    · intro k hk p hloc hlive
      by_cases hkb : sim.env.base.nodes + k < L.nodes.1
      · rw [hF.outside _ (.inl hkb)]
        exact ha k (by omega) p hloc hlive
      · have hkn : k < sim.env.table.nodes.length := by omega
        rw [hdownk k hkn (by omega) (by omega), hexit] at hloc
        simp only [Option.bind_some] at hloc
        have hlast := hF.last (by omega)
        rw [show runsAt sim.env e q * (L.trip + 1) + (L.trip + 1) - 1 =
          runsAt sim.env e q * (L.trip + 1) + L.trip by omega] at hlast
        exact hlast k (by omega) p hloc hlive
    · intro d hd hrd
      rcases hd with rfl | hd
      · have hself : st.1.runs[sim.env.base.loops + d]? = r₁.runs[sim.env.base.loops + d]? :=
          hF.others _ fun d' hd' hb => hb.2.2 (by rw [show d' = d by omega])
        rw [hself, hr₁, Array.getElem?_setIfInBounds_self_of_lt (by omega), Option.getD_some,
          ← hpe, firstFrames_child hE he, hs1]
      · obtain ⟨hdl, hmem, hne⟩ := hd
        have hde : d ≠ e := fun h => hne (by rw [h])
        rw [hF.below d ⟨hdl, hmem, hne⟩ hrd, ← hpe, firstFrames_down hE he hdl hde hmem (q + 1),
          hfirst, hs1]
        congr 2
        ring
    · rw [hF.others l fun d hd hb => hl d hd (.inr hb), hr₁]
      exact Array.getElem?_setIfInBounds_ne fun h => hl e h.symm (.inl rfl)
    · rw [hF.runsSize, hr₁, Array.size_setIfInBounds]
    · obtain ⟨ws, X, hfw, hl, hX⟩ := hF.publics
      refine ⟨X, ws, by rw [hX], ?_, hl⟩
      unfold loopWalk
      rw [hexit]
      simp only
      rw [show runsAt sim.env e q * (L.trip + 1) + L.trip - L.trip =
          runsAt sim.env e q * (L.trip + 1) by omega,
        show runsAt sim.env e q * (L.trip + 1) + L.trip + 1 -
          runsAt sim.env e q * (L.trip + 1) = L.trip + 1 by omega]
      exact hfw
  · have hm' : Graph.marks sim.g it.inside L.rows = some false := by rw [← wf.graph]; exact hm
    have hs0 : runsAt sim.env e (q + 1) = runsAt sim.env e q := by
      rw [hsucc, hm]
      rfl
    have hsz : L.nodes.1 + L.nodes.2 ≤ sim.pl.node + r.values.size := by
      rw [hnode, hs]
      omega
    have hcv := clear_value sim.pl L.nodes.2 r L.nodes.1
    have hcr := clear_runs sim.pl L.nodes.2 r L.nodes.1
    refine ⟨[], r.clear sim.pl L.nodes.1 L.nodes.2, fun rest => ?_, ?_, ?_, ?_, ?_,
      fun l _ => by rw [hcr.1], by rw [hcr.1], fun m hm => ?_,
      ⟨#[], [], by simp [hcr.2], by unfold loopWalk; rw [hexit]; rfl, .nil⟩⟩
    · simp only [hm', Option.bind_eq_bind, Option.bind_some, Bool.false_eq_true, ↓reduceIte,
        List.nil_append]
      rw [clear_hints]
      rfl
    · intro k hk p hloc hlive
      by_cases hkb : sim.env.base.nodes + k < L.nodes.1
      · rw [hcv _ (by omega) hsz]
        simp only [show ¬ (L.nodes.1 ≤ sim.env.base.nodes + k ∧
          sim.env.base.nodes + k < L.nodes.1 + L.nodes.2) by omega, ↓reduceIte]
        exact ha k (by omega) p hloc hlive
      · have hkn : k < sim.env.table.nodes.length := by omega
        rw [hdownk k hkn (by omega) (by omega), hexit] at hloc
        simp at hloc
    · intro k v hv
      rw [hcv _ (by omega) hsz] at hv
      split_ifs at hv
      exact ht k v hv
    · simp only [Sized]
      rw [clear_size]
      exact hs
    · intro d hd hrd
      rw [hcr.1]
      rcases hd with rfl | hd
      · rw [hrun0, ← hpe, firstFrames_child hE he, hs0]
      · obtain ⟨hdl, hmem, hne⟩ := hd
        have hde : d ≠ e := fun h => hne (by rw [h])
        rw [hbelow0 d ⟨hdl, hmem, hne⟩ hrd, ← hpe, firstFrames_down hE he hdl hde hmem (q + 1),
          hfirst, hs0]
    · rw [hcv _ (by omega) hsz]
      simp only [show ¬ (L.nodes.1 ≤ m ∧ m < L.nodes.1 + L.nodes.2) by omega, ↓reduceIte]

end Sim

end Heka.Sound
