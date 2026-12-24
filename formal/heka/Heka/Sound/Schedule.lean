-- SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
-- SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
-- SPDX-License-Identifier: MIT OR Apache-2.0

module

public import Heka.Sound.Accept

/-!
# The schedule's frames

The run simulation stands every iteration of a loop in a frame, and those frames must be the ones
G's run walks. `iterations` gives each loop of a table its frames in one block, over its parent's
frames in order, or over the block alone for a loop at the table's top. Each frame its rows mark
runs the loop once: its `trip` iterations and its exit, each iteration standing in the loop's index
and the counter G's run gives it, counted on across runs (`unrollList`). `iterations_frames` gives
each loop's frames and exits as that unrolling, with the parent's frames earlier in the list.
`unroll_at` reads it at a parent frame. Where its rows mark the loop, the run sits at the positions
the runs before it leave, `runsBefore` of them, with its exit the last.
-/

@[expose] public section

namespace Heka.Check

open Statement Hekate

/-- Iterations of each loop of a table in one block, each loop's in its
run order, and for each loop and each frame of its parent the position of
the last iteration of its run there, `none` where it does not run there. -/
structure Frames where
  its : Array (Array Iteration)
  exits : Array (Array (Option ℕ))

/-- Count of the frames of a scope, one for the block
at table top and one for each iteration of a loop. -/
def Frames.size (f : Frames) : Option ℕ → ℕ
  | none => 1
  | some k => ((f.its[k]?).map (·.size)).getD 0

/-- Frame `p` of a scope: the block at table top, its one frame, or iteration `p` of the loop. -/
def Frames.at (f : Frames) : Option ℕ → ℕ → Option Iteration
  | none, 0 => some .top
  | none, _ + 1 => none
  | some k, p => (f.its[k]?).bind (·[p]?)

/-- Frames of a scope in their order, the block alone at table top. -/
def Frames.list (f : Frames) : Option ℕ → List Iteration
  | none => [.top]
  | some k => ((f.its[k]?).map (·.toList)).getD []

/-- Position of the exit of loop `k`'s run in frame `q` of
its parent, `none` where the loop does not run there. -/
def Frames.exitAt (f : Frames) (k q : ℕ) : Option ℕ := ((f.exits[k]?).bind (·[q]?)).join

/-- Frames of table `index`'s loops in one block, by C's schedule and G's loops: a loop
at table top runs once where its rows mark, and a nested loop once on each iteration
of its parent its rows mark, each run its `trip` iterations and its exit, counted
on across runs. Refused where G's run would refuse to decide whether a loop runs. -/
def iterations (cx : Context) (index : ℕ) (table : Graph.Table) (base : Base)
    (b : Certificate.Body) : Except Refusal Frames :=
  (table.loops.zip b.loops).foldlM (init := (⟨#[], #[]⟩ : Frames)) fun f (L, l) => do
    let orphan := Refusal.record index s!"loop {l.index}'s parent is no earlier loop of its table"
    let parents : Array (Option ℕ × Iteration) ← match L.parent with
      | none => pure #[(none, .top)]
      | some p =>
        match f.its[p - base.loops]? with
        | some its =>
          if base.loops ≤ p then pure (its.mapIdx fun q it => (some q, it)) else throw orphan
        | none => throw orphan
    let mut iters : Array Iteration := #[]
    let mut exits : Array (Option ℕ) := #[]
    let mut run := 0
    for (q, it) in parents do
      match Graph.marks cx.graph it.inside L.rows with
      | none => throw (.record index s!"loop {l.index} runs on a column of a loop it is not in")
      | some false => exits := exits.push none
      | some true =>
        for j in List.range (L.trip + 1) do
          iters := iters.push
            ⟨it.row + l.start + j * l.block, (l.index, run * (L.trip + 1) + j) :: it.inside, q⟩
        exits := exits.push (some (iters.size - 1))
        run := run + 1
    pure ⟨f.its.push iters, f.exits.push exits⟩

/-- Index among `table`'s loops of loop `k`'s parent, `none` at table top. -/
def parentOf (table : Graph.Table) (base : Base) (k : ℕ) : Option ℕ :=
  (table.loops[k]?).bind fun L => L.parent.map (· - base.loops)

/-- Scopes from `scope` out to table top, `scope` first, with `fuel` steps out. -/
def outward (table : Graph.Table) (base : Base) : ℕ → Option ℕ → List (Option ℕ)
  | _, none => [none]
  | 0, some k => [some k]
  | fuel + 1, some k => some k :: outward table base fuel (parentOf table base k)

/-- Parent read off the parents of `table`'s loops is the one `parentOf` finds. -/
theorem parents_join {parents : Array (Option ℕ)} {table : Graph.Table} {base : Base}
    (h : parents = table.loops.toArray.map fun L => L.parent.map (· - base.loops)) (k : ℕ) :
    (parents[k]?).join = parentOf table base k := by
  subst h
  rw [Array.getElem?_map, List.getElem?_toArray]
  unfold parentOf
  cases table.loops[k]? <;> rfl

/-- Walk out along the parents of `table`'s loops is the walk `outward` makes. -/
theorem outwardIn_eq {parents : Array (Option ℕ)} {table : Graph.Table} {base : Base}
    (h : parents = table.loops.toArray.map fun L => L.parent.map (· - base.loops)) (fuel : ℕ)
    (s : Option ℕ) : outwardIn parents fuel s = outward table base fuel s := by
  induction fuel generalizing s with
  | zero => cases s <;> rfl
  | succ fuel ih =>
    cases s with
    | none => rfl
    | some k => simp only [outwardIn, outward, parents_join h, ih]

/-- `meet` finds the scope searching the walks `outward` makes finds. -/
theorem Env.meet_eq (env : Env) (a b : Option ℕ) :
    env.meet a b = (outward env.table env.base env.table.loops.length a).find?
      (outward env.table env.base env.table.loops.length b).contains := by
  simp only [Env.meet, outwardIn_eq env.parents_eq]

end Heka.Check

namespace Heka.Sound

open Statement Hekate Heka.Check

section Unrolling

theorem foldl_push {α : Type} (f : ℕ → α) :
    ∀ (n : ℕ) (start : Array α),
      (List.range n).foldl (fun acc j => acc.push (f j)) start =
        start ++ ((List.range n).map f).toArray
  | 0, start => by simp
  | n + 1, start => by
    rw [List.range_succ, List.foldl_append, foldl_push f n start]
    simp only [List.foldl_cons, List.foldl_nil, List.map_append, List.map_cons, List.map_nil]
    rw [← List.append_toArray, ← Array.append_assoc]
    rfl

/-- A loop that pushes one element per index of a range: the elements in order after the
start. -/
theorem forIn_push {α : Type} {ε : Type} (f : ℕ → α) (n : ℕ) (start : Array α) :
    forIn (m := Except ε) (List.range n) start
        (fun j acc => Except.ok (ForInStep.yield (acc.push (f j)))) =
      .ok (start ++ ((List.range n).map f).toArray) := by
  rw [show (fun j acc => Except.ok (ForInStep.yield (acc.push (f j)))) =
      (fun j (acc : Array α) => (pure (ForInStep.yield (acc.push (f j))) : Except ε _)) from rfl,
    List.forIn_pure_yield_eq_foldl, foldl_push]
  rfl

/-- One run of a loop in a parent frame: its `trip` iterations and its exit, counted on from the
runs before it. -/
def runFrames (L : Graph.Loop) (l : Certificate.Loop) (run : ℕ) (q : Option ℕ) (it : Iteration) :
    List Iteration :=
  (List.range (L.trip + 1)).map fun j =>
    ⟨it.row + l.start + j * l.block, (l.index, run * (L.trip + 1) + j) :: it.inside, q⟩

theorem runFrames_length (L : Graph.Loop) (l : Certificate.Loop) (run : ℕ) (q : Option ℕ)
    (it : Iteration) : (runFrames L l run q it).length = L.trip + 1 := by
  simp [runFrames]

/-- A loop's iterations over its parent's frames, from `run` runs on: each frame its rows mark
runs it once; with, for each parent frame, the position of the last iteration of its run
there. -/
def unrollList (g : Graph) (L : Graph.Loop) (l : Certificate.Loop) :
    ℕ → List (Option ℕ × Iteration) → Option (List Iteration × List (Option ℕ))
  | _, [] => some ([], [])
  | run, (q, it) :: rest =>
    match Graph.marks g it.inside L.rows with
    | none => none
    | some false => (unrollList g L l run rest).map fun (is, es) => (is, none :: es)
    | some true => (unrollList g L l (run + 1) rest).map fun (is, es) =>
      (runFrames L l run q it ++ is, some (run * (L.trip + 1) + L.trip) :: es)

/-- A loop over parent frames whose body runs a loop once in each frame its rows mark, pushing
the run's iterations and the position of its exit, and a `none` exit in each frame they do not:
its result is `unrollList`'s after what it started from. -/
theorem unroll_forIn {g : Graph} {L : Graph.Loop} {l : Certificate.Loop} {ε : Type}
    {body : Option ℕ × Iteration → Array Iteration × Array (Option ℕ) × ℕ →
      Except ε (ForInStep (Array Iteration × Array (Option ℕ) × ℕ))}
    (hnone : ∀ q it s, Graph.marks g it.inside L.rows = none → ∀ s', body (q, it) s ≠ .ok s')
    (hfalse : ∀ q it iters exits run, Graph.marks g it.inside L.rows = some false →
      body (q, it) (iters, exits, run) = .ok (.yield (iters, exits.push none, run)))
    (htrue : ∀ q it iters exits run, Graph.marks g it.inside L.rows = some true →
      body (q, it) (iters, exits, run) = .ok (.yield (iters ++ (runFrames L l run q it).toArray,
        exits.push (some (iters.size + L.trip)), run + 1))) :
    ∀ (ps : List (Option ℕ × Iteration)) (iters : Array Iteration) (exits : Array (Option ℕ))
      (run : ℕ) (res : Array Iteration × Array (Option ℕ) × ℕ),
      iters.size = run * (L.trip + 1) → forIn ps (iters, exits, run) body = .ok res →
      ∃ is es, unrollList g L l run ps = some (is, es) ∧ res.1 = iters ++ is.toArray ∧
        res.2.1 = exits ++ es.toArray
  | [], iters, exits, run, res, _, h => by
    simp only [List.forIn_nil, pure, Except.pure, Except.ok.injEq] at h
    subst h
    exact ⟨[], [], rfl, by simp, by simp⟩
  | (q, it) :: ps, iters, exits, run, res, hsize, h => by
    rw [List.forIn_cons] at h
    cases hm : Graph.marks g it.inside L.rows with
    | none =>
      cases hb : body (q, it) (iters, exits, run) with
      | error e =>
        rw [hb] at h
        cases h
      | ok s' => exact absurd hb (hnone q it _ hm s')
    | some b =>
      cases b with
      | false =>
        rw [hfalse q it iters exits run hm] at h
        simp only [bind, Except.bind] at h
        obtain ⟨is, es, hu, h1, h2⟩ := unroll_forIn hnone hfalse htrue ps iters (exits.push none)
          run res hsize h
        refine ⟨is, none :: es, by simp [unrollList, hm, hu], h1, ?_⟩
        rw [h2]
        simp
      | true =>
        rw [htrue q it iters exits run hm] at h
        simp only [bind, Except.bind] at h
        obtain ⟨is, es, hu, h1, h2⟩ := unroll_forIn hnone hfalse htrue ps _ _ (run + 1) res
          (by simp [hsize, runFrames_length, Nat.succ_mul]) h
        refine ⟨runFrames L l run q it ++ is, some (run * (L.trip + 1) + L.trip) :: es,
          by simp [unrollList, hm, hu], ?_, ?_⟩
        · rw [h1]
          simp
        · rw [h2, hsize]
          simp

/-- Unrolling of a loop over parent frames where its
`rows` decide every frame gives its frames and exits. -/
theorem unroll_some {g : Graph} {L : Graph.Loop} {l : Certificate.Loop} :
    ∀ (run : ℕ) (ps : List (Option ℕ × Iteration)),
      (∀ x ∈ ps, Graph.marks g x.2.inside L.rows ≠ none) →
      ∃ is es, unrollList g L l run ps = some (is, es)
  | _, [], _ => ⟨[], [], rfl⟩
  | run, (q, it) :: ps, h => by
    simp only [unrollList]
    cases hm : Graph.marks g it.inside L.rows with
    | none => exact absurd hm (h _ List.mem_cons_self)
    | some v =>
      cases v with
      | false =>
        obtain ⟨is, es, hu⟩ := unroll_some run ps fun x hx => h x (List.mem_cons_of_mem _ hx)
        exact ⟨is, none :: es, by rw [hu]; rfl⟩
      | true =>
        obtain ⟨is, es, hu⟩ := unroll_some (run + 1) ps fun x hx =>
          h x (List.mem_cons_of_mem _ hx)
        exact ⟨runFrames L l run q it ++ is, some (run * (L.trip + 1) + L.trip) :: es,
          by rw [hu]; rfl⟩

/-- Loop over parent frames whose body runs a loop once in each frame its rows mark,
pushing the run's iterations and its exit's position, and a `none` exit in each frame they
do not: accepted where `unrollList` gives frames, with them after what it started from. -/
theorem forIn_unroll {g : Graph} {L : Graph.Loop} {l : Certificate.Loop} {ε : Type}
    {body : Option ℕ × Iteration → Array Iteration × Array (Option ℕ) × ℕ →
      Except ε (ForInStep (Array Iteration × Array (Option ℕ) × ℕ))}
    (hfalse : ∀ q it iters exits run, Graph.marks g it.inside L.rows = some false →
      body (q, it) (iters, exits, run) = .ok (.yield (iters, exits.push none, run)))
    (htrue : ∀ q it iters exits run, Graph.marks g it.inside L.rows = some true →
      body (q, it) (iters, exits, run) = .ok (.yield (iters ++ (runFrames L l run q it).toArray,
        exits.push (some (iters.size + L.trip)), run + 1))) :
    ∀ (ps : List (Option ℕ × Iteration)) (iters : Array Iteration) (exits : Array (Option ℕ))
      (run : ℕ) (is : List Iteration) (es : List (Option ℕ)),
      iters.size = run * (L.trip + 1) → unrollList g L l run ps = some (is, es) →
      forIn ps (iters, exits, run) body = .ok (iters ++ is.toArray, exits ++ es.toArray,
        run + (ps.filter fun x => Graph.marks g x.2.inside L.rows == some true).length)
  | [], iters, exits, run, is, es, _, h => by
    simp only [unrollList, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp [pure, Except.pure]
  | (q, it) :: ps, iters, exits, run, is, es, hsize, h => by
    simp only [unrollList] at h
    rw [List.forIn_cons]
    cases hm : Graph.marks g it.inside L.rows with
    | none => rw [hm] at h; cases h
    | some v =>
      cases v with
      | false =>
        rw [hm] at h
        simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h
        obtain ⟨⟨is', es'⟩, hu, rfl, rfl⟩ := h
        rw [hfalse q it iters exits run hm]
        simp only [bind, Except.bind]
        rw [forIn_unroll hfalse htrue ps iters (exits.push none) run is' es' hsize hu]
        simp [hm]
      | true =>
        rw [hm] at h
        simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h
        obtain ⟨⟨is', es'⟩, hu, rfl, rfl⟩ := h
        rw [htrue q it iters exits run hm]
        simp only [bind, Except.bind]
        rw [forIn_unroll hfalse htrue ps (iters ++ (runFrames L l run q it).toArray)
          (exits.push (some (iters.size + L.trip))) (run + 1) is' es'
          (by simp [hsize, runFrames_length, Nat.succ_mul]) hu, hsize]
        simp [hm]
        omega

/-- The runs before parent frame `i`: the frames before it the loop's rows mark. -/
def runsBefore (g : Graph) (L : Graph.Loop) (ps : List (Option ℕ × Iteration)) (i : ℕ) : ℕ :=
  ((ps.take i).filter fun x => Graph.marks g x.2.inside L.rows == some true).length

/-- The unrolling at each parent frame: its rows decide whether the loop runs there; where they
mark it, the run's exit and its iterations, at the positions the runs before it leave, counted
on from `run`; where they do not, no exit. -/
theorem unroll_at {g : Graph} {L : Graph.Loop} {l : Certificate.Loop} :
    ∀ {run : ℕ} {ps : List (Option ℕ × Iteration)} {is : List Iteration}
      {es : List (Option ℕ)}, unrollList g L l run ps = some (is, es) →
      es.length = ps.length ∧
      ∀ i (hi : i < ps.length),
        (Graph.marks g ps[i].2.inside L.rows = some true ∧
          es[i]? = some (some ((run + runsBefore g L ps i) * (L.trip + 1) + L.trip)) ∧
          ∀ j, j ≤ L.trip → is[runsBefore g L ps i * (L.trip + 1) + j]? =
            some ⟨ps[i].2.row + l.start + j * l.block,
              (l.index, (run + runsBefore g L ps i) * (L.trip + 1) + j) :: ps[i].2.inside,
              ps[i].1⟩) ∨
        (Graph.marks g ps[i].2.inside L.rows = some false ∧ es[i]? = some none)
  | run, [], is, es, h => by
    simp only [unrollList, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨rfl, fun i hi => absurd hi (by simp)⟩
  | run, (q, it) :: ps, is, es, h => by
    simp only [unrollList] at h
    cases hm : Graph.marks g it.inside L.rows with
    | none => rw [hm] at h; cases h
    | some b =>
      cases b with
      | false =>
        rw [hm] at h
        simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h
        obtain ⟨⟨is', es'⟩, hu, rfl, rfl⟩ := h
        obtain ⟨hlen, hat⟩ := unroll_at hu
        refine ⟨by simp [hlen], fun i hi => ?_⟩
        cases i with
        | zero => exact .inr ⟨hm, rfl⟩
        | succ i =>
          have hi' : i < ps.length := by simpa using hi
          have hrb : runsBefore g L ((q, it) :: ps) (i + 1) = runsBefore g L ps i := by
            simp [runsBefore, List.take_succ_cons, hm]
          rcases hat i hi' with ⟨hmi, he, his⟩ | ⟨hmi, he⟩
          · refine .inl ⟨by simpa using hmi, by simpa [hrb] using he, fun j hj => ?_⟩
            rw [hrb]
            simpa using his j hj
          · exact .inr ⟨by simpa using hmi, by simpa using he⟩
      | true =>
        rw [hm] at h
        simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h
        obtain ⟨⟨is', es'⟩, hu, rfl, rfl⟩ := h
        obtain ⟨hlen, hat⟩ := unroll_at hu
        refine ⟨by simp [hlen], fun i hi => ?_⟩
        cases i with
        | zero =>
          refine .inl ⟨hm, by simp [runsBefore], fun j hj => ?_⟩
          simp only [runsBefore, List.take_zero, List.filter_nil, List.length_nil, zero_mul,
            zero_add, add_zero, List.getElem_cons_zero]
          rw [List.getElem?_append_left (by simp [runFrames_length]; omega)]
          simp [runFrames, List.getElem?_map, List.getElem?_range (show j < L.trip + 1 by omega)]
        | succ i =>
          have hi' : i < ps.length := by simpa using hi
          have hrb : runsBefore g L ((q, it) :: ps) (i + 1) = runsBefore g L ps i + 1 := by
            simp [runsBefore, List.take_succ_cons, hm]
          rcases hat i hi' with ⟨hmi, he, his⟩ | ⟨hmi, he⟩
          · refine .inl ⟨by simpa using hmi, ?_, fun j hj => ?_⟩
            · rw [hrb]
              simpa [Nat.add_assoc, Nat.add_comm 1] using he
            · have hidx : (runsBefore g L ps i + 1) * (L.trip + 1) + j =
                  (runFrames L l run q it).length + (runsBefore g L ps i * (L.trip + 1) + j) := by
                rw [runFrames_length]
                ring
              rw [hrb, hidx, List.getElem?_append_right (Nat.le_add_right _ _),
                Nat.add_sub_cancel_left, his j hj]
              simp only [List.getElem_cons_succ]
              rw [show run + 1 + runsBefore g L ps i = run + (runsBefore g L ps i + 1) by omega]
          · exact .inr ⟨by simpa using hmi, by simpa using he⟩

/-- Each frame of an unrolling is the iteration of its position: its
index the position counted on from `run`, and where its run has not
reached its exit, the next frame its run's next iteration, one block
on. -/
theorem unroll_next {g : Graph} {L : Graph.Loop} {l : Certificate.Loop} :
    ∀ {run : ℕ} {ps : List (Option ℕ × Iteration)} {is : List Iteration}
      {es : List (Option ℕ)}, unrollList g L l run ps = some (is, es) →
      ∀ x it, is[x]? = some it →
        it.inside.head? = some (l.index, run * (L.trip + 1) + x) ∧
        (x % (L.trip + 1) < L.trip → is[x + 1]? =
          some ⟨it.row + l.block, (l.index, run * (L.trip + 1) + x + 1) :: it.inside.tail,
            it.parent⟩)
  | run, [], is, es, h => by
    simp only [unrollList, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    intro x it hx
    simp at hx
  | run, (q, it0) :: ps, is, es, h => by
    simp only [unrollList] at h
    cases hm : Graph.marks g it0.inside L.rows with
    | none => rw [hm] at h; cases h
    | some b =>
      cases b with
      | false =>
        rw [hm] at h
        simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h
        obtain ⟨⟨is', es'⟩, hu, rfl, rfl⟩ := h
        exact unroll_next hu
      | true =>
        rw [hm] at h
        simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h
        obtain ⟨⟨is', es'⟩, hu, rfl, rfl⟩ := h
        intro x it hx
        have hlen := runFrames_length L l run q it0
        by_cases hxl : x < L.trip + 1
        · rw [List.getElem?_append_left (by omega)] at hx
          simp only [runFrames, List.getElem?_map, List.getElem?_range hxl, Option.map_some,
            Option.some.injEq] at hx
          subst hx
          refine ⟨rfl, fun hc => ?_⟩
          rw [Nat.mod_eq_of_lt hxl] at hc
          rw [List.getElem?_append_left (by omega)]
          simp only [runFrames, List.getElem?_map,
            List.getElem?_range (show x + 1 < L.trip + 1 by omega), Option.map_some,
            Option.some.injEq, Iteration.mk.injEq, List.tail_cons, and_true]
          refine ⟨by ring, by simp; ring⟩
        · rw [List.getElem?_append_right (by omega), hlen] at hx
          obtain ⟨hhead, hnext⟩ := unroll_next hu (x - (L.trip + 1)) it hx
          refine ⟨by rw [hhead]; congr 2; rw [Nat.add_mul, one_mul]; omega, fun hc => ?_⟩
          rw [List.getElem?_append_right (by omega), hlen,
            show x + 1 - (L.trip + 1) = x - (L.trip + 1) + 1 by omega]
          have hc' : (x - (L.trip + 1)) % (L.trip + 1) < L.trip := by
            rwa [← Nat.mod_eq_sub_mod (by omega)]
          rw [hnext hc']
          have hidx : (run + 1) * (L.trip + 1) + (x - (L.trip + 1)) + 1 =
              run * (L.trip + 1) + x + 1 := by
            rw [Nat.add_mul, one_mul]
            omega
          rw [hidx]

end Unrolling

section Frames

/-- `iterations` step by step: the frames after each loop, the loop's the unrolling of it over its
parent's frames, the block alone at table top, an earlier loop's frames otherwise. -/
theorem iterations_step {cx : Context} {index : ℕ} {table : Graph.Table} {base : Base}
    {b : Certificate.Body} {frames : Frames} (h : iterations cx index table base b = .ok frames) :
    ∃ ss : List Frames, ss.length = (table.loops.zip b.loops).length + 1 ∧
      ss[0]? = some ⟨#[], #[]⟩ ∧ ss[(table.loops.zip b.loops).length]? = some frames ∧
      ∀ i (hi : i < (table.loops.zip b.loops).length), ∃ s s' parents is es,
        ss[i]? = some s ∧ ss[i + 1]? = some s' ∧
        ((table.loops.zip b.loops)[i].1.parent = none → parents = [(none, .top)]) ∧
        (∀ p, (table.loops.zip b.loops)[i].1.parent = some p → base.loops ≤ p ∧
          p - base.loops < s.its.size ∧
          parents = (s.its[p - base.loops]!).toList.mapIdx fun q it => (some q, it)) ∧
        unrollList cx.graph (table.loops.zip b.loops)[i].1 (table.loops.zip b.loops)[i].2 0
          parents = some (is, es) ∧
        s' = ⟨s.its.push is.toArray, s.exits.push es.toArray⟩ := by
  unfold iterations at h
  obtain ⟨ss, hlen', h0, hN, hstep⟩ := foldlM_states h
  refine ⟨ss, hlen', h0, hN, fun i hi => ?_⟩
  obtain ⟨s, s', h1, h2, hf⟩ := hstep i hi
  simp only at hf
  split at hf
  · rename_i hpar
    simp only [pure, Except.pure, bind, Except.bind] at hf
    split at hf
    · cases hf
    · rename_i res hres
      simp only [Except.ok.injEq] at hf
      rw [← Array.forIn_toList] at hres
      obtain ⟨is, es, hu, hr1, hr2⟩ := unroll_forIn (g := cx.graph)
        (L := (table.loops.zip b.loops)[i].1) (l := (table.loops.zip b.loops)[i].2)
        (by
          intro q it s hm s' hb
          simp only [hm, throw, throwThe, MonadExceptOf.throw] at hb
          cases hb)
        (by
          intro q it iters exits run hm
          simp only [hm])
        (by
          intro q it iters exits run hm
          simp only [hm]
          rw [forIn_push]
          simp [runFrames])
        _ #[] #[] 0 res (by simp) hres
      refine ⟨s, s', [(none, .top)], is, es, h1, h2, fun _ => rfl,
        (fun p hp => by rw [hpar] at hp; cases hp), by simpa using hu, ?_⟩
      rw [← hf, hr1, hr2]
      simp
  · rename_i p hpar
    split at hf
    · rename_i its hits
      split at hf
      · rename_i hle
        simp only [pure, Except.pure, bind, Except.bind] at hf
        split at hf
        · cases hf
        · rename_i res hres
          simp only [Except.ok.injEq] at hf
          rw [← Array.forIn_toList] at hres
          obtain ⟨is, es, hu, hr1, hr2⟩ := unroll_forIn (g := cx.graph)
            (L := (table.loops.zip b.loops)[i].1) (l := (table.loops.zip b.loops)[i].2)
            (by
              intro q it s hm s' hb
              simp only [hm, throw, throwThe, MonadExceptOf.throw] at hb
              cases hb)
            (by
              intro q it iters exits run hm
              simp only [hm])
            (by
              intro q it iters exits run hm
              simp only [hm]
              rw [forIn_push]
              simp [runFrames])
            _ #[] #[] 0 res (by simp) hres
          have hlt : p - base.loops < s.its.size := (Array.getElem?_eq_some_iff.mp hits).1
          have hget : s.its[p - base.loops]! = its := by simp [getElem!_def, hits]
          refine ⟨s, s', (its.mapIdx fun q it => (some q, it)).toList, is, es, h1, h2,
            (fun hp => by rw [hpar] at hp; cases hp), (fun p' hp' => ?_), by simpa using hu, ?_⟩
          · rw [hpar, Option.some.injEq] at hp'
            subst hp'
            refine ⟨hle, hlt, ?_⟩
            rw [hget, Array.toList_mapIdx]
          · rw [← hf, hr1, hr2]
            simp
      · cases hf
    · cases hf

/-- `iterations` accepted: one entry of frames and exits per loop, each loop's the unrolling of
it over its parent's frames, the block alone at table top, an earlier loop's frames
otherwise. -/
theorem iterations_frames {cx : Context} {index : ℕ} {table : Graph.Table} {base : Base}
    {b : Certificate.Body} {frames : Frames} (h : iterations cx index table base b = .ok frames)
    (hlen : b.loops.length = table.loops.length) :
    frames.its.size = table.loops.length ∧ frames.exits.size = table.loops.length ∧
    ∀ lk (hlk : lk < table.loops.length), ∃ parents is es,
      (table.loops[lk].parent = none → parents = [(none, .top)]) ∧
      (∀ p, table.loops[lk].parent = some p → base.loops ≤ p ∧ p - base.loops < lk ∧
        parents = (frames.its[p - base.loops]!).toList.mapIdx fun q it => (some q, it)) ∧
      unrollList cx.graph table.loops[lk] (b.loops[lk]'(hlen ▸ hlk)) 0 parents =
        some (is, es) ∧
      frames.its[lk]! = is.toArray ∧ frames.exits[lk]! = es.toArray := by
  obtain ⟨ss, hss, h0, hN, step⟩ := iterations_step h
  have hz : (table.loops.zip b.loops).length = table.loops.length := by simp [hlen]
  have sizes : ∀ i, i ≤ table.loops.length → ∃ s, ss[i]? = some s ∧ s.its.size = i ∧
      s.exits.size = i := by
    intro i hi
    induction i with
    | zero => exact ⟨_, h0, rfl, rfl⟩
    | succ i ih =>
      obtain ⟨s, hs, h1, h2⟩ := ih (by omega)
      obtain ⟨s0, s', _, _, _, hs0, hs', -, -, -, rfl⟩ := step i (by omega)
      rw [hs] at hs0
      cases hs0
      exact ⟨_, hs', by simp [h1], by simp [h2]⟩
  have stable : ∀ i, i ≤ table.loops.length → ∀ s, ss[i]? = some s → ∀ j, j < i →
      ∃ sj, ss[j + 1]? = some sj ∧ s.its[j]! = sj.its[j]! ∧ s.exits[j]! = sj.exits[j]! := by
    intro i hi
    induction i with
    | zero => intro s _ j hj; omega
    | succ i ih =>
      intro s hs j hj
      obtain ⟨s0, s', _, _, _, hs0, hs', -, -, -, rfl⟩ := step i (by omega)
      rw [hs] at hs'
      cases hs'
      obtain ⟨si, hsi, hsize, hesize⟩ := sizes i (by omega)
      rw [hsi] at hs0
      cases hs0
      rcases Nat.lt_or_ge j i with hji | hji
      · obtain ⟨sj, hsj, e1, e2⟩ := ih (by omega) _ hsi j hji
        refine ⟨sj, hsj, ?_, ?_⟩
        · rw [← e1]
          simp [getElem!_def, Array.getElem?_push, hsize, Nat.ne_of_lt hji]
        · rw [← e2]
          simp [getElem!_def, Array.getElem?_push, hesize, Nat.ne_of_lt hji]
      · obtain rfl : j = i := by omega
        exact ⟨_, hs, rfl, rfl⟩
  obtain ⟨sN, hsN, hNsize, hNe⟩ := sizes table.loops.length le_rfl
  rw [hz] at hN
  rw [hN] at hsN
  cases hsN
  refine ⟨hNsize, hNe, fun lk hlk => ?_⟩
  obtain ⟨s, s', parents, is, es, hs, hs', hnone, hsome, hu, rfl⟩ := step lk (by omega)
  obtain ⟨sl, hsl, e1, e2⟩ := stable table.loops.length le_rfl _ hN lk hlk
  rw [hs'] at hsl
  cases hsl
  obtain ⟨sk, hsk, hksize, hkesize⟩ := sizes lk (by omega)
  rw [hs] at hsk
  cases hsk
  simp only [List.getElem_zip] at hnone hsome hu
  refine ⟨parents, is, es, hnone, fun p hp => ?_, hu, ?_, ?_⟩
  · obtain ⟨hle, hlt, hpar⟩ := hsome p hp
    refine ⟨hle, by omega, ?_⟩
    obtain ⟨sp, hsp, ep, -⟩ := stable table.loops.length le_rfl _ hN (p - base.loops)
      (by omega)
    obtain ⟨sp', hsp', ep', -⟩ := stable lk (by omega) _ hs (p - base.loops) (by omega)
    rw [hsp] at hsp'
    cases hsp'
    rw [hpar, ep, ← ep']
  · rw [e1, getElem!_def, Array.getElem?_push]
    simp [hksize]
  · rw [e2, getElem!_def, Array.getElem?_push]
    simp [hkesize]

end Frames

end Heka.Sound
