-- SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
-- SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
-- SPDX-License-Identifier: MIT OR Apache-2.0

module

public import Heka.Sound.Frames

/-!
# Run counters

Every column, stream and row mark G's run reads must be the one the checker read, and for that the
frames must stand each loop iteration where G's run stands it. G's `runLoop` counts each loop's
runs in the run's `runs`, and stands its iterations at `run * (trip + 1) + i`. The frames count a
loop's runs before a frame of its parent (`runsAt`), from the schedule's `runsBefore` over the
parent frames `iterations` takes (`parentsOf`). `frames_at` reads `iterations` at a parent frame.
Where the loop's rows mark that frame, the run's iterations stand from `runsAt` runs on, with the
exit the last of them. Where they do not, the loop has no exit there.

A loop deeper down counts its runs before the first frame of its parent's run inside the frame
above, and the count climbs this way up to the scope a block runs in (`firstFrames`). Down a loop's
chain from a frame of its parent's parent, the count is the descent through the parent's first
frame there (`firstFrames_down`). This is the step the run takes into each loop it reaches, and the
loop proofs match G's counters to the frames through it.
-/

@[expose] public section

namespace Heka.Sound

open Statement Hekate Heka.Check

variable {env : Env}

/-- The parent frames of loop `e` as `iterations` takes them: the block alone at table top, its
parent's frames otherwise, each with its position. -/
def parentsOf (env : Env) (e : ℕ) : List (Option ℕ × Iteration) :=
  match parentOf env.table env.base e with
  | none => [(none, .top)]
  | some p =>
    ((env.frames.its[p]?).map fun its => its.toList.mapIdx fun q it => (some q, it)).getD []

/-- The runs of loop `e` before frame `q` of its parent. -/
def runsAt (env : Env) (e q : ℕ) : ℕ :=
  match env.table.loops[e]? with
  | some L => runsBefore env.cx.graph L (parentsOf env e) q
  | none => 0

/-- The step down from a frame of a loop's parent to the first frame of its run there. -/
def firstOf (env : Env) (pos : ℕ) : Option ℕ → ℕ
  | some k => (((env.table.loops[k]?).map (·.trip)).getD 0 + 1) * runsAt env k pos
  | none => pos

/-- The frame of loop `d`'s parent in which `d`'s frames inside frame `q` of scope `sc` start:
`q` where `sc` is `d`'s parent, else the first frame of the parent's run inside the frame above,
down `d`'s chain from `sc`. -/
def firstFrames (env : Env) (sc : Option ℕ) (q d : ℕ) : ℕ :=
  ((((outward env.table env.base env.table.loops.length (some d)).takeWhile (· != sc)).drop 1)
    ).reverse.foldl (firstOf env) q

theorem firstFrames_child (hE : Earlier env.table env.base) {d : ℕ}
    (hd : d < env.table.loops.length) (q : ℕ) :
    firstFrames env (parentOf env.table env.base d) q d = q := by
  unfold firstFrames
  rw [outward_some hE hd]
  have hne : (some d != parentOf env.table env.base d) = true := by
    simp only [bne_iff_ne, ne_eq]
    intro h
    have := hE d d h.symm
    omega
  obtain ⟨tl, htl⟩ := outward_head (table := env.table) (base := env.base)
    env.table.loops.length (parentOf env.table env.base d)
  rw [htl]
  simp [hne]

/-- Down `d`'s chain from frame `q` of the parent of `e`, a loop on the chain: from `e`'s first
frame in `q` on. -/
theorem firstFrames_down (hE : Earlier env.table env.base) {e d : ℕ}
    (he : e < env.table.loops.length) (hd : d < env.table.loops.length) (hde : d ≠ e)
    (hmem : some e ∈ outward env.table env.base env.table.loops.length (some d)) (q : ℕ) :
    firstFrames env (parentOf env.table env.base e) q d =
      firstFrames env (some e) (firstOf env q (some e)) d := by
  obtain ⟨pre, hD, hpre⟩ := mem_outward hE d hd hmem
  have hsc : ∀ y ∈ pre, (y != parentOf env.table env.base e) = true := by
    intro y hy
    obtain ⟨j, rfl, hj⟩ := hpre y hy
    simp only [bne_iff_ne, ne_eq]
    intro h
    have := hE e j h.symm
    omega
  have hee : ∀ y ∈ pre, (y != some e) = true := by
    intro y hy
    obtain ⟨j, rfl, hj⟩ := hpre y hy
    simp only [bne_iff_ne, ne_eq, Option.some.injEq]
    omega
  have hpe : (some e != parentOf env.table env.base e) = true := by
    simp only [bne_iff_ne, ne_eq]
    intro h
    have := hE e e h.symm
    omega
  obtain ⟨tl, htl⟩ := outward_head (table := env.table) (base := env.base)
    env.table.loops.length (parentOf env.table env.base e)
  have hchain : outward env.table env.base env.table.loops.length (some d) =
      pre ++ some e :: parentOf env.table env.base e :: tl := by
    rw [hD, outward_some hE he, htl]
  obtain ⟨tl', htl'⟩ := outward_head (table := env.table) (base := env.base)
    env.table.loops.length (some d)
  have hpre_ne : pre ≠ [] := by
    rintro rfl
    rw [List.nil_append, outward_some hE he] at hD
    rw [htl'] at hD
    simp only [List.cons.injEq, Option.some.injEq] at hD
    exact hde hD.1
  obtain ⟨y, pre', rfl⟩ := List.exists_cons_of_ne_nil hpre_ne
  unfold firstFrames
  rw [hchain, List.takeWhile_append_of_pos hsc, List.takeWhile_append_of_pos hee]
  simp [hpe]

/-- A loop has run once more after a parent frame its rows mark. -/
theorem runsBefore_succ {g : Graph} {L : Graph.Loop} {ps : List (Option ℕ × Iteration)} {q : ℕ}
    (hq : q < ps.length) :
    runsBefore g L ps (q + 1) = runsBefore g L ps q +
      if Graph.marks g ps[q].2.inside L.rows = some true then 1 else 0 := by
  unfold runsBefore
  rw [List.take_add_one, List.getElem?_eq_getElem hq]
  simp only [Option.toList_some, List.filter_append, List.length_append]
  congr 1
  by_cases hm : Graph.marks g ps[q].2.inside L.rows = some true
  · simp [List.filter, hm]
  · have hf : (Graph.marks g ps[q].2.inside L.rows == some true) = false := by simpa using hm
    simp [List.filter, hm, hf]

/-- The frames of loop `e` at frame `q` of its parent, as `iterations` unrolls them: where its rows
mark the frame, its run there from the runs before, its exit the last; where they do not, no
exit. -/
theorem frames_at {cx : Context} {index : ℕ} {table : Graph.Table} {base : Base}
    {b : Certificate.Body} {frames : Frames} (hi : iterations cx index table base b = .ok frames)
    (hlen : b.loops.length = table.loops.length) {e : ℕ} (he : e < table.loops.length) {q : ℕ}
    (hq : q < (parentsOf (Env.of cx index table base b frames) e).length) :
    let env := Env.of cx index table base b frames
    let ps := parentsOf env e
    let L := table.loops[e]
    let l := b.loops[e]'(hlen ▸ he)
    (Graph.marks cx.graph ps[q].2.inside L.rows = some true ∧
      (frames.exits[e]?).bind (·[q]?) = some (some (runsAt env e q * (L.trip + 1) + L.trip)) ∧
      ∀ j, j ≤ L.trip → (frames.its[e]?).bind (·[runsAt env e q * (L.trip + 1) + j]?) =
        some ⟨ps[q].2.row + l.start + j * l.block,
          (l.index, runsAt env e q * (L.trip + 1) + j) :: ps[q].2.inside, ps[q].1⟩) ∨
    (Graph.marks cx.graph ps[q].2.inside L.rows = some false ∧
      (frames.exits[e]?).bind (·[q]?) = some none) := by
  intro env ps L l
  obtain ⟨hits, hexits, hall⟩ := iterations_frames hi hlen
  obtain ⟨parents, is, es, hnone, hsome, hun, his, hes⟩ := hall e he
  have hps : ps = parents := by
    show parentsOf (Env.of cx index table base b frames) e = parents
    unfold parentsOf parentOf
    simp only [Env.of, List.getElem?_eq_getElem he, Option.bind_some]
    cases hp : table.loops[e].parent with
    | none => exact (hnone hp).symm
    | some g =>
      obtain ⟨-, hge, hpar⟩ := hsome g hp
      simp only [Option.map_some]
      rw [hpar, Array.getElem?_eq_getElem (by omega)]
      simp [getElem!_pos frames.its (g - base.loops) (by omega)]
  have hrun : ∀ q, runsAt env e q = runsBefore cx.graph L parents q := by
    intro q
    show runsAt (Env.of cx index table base b frames) e q = _
    unfold runsAt
    simp only [Env.of, List.getElem?_eq_getElem he]
    rw [← hps]
    rfl
  have hq' : q < parents.length := hps ▸ hq
  obtain ⟨hlen', hat⟩ := unroll_at hun
  have hexit : (frames.exits[e]?).bind (·[q]?) = es[q]? := by
    rw [Array.getElem?_eq_getElem (by omega), Option.bind_some,
      ← getElem!_pos frames.exits e (by omega), hes, List.getElem?_toArray]
  have hit : ∀ x : ℕ, (frames.its[e]?).bind (·[x]?) = is[x]? := by
    intro x
    rw [Array.getElem?_eq_getElem (by omega), Option.bind_some,
      ← getElem!_pos frames.its e (by omega), his, List.getElem?_toArray]
  subst hps
  rcases hat q hq' with ⟨hm, hes', his'⟩ | ⟨hm, hes'⟩
  · refine .inl ⟨hm, ?_, fun j hj => ?_⟩
    · rw [hexit, hes', hrun, Nat.zero_add]
    · rw [hit, hrun, his' j hj, Nat.zero_add]
  · exact .inr ⟨hm, by rw [hexit, hes']⟩

/-- `iterations` accepted: a frame of a loop before its run's exit is
followed by its run's next iteration, one block on, its counter one
more, in the same frame of the loop's parent. -/
theorem at_next {cx : Context} {index : ℕ} {table : Graph.Table} {base : Base}
    {b : Certificate.Body} {frames : Frames} (hi : iterations cx index table base b = .ok frames)
    (hlen : b.loops.length = table.loops.length) {e : ℕ} (he : e < table.loops.length) {p : ℕ}
    {it : Iteration} (hit : frames.at (some e) p = some it)
    (hc : it.counter table.loops[e] < table.loops[e].trip) :
    ∃ it', frames.at (some e) (p + 1) = some it' ∧
      it'.row = it.row + (b.loops[e]'(hlen ▸ he)).block ∧ it'.parent = it.parent ∧
      it'.counter table.loops[e] = it.counter table.loops[e] + 1 := by
  obtain ⟨hits, -, hall⟩ := iterations_frames hi hlen
  obtain ⟨parents, is, es, -, -, hun, his, -⟩ := hall e he
  have hat : ∀ x, frames.at (some e) x = is[x]? := by
    intro x
    simp only [Frames.at]
    rw [Array.getElem?_eq_getElem (by omega), Option.bind_some,
      ← getElem!_pos frames.its e (by omega), his, List.getElem?_toArray]
  rw [hat] at hit
  obtain ⟨hhead, hnext⟩ := unroll_next hun p it hit
  have hidx : it.index = p := by
    simp only [Iteration.index, hhead, Option.map_some, Option.getD_some, Nat.zero_mul,
      Nat.zero_add]
  have hcp : p % (table.loops[e].trip + 1) < table.loops[e].trip := by
    simpa [Iteration.counter, hidx] using hc
  refine ⟨⟨it.row + (b.loops[e]'(hlen ▸ he)).block,
    ((b.loops[e]'(hlen ▸ he)).index, 0 * (table.loops[e].trip + 1) + p + 1) :: it.inside.tail,
    it.parent⟩, by rw [hat]; exact hnext hcp, rfl, rfl, ?_⟩
  simp only [Iteration.counter, Iteration.index, List.head?_cons, Option.map_some,
    Option.getD_some, Nat.zero_mul, Nat.zero_add, hhead]
  rw [Nat.add_mod, Nat.mod_eq_of_lt (show 1 < table.loops[e].trip + 1 by omega)]
  have : p % (table.loops[e].trip + 1) + 1 < table.loops[e].trip + 1 := by omega
  rw [Nat.mod_eq_of_lt this]

end Heka.Sound
