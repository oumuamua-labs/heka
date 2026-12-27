-- SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
-- SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
-- SPDX-License-Identifier: MIT OR Apache-2.0

module

public import Heka.Sound.Frames
public import Heka.Sound.Unrolled
public import Heka.Sound.Passes.Live
public import Heka.Sound.Schedule

/-!
# Where a live node is read

The callee of a `:pair` call must hold each argument in the input G's run reads it from.
C may keep that input in its own cells and tie it by a seed root to the state the input
starts, and the root holds only on the opening row of the state's loop. We therefore
show that such an input is read on the opening row and nowhere else. The class sweep
gives this, because it marks a class of a node live only where something reads the node.

The sweep keeps one invariant through both of its loops (`classLiveness_sourced`). Every class
it marks is one that a seed read, or a read of a class it marked, reaches (`ClassSourced`),
and each mark adds only the classes the read reaches (`marks_new`, `marks_work`). The sweep
knows three kinds of read. A seed reads an operand of an effect or a call, a node the checker
refuses, a result, or an input a table function keys in its `args` answer (`seedReads_node`).
A node's step reads its operands. A loop state reads its start on its run's opening
row, and in each later iteration the value its loop's path passes (`classReads_node`).

`readers` counts the operands of all these reads, and a node it counts once has
exactly one reader (`readers_one`). The table's top has one class, its one frame,
and a state reads its start on its run's first pass (`stepReads_start`). Together
these show that a live input of a `:pair` table function that only its state's
start reads is live in frame 0 alone (`classLiveness_pair_input`), read there on
the opening row alone, where the state is live and the seed root holds.
-/

@[expose] public section

namespace Heka.Sound

open Statement Hekate Heka.Check

variable {cutBound : ℕ}

theorem mark_mono {s : Sweep} {k p k' q' : ℕ} (h : isLive s.live k' q' = true) :
    isLive (s.mark k p).live k' q' = true := by
  unfold Sweep.mark
  split
  · rename_i hc
    rw [Bool.and_eq_true] at hc
    show isLive (s.live.set k p) k' q' = true
    rw [isLive_set hc.1, h, Bool.true_or]
  · exact h

theorem mark_new {s : Sweep} {k p k' q' : ℕ} (h : isLive (s.mark k p).live k' q' = true) :
    isLive s.live k' q' = true ∨ (k' = k ∧ q' = p) := by
  unfold Sweep.mark at h
  split at h
  · rename_i hc
    rw [Bool.and_eq_true] at hc
    change isLive (s.live.set k p) k' q' = true at h
    rw [isLive_set hc.1, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, beq_iff_eq] at h
    exact h
  · exact .inl h

theorem mark_work {s : Sweep} {k p : ℕ} :
    ∀ x ∈ (s.mark k p).work, x ∈ s.work ∨
      (x = (k, p) ∧ isLive (s.mark k p).live k p = true) := by
  intro x hx
  unfold Sweep.mark at hx ⊢
  split at hx
  · rename_i hc
    rcases List.mem_cons.mp hx with rfl | hx
    · refine .inr ⟨rfl, ?_⟩
      simp only [hc, ↓reduceIte]
      rw [Bool.and_eq_true] at hc
      rw [isLive_set hc.1]
      simp
    · exact .inl hx
  · exact .inl hx

/-- A loop whose every step keeps an invariant, stopping or not, keeps it. -/
theorem forIn_inv {α σ ε : Type} {f : α → σ → Except ε (ForInStep σ)} (P : σ → Prop) :
    ∀ (l : List α) (init res : σ), P init →
      (∀ a ∈ l, ∀ s r, P s → f a s = .ok r → P r.value) → forIn l init f = .ok res → P res
  | [], init, res, h, _, hr => by
    simp only [List.forIn_nil, pure, Except.pure, Except.ok.injEq] at hr
    subst hr
    exact h
  | a :: l, init, res, h, hf, hr => by
    rw [List.forIn_cons] at hr
    obtain ⟨r, hr1, hr2⟩ := bind_ok.mp hr
    have hP := hf a List.mem_cons_self init r h hr1
    cases r with
    | done b =>
      simp only [pure, Except.pure, Except.ok.injEq] at hr2
      subst hr2
      exact hP
    | yield b =>
      exact forIn_inv P l b res hP (fun a' ha' => hf a' (List.mem_cons_of_mem _ ha')) hr2

/-- A loop at table top whose run has an exit runs once: the exit is its trip, and the run's first
iteration is a frame. -/
theorem top_loop_exit {cx : Context} {index : ℕ} {table : Graph.Table} {base : Base}
    {b : Certificate.Body} {frames : Frames} (hi : iterations cx index table base b = .ok frames)
    (hlen : b.loops.length = table.loops.length) {e : ℕ} {L : Graph.Loop}
    (hL : table.loops[e]? = some L) (hpar : L.parent = none) {exit : ℕ}
    (hexit : frames.exitAt e 0 = some exit) :
    exit = L.trip ∧ ∃ it, frames.at (some e) 0 = some it := by
  obtain ⟨hits, hexs, hall⟩ := iterations_frames hi hlen
  obtain ⟨he, rfl⟩ := List.getElem?_eq_some_iff.mp hL
  obtain ⟨parents, is, es, hnone, -, hun, his, hes⟩ := hall e he
  rw [hnone hpar] at hun
  have hat : frames.at (some e) 0 = is[0]? := by
    simp only [Frames.at]
    rw [Array.getElem?_eq_getElem (by omega), Option.bind_some,
      ← getElem!_pos frames.its e (by omega), his, List.getElem?_toArray]
  have hex : (frames.exits[e]?).bind (·[0]?) = es[0]? := by
    rw [Array.getElem?_eq_getElem (by omega), Option.bind_some,
      ← getElem!_pos frames.exits e (by omega), hes, List.getElem?_toArray]
  unfold Frames.exitAt at hexit
  rw [hex] at hexit
  rw [hat]
  simp only [unrollList] at hun
  cases hm : Graph.marks cx.graph Iteration.top.inside table.loops[e].rows with
  | none =>
    rw [hm] at hun
    cases hun
  | some m =>
    cases m with
    | false =>
      simp only [hm, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hun
      obtain ⟨-, rfl⟩ := hun
      simp at hexit
    | true =>
      simp only [hm, Option.map_some, Option.some.injEq, Prod.mk.injEq, List.append_nil] at hun
      obtain ⟨rfl, rfl⟩ := hun
      refine ⟨by simpa using hexit.symm, ?_⟩
      simp [runFrames]

theorem count_pos {a : ℕ} {as : List Graph.Arg} (h : Graph.Arg.node a ∈ as) :
    1 ≤ (as.filter (isNode a)).length :=
  List.length_pos_of_mem (List.mem_filter.mpr ⟨h, by simp [isNode]⟩)

theorem count_two {a : ℕ} : ∀ {as : List Graph.Arg} {i j : ℕ}, i ≠ j →
    as[i]? = some (.node a) → as[j]? = some (.node a) → 2 ≤ (as.filter (isNode a)).length
  | [], _, _, _, hi, _ => by simp at hi
  | x :: as, 0, 0, hij, _, _ => absurd rfl hij
  | x :: as, 0, j + 1, _, hi, hj => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
    subst hi
    simp only [List.getElem?_cons_succ] at hj
    have := count_pos (List.mem_of_getElem? hj)
    simp only [List.filter_cons, isNode, beq_self_eq_true, ↓reduceIte, List.length_cons]
    omega
  | x :: as, i + 1, 0, _, hi, hj => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hj
    subst hj
    simp only [List.getElem?_cons_succ] at hi
    have := count_pos (List.mem_of_getElem? hi)
    simp only [List.filter_cons, isNode, beq_self_eq_true, ↓reduceIte, List.length_cons]
    omega
  | x :: as, i + 1, j + 1, hij, hi, hj => by
    have := count_two (as := as) (by omega) hi hj
    simp only [List.filter_cons]
    split <;> (try simp only [List.length_cons]) <;> omega

theorem sum_one {xs : List ℕ} {i : ℕ} (hi : i < xs.length) : xs[i] ≤ xs.sum :=
  List.le_sum_of_mem (List.getElem_mem hi)

theorem sum_two : ∀ {xs : List ℕ} {i j : ℕ}, i ≠ j → (hi : i < xs.length) →
    (hj : j < xs.length) → xs[i] + xs[j] ≤ xs.sum
  | [], _, _, _, hi, _ => absurd hi (Nat.not_lt_zero _)
  | x :: xs, 0, 0, hij, _, _ => absurd rfl hij
  | x :: xs, 0, j + 1, _, _, hj => by
    simp only [List.getElem_cons_zero, List.getElem_cons_succ, List.sum_cons]
    have := sum_one (xs := xs) (i := j) (by simpa using hj)
    omega
  | x :: xs, i + 1, 0, _, hi, _ => by
    simp only [List.getElem_cons_zero, List.getElem_cons_succ, List.sum_cons]
    have := sum_one (xs := xs) (i := i) (by simpa using hi)
    omega
  | x :: xs, i + 1, j + 1, hij, hi, hj => by
    simp only [List.getElem_cons_succ, List.sum_cons]
    have := sum_two (xs := xs) (i := i) (j := j) (by omega) (by simpa using hi)
      (by simpa using hj)
    omega

/-- A node that `readers` counts once and that the start of state `si` of loop `l` reads has no
other reader. No operand, effect, call, path or result reads it, and no other state starts at it. -/
theorem readers_one {table : Graph.Table} {a : ℕ} (h1 : readers table a = 1) {l : ℕ}
    {L : Graph.Loop} (hL : table.loops[l]? = some L) {si : ℕ} (hsi : si < L.states.length)
    (hstart : L.states[si].start = .node a) :
    (∀ n ∈ table.nodes, Graph.Arg.node a ∉ n.args) ∧
    (∀ e ∈ table.effects, Graph.Arg.node a ∉ e.args) ∧
    (∀ c ∈ table.calls, Graph.Arg.node a ∉ c.args) ∧
    Graph.Arg.node a ∉ table.results ∧
    (∀ L' ∈ table.loops, ∀ path ∈ L'.paths, Graph.Arg.node a ∉ path.next) ∧
    (∀ l' L' si', table.loops[l']? = some L' → (hsi' : si' < L'.states.length) →
      L'.states[si'].start = .node a → l' = l ∧ si' = si) := by
  unfold readers at h1
  simp only at h1
  obtain ⟨hl, rfl⟩ := List.getElem?_eq_some_iff.mp hL
  let term (L : Graph.Loop) : ℕ := ((L.states.map (·.start)).filter (isNode a)).length +
    (L.paths.map fun p => (p.next.filter (isNode a)).length).sum
  have hD : ((table.loops.map term).sum) ≥ term table.loops[l] := by
    have := sum_one (xs := table.loops.map term) (i := l) (by simpa using hl)
    simpa using this
  have hs : 1 ≤ ((table.loops[l].states.map (·.start)).filter (isNode a)).length :=
    count_pos (List.mem_map.mpr ⟨_, List.getElem_mem hsi, hstart⟩)
  have hterm : 1 ≤ term table.loops[l] := by
    show 1 ≤ _ + _
    omega
  have hDsum : (table.loops.map fun L => ((L.states.map (·.start)).filter (isNode a)).length +
      (L.paths.map fun p => (p.next.filter (isNode a)).length).sum).sum =
      (table.loops.map term).sum := rfl
  rw [hDsum] at h1
  refine ⟨fun n hn ha => ?_, fun e he ha => ?_, fun c hc ha => ?_, fun ha => ?_,
    fun L' hL' path hpath ha => ?_, fun l' L' si' hL' hsi' hst' => ?_⟩
  · have := List.le_sum_of_mem (List.mem_map.mpr ⟨n, hn, rfl⟩ :
      (n.args.filter (isNode a)).length ∈
        table.nodes.map fun n => (n.args.filter (isNode a)).length)
    have := count_pos ha
    omega
  · have := List.le_sum_of_mem (List.mem_map.mpr ⟨e, he, rfl⟩ :
      (e.args.filter (isNode a)).length ∈
        table.effects.map fun e => (e.args.filter (isNode a)).length)
    have := count_pos ha
    omega
  · have := List.le_sum_of_mem (List.mem_map.mpr ⟨c, hc, rfl⟩ :
      (c.args.filter (isNode a)).length ∈
        table.calls.map fun c => (c.args.filter (isNode a)).length)
    have := count_pos ha
    omega
  · have := count_pos ha
    omega
  · obtain ⟨l', hl', rfl⟩ := List.getElem_of_mem hL'
    have hp : 1 ≤ (table.loops[l'].paths.map fun p => (p.next.filter (isNode a)).length).sum :=
      le_trans (count_pos ha) (List.le_sum_of_mem (List.mem_map.mpr ⟨path, hpath, rfl⟩))
    by_cases hll : l' = l
    · subst hll
      have : 2 ≤ term table.loops[l'] := by
        show 2 ≤ _ + _
        omega
      omega
    · have h2 := sum_two (xs := table.loops.map term) (i := l) (j := l') (Ne.symm hll)
        (by simpa using hl) (by simpa using hl')
      have : 1 ≤ term table.loops[l'] := by
        show 1 ≤ _ + _
        omega
      simp only [List.getElem_map] at h2
      omega
  · obtain ⟨hl', rfl⟩ := List.getElem?_eq_some_iff.mp hL'
    by_cases hll : l' = l
    · subst hll
      refine ⟨rfl, ?_⟩
      by_contra hne
      have h2 := count_two (as := table.loops[l'].states.map (·.start)) (i := si) (j := si')
        (Ne.symm hne)
        (by rw [List.getElem?_map, List.getElem?_eq_getElem hsi, Option.map_some, hstart])
        (by rw [List.getElem?_map, List.getElem?_eq_getElem hsi', Option.map_some, hst'])
      have : 2 ≤ term table.loops[l'] := by
        show 2 ≤ _ + _
        omega
      omega
    · exfalso
      have h2 := sum_two (xs := table.loops.map term) (i := l) (j := l') (Ne.symm hll)
        (by simpa using hl) (by simpa using hl')
      have hs' : 1 ≤ ((table.loops[l'].states.map (·.start)).filter (isNode a)).length :=
        count_pos (List.mem_map.mpr ⟨_, List.getElem_mem hsi', hst'⟩)
      have : 1 ≤ term table.loops[l'] := by
        show 1 ≤ _ + _
        omega
      simp only [List.getElem_map] at h2
      omega

/-- Class sweep's invariant. Each class it marks is one a seed read, or a read
of a class it marked, reaches, and each entry of its work list is marked. -/
def ClassSourced (env : Env) (seeds : List LiveRead) (s : Sweep) : Prop :=
  (∀ k c, isLive s.live k c = true → ∃ r, (r ∈ seeds ∨ ∃ k' c' rs,
      isLive s.live k' c' = true ∧ env.classReads k' c' = .ok rs ∧ r ∈ rs) ∧
    ∃ cs, env.liveTargets r = .ok (k, cs) ∧ c ∈ cs) ∧
  ∀ x ∈ s.work, isLive s.live x.1 x.2 = true

/-- Read the sweep follows leaves it as it was where it followed the read's node and
box before, and otherwise marks the node in each class `liveTargets` gives. -/
theorem reach_marks {env : Env} {s s' : Sweep} {r : LiveRead} (h : s.reach env r = .ok s') :
    s' = s ∨ ∃ k cs, env.liveTargets r = .ok (k, cs) ∧
      s'.live = (cs.foldl (fun s c => s.mark k c) s).live ∧
      s'.work = (cs.foldl (fun s c => s.mark k c) s).work := by
  unfold Sweep.reach at h
  obtain ⟨⟨k, box⟩, hkey, h⟩ := bind_ok.mp h
  simp only at h
  split at h
  · simp only [pure, Except.pure, Except.ok.injEq] at h
    exact .inl h.symm
  · obtain ⟨cs, hcs, h⟩ := bind_ok.mp h
    simp only [pure, Except.pure, Except.ok.injEq] at h
    subst h
    refine .inr ⟨k, cs, ?_, rfl, rfl⟩
    rw [Env.liveTargets, hkey]
    simp only [bind, Except.bind, hcs, pure, Except.pure]

/-- Marking node `k` in classes `cs` keeps every mark. -/
theorem marks_mono {k : ℕ} : ∀ {cs : List ℕ} {s : Sweep} {k' c' : ℕ},
    isLive s.live k' c' = true → isLive (cs.foldl (fun s c => s.mark k c) s).live k' c' = true
  | [], _, _, _, h => h
  | _ :: _, _, _, _, h => by
    rw [List.foldl_cons]
    exact marks_mono (mark_mono h)

/-- Marking node `k` in classes `cs` adds marks for `k` in `cs` alone. -/
theorem marks_new {k : ℕ} : ∀ {cs : List ℕ} {s : Sweep} {k' c' : ℕ},
    isLive (cs.foldl (fun s c => s.mark k c) s).live k' c' = true →
      isLive s.live k' c' = true ∨ (k' = k ∧ c' ∈ cs)
  | [], _, _, _, h => .inl h
  | _ :: _, _, _, _, h => by
    rw [List.foldl_cons] at h
    rcases marks_new h with h | ⟨rfl, hc⟩
    · rcases mark_new h with h | ⟨rfl, rfl⟩
      · exact .inl h
      · exact .inr ⟨rfl, List.mem_cons_self⟩
    · exact .inr ⟨rfl, List.mem_cons_of_mem _ hc⟩

/-- Each entry of the work list after marking was there before or is marked. -/
theorem marks_work {k : ℕ} : ∀ {cs : List ℕ} {s : Sweep},
    ∀ x ∈ (cs.foldl (fun s c => s.mark k c) s).work, x ∈ s.work ∨
      isLive (cs.foldl (fun s c => s.mark k c) s).live x.1 x.2 = true
  | [], _, _, hx => .inl hx
  | _ :: _, _, x, hx => by
    rw [List.foldl_cons] at hx ⊢
    rcases marks_work x hx with hx | hl
    · rcases mark_work x hx with hx | ⟨rfl, hl⟩
      · exact .inl hx
      · exact .inr (marks_mono hl)
    · exact .inr hl

/-- Reaching from a seed read, or from a read of
a marked class, keeps the class sweep's invariant. -/
theorem classSourced_reach {env : Env} {seeds : List LiveRead} {s s' : Sweep} {r : LiveRead}
    (hs : ClassSourced env seeds s)
    (hr : r ∈ seeds ∨ ∃ k' c' rs, isLive s.live k' c' = true ∧ env.classReads k' c' = .ok rs ∧
      r ∈ rs)
    (h : s.reach env r = .ok s') : ClassSourced env seeds s' := by
  rcases reach_marks h with rfl | ⟨k, cs, ht, hlive, hwork⟩
  · exact hs
  refine ⟨fun k1 c1 hl => ?_, fun x hx => ?_⟩
  · rw [hlive] at hl
    rcases marks_new hl with hl | ⟨rfl, hc⟩
    · obtain ⟨r', hr', cs', ht', hc'⟩ := hs.1 k1 c1 hl
      refine ⟨r', ?_, cs', ht', hc'⟩
      rcases hr' with hr' | ⟨k', c', rs, hl', hrs, hr'⟩
      · exact .inl hr'
      · exact .inr ⟨k', c', rs, by rw [hlive]; exact marks_mono hl', hrs, hr'⟩
    · refine ⟨r, ?_, cs, ht, hc⟩
      rcases hr with hr | ⟨k', c', rs, hl', hrs, hr⟩
      · exact .inl hr
      · exact .inr ⟨k', c', rs, by rw [hlive]; exact marks_mono hl', hrs, hr⟩
  · rw [hwork] at hx
    rw [hlive]
    rcases marks_work x hx with hx | hl
    · exact marks_mono (hs.2 x hx)
    · exact hl

/-- Every class `classLiveness` finds node `k` live in is one
a seed read, or a read of a class it finds live, reaches. -/
theorem classLiveness_sourced {env : Env} {cl : ClassLiveness} (h : classLiveness env = .ok cl)
    {k c : ℕ} (hl : isLive cl.live k c = true) :
    ∃ seeds, env.seedReads = .ok seeds ∧ ∃ r, (r ∈ seeds ∨ ∃ k' c' rs,
      isLive cl.live k' c' = true ∧ env.classReads k' c' = .ok rs ∧ r ∈ rs) ∧
      ∃ cs, env.liveTargets r = .ok (k, cs) ∧ c ∈ cs := by
  unfold classLiveness at h
  simp only at h
  obtain ⟨seeds, hseeds, h⟩ := bind_ok.mp h
  obtain ⟨s1, h1, h⟩ := bind_ok.mp h
  obtain ⟨s2, h2, h⟩ := bind_ok.mp h
  have hinit : ∀ counts, ClassSourced env seeds ⟨LiveBits.of counts, [], ∅⟩ := by
    intro counts
    refine ⟨fun k1 c1 hl1 => ?_, fun x hx => by cases hx⟩
    rw [isLive_of] at hl1
    cases hl1
  have hs1 : ClassSourced env seeds s1 :=
    forIn_inv (ClassSourced env seeds) seeds _ s1 (hinit _) (fun r hr s x hs hx => by
      obtain ⟨s', hs', hx⟩ := bind_ok.mp hx
      simp only [pure, Except.pure, Except.ok.injEq] at hx
      subst hx
      exact classSourced_reach hs (.inl hr) hs') h1
  have hs2 : ClassSourced env seeds s2 := by
    rw [Std.Legacy.Range.forIn_eq_forIn_range'] at h2
    refine forIn_inv (ClassSourced env seeds) _ s1 s2 hs1 (fun _ _ s x hs hx => ?_) h2
    split at hx
    · simp only [pure, Except.pure, Except.ok.injEq] at hx
      subst hx
      exact hs
    · rename_i kk cc rest hwork
      obtain ⟨rs, hrs, hx⟩ := bind_ok.mp hx
      obtain ⟨s', hs', hx⟩ := bind_ok.mp hx
      simp only [pure, Except.pure, Except.ok.injEq] at hx
      subst hx
      have hlive : isLive s.live kk cc = true := hs.2 (kk, cc) (by rw [hwork]; simp)
      have hpop : ClassSourced env seeds { s with work := rest } ∧ isLive s.live kk cc = true :=
        ⟨⟨hs.1, fun y hy => hs.2 y (by rw [hwork]; exact List.mem_cons_of_mem _ hy)⟩, hlive⟩
      refine (forIn_inv (fun t : Sweep => ClassSourced env seeds t ∧ isLive t.live kk cc = true)
        rs _ s' hpop (fun r hr t y ht hy => ?_) hs').1
      obtain ⟨t', ht', hy⟩ := bind_ok.mp hy
      simp only [pure, Except.pure, Except.ok.injEq] at hy
      subst hy
      refine ⟨classSourced_reach ht.1 (.inr ⟨kk, cc, rs, ht.2, hrs, hr⟩) ht', ?_⟩
      rcases reach_marks ht' with rfl | ⟨k2, cs2, -, hl2, -⟩
      · exact ht.2
      · show isLive t'.live kk cc = true
        rw [hl2]
        exact marks_mono ht.2
  have hlv : cl.live = s2.live := by
    obtain ⟨⟨⟩, -, h⟩ := bind_ok.mp h
    obtain ⟨followed, -, h⟩ := bind_ok.mp h
    obtain ⟨reads1, -, h⟩ := bind_ok.mp h
    split at h <;> split at h <;> first
      | (simp only [pure, Except.pure, Except.ok.injEq] at h
         subst h
         rfl)
      | (obtain ⟨reads2, -, h⟩ := bind_ok.mp h
         simp only [pure, Except.pure, Except.ok.injEq] at h
         subst h
         rfl)
  rw [hlv] at hl
  obtain ⟨r, hr, cs, ht, hc⟩ := hs2.1 k c hl
  refine ⟨seeds, hseeds, r, ?_, cs, ht, hc⟩
  rcases hr with hr | ⟨k', c', rs, hl', hrs, hr⟩
  · exact .inl hr
  · exact .inr ⟨k', c', rs, by rw [hlv]; exact hl', hrs, hr⟩

/-- Read `LiveRead.of` makes is of the node its operand names. -/
theorem LiveRead.of_some {s : Option ℕ} {B : List Progression} {o : ℕ} {reader : LiveReader}
    {a : Graph.Arg} {r : LiveRead} (h : LiveRead.of s B o reader a = some r) :
    a = .node r.node := by
  cases a with
  | node m =>
    cases h
    rfl
  | const v => cases h

/-- Node that a class seed read names is an operand of an effect or a call, a node
the checker refuses, a result, or an input a table function keys in its `args` answer. -/
theorem seedReads_node {env : Env} {seeds : List LiveRead} (h : env.seedReads = .ok seeds)
    {r : LiveRead} (hr : r ∈ seeds) :
    (∃ e ∈ env.table.effects, Graph.Arg.node r.node ∈ e.args) ∨
      (∃ c ∈ env.table.calls, Graph.Arg.node r.node ∈ c.args) ∨
      (∃ k node, env.table.nodes[k]? = some node ∧ refuses node = true ∧
        r.node = env.base.nodes + k) ∨
      Graph.Arg.node r.node ∈ env.table.results ∨
      (env.table.protocol = .args ∧ r.node ∈ env.keyed) := by
  have hzip : ∀ {α : Type} {l : List α} {x : α × ℕ}, x ∈ l.zipIdx → x.1 ∈ l := fun hx =>
    List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp hx)
  unfold Env.seedReads at h
  simp only at h
  obtain ⟨effs, heffs, h⟩ := bind_ok.mp h
  obtain ⟨calls, hcalls, h⟩ := bind_ok.mp h
  simp only [pure, Except.pure, Except.ok.injEq] at h
  subst h
  rcases List.mem_append.mp hr with hr | hr
  · rcases List.mem_append.mp hr with hr | hr
    · rcases List.mem_append.mp hr with hr | hr
      · obtain ⟨⟨e, i⟩, hx, zs, hz, hrz⟩ := flatMapM_mem heffs r hr
        simp only at hz
        obtain ⟨Ds, -, hz⟩ := bind_ok.mp hz
        obtain ⟨D, -, ws, hws, hrw⟩ := flatMapM_mem hz r hrz
        obtain ⟨a, ha, hfa⟩ := filterMapM_mem _ hws r hrw
        refine .inl ⟨e, hzip hx, ?_⟩
        cases a with
        | const v => simp [pure, Except.pure] at hfa
        | node m =>
          simp only at hfa
          split at hfa
          · simp only [pure, Except.pure, Except.ok.injEq, Option.some.injEq] at hfa
            subst hfa
            exact ha
          · cases hfa
      · obtain ⟨⟨c, i⟩, hx, zs, hz, hrz⟩ := flatMapM_mem hcalls r hr
        simp only at hz
        obtain ⟨Ds, -, hz⟩ := bind_ok.mp hz
        simp only [pure, Except.pure, Except.ok.injEq] at hz
        subst hz
        obtain ⟨D, -, hrD⟩ := List.mem_flatMap.mp hrz
        obtain ⟨⟨a, j⟩, haj, hof⟩ := List.mem_filterMap.mp hrD
        cases a with
        | const v => exact absurd hof (by simp)
        | node m =>
          simp only [Option.some.injEq] at hof
          subst hof
          exact .inr (.inl ⟨c, hzip hx, hzip haj⟩)
    · obtain ⟨⟨node, k⟩, hx, hrk⟩ := List.mem_flatMap.mp hr
      have hk : env.table.nodes[k]? = some node := List.mem_zipIdx_iff_getElem?.mp hx
      simp only at hrk
      split at hrk
      · rename_i href
        obtain ⟨D, -, rfl⟩ := List.mem_map.mp hrk
        exact .inr (.inr (.inl ⟨k, node, hk, href, rfl⟩))
      · cases hrk
  · split at hr
    · rcases List.mem_append.mp hr with hr | hr
      · obtain ⟨a, ha, hof⟩ := List.mem_filterMap.mp hr
        obtain rfl := LiveRead.of_some hof
        exact .inr (.inr (.inr (.inl ha)))
      · split at hr
        · rename_i hpr
          obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hr
          refine .inr (.inr (.inr (.inr ⟨?_, hm⟩)))
          revert hpr
          cases env.table.protocol <;> simp
        · cases hr
    · cases hr

/-- Every read node `k` makes on class `c` names one of its operands,
or, where `k` is a state, its start on a class whose last counter holds
its run's opening pass, or a value one of its loop's paths passes. -/
theorem classReads_node {env : Env} (hix : env.classIndex = env.lcs.map ClassIndex.of) {k c : ℕ}
    {rs : List LiveRead} (h : env.classReads k c = .ok rs) {r : LiveRead} (hr : r ∈ rs) :
    ∃ node, env.table.nodes[k]? = some node ∧
      (Graph.Arg.node r.node ∈ node.args ∨ (node.op = .state ∧ ∃ l L si,
        (env.scopes[k]?).getD none = some l ∧ env.table.loops[l]? = some L ∧
        L.states.findIdx? (·.node == env.base.nodes + k) = some si ∧
        ∃ hsi : si < L.states.length, L.states[si].node = env.base.nodes + k ∧
        ((∃ D Q, (frameBoxes env.lcs (some l))[c]? = some D ∧ D.getLast? = some Q ∧
            Q.contains 0 = true ∧ L.states[si].start = .node r.node) ∨
          ∃ path ∈ L.paths, Graph.Arg.node r.node ∈ path.next))) := by
  unfold Env.classReads at h
  simp only [classBox_eq hix, Env.nodes_getElem?] at h
  cases hn : env.table.nodes[k]? with
  | none =>
    simp only [hn, pure, Except.pure, Except.ok.injEq] at h
    subst h
    cases hr
  | some node =>
    refine ⟨node, rfl, ?_⟩
    simp only [hn] at h
    cases hD : (frameBoxes env.lcs ((env.scopes[k]?).getD none))[c]? with
    | none =>
      simp only [hD, pure, Except.pure, Except.ok.injEq] at h
      subst h
      cases hr
    | some D =>
      simp only [hD] at h
      have hargs : (pure (node.args.filterMap
          (LiveRead.of ((env.scopes[k]?).getD none) D (env.row k) (.node (env.base.nodes + k)))) :
          Except Refusal (List LiveRead)) = .ok rs → Graph.Arg.node r.node ∈ node.args := by
        intro hx
        simp only [pure, Except.pure, Except.ok.injEq] at hx
        subst hx
        obtain ⟨a, ha, hof⟩ := List.mem_filterMap.mp hr
        obtain rfl := LiveRead.of_some hof
        exact ha
      cases hop : node.op
      case prim name => exact .inl (hargs (by simpa [hop] using h))
      case select =>
        simp only [hop, pure, Except.pure, Except.ok.injEq] at h
        subst h
        obtain ⟨a, ha, hof⟩ := List.mem_filterMap.mp hr
        obtain rfl := LiveRead.of_some hof
        refine .inl ?_
        generalize node.args = args at ha ⊢
        rcases args with _ | ⟨t, _ | ⟨x, _ | ⟨y, _ | ⟨z, rest⟩⟩⟩⟩
        · exact ha
        · exact ha
        · exact ha
        · simp only at ha
          split at ha
          · rename_i bit _
            rcases List.mem_cons.mp ha with hat | ha
            · rw [hat]
              exact List.mem_cons_self
            · rw [List.mem_singleton] at ha
              rw [ha]
              cases bit <;> simp
          · exact ha
        · exact ha
      case gather => exact .inl (hargs (by simpa [hop] using h))
      case commit => exact .inl (hargs (by simpa [hop] using h))
      case stream =>
        simp only [hop] at h
        obtain ⟨⟨⟩, -, h⟩ := bind_ok.mp h
        split at h
        · obtain ⟨⟨⟩, -, h⟩ := bind_ok.mp h
          simp only [pure, Except.pure, Except.ok.injEq] at h
          subst h
          cases hr
        · obtain ⟨⟨⟩, -, h⟩ := bind_ok.mp h
          simp only [pure, Except.pure, Except.ok.injEq] at h
          subst h
          obtain ⟨y, -, hy⟩ := List.mem_filterMap.mp hr
          obtain ⟨a, ha, hof⟩ := Option.bind_eq_some_iff.mp hy
          obtain rfl := LiveRead.of_some hof
          obtain ⟨hk, hnode⟩ := List.getElem?_eq_some_iff.mp hn
          rw [env.args_at hk, hnode, List.getElem?_toArray] at ha
          exact .inl (List.mem_of_getElem? ha)
      case state =>
        refine .inr ⟨rfl, ?_⟩
        simp only [hop] at h
        cases hsc : (env.scopes[k]?).getD none with
        | none =>
          simp only [hsc] at h
          cases h
        | some l =>
          simp only [hsc] at h hD
          cases hL : env.table.loops[l]? with
          | none =>
            simp only [hL] at h
            cases h
          | some L =>
            simp only [hL] at h
            cases hfi : L.states.findIdx? (·.node == env.base.nodes + k) with
            | none =>
              simp only [hfi] at h
              cases h
            | some si =>
              simp only [hfi] at h
              obtain ⟨hsi, hsin, -⟩ := List.findIdx?_eq_some_iff_getElem.mp hfi
              simp only [beq_iff_eq] at hsin
              refine ⟨l, L, si, rfl, hL, hfi, hsi, hsin, ?_⟩
              cases hQ : D.getLast? with
              | none =>
                simp only [hQ, pure, Except.pure, Except.ok.injEq] at h
                subst h
                cases hr
              | some Q =>
                simp only [hQ, List.getElem?_eq_getElem hsi] at h
                split at h
                · obtain ⟨paths, hpaths, h⟩ := bind_ok.mp h
                  simp only [pure, Except.pure, Except.ok.injEq] at h
                  subst h
                  rcases List.mem_append.mp hr with hr | hr
                  · cases hc0 : Q.contains 0 <;>
                      simp only [hc0, Option.mem_toList, List.not_mem_nil] at hr
                    exact .inl ⟨D, Q, hD, hQ, hc0, LiveRead.of_some hr⟩
                  · obtain ⟨⟨C, cC⟩, -, hC⟩ := filterMapM_mem _ hpaths r hr
                    simp only at hC
                    split at hC
                    · split at hC
                      · rename_i q hq
                        split at hC
                        · rename_i a ha
                          simp only [pure, Except.pure, Except.ok.injEq] at hC
                          obtain rfl := LiveRead.of_some hC
                          cases hpq : L.paths[q]? with
                          | none =>
                            rw [hpq] at ha
                            cases ha
                          | some path =>
                            rw [hpq, Option.bind_some] at ha
                            exact .inr ⟨path, List.mem_of_getElem? hpq, List.mem_of_getElem? ha⟩
                        · cases hC
                      · cases hC
                    · simp [pure, Except.pure] at hC
                · simp only [pure, Except.pure, Except.ok.injEq] at h
                  subst h
                  cases hc0 : Q.contains 0 <;>
                    simp only [hc0, Option.mem_toList, List.not_mem_nil] at hr
                  exact .inl ⟨D, Q, hD, hQ, hc0, LiveRead.of_some hr⟩
      case column col =>
        simp only [hop] at h
        split at h
        · obtain ⟨⟨⟩, -, h⟩ := bind_ok.mp h
          simp only [pure, Except.pure, Except.ok.injEq] at h
          subst h
          cases hr
        · cases h
      all_goals
        simp only [hop, pure, Except.pure, Except.ok.injEq, throw, throwThe,
          MonadExceptOf.throw] at h
        first
          | (subst h
             cases hr)
          | cases h

/-- Node `liveTargets` names is the one the read names, counted from the table's first. -/
theorem liveTargets_node {env : Env} {r : LiveRead} {k : ℕ} {cs : List ℕ}
    (h : env.liveTargets r = .ok (k, cs)) :
    r.node = env.base.nodes + k ∧ k < env.table.nodes.length := by
  obtain ⟨h1, rfl, -⟩ := liveTargets_ok h
  simp only [inRange, Bool.and_eq_true, decide_eq_true_eq] at h1
  exact ⟨by omega, by omega⟩

/-- Input at the top of a table function that answers by `:pair`, read only by the start
of a state of a loop at the top, is live by classes in frame 0 alone where it is live at
all, and read there on the row of the loop's first iteration, where the state is live. -/
theorem classLiveness_pair_input {cx : Context} {index : ℕ} {table : Graph.Table}
    {b : Certificate.Body} {fixed : List FixedRead} {lcs : Array LoopClasses}
    (hcx : cx = Context.of cx.graph)
    (hp : passClasses cx index table (base cx.graph index) b fixed cutBound = .ok lcs)
    (hlen : b.loops.length = table.loops.length)
    (hord : ordered index table (base cx.graph index) = .ok ())
    (hblock : ∀ L ∈ b.loops, 0 < L.block) {env : Env}
    (henv : env = Env.of cx index table (base cx.graph index) b lcs)
    {cl : ClassLiveness} (hcl : classLiveness env = .ok cl)
    (hpr : env.table.protocol = .pair) {l : ℕ} {L : Graph.Loop}
    (hL : env.table.loops[l]? = some L) (hpar : L.parent = none) {si : ℕ}
    (hsi : si < L.states.length) {ka : ℕ}
    (hstart : L.states[si].start = .node (env.base.nodes + ka))
    (h1 : readers env.table (env.base.nodes + ka) = 1) (hka : ka < env.table.nodes.length)
    {slot : ℕ} (hop : env.table.nodes[ka].op = .input slot)
    (hsc : (env.scopes[ka]?).getD none = none) {q : ℕ} (hlive : cl.Live env ka q) :
    q = 0 ∧ ∃ it, env.frames.at (some l) 0 = some it ∧ it.counter L = 0 ∧
      cl.Reads env ka 0 it.row ∧ cl.Live env (L.states[si].node - env.base.nodes) 0 := by
  obtain ⟨-, -, -, -, hreadsOf⟩ := classLiveness_closed hcx hp hlen hord hblock henv hcl
  subst henv
  set env := Env.of cx index table (base cx.graph index) b lcs with henv
  have etab : env.table = table := rfl
  have elcs : env.lcs = lcs := rfl
  have hop' : env.table.nodes[ka].op = .input slot := hop
  obtain ⟨hR1, hR2, hR3, hR4, hR5, hR6⟩ := readers_one h1 hL hsi hstart
  have htop : ∀ {q : ℕ}, cl.Live env ka q → q = 0 ∧ isLive cl.live ka 0 = true := by
    intro q hq
    obtain ⟨c, D, y, hD, hy, -, hkc⟩ := hq
    rw [hsc] at hD hy
    have hq1 : q < 1 := by
      have := (List.getElem?_eq_some_iff.mp hy).1
      simpa [passList] using this
    have hc1 : c < 1 := by
      have := (List.getElem?_eq_some_iff.mp hD).1
      simpa [frameBoxes] using this
    obtain rfl : q = 0 := by omega
    obtain rfl : c = 0 := by omega
    exact ⟨rfl, hkc⟩
  obtain ⟨rfl, hka0⟩ := htop hlive
  refine ⟨rfl, ?_⟩
  obtain ⟨cseeds, hcseeds, r, hr, cs, ht, -⟩ := classLiveness_sourced hcl hka0
  have hra : r.node = env.base.nodes + ka := (liveTargets_node ht).1
  rcases hr with hr | ⟨k', c', rs, hl', hrs, hr⟩
  · exfalso
    rcases seedReads_node hcseeds hr with ⟨e, he, hea⟩ | ⟨c, hc, hca⟩ |
      ⟨k, node, hnode, href, hrk⟩ | hres | ⟨hargs, -⟩
    · exact hR2 e he (hra ▸ hea)
    · exact hR3 c hc (hra ▸ hca)
    · rw [hra] at hrk
      have hkk : k = ka := by omega
      subst hkk
      rw [List.getElem?_eq_getElem hka, Option.some.injEq] at hnode
      subst hnode
      simp [refuses, hop'] at href
    · exact hR4 (hra ▸ hres)
    · rw [hpr] at hargs
      cases hargs
  · obtain ⟨node, hnode, hcases⟩ := classReads_node rfl hrs hr
    rcases hcases with hin | ⟨hst, l', L', si', hsc', hL', hfi, hsi', hnk',
      (⟨D', Q, hD', hQ, hQ0, hsta⟩ | ⟨path, hpath, hpn⟩)⟩
    · exact absurd (hra ▸ hin) (hR1 node (List.mem_of_getElem? hnode))
    · rw [hra] at hsta
      obtain ⟨hll, hss⟩ := hR6 l' L' si' hL' hsi' hsta
      subst l' si'
      rw [hL, Option.some.injEq] at hL'
      subst L'
      have hk' : L.states[si].node - env.base.nodes = k' := by omega
      rw [hk']
      have hsize : lcs.size = table.loops.length := (passClasses_at hp hlen).1
      have hlt : l < table.loops.length := (List.getElem?_eq_some_iff.mp hL).1
      have hl : l < lcs.size := by omega
      have hLl : table.loops[l] = L := (List.getElem?_eq_some_iff.mp hL).2
      obtain ⟨-, -, -, -, hpar', -, htopd, -⟩ := loop_at hp hlen hlt hl
      have hnone : lcs[l].parent = none := by
        rw [hpar', hLl, hpar]
        rfl
      have hdims : lcs[l].dims = [lcs[l].trip + 1] := (htopd hnone).1
      obtain ⟨C, hC, hm, hCD⟩ := frameBoxes_mem hl D' (List.mem_of_getElem? hD')
      have hfirst := first_mem (classes_cut hp hlen hl C hC)
      have hlen1 : D'.length = 1 := by
        have h1 := pass_length hp hlen hl ⟨C, hC, hm, hfirst⟩
        rw [hdims, length_of_points hfirst] at h1
        rw [← hCD]
        simpa using h1
      obtain ⟨Q', rfl⟩ := List.length_eq_one_iff.mp hlen1
      simp only [List.getLast?_singleton, Option.some.injEq] at hQ
      subst hQ
      have h0 : [0] ∈ points [Q'] :=
        mem_points_cons.mpr ⟨0, contains_iff_mem.mp hQ0, [], by simp [points], rfl⟩
      obtain ⟨hmemL, hsorted, -⟩ := passList_spec hp hlen l hl
      have hin0 : [0] ∈ passList lcs table.loops.length (some l) :=
        (hmemL [0]).mpr ⟨C, hC, hm, by rw [hCD]; exact h0⟩
      obtain ⟨i, hi, higet⟩ := List.getElem_of_mem hin0
      have hi0 : i = 0 := by
        by_contra hne
        have hrel := List.pairwise_iff_getElem.mp hsorted 0 i (by omega) hi (by omega)
        rw [higet] at hrel
        have hp0 := pass_length hp hlen hl ((hmemL _).mp
          (List.getElem_mem (show 0 < (passList lcs table.loops.length (some l)).length by omega)))
        rw [hdims] at hp0
        obtain ⟨j, hj⟩ := List.length_eq_one_iff.mp (by simpa using hp0)
        rw [hj] at hrel
        simp [lexLt] at hrel
      subst hi0
      have hget0 : (passList lcs table.loops.length (some l))[0]? = some [0] := by
        rw [List.getElem?_eq_getElem hi, higet]
      have hlive0 : cl.Live env k' 0 := by
        unfold Heka.Check.ClassLiveness.Live
        exact ⟨c', [Q'], [0], by rw [hsc']; exact hD', by rw [hsc']; exact hget0, h0, hl'⟩
      have hat : env.frames.at (some l) 0 =
          some (passFrame lcs table.loops.length (some l) [0]) := by
        rw [at_eq (env := env), elcs, etab, hget0]
        rfl
      have hctr : (passFrame lcs table.loops.length (some l) [0]).counter L = 0 := by
        have := pass_counter hp hlen hl hlt (List.mem_of_getElem? hD') h0
        rw [hLl] at this
        simpa using this
      refine ⟨_, hat, hctr, ?_, hlive0⟩
      obtain ⟨hk'', hnk⟩ := List.getElem?_eq_some_iff.mp hnode
      have hsteps := stepReads_start hk'' (by rw [hnk]; exact hst) hsc' hL hsi' hfi hat hctr
      obtain ⟨rs0, hrs0, hall⟩ := hreadsOf k' 0 hlive0
      rw [hsteps, Except.ok.injEq] at hrs0
      subst hrs0
      obtain ⟨t, ht0, hrec⟩ := hall _ List.mem_cons_self
      obtain ⟨k0, p0, rfl⟩ := target_some (h := ht0) hstart
      obtain ⟨m, hm', hk0, -⟩ := target_spec ht0
      simp only at hm'
      rw [hstart, Graph.Arg.node.injEq] at hm'
      obtain rfl : k0 = ka := by omega
      obtain ⟨hl0, hrd⟩ := hrec _ p0 rfl
      obtain ⟨rfl, -⟩ := htop hl0
      exact hrd
    · exact absurd (hra ▸ hpn) (hR5 L' (List.mem_of_getElem? hL') path hpath)

end Heka.Sound
