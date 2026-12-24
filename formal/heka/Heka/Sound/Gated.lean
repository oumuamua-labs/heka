-- SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
-- SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
-- SPDX-License-Identifier: MIT OR Apache-2.0

module

public import Heka.Sound.Held
public import Heka.Sound.Passes.Live
public import Heka.Sound.Passes.Rows

/-!
# Gate check by classes

`gated_frames` derives the gate check frame by frame (`Gated`), as the proofs downstream read it,
from the check heka-check makes once per class of passes and of blocks. Each frame of the scope
a group of roots is needed in is the frame of a pass in one class, on which whether the group
is needed and the row it is needed on, counted from the pass's first, take one value and stay
inside the rows the cut reads (`neededIn_classes`). The rows of a class lie at or before the row
of its last pass, and the selector's fixed control bit takes one value on the rows of the class's
passes in every block and on each class of blocks. The check made on the first pass of each
class, in the first block of each class of blocks, then stands for every frame and every block.
-/

@[expose] public section

namespace Heka.Sound

open Statement Hekate Heka.Check

variable {cutBound : ℕ}

section Spans

/-- Row `reach` gives is the last row of the run of a loop whose parent is `owner`. -/
theorem reach_child {table : Graph.Table} {base : Base} {b : Certificate.Body}
    {owner : Option ℕ} : ∀ fuel k row, reach table base b owner fuel k = some row →
      ∃ (k' : ℕ) (L : Graph.Loop) (bl : Certificate.Loop), table.loops[k']? = some L ∧
        b.loops[k']? = some bl ∧ L.parent = owner ∧ row = bl.start + bl.rows - 1
  | 0, _, _, h => by simp [reach] at h
  | fuel + 1, k, row, h => by
    unfold reach at h
    cases hL : table.loops[k]? with
    | none => simp [hL] at h
    | some L =>
      simp only [hL, Option.bind_eq_bind, Option.bind_some] at h
      split at h
      · rename_i hpar
        cases hbl : b.loops[k]? with
        | none => simp [hbl] at h
        | some bl =>
          simp only [hbl, Option.bind_some, Option.pure_def, Option.some.injEq] at h
          exact ⟨k, L, bl, hL, hbl, beq_iff_eq.mp hpar, h.symm⟩
      · cases hp : L.parent with
        | none => simp [hp] at h
        | some p =>
          simp only [hp, Option.bind_some] at h
          exact reach_child fuel _ _ h

end Spans

section Needs

variable {cx : Context} {index : ℕ} {table : Graph.Table} {b : Certificate.Body}
  {fixed : List FixedRead} {lcs : Array LoopClasses}

/-- Function `at_` of the frames of loop `l` takes one value on each of the loop's
pass classes, and each row it gives lies inside the rows the cut of the loop reads. -/
def ClassNeeds (lcs : Array LoopClasses) (table : Graph.Table) (base : Base)
    (b : Certificate.Body) (l : ℕ) (at_ : Iteration → Except Refusal (Option ℕ)) : Prop :=
  ∃ (hl : l < lcs.size) (hlt : l < b.loops.length), ∀ C ∈ lcs[l].classes, C.member = true →
    ∀ y ∈ points C.box, ∀ y' ∈ points C.box,
      at_ (passFrame lcs table.loops.length (some l) y) =
        at_ (passFrame lcs table.loops.length (some l) y') ∧
      ∀ off, at_ (passFrame lcs table.loops.length (some l) y) = .ok (some off) →
        off < passSpan table base b l b.loops[l]

/-- Need of a node group, its node's own row wherever the node runs, meets `ClassNeeds`. -/
theorem needs_runs (hcx : cx = Context.of cx.graph)
    (hp : passClasses cx index table (base cx.graph index) b fixed cutBound = .ok lcs)
    (hlen : b.loops.length = table.loops.length) {k l : ℕ} (hk : k < table.nodes.length)
    (hsc : scope table ((base cx.graph index).nodes + k) = some l) :
    ClassNeeds lcs table (base cx.graph index) b l fun it =>
      pure (if (Env.of cx index table (base cx.graph index) b lcs).runsAt k it then
        some ((b.rows[k]?).getD 0) else none) := by
  have hsize := (passClasses_at hp hlen).1
  obtain ⟨L, hL, -⟩ := scope_some hsc
  have hlt : l < table.loops.length := (List.getElem?_eq_some_iff.mp hL).1
  refine ⟨by omega, by omega, fun C hC hm y hy y' hy' => ⟨?_, fun off hoff => ?_⟩⟩
  · dsimp only
    rw [runsAt_class hcx hp hlen hk hsc (by omega) hC hm hy hy']
  · dsimp only at hoff
    simp only [pure, Except.pure, Except.ok.injEq] at hoff
    split at hoff
    · cases hrow : b.rows[k]? with
      | none =>
        simp only [hrow, Option.getD_none, Option.some.injEq] at hoff
        exact lt_passSpan (.inl (by omega))
      | some x =>
        simp only [hrow, Option.getD_some, Option.some.injEq] at hoff
        subst hoff
        exact lt_passSpan (.inr (.inl ⟨k, hrow, hsc⟩))
    · cases hoff

/-- Need of a group on a row inside the span, where G
decides rows `rows` mark the frame, meets `ClassNeeds`. -/
theorem needs_marked (hcx : cx = Context.of cx.graph)
    (hp : passClasses cx index table (base cx.graph index) b fixed cutBound = .ok lcs)
    (hlen : b.loops.length = table.loops.length) {l : ℕ} (hlt : l < table.loops.length)
    {rows : Graph.Rows} (hrows : rows ∈ marksOn cx table (base cx.graph index) l) {row : ℕ}
    (hrow : ∀ h : l < b.loops.length, row < passSpan table (base cx.graph index) b l b.loops[l])
    (err : Refusal) :
    ClassNeeds lcs table (base cx.graph index) b l fun it =>
      match Graph.marks cx.graph it.inside rows with
      | some m => pure (if m = true then some row else none)
      | none => throw err := by
  have hsize := (passClasses_at hp hlen).1
  refine ⟨by omega, by omega, fun C hC hm y hy y' hy' => ⟨?_, fun off hoff => ?_⟩⟩
  · have hmk : Graph.marks cx.graph (passFrame lcs table.loops.length (some l) y).inside rows =
        Graph.marks cx.graph (passFrame lcs table.loops.length (some l) y').inside rows :=
      marks_stable hcx hp hlen (by omega) hrows hC hm hy hy'
    dsimp only
    rw [hmk]
  · dsimp only at hoff
    split at hoff
    · simp only [pure, Except.pure, Except.ok.injEq] at hoff
      split at hoff
      · simp only [Option.some.injEq] at hoff
        subst hoff
        exact hrow _
      · cases hoff
    · simp [throw, throwThe, MonadExceptOf.throw] at hoff

/-- Need of path `path`'s transition, on the last row of each pass
before the exit where G takes that path, meets `ClassNeeds`. -/
theorem needs_step (hcx : cx = Context.of cx.graph)
    (hp : passClasses cx index table (base cx.graph index) b fixed cutBound = .ok lcs)
    (hlen : b.loops.length = table.loops.length) {l : ℕ} {L : Graph.Loop}
    (hL : table.loops[l]? = some L) (path : ℕ) (err : Refusal) :
    ClassNeeds lcs table (base cx.graph index) b l fun it =>
      if it.counter L < L.trip then
        match firstPath cx.graph it.inside L.paths with
        | some q => pure (if q == path then some (((b.loops[l]?).map (·.block)).getD 1 - 1)
          else none)
        | none => throw err
      else pure none := by
  have hsize := (passClasses_at hp hlen).1
  have hlt : l < table.loops.length := (List.getElem?_eq_some_iff.mp hL).1
  have hLl : table.loops[l] = L := (List.getElem?_eq_some_iff.mp hL).2
  obtain ⟨-, htrip, -⟩ := loop_at hp hlen hlt (by omega)
  refine ⟨by omega, by omega, fun C hC hm y hy y' hy' => ⟨?_, fun off hoff => ?_⟩⟩
  · have hD := box_frame (by omega) hC hm
    have hcy := pass_counter hp hlen (by omega) hlt hD hy
    have hcy' := pass_counter hp hlen (by omega) hlt hD hy'
    have hends := (ends_stable hp hlen (by omega) hD hy hy').2
    rw [hLl] at hcy hcy'
    rw [htrip, hLl] at hends
    have hfp : firstPath cx.graph (passFrame lcs table.loops.length (some l) y).inside L.paths =
        firstPath cx.graph (passFrame lcs table.loops.length (some l) y').inside L.paths :=
      firstPath_congr cx.graph L.paths fun q hq => marks_stable hcx hp hlen (by omega) (by
        simp only [marksOn, List.mem_append]
        refine .inl (.inl (.inl (.inl (.inr ?_))))
        rw [hL]
        exact List.mem_map.mpr ⟨q, hq, rfl⟩) hC hm hy hy'
    dsimp only
    rw [hcy, hcy', hfp]
    simp only [hends]
  · dsimp only at hoff
    split at hoff
    · split at hoff
      · simp only [pure, Except.pure, Except.ok.injEq] at hoff
        split at hoff
        · simp only [Option.some.injEq] at hoff
          subst hoff
          refine lt_passSpan (.inl ?_)
          simp only [List.getElem?_eq_getElem (show l < b.loops.length by omega),
            Option.map_some, Option.getD_some]
          omega
        · cases hoff
      · simp [throw, throwThe, MonadExceptOf.throw] at hoff
    · simp [pure, Except.pure] at hoff

/-- Need of a seed, on the opening row of each run, meets `ClassNeeds`. -/
theorem needs_open
    (hp : passClasses cx index table (base cx.graph index) b fixed cutBound = .ok lcs)
    (hlen : b.loops.length = table.loops.length) {l : ℕ} {L : Graph.Loop}
    (hL : table.loops[l]? = some L) :
    ClassNeeds lcs table (base cx.graph index) b l fun it =>
      (pure (if it.counter L == 0 then some 0 else none) : Except Refusal (Option ℕ)) := by
  have hsize := (passClasses_at hp hlen).1
  have hlt : l < table.loops.length := (List.getElem?_eq_some_iff.mp hL).1
  have hLl : table.loops[l] = L := (List.getElem?_eq_some_iff.mp hL).2
  refine ⟨by omega, by omega, fun C hC hm y hy y' hy' => ⟨?_, fun off hoff => ?_⟩⟩
  · have hD := box_frame (by omega) hC hm
    have hcy := pass_counter hp hlen (by omega) hlt hD hy
    have hcy' := pass_counter hp hlen (by omega) hlt hD hy'
    have hends := (ends_stable hp hlen (by omega) hD hy hy').1
    rw [hLl] at hcy hcy'
    dsimp only
    rw [hcy, hcy']
    by_cases h0 : y.getD (C.box.length - 1) 0 = 0
    · rw [h0, hends.mp h0]
    · have h0' : y'.getD (C.box.length - 1) 0 ≠ 0 := fun h => h0 (hends.mpr h)
      simp only [beq_false_of_ne h0, beq_false_of_ne h0']
  · dsimp only at hoff
    simp only [pure, Except.pure, Except.ok.injEq] at hoff
    split at hoff
    · simp only [Option.some.injEq] at hoff
      subst hoff
      exact lt_passSpan (.inl (Nat.zero_le _))
    · cases hoff

theorem eq_stable {k : ℕ} {breaks : List ℕ} (hk : k ∈ breaks) (hk1 : k + 1 ∈ breaks) :
    Stable (fun g => g == k) breaks 1 := fun x y hside hmod => by
  have h := (point_stable k true false).mono (fun v hv => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl <;> assumption) (Nat.dvd_refl 1) x y hside hmod
  clear hside hmod
  by_cases hx : x = k <;> by_cases hy : y = k <;> simp_all

/-- Need of a tie, on its stream's row in the pass whose index
is its element's where the stream runs, meets `ClassNeeds`. -/
theorem needs_tie (hcx : cx = Context.of cx.graph)
    (hp : passClasses cx index table (base cx.graph index) b fixed cutBound = .ok lcs)
    (hlen : b.loops.length = table.loops.length) {s l k : ℕ} (hs : s < table.nodes.length)
    (hsc : scope table ((base cx.graph index).nodes + s) = some l)
    (hop : table.nodes[s].op = .stream)
    (hk : k ∈ tieBreaks b ((base cx.graph index).nodes + s))
    (hk1 : k + 1 ∈ tieBreaks b ((base cx.graph index).nodes + s)) :
    ClassNeeds lcs table (base cx.graph index) b l fun it =>
      pure (if (it.index == k &&
          (Env.of cx index table (base cx.graph index) b lcs).runsAt s it) = true then
        some ((b.rows[s]?).getD 0) else none) := by
  have hsize := (passClasses_at hp hlen).1
  obtain ⟨L, hL, -⟩ := scope_some hsc
  have hlt : l < table.loops.length := (List.getElem?_eq_some_iff.mp hL).1
  have hl : l < lcs.size := by omega
  obtain ⟨-, -, -, -, -, -, -, -, -, -, ⟨_, nodeReads, hreads, -, hstreams, -⟩, -⟩ :=
    loop_at hp hlen hlt hl
  obtain ⟨rs, hrs, hcol⟩ := hstreams s table.nodes[s] hsc (List.getElem?_eq_getElem hs) hop
  have hin : ∀ r ∈ rs, r ∈ lcs[l].reads := fun r hr => by
    rw [hreads]
    exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_left _
      (List.mem_flatten.mpr ⟨rs, hrs, hr⟩)))
  have hN : 0 < table.loops.length := by omega
  have ho : enclosing lcs lcs[l].index table.loops.length (some l) = some lcs[l] := by
    obtain ⟨M, hM⟩ : ∃ M, table.loops.length = M + 1 := ⟨table.loops.length - 1, by omega⟩
    rw [hM]
    simp [enclosing, Array.getElem?_eq_getElem hl]
  have hidx : ∀ z, (passFrame lcs table.loops.length (some l) z).index = lcs[l].global z :=
    fun z => by simp [Iteration.index, passFrame, passInside_head hl z hN]
  refine ⟨hl, by omega, fun C hC hm y hy y' hy' => ⟨?_, fun off hoff => ?_⟩⟩
  · have hg := column_stable hp hlen hl hC hm ho hcol Nat.one_pos
      (eq_stable (List.mem_append_right _ hk) (List.mem_append_right _ hk1)) hin hy hy'
    dsimp only at hg ⊢
    rw [hidx, hidx, hg, runsAt_class hcx hp hlen hs hsc hl hC hm hy hy']
  · dsimp only at hoff
    simp only [pure, Except.pure, Except.ok.injEq] at hoff
    split at hoff
    · cases hrow : b.rows[s]? with
      | none =>
        simp only [hrow, Option.getD_none, Option.some.injEq] at hoff
        exact lt_passSpan (.inl (by omega))
      | some x =>
        simp only [hrow, Option.getD_some, Option.some.injEq] at hoff
        subst hoff
        exact lt_passSpan (.inr (.inl ⟨s, hrow, hsc⟩))
    · cases hoff

theorem env_scope {cx : Context} {index : ℕ} {table : Graph.Table} {base : Base}
    {b : Certificate.Body} {k l : ℕ}
    (h : ((Env.of cx index table base b lcs).scopes[k]?).getD none = some l) :
    k < table.nodes.length ∧ scope table (base.nodes + k) = some l := by
  by_cases hk : k < table.nodes.length
  · exact ⟨hk, by rw [← scopes_of hk]; exact h⟩
  · simp [Env.of, hk] at h

/-- Frames of loop `l` that `neededIn` names for a group of roots: whether the group is
needed and its row take one value on each pass class, inside the rows the cut reads. -/
theorem neededIn_classes (hcx : cx = Context.of cx.graph)
    (htab : cx.graph.tables[index]? = some table)
    (hp : passClasses cx index table (base cx.graph index) b fixed cutBound = .ok lcs)
    (hlen : b.loops.length = table.loops.length) (hrec : records cx index table b = .ok ())
    (hfirst : ∀ (e : ℕ) (L : Graph.Loop), table.loops[e]? = some L →
      (base cx.graph index).nodes ≤ L.nodes.1)
    {r : Certificate.Roots} (hr : r ∈ b.roots) {l : ℕ}
    {at_ : Iteration → Except Refusal (Option ℕ)}
    (hin : neededIn (Env.of cx index table (base cx.graph index) b lcs) b r =
      .ok (some l, at_)) :
    ClassNeeds lcs table (base cx.graph index) b l at_ := by
  have hnames := records_names hrec r hr
  have hsize := (passClasses_at hp hlen).1
  have hroot : ∀ {e : ℕ} {L : Graph.Loop}, table.loops.zipIdx.find?
      (fun x => x.1.states.any fun st => st.node == e) = some (L, l) →
      table.loops[l]? = some L := fun h =>
    List.mem_zipIdx_iff_getElem?.mp (List.mem_of_find?_eq_some h)
  unfold neededIn at hin
  split at hin
  · rename_i n _ _
    simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hin
    obtain ⟨hsc, rfl⟩ := hin
    obtain ⟨hkn, hsc'⟩ := env_scope hsc
    simp only [Env.of_row]
    exact needs_runs hcx hp hlen hkn hsc'
  · rename_i n _ _
    simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hin
    obtain ⟨hsc, rfl⟩ := hin
    obtain ⟨hkn, hsc'⟩ := env_scope hsc
    simp only [Env.of_row]
    exact needs_runs hcx hp hlen hkn hsc'
  · rename_i state path _ _
    dsimp only at hin
    obtain ⟨⟨L, k⟩, hloop, hin⟩ := bind_ok.mp hin
    split at hloop
    · rename_i found hfind
      simp only [pure, Except.pure, Except.ok.injEq] at hloop
      subst hloop
      simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq, Option.some.injEq] at hin
      obtain ⟨rfl, rfl⟩ := hin
      exact needs_step hcx hp hlen (hroot hfind) path _
    · simp [throw, throwThe, MonadExceptOf.throw] at hloop
  · rename_i state _ _
    dsimp only at hin
    obtain ⟨⟨L, k⟩, hloop, hin⟩ := bind_ok.mp hin
    split at hloop
    · rename_i found hfind
      simp only [pure, Except.pure, Except.ok.injEq] at hloop
      subst hloop
      simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq, Option.some.injEq] at hin
      obtain ⟨rfl, rfl⟩ := hin
      exact needs_open hp hlen (hroot hfind)
    · simp [throw, throwThe, MonadExceptOf.throw] at hloop
  case h_5 | h_6 =>
    rename_i e _ hdem
    rw [hdem] at hnames
    simp only [Context.names, inRange, Bool.and_eq_true, decide_eq_true_eq] at hnames
    obtain ⟨⟨he1, he2⟩, -⟩ := hnames
    obtain ⟨j, rfl⟩ : ∃ j, e = (base cx.graph index).effects + j :=
      ⟨e - (base cx.graph index).effects, by omega⟩
    have hj : j < table.effects.length := by omega
    have hce := context_effects htab hj
    rw [← hcx] at hce
    have hsel : table.effects[j].owner = some ((base cx.graph index).loops + l) →
        table.effects[j].selector ∈ marksOn cx table (base cx.graph index) l :=
      effect_marksOn cx (List.getElem_mem hj)
    dsimp only at hin
    split at hin
    · rename_i effect heff
      change cx.effects[(base cx.graph index).effects + j]? = some effect at heff
      rw [hce, Option.some.injEq] at heff
      subst heff
      split at hin
      · rename_i a ha
        split at hin
        · split at hin
          · rename_i hnone
            obtain ⟨-, -, hin⟩ := bind_ok.mp hin
            obtain ⟨-, -, hown⟩ := within_ok hin
            rw [(hown l rfl).1] at hnone
            simp at hnone
          · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hin
        · rename_i k hsa
          split at hin
          · rename_i hkeq
            obtain ⟨ready, hready, hin⟩ := bind_ok.mp hin
            obtain ⟨rfl, -, hown⟩ := within_ok hin
            obtain ⟨hown, hlt⟩ := hown l rfl
            simp only [pure, Except.pure, Except.ok.injEq] at hready
            subst hready
            refine needs_marked hcx hp hlen hlt (hsel hown) (fun _ => ?_) _
            rw [hown, beq_iff_eq, Option.some.injEq] at hkeq
            obtain rfl : k = l := by omega
            obtain ⟨L, hL, hrun, -⟩ := scope_some hsa
            have ha : (base cx.graph index).nodes ≤ a := le_trans (hfirst _ L hL) hrun.1
            have hsc' : scope table ((base cx.graph index).nodes +
                (a - (base cx.graph index).nodes)) = some k := by
              rw [Nat.add_sub_of_le ha]
              exact hsa
            rw [Env.of_row]
            show (b.rows[a - (base cx.graph index).nodes]?).getD 0 < _
            cases hrow : b.rows[a - (base cx.graph index).nodes]? with
            | none => exact lt_passSpan (.inl (Nat.zero_le _))
            | some x => exact lt_passSpan (.inr (.inl ⟨_, hrow, hsc'⟩))
          · split at hin
            · rename_i row hreach
              obtain ⟨ready, hready, hin⟩ := bind_ok.mp hin
              obtain ⟨rfl, -, hown⟩ := within_ok hin
              obtain ⟨hown, hlt⟩ := hown l rfl
              simp only [pure, Except.pure, Except.ok.injEq] at hready
              subst hready
              refine needs_marked hcx hp hlen hlt (hsel hown) (fun _ => ?_) _
              obtain ⟨k', L, bl, hL, hbl, hpar, hrow⟩ := reach_child _ _ _ hreach
              rw [hown] at hpar
              exact lt_passSpan (.inr (.inr (.inr ⟨L, bl, zip_mem hL hbl, hpar, by omega⟩)))
            · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hin
      · simp [throw, throwThe, MonadExceptOf.throw] at hin
    · simp [throw, throwThe, MonadExceptOf.throw] at hin
  case h_7 =>
    rename_i call res _ hdem
    rw [hdem] at hnames
    simp only [Context.names, inRange, Bool.and_eq_true, decide_eq_true_eq] at hnames
    obtain ⟨⟨hc1, hc2⟩, -⟩ := hnames
    obtain ⟨j, rfl⟩ : ∃ j, call = (base cx.graph index).calls + j :=
      ⟨call - (base cx.graph index).calls, by omega⟩
    have hj : j < table.calls.length := by omega
    have hcc := context_calls htab hj
    rw [← hcx] at hcc
    dsimp only at hin
    split at hin
    · rename_i c hc
      change cx.calls[(base cx.graph index).calls + j]? = some c at hc
      rw [hcc, Option.some.injEq] at hc
      subst hc
      obtain ⟨rfl, -, hown⟩ := within_ok hin
      obtain ⟨hown, hlt⟩ := hown l rfl
      have hown' : table.calls[j].owner = some ((base cx.graph index).loops + l) := hown
      refine needs_marked hcx hp hlen hlt ?_ (fun _ => ?_) _
      · simp only [marksOn, List.mem_append]
        exact .inr (List.mem_map.mpr ⟨_, List.mem_filter.mpr
          ⟨List.getElem_mem hj, by simp [hown']⟩, rfl⟩)
      · cases hfind : b.calls.find? (·.index == (base cx.graph index).calls + j) with
        | none => exact lt_passSpan (.inl (Nat.zero_le _))
        | some bc =>
          obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp (List.mem_of_find?_eq_some hfind)
          have hix : bc.index = (base cx.graph index).calls + j := by
            simpa using List.find?_some hfind
          have hlens := congrArg List.length (records_index hrec).2
          simp only [List.length_map, List.length_range'] at hlens
          have hilt : i < table.calls.length := by
            have := (List.getElem?_eq_some_iff.mp hi).1
            omega
          have hmap := congrArg (·[i]?) (records_index hrec).2
          simp [hi, hilt] at hmap
          obtain rfl : j = i := by omega
          exact lt_passSpan (.inr (.inr (.inl
            ⟨_, bc, zip_mem (List.getElem?_eq_getElem hj) hi, hown', rfl⟩)))
    · simp [throw, throwThe, MonadExceptOf.throw] at hin
  case h_8 =>
    rename_i stream k _ hdem
    have hn := hnames
    rw [hdem] at hn
    simp only [Context.names, inRange, Bool.and_eq_true, decide_eq_true_eq] at hn
    obtain ⟨⟨⟨hs1, -⟩, hop⟩, -⟩ := hn
    dsimp only at hin
    split at hin
    · simp [throw, throwThe, MonadExceptOf.throw] at hin
    · rename_i l' hl'
      simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq, Option.some.injEq] at hin
      obtain ⟨rfl, rfl⟩ := hin
      change ((Env.of cx index table (base cx.graph index) b lcs).scopes[stream -
        (base cx.graph index).nodes]?).getD none = _ at hl'
      obtain ⟨hs, hsc⟩ := env_scope hl'
      have hnode := context_nodes htab hs
      rw [← hcx, Nat.add_sub_of_le hs1] at hnode
      rw [hnode] at hop
      simp only [Option.map_some, Option.getD_some] at hop
      have hst : table.nodes[stream - (base cx.graph index).nodes].op = .stream := by
        revert hop
        cases table.nodes[stream - (base cx.graph index).nodes].op <;> simp
      have hbreak : ∀ x ∈ [k, k + 1], x ∈ tieBreaks b
          ((base cx.graph index).nodes + (stream - (base cx.graph index).nodes)) := by
        intro x hx
        unfold tieBreaks
        refine List.mem_flatMap.mpr ⟨r, hr, ?_⟩
        simp only [hdem, Nat.add_sub_of_le hs1, beq_self_eq_true, ↓reduceIte]
        exact hx
      simp only [Env.of_row]
      exact needs_tie hcx hp hlen hs hsc hst (hbreak k (by simp)) (hbreak (k + 1) (by simp))
  case h_9 =>
    simp [pure, Except.pure] at hin

theorem filterMapM_some {α β ε : Type} {f : α → Except ε (Option β)} :
    ∀ {l : List α}, (∀ x ∈ l, ∃ o, f x = .ok o) → ∃ res, l.filterMapM f = .ok res
  | [], _ => ⟨[], rfl⟩
  | a :: l, h => by
    obtain ⟨o, ho⟩ := h a List.mem_cons_self
    obtain ⟨res, hres⟩ := filterMapM_some fun x hx => h x (List.mem_cons_of_mem _ hx)
    rw [List.filterMapM_cons, ho]
    cases o with
    | none => exact ⟨res, hres⟩
    | some y => exact ⟨y :: res, by rw [hres]; rfl⟩

/-- Where `neededBoxes` names boxes for group `r` of loop `l`, each frame of
the loop lies in a class `meeting` lists for one of them or needs no group there. -/
theorem neededBoxes_cover {env : Env} (hix : env.classIndex = env.lcs.map ClassIndex.of)
    (hp : passClasses env.cx env.index env.table env.base env.body fixed cutBound = .ok env.lcs)
    (hf : iterations env.cx env.index env.table env.base env.body = .ok env.frames)
    (hlen : env.body.loops.length = env.table.loops.length) {b : Certificate.Body}
    {r : Certificate.Roots} {l : ℕ} {at_ : Iteration → Except Refusal (Option ℕ)}
    (hin : neededIn env b r = .ok (some l, at_)) {boxes : List (List Progression)}
    (honly : neededBoxes env r = .ok (some boxes)) {q : ℕ} {it : Iteration}
    (hq : env.frames.at (some l) q = some it) {y : List ℕ}
    (hyq : (passList env.lcs env.table.loops.length (some l))[q]? = some y)
    {D : List Progression} (hD : D ∈ frameBoxes env.lcs (some l)) (hy : y ∈ points D) :
    D ∈ boxes.flatMap (fun B => (env.meeting (some l) B).map Prod.fst) ∨ at_ it = .ok none := by
  unfold neededBoxes at honly
  split at honly
  · rename_i stream k hkind hdemand
    split at honly
    · rename_i l' hscope
      obtain ⟨x, hx, honly⟩ := bind_ok.mp honly
      simp only [pure, Except.pure, Except.ok.injEq, Option.some.injEq] at honly
      subst honly
      unfold neededIn at hin
      simp only [hkind, hdemand, hscope, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq,
        Option.some.injEq] at hin
      obtain ⟨rfl, rfl⟩ := hin
      by_cases hidx : it.index = k
      · left
        have hqk : q = k := (at_index hf hlen hq).symm.trans hidx
        subst hqk
        have hxy : x = some y := (pointOf_at hp hlen hx).trans hyq
        subst hxy
        obtain ⟨c, hc⟩ := List.mem_iff_getElem?.mp hD
        obtain ⟨I, hI, -⟩ := mem_boxInter.mpr ⟨hy, singles_mem_points y⟩
        refine List.mem_flatMap.mpr ⟨y.map fun v => ⟨v, 1, 1⟩, by simp, ?_⟩
        exact List.mem_map.mpr ⟨(D, c), (mem_meeting hix hp hlen).mpr ⟨hc, by simp [hI]⟩, rfl⟩
      · right
        simp [hidx]
    · simp [pure, Except.pure] at honly
  · simp [pure, Except.pure] at honly

/-- Each row `needed` gives lies at or before the last row of a pair
`neededClasses` gives, and where that last row is inside the block, every fixed
column of Π reads alike on the row and on the pair's first row in every block. -/
theorem needed_classes {fs : List FixedColumn} {h : Certificate.Height} {n : ℕ}
    (hcx : cx = Context.of cx.graph) (htab : cx.graph.tables[index]? = some table)
    (hp : passClasses cx index table (base cx.graph index) b (fixedRows fs h n) cutBound = .ok lcs)
    (hlen : b.loops.length = table.loops.length) (hrec : records cx index table b = .ok ())
    (hfirst : ∀ (e : ℕ) (L : Graph.Loop), table.loops[e]? = some L →
      (base cx.graph index).nodes ≤ L.nodes.1)
    {r : Certificate.Roots} (hr : r ∈ b.roots) {cs : List (ℕ × ℕ)}
    (hc : neededClasses (Env.of cx index table (base cx.graph index) b lcs) b r =
      .ok cs) :
    ∃ rows, needed (Env.of cx index table (base cx.graph index) b lcs) b r = .ok rows ∧
      ∀ row ∈ rows, ∃ c ∈ cs, row ≤ c.2 ∧ (c.2 < h.block → ∀ f ∈ fs, ∀ blk,
        blk < h.blocks → f.shape.valueAtRow (blk * h.block + row) n =
          f.shape.valueAtRow (blk * h.block + c.1) n) := by
  have hf : iterations cx index table (base cx.graph index) b =
      .ok (Env.of cx index table (base cx.graph index) b lcs).frames :=
    iterations_eq (env := Env.of cx index table (base cx.graph index) b lcs) hcx hp hlen
  set frames := (Env.of cx index table (base cx.graph index) b lcs).frames
  unfold neededClasses at hc
  obtain ⟨⟨sc, at_⟩, hin, hc⟩ := bind_ok.mp hc
  obtain ⟨only, honly, hc⟩ := bind_ok.mp hc
  simp only [Env.of] at hc
  have hbox := filterMapM_ok hc
  have hall : ∀ it ∈ frames.list sc, ∃ o, at_ it = .ok o ∧ ∀ off, o = some off →
      ∃ c ∈ cs, it.row + off ≤ c.2 ∧ (c.2 < h.block → ∀ f ∈ fs, ∀ blk,
        blk < h.blocks → f.shape.valueAtRow (blk * h.block + (it.row + off)) n =
          f.shape.valueAtRow (blk * h.block + c.1) n) := by
    cases sc with
    | none =>
      intro it hit
      simp only [Frames.list, List.mem_singleton] at hit
      subst hit
      obtain ⟨o, ho, hmem⟩ := hbox [] (by simp [frameBoxes])
      obtain ⟨o', ho', hpure⟩ := bind_ok.mp ho
      simp only [pure, Except.pure, Except.ok.injEq] at hpure
      have htop : passFrame lcs table.loops.length none (pointAt [] []) = Iteration.top := by
        simp [passFrame, passRow, passInside, Iteration.top]
      refine ⟨o', by rw [← htop]; exact ho', fun off hoff => ?_⟩
      subst hoff
      rw [← hpure] at hmem
      refine ⟨_, hmem _ rfl, by simp [passRow, Iteration.top], fun _ f _ blk _ => ?_⟩
      simp [passFrame, passRow, Iteration.top]
    | some l =>
      obtain ⟨hl, hlt, hcls⟩ := neededIn_classes hcx htab hp hlen hrec hfirst hr hin
      intro it hit
      obtain ⟨q, hq⟩ : ∃ q, frames.at (some l) q = some it := by
        simp only [Frames.list] at hit
        cases hi : frames.its[l]? with
        | none => simp [hi] at hit
        | some its =>
          simp only [hi, Option.map_some, Option.getD_some] at hit
          obtain ⟨q, hq⟩ := List.mem_iff_getElem?.mp hit
          exact ⟨q, by simpa [Frames.at, hi] using hq⟩
      obtain ⟨-, D, hD, y, hy, hyq, hit'⟩ := frame_class hcx hf hp hlen hq
      have hwalk : D ∈ (match some l, only with
          | some l, some boxes => boxes.flatMap fun B =>
            ((Env.of cx index table (base cx.graph index) b lcs).meeting (some l) B).map Prod.fst
          | _, _ => frameBoxes lcs (some l)) ∨ at_ it = .ok none := by
        cases only with
        | none => exact .inl hD
        | some boxes =>
          exact neededBoxes_cover (env := Env.of cx index table (base cx.graph index) b lcs)
            rfl hp hf hlen hin honly hq hyq hD hy
      subst hit'
      obtain ⟨C, hC, hm, rfl⟩ := frameBoxes_mem hl _ hD
      have hy0 := first_mem (classes_cut hp hlen hl C hC)
      obtain ⟨heq, hspan⟩ := hcls C hC hm _ hy _ hy0
      rcases hwalk with hwalk | hnone
      swap
      · exact ⟨none, hnone, fun _ h => by cases h⟩
      obtain ⟨o, ho, hmem⟩ := hbox C.box hwalk
      obtain ⟨o', ho', hpure⟩ := bind_ok.mp ho
      simp only [pure, Except.pure, Except.ok.injEq] at hpure
      refine ⟨o', heq.trans ho', fun off hoff => ?_⟩
      subst hoff
      have hoff := hspan off (heq.trans ho')
      have hle := row_le_last hp hlen hl hC hm hy
      have hle0 := row_le_last hp hlen hl hC hm hy0
      rw [← hpure] at hmem
      refine ⟨_, hmem _ rfl, by dsimp only; omega, fun hlast f hfm blk hblk => ?_⟩
      dsimp only at hlast ⊢
      exact fixed_row_stable hp hlen hl (by omega) hC hm hy hy0 hfm hoff (by omega) (by omega)
        hblk
  obtain ⟨rows, hrows⟩ := filterMapM_some (l := frames.list sc)
    (f := fun it => do let o ← at_ it; pure (o.map (it.row + ·))) fun it hit => by
      obtain ⟨o, ho, -⟩ := hall it hit
      exact ⟨o.map (it.row + ·), by simp only [ho, bind, Except.bind, pure, Except.pure]⟩
  refine ⟨rows, ?_, fun row hrow => ?_⟩
  · unfold needed
    rw [hin]
    exact hrows
  · obtain ⟨it, hit, hfit⟩ := filterMapM_mem _ hrows row hrow
    obtain ⟨o, ho, hfit⟩ := bind_ok.mp hfit
    obtain ⟨o', ho', hcov⟩ := hall it hit
    obtain rfl := Except.ok.inj (ho.symm.trans ho')
    simp only [pure, Except.pure, Except.ok.injEq] at hfit
    obtain ⟨off, hoff, rfl⟩ := Option.map_eq_some_iff.mp hfit
    exact hcov off hoff

/-- Once `gated` accepts on pass classes and block classes, `Gated` holds in every frame of
the table's loops. Each transition then has its next row inside the block, and the control
bit of each gated group is on, in every block, at each row the group is needed on. -/
theorem gated_frames {t : Table} {fs : List FixedColumn} (hfs : SeatPins t fs)
    {o : Certificate.Offsets} {h : Certificate.Height} {n : ℕ}
    (hcx : cx = Context.of cx.graph) (htab : cx.graph.tables[index]? = some table)
    (hp : passClasses cx index table (base cx.graph index) b (fixedRows fs h n) cutBound = .ok lcs)
    (hlen : b.loops.length = table.loops.length) (hrec : records cx index table b = .ok ())
    (hfirst : ∀ (e : ℕ) (L : Graph.Loop), table.loops[e]? = some L →
      (base cx.graph index).nodes ≤ L.nodes.1)
    (hg : gated (Env.of cx index table (base cx.graph index) b lcs) o h n b (fixedRows fs h n)
      cutBound = .ok ()) :
    Gated (Env.of cx index table (base cx.graph index) b lcs) t o h n b := by
  unfold gated at hg
  simp only [Env.gateAt_eq, pinSlots, fixedReadAt_keyedBy] at hg
  obtain ⟨⟨⟩, htr, hg⟩ := bind_ok.mp hg
  obtain ⟨⟨⟩, hgr, -⟩ := bind_ok.mp hg
  refine ⟨fun r hr hk => ?_, fun r hr hk s hs => ?_⟩
  · have hx := forIn_each (by yields) htr r hr
    simp only [hk, beq_self_eq_true, ↓reduceIte] at hx
    obtain ⟨cs, hcs, hx⟩ := bind_ok.mp hx
    obtain ⟨⟨⟩, hx, -⟩ := bind_ok.mp hx
    obtain ⟨rows, hrows, hcov⟩ := needed_classes hcx htab hp hlen hrec hfirst hr hcs
    refine ⟨rows, hrows, fun row hrow => ?_⟩
    obtain ⟨⟨first, last⟩, hc, hle, -⟩ := hcov row hrow
    have hle' : row ≤ last := hle
    have hy := forIn_each (by yields) hx (first, last) hc
    obtain ⟨⟨⟩, hreq, -⟩ := bind_ok.mp hy
    rw [require_ok, decide_eq_true_eq] at hreq
    omega
  · have hx := forIn_each (by yields) hgr r hr
    generalize hkind : r.kind = kind at hk hx
    rw [hs] at hx
    cases kind
    all_goals try exact absurd rfl hk
    all_goals
      simp only at hx
      split at hx
      · rename_i s' control hfind
        obtain ⟨F, hF, hx⟩ := bind_ok.mp hx
        obtain ⟨f, hf, rfl, hpin, -⟩ := fixedRead_ok hfs hF
        obtain ⟨cs, hcs, hx⟩ := bind_ok.mp hx
        obtain ⟨⟨⟩, hx, -⟩ := bind_ok.mp hx
        obtain ⟨rows, hrows, hcov⟩ := needed_classes hcx htab hp hlen hrec hfirst hr hcs
        refine ⟨s', control, f.shape, rows, hfind, hpin, hrows, fun row hrow => ?_⟩
        obtain ⟨⟨first, last⟩, hc, hle, hfix⟩ := hcov row hrow
        have hle' : row ≤ last := hle
        have hy := forIn_each (by yields) hx (first, last) hc
        obtain ⟨⟨⟩, h1, hy⟩ := bind_ok.mp hy
        rw [require_ok, decide_eq_true_eq] at h1
        refine ⟨by omega, fun blk hblk => ?_⟩
        rw [hfix h1 f hf blk hblk]
        split at hy
        · rename_i rws hrws
          obtain ⟨at0, hat0, hval⟩ := rowClasses_cover hrws hblk Nat.one_pos
          have hval' := hval _ List.mem_cons_self
          simp only [FixedRead.of, Nat.add_zero] at hval'
          rw [hval']
          obtain ⟨⟨⟩, hz, -⟩ := bind_ok.mp hy
          have hw := forIn_each (by yields) hz at0 hat0
          obtain ⟨⟨⟩, h2, -⟩ := bind_ok.mp hw
          rw [require_ok] at h2
          simpa [FixedRead.of] using h2
        · cases hy
      · cases hx

end Needs

end Heka.Sound
