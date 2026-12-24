-- SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
-- SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
-- SPDX-License-Identifier: MIT OR Apache-2.0

module

public import Heka.Sound.Block
public import Heka.Sound.Passes.Frames

/-!
# Publishes found on the classes

`slots` reads the publishes of the main table in the order G's run makes them, the order
`walk` states by visiting every pass of every loop. `walkClasses` lists the same publishes
and visits only the passes whose block, inner loops included, makes one, the passes
inside the boxes `publishingOf` builds from the classes of the loops. On each pass it
walks the effects and loops of its block in the order `walkSteps` lists once per scope,
the order `walk` meets them node by node (`walkClasses_eq`). A pass outside those boxes
makes no publish under `walk` (`walk_quiet`), the counters of a run that fall inside them
are those `publishingAt` reads off the chosen trees of the loop and of the loops inside
it (`publishingAt_index`), and where `walkClasses` accepts, `walk` accepts with the same
list (`walkClasses_walk`), the list the proofs of the public vector read (`slots_split`).
-/

@[expose] public section

namespace Heka.Sound

open Statement Hekate Heka.Check

variable {fixed : List FixedRead}
variable {cutBound : ℕ}

section Steps

/-- Whether `walkClasses` lists effect `e` of
the block of scope `owner` in its pass at point `x`. -/
def walkRunsC (env : Env) (owner : Option ℕ) (x : List ℕ) (e : Graph.Effect) :
    Except Refusal Bool :=
  match e.kind, Graph.marks env.cx.graph (passInside env.lcs x env.table.loops.length owner)
      e.selector with
  | .assert, _ => pure false
  | .publish, some m => pure m
  | .publish, none => throw (.record env.index "a publish runs on a column of no loop it is in")

/-- List of `walkClasses` grown by effects `es` of the block
of scope `owner` in its pass at `x`, each it lists. -/
def walkDueC (env : Env) (owner : Option ℕ) (x : List ℕ) (es : List Graph.Effect)
    (out : List Walk) : Except Refusal (List Walk) :=
  es.foldlM (fun out e => do
    if ← walkRunsC env owner x e then
      pure (out ++ [(e, owner, ((owner.bind (env.lcs[·]?)).map (·.global x)).getD 0)])
    else pure out) out

/-- List of `walkClasses` for the run of loop `l` in the pass of its parent at `x`, each pass
`publishingAt` gives in turn on the loop's steps, and none where the loop does not run there. -/
def loopWalkC (env : Env) (pubs : Array (List ChosenIndex))
    (steps : Array (List WalkStep)) (fuel : ℕ) (x : List ℕ) (l : ℕ) :
    Except Refusal (List Walk) :=
  if (env.lcs[l]?).any (runsOn · x) then
    (publishingAt (pubs.getD l []) x).foldlM (fun out j =>
      (out ++ ·) <$> walkClasses env pubs steps fuel (some l) (x ++ [j]) (steps.getD l [])) []
  else pure []

/-- Step of `walkClasses` at node `n` of the block of scope
`owner` in its pass at `x`, as `walkStep` steps `walk`. -/
def walkStepC (env : Env) (pubs : Array (List ChosenIndex))
    (steps : Array (List WalkStep)) (fuel : ℕ) (owner : Option ℕ) (x : List ℕ)
    (s : List Graph.Effect × List Walk × ℕ) (n : ℕ) :
    Except Refusal (List Graph.Effect × List Walk × ℕ) := do
  let out ← walkDueC env owner x (s.1.partition (·.after ≤ n)).1 s.2.1
  if n < s.2.2 then return ((s.1.partition (·.after ≤ n)).2, out, s.2.2)
  let here := env.table.loops.zipIdx.filter fun y =>
    y.1.parent == owner.map (· + env.base.loops) && y.1.nodes.1 == n
  let out ← here.foldlM (fun out y => (out ++ ·) <$> loopWalkC env pubs steps fuel x y.2) out
  pure ((s.1.partition (·.after ≤ n)).2, out,
    here.foldl (fun next y => max next (n + y.1.nodes.2)) n)

/-- `walkDueC` on the array `walkClasses` grows. -/
def walkDueA (env : Env) (owner : Option ℕ) (x : List ℕ) (es : List Graph.Effect)
    (out : Array Walk) : Except Refusal (Array Walk) :=
  es.foldlM (fun out e => do
    if ← walkRunsC env owner x e then
      pure (out.push (e, owner, ((owner.bind (env.lcs[·]?)).map (·.global x)).getD 0))
    else pure out) out

/-- `loopWalkC` appended to the array `walkClasses` grows. -/
def loopWalkA (env : Env) (pubs : Array (List ChosenIndex))
    (steps : Array (List WalkStep)) (fuel : ℕ) (x : List ℕ) (l : ℕ) (out : Array Walk) :
    Except Refusal (Array Walk) :=
  if (env.lcs[l]?).any (runsOn · x) then
    (publishingAt (pubs.getD l []) x).foldlM (fun out j => (fun w : List Walk => out ++ w) <$>
      walkClasses env pubs steps fuel (some l) (x ++ [j]) (steps.getD l [])) out
  else pure out

/-- `walkStepC` on the array `walkClasses` grows. -/
def walkStepA (env : Env) (pubs : Array (List ChosenIndex))
    (steps : Array (List WalkStep)) (fuel : ℕ) (owner : Option ℕ) (x : List ℕ)
    (s : List Graph.Effect × Array Walk × ℕ) (n : ℕ) :
    Except Refusal (List Graph.Effect × Array Walk × ℕ) := do
  let out ← walkDueA env owner x (s.1.partition (·.after ≤ n)).1 s.2.1
  if n < s.2.2 then return ((s.1.partition (·.after ≤ n)).2, out, s.2.2)
  let here := env.table.loops.zipIdx.filter fun y =>
    y.1.parent == owner.map (· + env.base.loops) && y.1.nodes.1 == n
  let out ← here.foldlM (fun out y => loopWalkA env pubs steps fuel x y.2 out) out
  pure ((s.1.partition (·.after ≤ n)).2, out,
    here.foldl (fun next y => max next (n + y.1.nodes.2)) n)

/-- What `walkClasses` does on an effect or a loop of its block, on the array it grows. -/
def walkActA (env : Env) (pubs : Array (List ChosenIndex))
    (steps : Array (List WalkStep)) (fuel : ℕ) (owner : Option ℕ) (x : List ℕ)
    (out : Array Walk) : WalkStep → Except Refusal (Array Walk)
  | .effect e => walkDueA env owner x [e] out
  | .loop l => loopWalkA env pubs steps fuel x l out

/-- Fold whose step a map `g` of its state carries onto the step of another
fold gives, mapped by `g`, the other fold from the mapped start. -/
theorem foldlM_hom {m : Type → Type} [Monad m] [LawfulMonad m] {α σ τ : Type} (g : σ → τ)
    {f : σ → α → m σ} {f' : τ → α → m τ} (hf : ∀ s a, g <$> f s a = f' (g s) a) :
    ∀ (l : List α) (s : σ), g <$> l.foldlM f s = l.foldlM f' (g s)
  | [], s => by simp
  | a :: l, s => by
    rw [List.foldlM_cons, List.foldlM_cons, ← hf, map_bind, bind_map_left]
    congr 1
    funext s'
    exact foldlM_hom g hf l s'

theorem walkDueA_toList (env : Env) (owner : Option ℕ) (x : List ℕ) (es : List Graph.Effect)
    (out : Array Walk) : Array.toList <$> walkDueA env owner x es out =
      walkDueC env owner x es out.toList := by
  unfold walkDueA walkDueC
  refine foldlM_hom Array.toList (fun out e => ?_) es out
  simp only [map_bind]
  congr 1
  funext b
  cases b <;> simp

theorem loopWalkA_toList (env : Env) (pubs : Array (List ChosenIndex))
    (steps : Array (List WalkStep)) (fuel : ℕ) (x : List ℕ) (l : ℕ) (out : Array Walk) :
    Array.toList <$> loopWalkA env pubs steps fuel x l out =
      (out.toList ++ ·) <$> loopWalkC env pubs steps fuel x l := by
  unfold loopWalkA loopWalkC
  split
  · rw [foldlM_hom Array.toList (f' := fun acc j =>
      (acc ++ ·) <$> walkClasses env pubs steps fuel (some l) (x ++ [j]) (steps.getD l []))
      (fun acc j => by simp [Functor.map_map]), foldlM_append]
  · simp

/-- `walkDueA` on effects `es` does the steps of those effects in turn. -/
theorem walkDueA_steps (env : Env) (pubs : Array (List ChosenIndex))
    (steps : Array (List WalkStep)) (fuel : ℕ) (owner : Option ℕ) (x : List ℕ)
    (es : List Graph.Effect) (out : Array Walk) :
    walkDueA env owner x es out =
      (es.map WalkStep.effect).foldlM (walkActA env pubs steps fuel owner x) out := by
  rw [List.foldlM_map]
  unfold walkDueA
  congr 1
  funext o e
  simp only [walkActA, walkDueA, List.foldlM_cons, List.foldlM_nil, bind_pure]

/-- Fold of `G` over nodes, after the steps `acc` are done, is the steps `F` lists over those
nodes done in turn after them, where `F` lists at each node exactly what `G` does there. -/
theorem foldlM_fuse
    (G : List Graph.Effect × Array Walk × ℕ → ℕ →
      Except Refusal (List Graph.Effect × Array Walk × ℕ))
    (F : List Graph.Effect × Array WalkStep × ℕ → ℕ → List Graph.Effect × Array WalkStep × ℕ)
    (act : Array Walk → WalkStep → Except Refusal (Array Walk))
    (hF : ∀ p acc next out n, (do let o ← acc.toList.foldlM act out; G (p, o, next) n) =
      (do
        let o ← (F (p, acc, next) n).2.1.toList.foldlM act out
        pure ((F (p, acc, next) n).1, o, (F (p, acc, next) n).2.2))) :
    ∀ (ns : List ℕ) p acc next out,
      (do let o ← acc.toList.foldlM act out; ns.foldlM G (p, o, next)) =
      (do
        let o ← (ns.foldl F (p, acc, next)).2.1.toList.foldlM act out
        pure ((ns.foldl F (p, acc, next)).1, o, (ns.foldl F (p, acc, next)).2.2))
  | [], p, acc, next, out => by simp
  | n :: ns, p, acc, next, out => by
    simp only [List.foldlM_cons, List.foldl_cons]
    rw [← bind_assoc, hF p acc next out n, bind_assoc]
    simp only [pure_bind]
    exact foldlM_fuse G F act hF ns _ _ _ out

/-- `walkClasses` on the steps `walkSteps` lists is its fold of `walkStepA` over
the nodes of the block, then the effects left, on the array it grows. -/
theorem walkClasses_eqA (env : Env) (pubs : Array (List ChosenIndex))
    (steps : Array (List WalkStep)) (fuel : ℕ) (owner : Option ℕ) (x : List ℕ) (lo hi : ℕ) :
    walkClasses env pubs steps (fuel + 1) owner x (walkSteps env owner lo hi) = (do
      let s ← (List.range' lo (hi - lo)).foldlM (walkStepA env pubs steps fuel owner x)
        (env.table.effects.filter (·.owner == owner.map (· + env.base.loops)), #[], lo)
      let out ← walkDueA env owner x s.1 s.2.1
      pure out.toList) := by
  have hL : ∀ here : List WalkStep, walkClasses env pubs steps (fuel + 1) owner x here =
      Array.toList <$> here.foldlM (walkActA env pubs steps fuel owner x) #[] := by
    intro here
    rw [walkClasses]
    rw [forIn_yield_foldlM _ _ _ (walkActA env pubs steps fuel owner x) (fun step out => ?_)]
    · simp only [bind_pure_comp]
    · cases step with
      | effect e =>
        dsimp only
        simp only [walkActA, walkDueA, List.foldlM_cons, List.foldlM_nil, bind_pure, map_bind]
        congr 1
        funext b
        split <;> simp
      | loop l =>
        dsimp only
        unfold walkActA loopWalkA
        by_cases hrun : (env.lcs[l]?).any (runsOn · x) = true
        · simp only [hrun, ↓reduceIte]
          rw [forIn_yield_foldlM _ _ _
            (fun (acc : Array Walk) j => (fun w : List Walk => acc ++ w) <$>
              walkClasses env pubs steps fuel (some l) (x ++ [j]) (steps.getD l []))
            (fun j s => ?_)]
          · simp only [bind_pure_comp]
          · simp only [bind_pure_comp, Functor.map_map]
        · simp [hrun]
  have hF : ∀ p acc next out n,
      (do
        let o ← acc.toList.foldlM (walkActA env pubs steps fuel owner x) out
        walkStepA env pubs steps fuel owner x (p, o, next) n) =
      (do
        let o ← (walkStepsAt (env.table.loops.zipIdx.filter
          (·.1.parent == owner.map (· + env.base.loops))) (p, acc, next) n).2.1.toList.foldlM
            (walkActA env pubs steps fuel owner x) out
        pure ((walkStepsAt (env.table.loops.zipIdx.filter
            (·.1.parent == owner.map (· + env.base.loops))) (p, acc, next) n).1, o,
          (walkStepsAt (env.table.loops.zipIdx.filter
            (·.1.parent == owner.map (· + env.base.loops))) (p, acc, next) n).2.2)) := by
    intro p acc next out n
    have hhere : (env.table.loops.zipIdx.filter
        (·.1.parent == owner.map (· + env.base.loops))).filter (·.1.nodes.1 == n) =
          env.table.loops.zipIdx.filter fun y =>
            y.1.parent == owner.map (· + env.base.loops) && y.1.nodes.1 == n := by
      rw [List.filter_filter]
      congr 1
      funext y
      exact Bool.and_comm _ _
    unfold walkStepA walkStepsAt
    simp only [walkDueA_steps env pubs steps fuel owner x, hhere]
    by_cases hlt : n < next
    · simp only [hlt, ↓reduceIte, Array.toList_appendList, List.foldlM_append, bind_assoc]
    · simp only [hlt, ↓reduceIte, Array.toList_appendList, List.foldlM_append, bind_assoc,
        List.foldlM_map]
      rfl
  rw [hL]
  unfold walkSteps
  dsimp only
  rw [Array.toList_appendList, List.foldlM_append]
  have hfuse := foldlM_fuse (walkStepA env pubs steps fuel owner x) _ _ hF
    (List.range' lo (hi - lo))
    (env.table.effects.filter (·.owner == owner.map (· + env.base.loops))) #[] lo #[]
  simp only [List.foldlM_nil, pure_bind] at hfuse
  rw [hfuse, bind_assoc]
  simp only [pure_bind, walkDueA_steps env pubs steps fuel owner x, map_bind, bind_pure_comp]

/-- `walkClasses` on the steps `walkSteps` lists is its fold of
`walkStepC` over the nodes of the block, then the effects left. -/
theorem walkClasses_eq (env : Env) (pubs : Array (List ChosenIndex))
    (steps : Array (List WalkStep)) (fuel : ℕ) (owner : Option ℕ) (x : List ℕ) (lo hi : ℕ) :
    walkClasses env pubs steps (fuel + 1) owner x (walkSteps env owner lo hi) = (do
      let s ← (List.range' lo (hi - lo)).foldlM (walkStepC env pubs steps fuel owner x)
        (env.table.effects.filter (·.owner == owner.map (· + env.base.loops)), [], lo)
      walkDueC env owner x s.1 s.2.1) := by
  have hstep : ∀ (s : List Graph.Effect × Array Walk × ℕ) (n : ℕ),
      (fun s => (s.1, s.2.1.toList, s.2.2)) <$> walkStepA env pubs steps fuel owner x s n =
        walkStepC env pubs steps fuel owner x (s.1, s.2.1.toList, s.2.2) n := by
    intro s n
    unfold walkStepA walkStepC
    simp only [← walkDueA_toList, map_bind, bind_map_left]
    congr 1
    funext out
    split
    · simp
    · simp only [map_bind, map_pure]
      rw [← foldlM_hom Array.toList (f := fun out y => loopWalkA env pubs steps fuel x y.2 out)
        (fun out y => loopWalkA_toList env pubs steps fuel x y.2 out), bind_map_left]
  rw [walkClasses_eqA, ← show (fun s : List Graph.Effect × Array Walk × ℕ =>
      (s.1, s.2.1.toList, s.2.2)) (env.table.effects.filter
        (·.owner == owner.map (· + env.base.loops)), #[], lo) =
      (env.table.effects.filter (·.owner == owner.map (· + env.base.loops)), [], lo) from rfl,
    ← foldlM_hom _ hstep, bind_map_left]
  congr 1
  funext s
  rw [← walkDueA_toList, bind_pure_comp]

end Steps

section Boxes

/-- Boxes holding each pass of loop `l` whose block, inner loops included, makes
a publish or has `walkClasses` refuse one. They are the loop's classes where
a publish of its own runs or is refused, and the boxes of each inner loop with its
counter dropped. `walkClasses` descends into these passes alone. -/
def publishingOf (env : Env) (l : ℕ) : List (List Progression) :=
  let inner := ((List.range env.lcs.size).filter fun c =>
      decide (l < c) && (env.lcs[c]?).any (·.parent == some l)).attach.flatMap fun ⟨c, hc⟩ =>
    have : env.lcs.size - c < env.lcs.size - l := by
      simp only [List.mem_filter, List.mem_range, Bool.and_eq_true, decide_eq_true_eq] at hc
      omega
    (publishingOf env c).map (·.dropLast)
  ownPublishing env l ++ inner
termination_by env.lcs.size - l

/-- Box `ownPublishing` holds for loop `l` is the box of a class the loop runs in. -/
theorem mem_ownPublishing {env : Env} {l : ℕ} {B : List Progression}
    (hB : B ∈ ownPublishing env l) :
    ∃ lc, env.lcs[l]? = some lc ∧ ∃ C ∈ lc.classes, C.member = true ∧ B = C.box := by
  unfold ownPublishing at hB
  cases hl : env.lcs[l]? with
  | none => simp [hl] at hB
  | some lc =>
    simp only [hl] at hB
    obtain ⟨C, hC, rfl⟩ := List.mem_map.mp hB
    obtain ⟨hC, hsel⟩ := List.mem_filter.mp hC
    simp only [Bool.and_eq_true] at hsel
    exact ⟨lc, rfl, C, hC, hsel.1, rfl⟩

/-- Box of each class of loop `l` where a publish of
its own runs or fails is one `publishingOf` holds. -/
theorem publishingOf_own {env : Env} {l : ℕ} {lc : LoopClasses} (hl : env.lcs[l]? = some lc)
    {C : PassClass} (hC : C ∈ lc.classes) (hm : C.member = true)
    (hpub : (env.table.effects.any fun e => (e.kind matches .publish) &&
      e.owner == some (l + env.base.loops) &&
        Graph.marks env.cx.graph (passInside env.lcs (pointAt C.box (C.box.map fun _ => 0))
          env.table.loops.length (some l)) e.selector != some false) = true) :
    C.box ∈ publishingOf env l := by
  rw [publishingOf]
  refine List.mem_append_left _ ?_
  simp only [ownPublishing, hl]
  exact List.mem_map.mpr ⟨C, List.mem_filter.mpr ⟨hC, by rw [hm]; exact hpub⟩, rfl⟩

/-- Box of an inner loop that `publishingOf` holds, its
counter dropped, is one it holds for the loop around it. -/
theorem publishingOf_inner {env : Env} {l c : ℕ} (hlc : l < c) (hc : c < env.lcs.size)
    (hpar : (env.lcs[c]?).any (·.parent == some l) = true) {B : List Progression}
    (hB : B ∈ publishingOf env c) : B.dropLast ∈ publishingOf env l := by
  rw [publishingOf]
  refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨⟨c, ?_⟩, List.mem_attach _ _, ?_⟩)
  · simp only [List.mem_filter, List.mem_range, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨hc, hlc, hpar⟩
  · exact List.mem_map.mpr ⟨B, hB, rfl⟩

/-- Box `publishingOf` holds for loop `l` is one `ownPublishing`
holds for it or a box of an inner loop with its counter dropped. -/
theorem mem_publishingOf {env : Env} {l : ℕ} {B : List Progression}
    (hB : B ∈ publishingOf env l) :
    B ∈ ownPublishing env l ∨
      ∃ c, l < c ∧ c < env.lcs.size ∧ (env.lcs[c]?).any (·.parent == some l) = true ∧
        ∃ B' ∈ publishingOf env c, B = B'.dropLast := by
  rw [publishingOf] at hB
  rcases List.mem_append.mp hB with hown | hinner
  · exact Or.inl hown
  · right
    obtain ⟨⟨c, hc⟩, -, hmap⟩ := List.mem_flatMap.mp hinner
    dsimp only at hmap
    simp only [List.mem_filter, List.mem_range, Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨B', hB', rfl⟩ := List.mem_map.mp hmap
    exact ⟨c, hc.2.1, hc.1, hc.2.2, B', hB', rfl⟩

/-- Boxes `publishingOf` holds for a loop have positive steps and counts, one
progression per counter of the loop, and passes of the loop for points. -/
theorem publishingOf_box {env : Env}
    (h : passClasses env.cx env.index env.table env.base env.body fixed cutBound = .ok env.lcs)
    (hlen : env.body.loops.length = env.table.loops.length) :
    ∀ l (hl : l < env.lcs.size), ∀ B ∈ publishingOf env l,
      (∀ Q ∈ B, 0 < Q.step ∧ 0 < Q.count) ∧ B.length = env.lcs[l].dims.length ∧
        ∀ y ∈ points B, IsPass env.lcs[l] y := by
  have hsize := (passClasses_at h hlen).1
  suffices key : ∀ d l, env.lcs.size - l = d → ∀ (hl : l < env.lcs.size), ∀ B ∈ publishingOf env l,
      (∀ Q ∈ B, 0 < Q.step ∧ 0 < Q.count) ∧ B.length = env.lcs[l].dims.length ∧
        ∀ y ∈ points B, IsPass env.lcs[l] y from fun l => key _ l rfl
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro l hd hl B hB
    rcases mem_publishingOf hB with hown | ⟨c, hlt, hc, hpar, B', hB', rfl⟩
    · obtain ⟨lc, hlc, C, hC, hm, rfl⟩ := mem_ownPublishing hown
      obtain rfl : env.lcs[l] = lc :=
        Option.some.inj ((Array.getElem?_eq_getElem hl).symm.trans hlc)
      have hcut := classes_cut h hlen hl C hC
      refine ⟨fun Q hQ => ⟨step_of_cutBox hcut Q hQ, count_of_cutBox hcut Q hQ⟩, ?_,
        fun y hy => ⟨C, hC, hm, hy⟩⟩
      have hfirst := first_mem hcut
      rw [← length_of_points hfirst]
      exact length_of_ipoints (mem_of_cutBox hcut hfirst)
    · obtain ⟨hsteps, hlenB, hpass⟩ := ih (env.lcs.size - c) (by omega) c rfl hc B' hB'
      have hparc : env.lcs[c].parent = some l := by
        simpa [Array.getElem?_eq_getElem hc] using hpar
      obtain ⟨-, -, -, -, -, -, -, hdims, hruns, -⟩ := loop_at h hlen (by omega) hc
      obtain ⟨hlp, hdl, -⟩ := hdims l hparc
      obtain ⟨B₀, Q, rfl⟩ : ∃ B₀ Q, B' = B₀ ++ [Q] := by
        cases B' using List.reverseRecOn with
        | nil =>
          rw [hdl] at hlenB
          simp at hlenB
        | append_singleton B₀ Q => exact ⟨B₀, Q, rfl⟩
      rw [List.dropLast_concat]
      refine ⟨fun Q' hQ' => hsteps Q' (List.mem_append_left _ hQ'), ?_, fun y hy => ?_⟩
      · rw [List.length_append, List.length_singleton, hdl, List.length_append,
          List.length_singleton] at hlenB
        omega
      · have hQ := hsteps Q (List.mem_append_right _ (List.mem_singleton.mpr rfl))
        have hsnoc : y ++ [Q.first] ∈ points (B₀ ++ [Q]) :=
          mem_points_snoc.mpr ⟨hy, List.mem_range'.mpr ⟨0, hQ.2, by simp⟩⟩
        obtain ⟨D, hD, w, hw, j, -, heq⟩ := (pass_iff h hlen hc _).mp (hpass _ hsnoc)
        obtain ⟨rfl, -⟩ := List.append_inj' heq rfl
        rw [hruns, hparc] at hD
        obtain ⟨C, hC, hm, rfl⟩ := frameBoxes_mem hl D (List.mem_filter.mp hD).1
        exact ⟨C, hC, hm, hw⟩

/-- Values of list `L` sorted without duplicates are the values below `n` where `p`
holds, for `p` holding exactly at the values of `L` and nowhere from `n` on. -/
theorem dedupSorted_mergeSort {L : List ℕ} {p : ℕ → Bool} {n : ℕ}
    (hmem : ∀ j, j ∈ L ↔ p j = true) (hlt : ∀ j, p j = true → j < n) :
    dedupSorted L.mergeSort = (List.range n).filter p := by
  have hsorted := dedupSorted_lt (List.pairwise_mergeSort' (· ≤ ·) L)
  apply List.Perm.eq_of_pairwise (le := fun a b => a ≤ b)
  · intro a b _ _ hab hba
    omega
  · exact hsorted.imp Nat.le_of_lt
  · exact (List.pairwise_lt_range.imp Nat.le_of_lt).sublist List.filter_sublist
  · rw [List.perm_ext_iff_of_nodup (hsorted.imp Nat.ne_of_lt) (List.nodup_range.filter _)]
    intro j
    simp only [mem_dedupSorted, List.mem_mergeSort, List.mem_filter, List.mem_range, hmem j]
    exact ⟨fun hp => ⟨hlt j hp, hp⟩, fun hj => hj.2⟩

/-- Box of positive steps one progression longer than point `x` holds `x ++ [j]`
exactly where its progressions before the last hold `x` and its last holds `j`. -/
theorem holds_snoc_iff {B : List Progression} {x : List ℕ} {j : ℕ} (hs : ∀ Q ∈ B, 0 < Q.step)
    (hlen : B.length = x.length + 1) :
    holds B (x ++ [j]) = true ↔ holds (B.take x.length) x = true ∧
      ∃ Q, B[x.length]? = some Q ∧ j ∈ List.range' Q.first Q.count Q.step := by
  obtain ⟨B₀, Q₀, rfl⟩ : ∃ B₀ Q₀, B = B₀ ++ [Q₀] := by
    cases B using List.reverseRecOn with
    | nil => simp at hlen
    | append_singleton B₀ Q => exact ⟨B₀, Q, rfl⟩
  have hlen₀ : B₀.length = x.length := by simpa using hlen
  have hs₀ : ∀ Q ∈ B₀, 0 < Q.step := fun Q hQ => hs Q (List.mem_append_left _ hQ)
  rw [holds_iff hs, mem_points_snoc, ← holds_iff hs₀, List.take_left' hlen₀, ← hlen₀,
    List.getElem?_concat_length]
  simp

/-- Pieces the indexes `publishingTrees` gives loop `l` list under point `x` are the pieces
at coordinate `x.length` of the boxes `publishingOf` holds for it that hold `x` before it. -/
theorem mem_publishingTrees {env : Env}
    (h : passClasses env.cx env.index env.table env.base env.body fixed cutBound = .ok env.lcs)
    (hlen : env.body.loops.length = env.table.loops.length) {trees : Array ChosenIndex}
    (htrees : ∀ d (hd : d < env.lcs.size), trees[d]? = some (ChosenIndex.of
      env.lcs[d].dims.length (cutTree env.lcs[d].dims env.lcs[d].reads) (ownPublishing env d))) :
    ∀ l (hl : l < env.lcs.size) (x : List ℕ), x.length < env.lcs[l].dims.length → ∀ Q,
      ((∃ t ∈ publishingTrees env trees l, Q ∈ t.under x) ↔
        ∃ B ∈ publishingOf env l, holds (B.take x.length) x = true ∧ B[x.length]? = some Q) := by
  have hsize := (passClasses_at h hlen).1
  suffices key : ∀ d l, env.lcs.size - l = d → ∀ (hl : l < env.lcs.size) (x : List ℕ),
      x.length < env.lcs[l].dims.length → ∀ Q,
      ((∃ t ∈ publishingTrees env trees l, Q ∈ t.under x) ↔
        ∃ B ∈ publishingOf env l, holds (B.take x.length) x = true ∧ B[x.length]? = some Q)
    from fun l => key _ l rfl
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro l hd hl x hx Q
    have hsubl : ∀ D ∈ ownPublishing env l, D ∈ cutBox env.lcs[l].dims env.lcs[l].reads := by
      intro D hD
      obtain ⟨lc, hlc, C, hC, -, rfl⟩ := mem_ownPublishing hD
      obtain rfl : env.lcs[l] = lc :=
        Option.some.inj ((Array.getElem?_eq_getElem hl).symm.trans hlc)
      exact classes_cut h hlen hl C hC
    have hunder := ChosenIndex.under_of hsubl hx Q
    have hany := ChosenIndex.any_of hsubl
    have hinner : ∀ c (hcs : c < env.lcs.size), l < c →
        (env.lcs[c]?).any (·.parent == some l) = true →
        ((∃ t ∈ publishingTrees env trees c, Q ∈ t.under x) ↔
          ∃ B' ∈ publishingOf env c, holds (B'.dropLast.take x.length) x = true ∧
            B'.dropLast[x.length]? = some Q) := by
      intro c hcs hlc hpar
      have hparc : env.lcs[c].parent = some l := by
        simpa [Array.getElem?_eq_getElem hcs] using hpar
      obtain ⟨-, -, -, -, -, -, -, hdims, -, -⟩ := loop_at h hlen (by omega) hcs
      obtain ⟨hlp, hdl, -⟩ := hdims l hparc
      have hxc : x.length < env.lcs[c].dims.length := by
        rw [hdl, List.length_append]
        omega
      rw [ih (env.lcs.size - c) (by omega) c rfl hcs x hxc Q]
      refine exists_congr fun B' => and_congr_right fun hB' => ?_
      have hlenB := (publishingOf_box h hlen c hcs B' hB').2.1
      rw [hdl, List.length_append, List.length_singleton] at hlenB
      have htk : B'.dropLast.take x.length = B'.take x.length := by
        rw [List.dropLast_eq_take, List.take_take, Nat.min_eq_left (by omega)]
      have hgt : B'.dropLast[x.length]? = B'[x.length]? := by
        rw [List.dropLast_eq_take, List.getElem?_take]
        simp only [show x.length < B'.length - 1 by omega, ↓reduceIte]
      rw [htk, hgt]
    rw [publishingTrees]
    constructor
    · rintro ⟨t, ht, hq⟩
      rcases List.mem_append.mp ht with ht | ht
      · rw [htrees l hl] at ht
        have ht' : t = ChosenIndex.of env.lcs[l].dims.length
            (cutTree env.lcs[l].dims env.lcs[l].reads) (ownPublishing env l) := by
          simp only [Option.filter] at ht
          split at ht
          · simpa using ht
          · simp at ht
        subst ht'
        obtain ⟨D, hD, hh, hDq⟩ := hunder.mp hq
        exact ⟨D, by rw [publishingOf]; exact List.mem_append_left _ hD, hh, hDq⟩
      · obtain ⟨⟨c, hc⟩, -, ht⟩ := List.mem_flatMap.mp ht
        dsimp only at ht
        simp only [List.mem_filter, List.mem_range, Bool.and_eq_true, decide_eq_true_eq] at hc
        obtain ⟨B', hB', hh, hBq⟩ := (hinner c hc.1 hc.2.1 hc.2.2).mp ⟨t, ht, hq⟩
        exact ⟨B'.dropLast, publishingOf_inner hc.2.1 hc.1 hc.2.2 hB', hh, hBq⟩
    · rintro ⟨B, hB, hh, hBq⟩
      rcases mem_publishingOf hB with hown | ⟨c, hlc, hcs, hpar, B', hB', rfl⟩
      · refine ⟨_, List.mem_append_left _ ?_, hunder.mpr ⟨B, hown, hh, hBq⟩⟩
        rw [htrees l hl]
        simp [Option.filter, hany.mpr ⟨B, hown⟩]
      · obtain ⟨t, ht, hq⟩ := (hinner c hcs hlc hpar).mpr ⟨B', hB', hh, hBq⟩
        refine ⟨t, List.mem_append_right _
          (List.mem_flatMap.mpr ⟨⟨c, ?_⟩, List.mem_attach _ _, ht⟩), hq⟩
        simp only [List.mem_filter, List.mem_range, Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨hcs, hlc, hpar⟩

/-- Counters `publishingAt` gives a run of loop `l` in the pass of its parent at
point `x`, from the indexes `publishingTrees` gives the loop, are those below its
count whose pass lies in a box `publishingOf` holds for the loop. -/
theorem publishingAt_trees {env : Env}
    (h : passClasses env.cx env.index env.table env.base env.body fixed cutBound = .ok env.lcs)
    (hlen : env.body.loops.length = env.table.loops.length) {trees : Array ChosenIndex}
    (htrees : ∀ d (hd : d < env.lcs.size), trees[d]? = some (ChosenIndex.of
      env.lcs[d].dims.length (cutTree env.lcs[d].dims env.lcs[d].reads) (ownPublishing env d)))
    {l : ℕ} (hl : l < env.lcs.size) {x : List ℕ} (hx : x.length + 1 = env.lcs[l].dims.length) :
    publishingAt (publishingTrees env trees l) x =
      (List.range (env.lcs[l].trip + 1)).filter fun j =>
        (publishingOf env l).any fun B => holds B (x ++ [j]) := by
  unfold publishingAt
  refine dedupSorted_mergeSort (fun j => ?_) (fun j hj => ?_)
  · simp only [List.mem_flatMap, List.any_eq_true]
    constructor
    · rintro ⟨Q, ⟨t, ht, hq⟩, hj⟩
      obtain ⟨B, hB, hh, hBq⟩ := (mem_publishingTrees h hlen htrees l hl x (by omega) Q).mp
        ⟨t, ht, hq⟩
      obtain ⟨hs, hlB, -⟩ := publishingOf_box h hlen l hl B hB
      exact ⟨B, hB, (holds_snoc_iff (fun Q' hQ' => (hs Q' hQ').1) (by omega)).mpr
        ⟨hh, Q, hBq, hj⟩⟩
    · rintro ⟨B, hB, hhold⟩
      obtain ⟨hs, hlB, -⟩ := publishingOf_box h hlen l hl B hB
      obtain ⟨hh, Q, hBq, hj⟩ := (holds_snoc_iff (fun Q' hQ' => (hs Q' hQ').1)
        (by omega)).mp hhold
      obtain ⟨t, ht, hq⟩ := (mem_publishingTrees h hlen htrees l hl x (by omega) Q).mpr
        ⟨B, hB, hh, hBq⟩
      exact ⟨Q, ⟨t, ht, hq⟩, hj⟩
  · obtain ⟨B, hB, hhold⟩ := List.any_eq_true.mp hj
    obtain ⟨hs, -, hpass⟩ := publishingOf_box h hlen l hl B hB
    obtain ⟨D, -, w, -, j', hj', heq⟩ :=
      (pass_iff h hlen hl _).mp (hpass _ ((holds_iff fun Q hQ => (hs Q hQ).1).mp hhold))
    obtain ⟨-, hjj⟩ := List.append_inj' heq rfl
    simp only [List.cons.injEq, and_true] at hjj
    omega

/-- Counters `publishingAt` gives a run of loop `l` in the pass of its parent at
point `x`, from the indexes `publishingIndex` builds, are those below its
count whose pass lies in a box `publishingOf` holds for the loop. -/
theorem publishingAt_index {env : Env}
    (h : passClasses env.cx env.index env.table env.base env.body fixed cutBound = .ok env.lcs)
    (hlen : env.body.loops.length = env.table.loops.length)
    (hix : env.classIndex = env.lcs.map ClassIndex.of) {l : ℕ} (hl : l < env.lcs.size)
    {x : List ℕ} (hx : x.length + 1 = env.lcs[l].dims.length) :
    publishingAt ((publishingIndex env).getD l []) x =
      (List.range (env.lcs[l].trip + 1)).filter fun j =>
        (publishingOf env l).any fun B => holds B (x ++ [j]) := by
  unfold publishingIndex
  dsimp only
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_map, List.getElem?_toArray,
    List.getElem?_range hl, Option.map_some, Option.getD_some]
  refine publishingAt_trees h hlen (fun d hd => ?_) hl hx
  rw [Array.getElem?_map, List.getElem?_toArray, List.getElem?_range hd, Option.map_some, hix,
    Array.getElem?_map, Array.getElem?_eq_getElem hd, Option.map_some, ← env.lcs[d].tree_eq]
  rfl

end Boxes

section Frames

variable {env : Env} (hcx : env.cx = Context.of env.cx.graph)
  (h : passClasses env.cx env.index env.table env.base env.body fixed cutBound = .ok env.lcs)
  (hlen : env.body.loops.length = env.table.loops.length)

/-- Frame `q` of scope `owner` is the frame of the pass `passList` lists there. -/
theorem at_passList {owner : Option ℕ} {q : ℕ}
    (hq : q < (passList env.lcs env.table.loops.length owner).length) :
    env.frames.at owner q = some (passFrame env.lcs env.table.loops.length owner
      (passList env.lcs env.table.loops.length owner)[q]) := by
  rw [at_eq owner q, List.getElem?_eq_getElem hq, Option.map_some]

/-- Exit of loop `c` in frame `q` of its parent is the last pass of its
run on the parent's pass there, none where it does not run there. -/
theorem exitAt_passList {c : ℕ} (hc : c < env.lcs.size) {owner : Option ℕ}
    (hpar : env.lcs[c].parent = owner) {q : ℕ}
    (hq : q < (passList env.lcs env.table.loops.length owner).length) :
    env.frames.exitAt c q =
      if runsOn env.lcs[c] (passList env.lcs env.table.loops.length owner)[q] then
        some (env.lcs[c].global
          ((passList env.lcs env.table.loops.length owner)[q] ++ [env.lcs[c].trip]))
      else none := by
  subst hpar
  rw [exitAt_eq hc q, List.getElem?_eq_getElem hq, Option.bind_some]

include h hlen in
/-- Global index `walkClasses` lists a publish at, on the pass `passList` lists at `q`, is `q`. -/
theorem index_passList {owner : Option ℕ} (hown : ∀ p, owner = some p → p < env.lcs.size)
    {q : ℕ} (hq : q < (passList env.lcs env.table.loops.length owner).length) :
    ((owner.bind (env.lcs[·]?)).map
      (·.global (passList env.lcs env.table.loops.length owner)[q])).getD 0 = q := by
  cases owner with
  | none =>
    simp only [passList, List.length_singleton, Nat.lt_one_iff] at hq
    subst hq
    rfl
  | some p =>
    have hp := hown p rfl
    simp only [Option.bind_some, Array.getElem?_eq_getElem hp, Option.map_some, Option.getD_some]
    exact (passList_spec h hlen p hp).2.2 q hq

/-- Effect `walkClasses` lists on the pass at `x` is one `walk` lists in the frame of that pass. -/
theorem walkRunsC_eq {owner : Option ℕ} {x : List ℕ} {q : ℕ}
    (hat : env.frames.at owner q = some (passFrame env.lcs env.table.loops.length owner x)) :
    walkRunsC env owner x = walkRuns env owner q := by
  funext e
  unfold walkRunsC walkRuns
  rw [hat]
  rfl

/-- Effects `walkClasses` lists on the pass at `x`
are those `walk` lists in the frame of that pass. -/
theorem walkDueC_eq {owner : Option ℕ} {x : List ℕ} {q : ℕ}
    (hat : env.frames.at owner q = some (passFrame env.lcs env.table.loops.length owner x))
    (hq : ((owner.bind (env.lcs[·]?)).map (·.global x)).getD 0 = q) :
    walkDueC env owner x = walkDue env owner q := by
  funext es out
  unfold walkDueC walkDue
  rw [walkRunsC_eq hat, hq]

include h hlen in
/-- Pass of the run of loop `c` on the pass of its parent at `x`, its counter
`j` appended, is a pass of the loop, at the place `passList` lists it. -/
theorem run_pass {c : ℕ} (hc : c < env.lcs.size) {x : List ℕ}
    (hrun : runsOn env.lcs[c] x = true) {j : ℕ} (hj : j < env.lcs[c].trip + 1) :
    IsPass env.lcs[c] (x ++ [j]) ∧
      env.lcs[c].global (x ++ [j]) =
        (env.lcs[c].runsIn.map fun D => lexCount D x).sum * (env.lcs[c].trip + 1) + j ∧
      ∃ hi : env.lcs[c].global (x ++ [j]) <
          (passList env.lcs env.table.loops.length (some c)).length,
        (passList env.lcs env.table.loops.length (some c))[env.lcs[c].global (x ++ [j])] =
          x ++ [j] := by
  obtain ⟨D, hD, hx⟩ := (runsOn_iff h hlen hc x).mp hrun
  have hpass : IsPass env.lcs[c] (x ++ [j]) := (pass_iff h hlen hc _).mpr ⟨D, hD, x, hx, j, hj, rfl⟩
  have hl := pass_length h hlen hc hpass
  rw [List.length_append, List.length_singleton] at hl
  refine ⟨hpass, global_snoc h hlen hc hl j, ?_⟩
  obtain ⟨hmem, -, hidx⟩ := passList_spec h hlen c hc
  obtain ⟨i, hi, hpi⟩ := List.getElem_of_mem ((hmem _).mpr hpass)
  obtain rfl : env.lcs[c].global (x ++ [j]) = i := by rw [← hpi, hidx i hi]
  exact ⟨hi, hpi⟩

end Frames

section Walk

variable {env : Env} (hcx : env.cx = Context.of env.cx.graph)
  (h : passClasses env.cx env.index env.table env.base env.body fixed cutBound = .ok env.lcs)
  (hlen : env.body.loops.length = env.table.loops.length)

/-- Fold appending what `f` gives skips every element `P` rejects where `f` gives nothing. -/
theorem foldlM_skip {α β ε : Type} (f : α → Except ε (List β)) (P : α → Bool) :
    ∀ (l : List α) (init : List β), (∀ a ∈ l, P a = false → f a = .ok []) →
      l.foldlM (fun acc a => (acc ++ ·) <$> f a) init =
        (l.filter P).foldlM (fun acc a => (acc ++ ·) <$> f a) init
  | [], _, _ => rfl
  | a :: l, init, hq => by
    have ih := foldlM_skip f P l
    have hq' : ∀ b ∈ l, P b = false → f b = .ok [] := fun b hb => hq b (List.mem_cons_of_mem a hb)
    cases hP : P a with
    | true =>
      simp only [List.filter_cons, hP, ↓reduceIte, List.foldlM_cons]
      congr 1
      funext w
      exact ih _ hq'
    | false =>
      simp only [List.filter_cons, hP, Bool.false_eq_true, ↓reduceIte, List.foldlM_cons,
        hq a List.mem_cons_self hP]
      simp only [Functor.map, Except.map, bind, Except.bind, List.append_nil]
      exact ih init hq'

/-- Fold appending what `f` gives, where `f` gives nothing on every element, leaves its start. -/
theorem foldlM_quiet {α β ε : Type} (f : α → Except ε (List β)) (l : List α) (init : List β)
    (hq : ∀ a ∈ l, f a = .ok []) : l.foldlM (fun acc a => (acc ++ ·) <$> f a) init = .ok init := by
  rw [foldlM_skip f (fun _ => false) l init fun a ha _ => hq a ha]
  simp only [List.filter_false, List.foldlM_nil]
  rfl

/-- Effects `walk` lists none of leave its list as it was. -/
theorem walkDue_quiet {owner : Option ℕ} {q : ℕ} :
    ∀ (es : List Graph.Effect) (out : List Walk), (∀ e ∈ es, walkRuns env owner q e = .ok false) →
      walkDue env owner q es out = .ok out
  | [], _, _ => rfl
  | e :: es, out, hq => by
    unfold walkDue at walkDue_quiet ⊢
    rw [List.foldlM_cons, hq e List.mem_cons_self]
    exact walkDue_quiet es out fun e' he' => hq e' (List.mem_cons_of_mem e he')

include hcx h hlen in
/-- `walkClasses` lists no effect of loop `l` on a pass of
the loop outside the boxes `publishingOf` holds for it. -/
theorem runs_quiet {l : ℕ} (hl : l < env.lcs.size) {x : List ℕ} (hx : IsPass env.lcs[l] x)
    (hquiet : ∀ B ∈ publishingOf env l, holds B x = false) {e : Graph.Effect}
    (he : e ∈ env.table.effects) (hown : e.owner = some (l + env.base.loops)) :
    walkRunsC env (some l) x e = .ok false := by
  obtain ⟨C, hC, hm, hxC⟩ := hx
  have hcut := classes_cut h hlen hl C hC
  have hany : (env.table.effects.any fun e => (e.kind matches .publish) &&
      e.owner == some (l + env.base.loops) &&
      Graph.marks env.cx.graph (passInside env.lcs (pointAt C.box (C.box.map fun _ => 0))
        env.table.loops.length (some l)) e.selector != some false) = false := by
    refine Bool.eq_false_iff.mpr fun hb => ?_
    have hq := hquiet _ (publishingOf_own (Array.getElem?_eq_getElem hl) hC hm hb)
    rw [(holds_iff (step_of_cutBox hcut)).mpr hxC] at hq
    cases hq
  have he' := List.any_eq_false.mp hany e he
  unfold walkRunsC
  cases hk : e.kind with
  | assert => rfl
  | publish =>
    have hsel := effect_marksOn env.cx he (by rw [hown, Nat.add_comm])
    have hstab := marks_stable hcx h hlen hl hsel hC hm (first_mem hcut) hxC
    have hfalse : Graph.marks env.cx.graph (passInside env.lcs
        (pointAt C.box (C.box.map fun _ => 0)) env.table.loops.length (some l)) e.selector =
        some false := by
      simpa [hk, hown] using he'
    rw [← hstab, hfalse]
    rfl

include h hlen in
/-- Pass of an inner loop on a pass outside the boxes `publishingOf` holds
for its parent lies outside the boxes it holds for the inner loop. -/
theorem inner_quiet {l c : ℕ} (hlc : l < c) (hc : c < env.lcs.size)
    (hparc : env.lcs[c].parent = some l) {x : List ℕ}
    (hquiet : ∀ B ∈ publishingOf env l, holds B x = false) (j : ℕ) :
    ∀ B ∈ publishingOf env c, holds B (x ++ [j]) = false := by
  intro B hB
  refine Bool.eq_false_iff.mpr fun hhold => ?_
  obtain ⟨hs, -, -⟩ := publishingOf_box h hlen c hc B hB
  obtain ⟨B₀, Q, rfl⟩ : ∃ B₀ Q, B = B₀ ++ [Q] := by
    cases B using List.reverseRecOn with
    | nil => simp [holds] at hhold
    | append_singleton B₀ Q => exact ⟨B₀, Q, rfl⟩
  have hs₀ : ∀ Q' ∈ B₀, 0 < Q'.step := fun Q' hQ' => (hs Q' (List.mem_append_left _ hQ')).1
  have hx : x ∈ points B₀ :=
    (mem_points_snoc.mp ((holds_iff fun Q' hQ' => (hs Q' hQ').1).mp hhold)).1
  have hB₀ := publishingOf_inner hlc hc (by simp [Array.getElem?_eq_getElem hc, hparc]) hB
  rw [List.dropLast_concat] at hB₀
  have hq := hquiet B₀ hB₀
  rw [(holds_iff hs₀).mpr hx] at hq
  cases hq

include hcx h hlen in
/-- Pass of loop `l` outside the boxes `publishingOf` holds for it makes
no publish under `walk`, at any fuel past the loops from `l` on. -/
theorem walk_quiet : ∀ F l, l < env.lcs.size → env.lcs.size - l ≤ F →
    ∀ q (hq : q < (passList env.lcs env.table.loops.length (some l)).length),
      (∀ B ∈ publishingOf env l,
        holds B (passList env.lcs env.table.loops.length (some l))[q] = false) →
      ∀ lo hi, walk env F (some l) q lo hi = .ok [] := by
  have hsize := (passClasses_at h hlen).1
  have hpb := passClasses_parents h hlen
  intro F
  induction F with
  | zero => intro l hl hF; omega
  | succ F ih =>
    intro l hl hF q hq hquiet lo hi
    set x := (passList env.lcs env.table.loops.length (some l))[q] with hxdef
    have hat := at_passList (owner := some l) hq
    have hx : IsPass env.lcs[l] x := ((passList_spec h hlen l hl).1 x).mp (List.getElem_mem hq)
    have hruns : ∀ e ∈ env.table.effects, (e.owner == (some l).map (· + env.base.loops)) = true →
        walkRuns env (some l) q e = .ok false := by
      intro e he ho
      rw [← walkRunsC_eq hat]
      exact runs_quiet hcx h hlen hl hx hquiet he (by simpa using ho)
    have hloop : ∀ y ∈ env.table.loops.zipIdx, y.1.parent = some (l + env.base.loops) → ∀ n,
        loopWalk env F q y.2 y.1 n = .ok [] := by
      rintro ⟨L, c⟩ hy hpar n
      have hyc := List.mem_zipIdx_iff_getElem?.mp hy
      have hct : c < env.table.loops.length := (List.getElem?_eq_some_iff.mp hyc).1
      have hc : c < env.lcs.size := by omega
      have hLc : env.table.loops[c] = L :=
        Option.some.inj ((List.getElem?_eq_getElem hct).symm.trans hyc)
      obtain ⟨-, htrip, -, -, hparK, -⟩ := loop_at h hlen hct hc
      have hparc : env.lcs[c].parent = some l := by
        rw [hparK, hLc, hpar]
        simp
      have hLt : L.trip = env.lcs[c].trip := by rw [htrip, hLc]
      have hlc : l < c := hpb c hc l hparc
      unfold loopWalk
      rw [exitAt_passList hc hparc hq, ← hxdef]
      by_cases hrun : runsOn env.lcs[c] x = true
      · simp only [hrun, ↓reduceIte]
        obtain ⟨-, hexit, -⟩ := run_pass h hlen hc hrun (j := env.lcs[c].trip) (by omega)
        refine foldlM_quiet _ _ _ fun p hp => ?_
        rw [List.mem_range'_1] at hp
        have hit : p - (env.lcs[c].global (x ++ [env.lcs[c].trip]) - L.trip) <
            env.lcs[c].trip + 1 := by omega
        obtain ⟨-, hglob, hidx, hpi⟩ := run_pass h hlen hc hrun hit
        have hp' : p = env.lcs[c].global
            (x ++ [p - (env.lcs[c].global (x ++ [env.lcs[c].trip]) - L.trip)]) := by omega
        rw [hp']
        exact ih c hc (by omega) _ hidx
          (by rw [hpi]; exact inner_quiet h hlen hlc hc hparc hquiet _) _ _
      · simp only [hrun, Bool.false_eq_true, ↓reduceIte]
        rfl
    have hstep : ∀ n (s : List Graph.Effect × List Walk × ℕ),
        (∀ e ∈ s.1, walkRuns env (some l) q e = .ok false) → s.2.1 = [] →
        ∃ s', walkStep env F (some l) q s n = .ok s' ∧
          (∀ e ∈ s'.1, walkRuns env (some l) q e = .ok false) ∧ s'.2.1 = [] := by
      intro n s hs hout
      have hsub : ∀ e ∈ (s.1.partition (·.after ≤ n)).2,
          walkRuns env (some l) q e = .ok false := by
        intro e he
        rw [List.partition_eq_filter_filter] at he
        exact hs e (List.mem_filter.mp he).1
      have hdue : walkDue env (some l) q (s.1.partition (·.after ≤ n)).1 s.2.1 = .ok [] := by
        rw [hout]
        refine walkDue_quiet _ _ fun e he => hs e ?_
        rw [List.partition_eq_filter_filter] at he
        exact (List.mem_filter.mp he).1
      unfold walkStep
      rw [hdue]
      simp only [bind, Except.bind]
      by_cases hlt : n < s.2.2
      · simp only [hlt, ↓reduceIte]
        exact ⟨_, rfl, hsub, rfl⟩
      · simp only [hlt, ↓reduceIte]
        have hq0 := foldlM_quiet (fun (y : Graph.Loop × ℕ) => loopWalk env F q y.2 y.1 n)
          (env.table.loops.zipIdx.filter fun y =>
            y.1.parent == (some l).map (· + env.base.loops) && y.1.nodes.1 == n) []
          fun y hy => by
            obtain ⟨hy, hpy⟩ := List.mem_filter.mp hy
            simp only [Bool.and_eq_true, beq_iff_eq, Option.map_some] at hpy
            exact hloop y hy hpy.1 n
        rw [hq0]
        exact ⟨_, rfl, hsub, rfl⟩
    have hfold : ∀ (ns : List ℕ) (s : List Graph.Effect × List Walk × ℕ),
        (∀ e ∈ s.1, walkRuns env (some l) q e = .ok false) → s.2.1 = [] →
        ∃ s', ns.foldlM (walkStep env F (some l) q) s = .ok s' ∧
          (∀ e ∈ s'.1, walkRuns env (some l) q e = .ok false) ∧ s'.2.1 = [] := by
      intro ns
      induction ns with
      | nil => intro s hs hout; exact ⟨s, rfl, hs, hout⟩
      | cons n ns ihn =>
        intro s hs hout
        obtain ⟨s₁, hs₁, hp₁, ho₁⟩ := hstep n s hs hout
        obtain ⟨s₂, hs₂, hp₂, ho₂⟩ := ihn s₁ hp₁ ho₁
        exact ⟨s₂, by rw [List.foldlM_cons, hs₁]; exact hs₂, hp₂, ho₂⟩
    obtain ⟨s', hs', hp', ho'⟩ := hfold (List.range' lo (hi - lo))
      (env.table.effects.filter (·.owner == (some l).map (· + env.base.loops)), [], lo)
      (fun e he => hruns e (List.mem_filter.mp he).1 (List.mem_filter.mp he).2) rfl
    rw [walk_eq, hs']
    simp only [bind, Except.bind]
    rw [ho']
    exact walkDue_quiet _ _ hp'

include hcx h hlen in
/-- Where `walkClasses` accepts on the pass `passList` lists at `q` and the steps of `walkSteps`,
`walk` accepts in frame `q` with the same list, at a fuel past the loops from the scope on. -/
theorem walkClasses_walk (pubs : Array (List ChosenIndex))
    (hpubs : ∀ l (hl : l < env.lcs.size) (x : List ℕ), x.length + 1 = env.lcs[l].dims.length →
      publishingAt (pubs.getD l []) x = (List.range (env.lcs[l].trip + 1)).filter fun j =>
        (publishingOf env l).any fun B => holds B (x ++ [j]))
    (steps : Array (List WalkStep))
    (hsteps : ∀ l (hl : l < env.table.loops.length), steps.getD l [] = walkSteps env (some l)
      env.table.loops[l].nodes.1 (env.table.loops[l].nodes.1 + env.table.loops[l].nodes.2)) :
    ∀ F (owner : Option ℕ), (∀ p, owner = some p → p < env.lcs.size) →
      env.lcs.size + 1 ≤ F + (owner.map (· + 1)).getD 0 →
      ∀ q (hq : q < (passList env.lcs env.table.loops.length owner).length) lo hi ws,
        walkClasses env pubs steps F owner (passList env.lcs env.table.loops.length owner)[q]
          (walkSteps env owner lo hi) = .ok ws → walk env F owner q lo hi = .ok ws := by
  have hsize := (passClasses_at h hlen).1
  have hpb := passClasses_parents h hlen
  intro F
  induction F with
  | zero =>
    intro owner hown hF q hq lo hi ws hw
    simp [walkClasses, throw, throwThe, MonadExceptOf.throw] at hw
  | succ F ih =>
    intro owner hown hF q hq lo hi ws hw
    obtain ⟨x, hxdef⟩ : ∃ x, (passList env.lcs env.table.loops.length owner)[q] = x := ⟨_, rfl⟩
    have hat := at_passList hq
    have hdue := walkDueC_eq hat (index_passList h hlen hown hq)
    rw [hxdef] at hw hdue
    have hloop : ∀ y ∈ env.table.loops.zipIdx, y.1.parent = owner.map (· + env.base.loops) →
        ∀ n, y.1.nodes.1 = n → ∀ w, loopWalkC env pubs steps F x y.2 = .ok w →
          loopWalk env F q y.2 y.1 n = .ok w := by
      rintro ⟨L, c⟩ hy hpar n hn w hw
      have hyc := List.mem_zipIdx_iff_getElem?.mp hy
      have hct : c < env.table.loops.length := (List.getElem?_eq_some_iff.mp hyc).1
      have hc : c < env.lcs.size := by omega
      have hLc : env.table.loops[c] = L :=
        Option.some.inj ((List.getElem?_eq_getElem hct).symm.trans hyc)
      obtain ⟨-, htrip, -, -, hparK, -⟩ := loop_at h hlen hct hc
      have hparc : env.lcs[c].parent = owner := by
        rw [hparK, hLc, hpar]
        cases owner <;> simp
      have hLt : L.trip = env.lcs[c].trip := by rw [htrip, hLc]
      have hst : steps.getD c [] = walkSteps env (some c) n (n + L.nodes.2) := by
        rw [hsteps c hct, hLc]
        simp only at hn
        rw [hn]
      have hfuel : env.lcs.size - c ≤ F ∧ env.lcs.size + 1 ≤ F + (c + 1) := by
        cases owner with
        | none =>
          simp at hF
          omega
        | some p =>
          have := hpb c hc p hparc
          simp at hF
          omega
      unfold loopWalkC at hw
      unfold loopWalk
      rw [exitAt_passList hc hparc hq, hxdef]
      simp only [Array.getElem?_eq_getElem hc, Option.any_some] at hw
      by_cases hrun : runsOn env.lcs[c] x = true
      · simp only [hrun, ↓reduceIte] at hw ⊢
        have hlenx : x.length + 1 = env.lcs[c].dims.length := by
          have := pass_length h hlen hc (run_pass h hlen hc hrun (j := 0) (by omega)).1
          simpa using this
        rw [hpubs c hc x hlenx] at hw
        have hsnoc := global_snoc h hlen hc hlenx
        generalize (env.lcs[c].runsIn.map fun D => lexCount D x).sum = S at hsnoc
        have hrange : List.range' (env.lcs[c].global (x ++ [env.lcs[c].trip]) - L.trip)
            (env.lcs[c].global (x ++ [env.lcs[c].trip]) + 1 -
              (env.lcs[c].global (x ++ [env.lcs[c].trip]) - L.trip)) =
            (List.range (env.lcs[c].trip + 1)).map fun j => env.lcs[c].global (x ++ [j]) := by
          rw [hsnoc, hLt, List.range'_eq_map_range,
            show S * (env.lcs[c].trip + 1) + env.lcs[c].trip + 1 -
              (S * (env.lcs[c].trip + 1) + env.lcs[c].trip - env.lcs[c].trip) =
              env.lcs[c].trip + 1 by omega]
          refine List.map_congr_left fun j _ => ?_
          rw [hsnoc]
          omega
        rw [hrange, List.foldlM_map]
        rw [foldlM_skip (fun j => walk env F (some c) (env.lcs[c].global (x ++ [j])) n
          (n + L.nodes.2)) (fun j => (publishingOf env c).any fun B => holds B (x ++ [j])) _ _ ?_]
        · refine foldlM_mono _ (fun j hj s s' hs => ?_) _ _ hw
          have hjt : j < env.lcs[c].trip + 1 := List.mem_range.mp (List.mem_filter.mp hj).1
          obtain ⟨-, -, hidx, hpi⟩ := run_pass h hlen hc hrun hjt
          cases hwc : walkClasses env pubs steps F (some c) (x ++ [j]) (steps.getD c []) with
          | error e =>
            rw [hwc] at hs
            cases hs
          | ok w' =>
            rw [hwc] at hs
            have hwk := ih (some c) (fun p hp => by cases hp; exact hc) (by simpa using hfuel.2)
              _ hidx n (n + L.nodes.2) w' (by rw [hpi, ← hst]; exact hwc)
            simp only [hwk]
            exact hs
        · intro j hj hP
          have hjt : j < env.lcs[c].trip + 1 := List.mem_range.mp hj
          obtain ⟨-, -, hidx, hpi⟩ := run_pass h hlen hc hrun hjt
          refine walk_quiet hcx h hlen F c hc hfuel.1 _ hidx ?_ _ _
          rw [hpi]
          exact fun B hB => Bool.eq_false_iff.mpr (List.any_eq_false.mp hP B hB)
      · simp only [hrun, Bool.false_eq_true, ↓reduceIte] at hw ⊢
        exact hw
    rw [walkClasses_eq] at hw
    rw [walk_eq]
    obtain ⟨s, hs, hd⟩ := bind_ok.mp hw
    rw [foldlM_mono _ (fun n _ s s' hss => ?_) _ _ hs]
    · simp only [bind, Except.bind]
      rw [← hdue]
      exact hd
    · unfold walkStepC at hss
      unfold walkStep
      rw [hdue] at hss
      obtain ⟨out, hout, hss⟩ := bind_ok.mp hss
      rw [hout]
      simp only [bind, Except.bind] at hss ⊢
      split at hss
      · rename_i hlt
        simp only [hlt, ↓reduceIte]
        exact hss
      · rename_i hlt
        simp only [hlt, ↓reduceIte]
        obtain ⟨out', hh, hss⟩ := bind_ok.mp hss
        rw [foldlM_mono _ (fun y hy s s' hy' => ?_) _ _ hh]
        · exact hss
        · obtain ⟨hy, hpy⟩ := List.mem_filter.mp hy
          simp only [Bool.and_eq_true, beq_iff_eq] at hpy
          cases hlw : loopWalkC env pubs steps F x y.2 with
          | error e =>
            rw [hlw] at hy'
            cases hy'
          | ok w =>
            rw [hlw] at hy'
            rw [hloop y hy hpy.1 n hpy.2 w hlw]
            exact hy'

end Walk

end Heka.Sound
