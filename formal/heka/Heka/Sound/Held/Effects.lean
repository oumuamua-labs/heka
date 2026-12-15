-- SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
-- SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
-- SPDX-License-Identifier: MIT OR Apache-2.0

module

public import Heka.Sound.Held

/-!
# The effect step of a held seat

Every effect of a held seat must step as G's run steps it, and it does (`effectStep`). Where its
selector leaves a frame unmarked, the effect does nothing. Where it marks the frame, a publish
appends the values its operands hold, and an assertion finds its bit one.

The effect's operands come first. Liveness reads each node an effect takes where its selector marks
the frame, on the row where the node is ready there (`seeds_effect`). `ordered` keeps every such
node before the point where G's block runs the effect (`ordered_effect`), and the run therefore
agrees on each. `types` reads an assertion's operand as one bit and a publish's operands as nodes
(`types_effect`).

An assertion that runs is held by a group of roots (`demanded_assert`), gated on that row
(`needed_effect`). `:assert` roots force the bit. `:assert=` roots hold the operands of the `=`
folded into the assertion equal on that `=`'s own row, where `good` makes the `=` true. Either way
the bit is one, as G's run requires.
-/

@[expose] public section

namespace Heka.Sound

open Statement Hekate Heka.Check

/-- `Env.seeds` accepted: G's `marks` decides the effect's
selector in each frame of its scope, and where it marks the frame
every node the effect takes is read on the row it is ready on. -/
theorem seeds_effect {env : Env} {seeds : List Read} (h : env.seeds = .ok seeds) {i : ℕ}
    {e : Graph.Effect} (he : env.table.effects[i]? = some e) {q : ℕ}
    (hq : q < env.frames.size (e.owner.map (· - env.base.loops))) :
    ∃ it b, env.frames.at (e.owner.map (· - env.base.loops)) q = some it ∧
      Graph.marks env.cx.graph it.inside e.selector = some b ∧
      (b = true → ∀ m, Graph.Arg.node m ∈ e.args → ∃ rd,
        env.ready (e.owner.map (· - env.base.loops)) (m - env.base.nodes) = some rd ∧
        (⟨e.owner.map (· - env.base.loops), q,
          env.frameRow (e.owner.map (· - env.base.loops)) q + rd, .node m⟩ : Read) ∈ seeds) := by
  unfold Env.seeds at h
  simp only at h
  obtain ⟨r1, h1, h⟩ := bind_ok.mp h
  obtain ⟨r2, h2, h⟩ := bind_ok.mp h
  obtain ⟨r3, h3, h⟩ := bind_ok.mp h
  have hfin : ∀ x ∈ r3, x ∈ seeds := by
    intro x hx
    split at h
    · split at h
      · simp only [↓reduceIte, pure, Except.pure, Except.ok.injEq] at h
        rw [← h]
        exact List.mem_append_left _ (List.mem_append_left _ hx)
      · simp only [Bool.false_eq_true, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at h
        rw [← h]
        exact List.mem_append_left _ hx
    · simp only [pure, Except.pure, Except.ok.injEq] at h
      rw [← h]
      exact hx
  have k2 : ∀ x ∈ r1, x ∈ r2 := forIn_keeps (fun a s r hr => by
    obtain ⟨qs, -, hr⟩ := bind_ok.mp hr
    obtain ⟨inner, hin, hr⟩ := bind_ok.mp hr
    simp only [pure, Except.pure, Except.ok.injEq] at hr
    refine ⟨_, hr.symm, forIn_keeps (fun q s r hr' => ?_) _ s inner hin⟩
    simp only [pure, Except.pure, Except.ok.injEq] at hr'
    exact ⟨_, hr'.symm, fun x hx => List.mem_append_left _ hx⟩) _ r1 r2 h2
  have k3 : ∀ x ∈ r2, x ∈ r3 := forIn_keeps (fun a s r hr => by
    split at hr
    · obtain ⟨inner, hin, hr⟩ := bind_ok.mp hr
      simp only [pure, Except.pure, Except.ok.injEq] at hr
      refine ⟨_, hr.symm, forIn_keeps (fun q s r hr' => ?_) _ s inner hin⟩
      split at hr'
      · simp only [pure, Except.pure, Except.ok.injEq] at hr'
        exact ⟨_, hr'.symm, fun x hx => List.mem_append_left _ hx⟩
      · simp only [pure, Except.pure, Except.ok.injEq] at hr'
        exact ⟨_, hr'.symm, fun x hx => hx⟩
    · simp only [pure, Except.pure, Except.ok.injEq] at hr
      exact ⟨_, hr.symm, fun x hx => hx⟩) _ r2 r3 h3
  have hmem : (e, i) ∈ env.table.effects.zipIdx := List.mem_zipIdx_iff_getElem?.mpr he
  obtain ⟨s0, r0, hran⟩ := forIn_ran (fun a s s' hd => by
    obtain ⟨qs, -, hd⟩ := bind_ok.mp hd
    obtain ⟨inner, -, hd⟩ := bind_ok.mp hd
    simp [pure, Except.pure] at hd) h1 hmem
  obtain ⟨qs, hqs, hran⟩ := bind_ok.mp hran
  obtain ⟨it, b, hit, hmk, hin⟩ := runsOn_spec hqs hq
  refine ⟨it, b, hit, hmk, fun hb m hm => ?_⟩
  have hqin := hin hb
  simp only at hqs hran
  obtain ⟨sq, hsq, -⟩ := bind_ok.mp hran
  obtain ⟨s1, rq, hq1⟩ := forIn_ran (fun a s s' hd => by
    obtain ⟨inner, -, hd⟩ := bind_ok.mp hd
    simp [pure, Except.pure] at hd) hsq hqin
  obtain ⟨sa, hsa, -⟩ := bind_ok.mp hq1
  obtain ⟨s2, ra, ha2⟩ := forIn_ran (fun a s s' hd => by
    cases a with
    | const c => simp [pure, Except.pure] at hd
    | node m' =>
      simp only at hd
      split at hd
      · simp [pure, Except.pure] at hd
      · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hd) hsa hm
  simp only at ha2
  cases hready : env.ready (Option.map (fun x => x - env.base.loops) e.owner) (m - env.base.nodes)
    with
  | none =>
    rw [hready] at ha2
    simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at ha2
  | some rd =>
    refine ⟨rd, rfl, hfin _ (k3 _ (k2 _ ?_))⟩
    refine forIn_adds (fun a s r hr => ?_) (a := (e, i)) (fun s r hr => ?_) _ [] r1 hmem h1
    · obtain ⟨qs', -, hr⟩ := bind_ok.mp hr
      obtain ⟨inner, hin', hr⟩ := bind_ok.mp hr
      simp only [pure, Except.pure, Except.ok.injEq] at hr
      refine ⟨_, hr.symm, forIn_keeps (fun q' s r hr' => ?_) _ s inner hin'⟩
      obtain ⟨inner2, hin2, hr'⟩ := bind_ok.mp hr'
      simp only [pure, Except.pure, Except.ok.injEq] at hr'
      refine ⟨_, hr'.symm, forIn_keeps (fun a' s r hr'' => ?_) _ s inner2 hin2⟩
      cases a' with
      | const c =>
        simp only [pure, Except.pure, Except.ok.injEq] at hr''
        exact ⟨_, hr''.symm, fun x hx => hx⟩
      | node m' =>
        simp only at hr''
        split at hr''
        · simp only [pure, Except.pure, Except.ok.injEq] at hr''
          exact ⟨_, hr''.symm, fun x hx => List.mem_append_left _ hx⟩
        · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hr''
    · simp only at hr
      obtain ⟨qs', hqs', hr⟩ := bind_ok.mp hr
      rw [hqs, Except.ok.injEq] at hqs'
      subst hqs'
      obtain ⟨inner, hin', hr⟩ := bind_ok.mp hr
      simp only [pure, Except.pure, Except.ok.injEq] at hr
      refine ⟨_, hr.symm, ?_⟩
      refine forIn_adds (fun q' s r hr' => ?_) (a := q) (fun s r hr' => ?_) _ s inner hqin hin'
      · obtain ⟨inner2, hin2, hr'⟩ := bind_ok.mp hr'
        simp only [pure, Except.pure, Except.ok.injEq] at hr'
        refine ⟨_, hr'.symm, forIn_keeps (fun a' s r hr'' => ?_) _ s inner2 hin2⟩
        cases a' with
        | const c =>
          simp only [pure, Except.pure, Except.ok.injEq] at hr''
          exact ⟨_, hr''.symm, fun x hx => hx⟩
        | node m' =>
          simp only at hr''
          split at hr''
          · simp only [pure, Except.pure, Except.ok.injEq] at hr''
            exact ⟨_, hr''.symm, fun x hx => List.mem_append_left _ hx⟩
          · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hr''
      · obtain ⟨inner2, hin2, hr'⟩ := bind_ok.mp hr'
        simp only [pure, Except.pure, Except.ok.injEq] at hr'
        refine ⟨_, hr'.symm, ?_⟩
        refine forIn_adds (fun a' s r hr'' => ?_) (a := Graph.Arg.node m) (fun s r hr'' => ?_) _ s
          inner2 hm hin2
        · cases a' with
          | const c =>
            simp only [pure, Except.pure, Except.ok.injEq] at hr''
            exact ⟨_, hr''.symm, fun x hx => hx⟩
          | node m' =>
            simp only at hr''
            split at hr''
            · simp only [pure, Except.pure, Except.ok.injEq] at hr''
              exact ⟨_, hr''.symm, fun x hx => List.mem_append_left _ hx⟩
            · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hr''
        · simp only [hready, pure, Except.pure, Except.ok.injEq] at hr''
          exact ⟨_, hr''.symm, by simp⟩

/-- An effect `types` accepts: it reads no static integer,
an assertion reads one bit, and a publish reads nodes alone. -/
theorem types_effect {g : Graph} (h : types g = .ok ()) {i : ℕ} {t : Graph.Table}
    (ht : g.tables[i]? = some t) {k : ℕ} {e : Graph.Effect} (he : t.effects[k]? = some e) :
    (∀ a ∈ e.args, isInt (Context.of g) a = false) ∧
    (e.kind = .assert → ∃ a, e.args = [a] ∧ readsAs (Context.of g) (.word 1) a = true) ∧
    (e.kind = .publish → ∀ a ∈ e.args, ∃ m, a = .node m) := by
  unfold types at h
  simp only at h
  obtain ⟨⟨⟩, -, h⟩ := bind_ok.mp h
  obtain ⟨⟨⟩, -, h⟩ := bind_ok.mp h
  obtain ⟨⟨⟩, hloop, -⟩ := bind_ok.mp h
  have hx := forIn_each (by yields) hloop (t, i) (List.mem_zipIdx_iff_getElem?.mpr ht)
  simp only at hx
  obtain ⟨⟨⟩, -, hx⟩ := bind_ok.mp hx
  obtain ⟨⟨⟩, -, hx⟩ := bind_ok.mp hx
  obtain ⟨⟨⟩, -, hx⟩ := bind_ok.mp hx
  obtain ⟨⟨⟩, -, hx⟩ := bind_ok.mp hx
  obtain ⟨⟨⟩, -, hx⟩ := bind_ok.mp hx
  obtain ⟨⟨⟩, heffs, -⟩ := bind_ok.mp hx
  have hy := forIn_each (by yields) heffs (e, k) (List.mem_zipIdx_iff_getElem?.mpr he)
  simp only at hy
  obtain ⟨⟨⟩, h1, hy⟩ := bind_ok.mp hy
  rw [require_ok] at h1
  simp only [Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at h1
  refine ⟨fun a ha => (h1.2 a ha).1, fun hk => ?_, fun hk => ?_⟩
  · rw [hk] at hy
    simp only [↓reduceIte] at hy
    obtain ⟨⟨⟩, h2, -⟩ := bind_ok.mp hy
    rw [require_ok] at h2
    split at h2
    · rename_i a ha
      exact ⟨a, ha, h2⟩
    · cases h2
  · rw [hk] at hy
    simp only [Bool.false_eq_true, ↓reduceIte] at hy
    obtain ⟨⟨⟩, h3, -⟩ := bind_ok.mp hy
    rw [require_ok, List.all_eq_true] at h3
    intro a ha
    have := h3 a ha
    cases a with
    | node m => exact ⟨m, rfl⟩
    | const c => simp at this

/-- `demanded` accepted: an assertion its selector marks in a frame
of its scope is held by a group of `:assert` or `:assert=` roots. -/
theorem demanded_assert {env : Env} {lv : Liveness} {entries : Array (Option Lowered)}
    (h : demanded env lv entries = .ok ()) {i : ℕ} {e : Graph.Effect}
    (he : env.table.effects[i]? = some e) (hk : e.kind = .assert) {q : ℕ}
    (hq : q < env.frames.size (e.owner.map (· - env.base.loops))) {it : Iteration}
    (hit : env.frames.at (e.owner.map (· - env.base.loops)) q = some it)
    (hmk : Graph.marks env.cx.graph it.inside e.selector = some true) :
    ∃ r ∈ env.body.roots, r.demand = .effect (env.base.effects + i) ∧
      (r.kind = .assert ∨ r.kind = .assertEq) := by
  unfold demanded at h
  simp only at h
  obtain ⟨⟨⟩, -, h⟩ := bind_ok.mp h
  obtain ⟨⟨⟩, -, h⟩ := bind_ok.mp h
  obtain ⟨⟨⟩, -, h⟩ := bind_ok.mp h
  obtain ⟨⟨⟩, heffs, -⟩ := bind_ok.mp h
  have hy := forIn_each (by yields) heffs (e, i) (List.mem_zipIdx_iff_getElem?.mpr he)
  simp only [hk, ↓reduceIte] at hy
  obtain ⟨runs, hruns, hy⟩ := bind_ok.mp hy
  obtain ⟨it', b, hit', hmk', hin⟩ := runsOn_spec hruns hq
  rw [hit, Option.some.injEq] at hit'
  subst hit'
  rw [hmk, Option.some.injEq] at hmk'
  subst hmk'
  have hne : runs.isEmpty = false :=
    List.isEmpty_eq_false_iff.mpr (List.ne_nil_of_mem (hin rfl))
  simp only [hne, Bool.not_false, ↓reduceIte] at hy
  obtain ⟨⟨⟩, hreq, -⟩ := bind_ok.mp hy
  rw [require_ok] at hreq
  simp only [Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hreq
  rcases hreq with ⟨r, hr, hk', hd⟩ | ⟨r, hr, hk', hd⟩
  · exact ⟨r, hr, hd, .inl hk'⟩
  · exact ⟨r, hr, hd, .inr hk'⟩

/-- The template of a group of `:assert` roots: one plus the
asserted value's word, under the group's gate. -/
theorem assert_template {env : Env} {o : Certificate.Offsets} {faces : Array Faces}
    {entries : Array (Option Lowered)} {r : Certificate.Roots} {d : ℕ}
    (hk : r.kind = .assert) (hd : r.demand = .effect d) {wants : List (List Poly)}
    (h : groupTemplates env o faces entries r = .ok wants) :
    ∃ a w ws, (env.cx.effects[d]?).bind (·.args.head?) = some a ∧
      argWord env faces a = .ok w ∧ wants = [ws] ∧ gatedBy env o r.gate [1 + w] = .ok ws := by
  unfold groupTemplates at h
  simp only [hk, hd] at h
  split at h
  · rename_i a ha
    obtain ⟨w, hw, h⟩ := bind_ok.mp h
    obtain ⟨ws, hws, h⟩ := bind_ok.mp h
    simp only [pure, Except.pure, Except.ok.injEq] at h
    exact ⟨a, w, ws, ha, hw, h.symm, hws⟩
  · cases h

/-- The template of a group of `:assert=` roots: the sum of the words of
the two operands of the `=` folded into the assertion, under the group's gate. -/
theorem assertEq_template {env : Env} {o : Certificate.Offsets} {faces : Array Faces}
    {entries : Array (Option Lowered)} {r : Certificate.Roots} {d : ℕ}
    (hk : r.kind = .assertEq) (hd : r.demand = .effect d) {wants : List (List Poly)}
    (h : groupTemplates env o faces entries r = .ok wants) :
    ∃ m x y wx wy ws, (env.cx.effects[d]?).bind (·.args.head?) = some (.node m) ∧
      (env.table.nodes[m - env.base.nodes]?).map (·.args) = some [x, y] ∧
      asserted env m = true ∧ argWord env faces x = .ok wx ∧ argWord env faces y = .ok wy ∧
      wants = [ws] ∧ gatedBy env o r.gate [wx + wy] = .ok ws := by
  unfold groupTemplates at h
  simp only [hk, hd] at h
  split at h
  · rename_i m hm
    split at h
    · rename_i x y hxy
      obtain ⟨⟨⟩, hreq, h⟩ := bind_ok.mp h
      rw [require_ok] at hreq
      obtain ⟨wx, hwx, h⟩ := bind_ok.mp h
      obtain ⟨wy, hwy, h⟩ := bind_ok.mp h
      obtain ⟨ws, hws, h⟩ := bind_ok.mp h
      simp only [pure, Except.pure, Except.ok.injEq] at h
      exact ⟨m, x, y, wx, wy, ws, hm, hxy, hreq, hwx, hwy, h.symm, hws⟩
    · cases h
  · cases h

/-- `ordered` accepted: an effect runs in a loop of its table, and reads nodes of
its table evaluated before G's block runs it, by its position and its block's end. -/
theorem ordered_effect {index : ℕ} {table : Graph.Table} {base : Base}
    (h : ordered index table base = .ok ()) {k : ℕ} {e : Graph.Effect}
    (he : table.effects[k]? = some e) :
    (∀ l, e.owner = some l → base.loops ≤ l ∧ l < base.loops + table.loops.length) ∧
    ∀ m, Graph.Arg.node m ∈ e.args → base.nodes ≤ m ∧ m < e.after ∧
      (e.owner = none → m < base.nodes + table.nodes.length) ∧
      ∀ l L, e.owner = some l → table.loops[l - base.loops]? = some L →
        m < L.nodes.1 + L.nodes.2 := by
  unfold ordered at h
  simp only at h
  obtain ⟨⟨⟩, -, h⟩ := bind_ok.mp h
  obtain ⟨⟨⟩, h2, -⟩ := bind_ok.mp h
  have hx := forIn_each (by yields) h2 (e, k) (List.mem_zipIdx_iff_getElem?.mpr he)
  obtain ⟨⟨⟩, h1, hx⟩ := bind_ok.mp hx
  obtain ⟨⟨⟩, h3, -⟩ := bind_ok.mp hx
  rw [require_ok] at h1 h3
  refine ⟨fun l hl => ?_, fun m hm => ?_⟩
  · simpa [hl] using h1
  · rw [List.all_eq_true] at h3
    have hmm := h3 _ hm
    cases ho : e.owner with
    | none =>
      simp only [ho, Bool.and_eq_true, decide_eq_true_eq, lt_min_iff] at hmm
      exact ⟨hmm.1, hmm.2.1, fun _ => hmm.2.2, fun l L hl => by cases hl⟩
    | some l =>
      simp only [ho, Bool.and_eq_true, decide_eq_true_eq, lt_min_iff] at hmm
      refine ⟨hmm.1, hmm.2.1, fun h => (by cases h), fun l' L hl hL => ?_⟩
      cases hl
      have := hmm.2.2
      rw [hL] at this
      simpa using this

/-- An assertion's group is needed on the row its node
is read on, in each frame its selector marks. -/
theorem needed_effect {env : Env} {r : Certificate.Roots}
    (hkind : r.kind = .assert ∨ r.kind = .assertEq) {d : ℕ} (hd : r.demand = .effect d)
    {e : Graph.Effect} (hcx : env.cx.effects[d]? = some e)
    (hown : ∀ l, e.owner = some l → env.base.loops ≤ l) {m : ℕ}
    (hhead : e.args.head? = some (.node m))
    (hscope : (env.scopes[m - env.base.nodes]?).getD none = Check.scope env.table m)
    {rd : ℕ} (hready : env.ready (e.owner.map (· - env.base.loops)) (m - env.base.nodes) = some rd)
    {q : ℕ} {it : Iteration} (hit : env.frames.at (e.owner.map (· - env.base.loops)) q = some it)
    (hmk : Graph.marks env.cx.graph it.inside e.selector = some true)
    {rows : List ℕ} (hn : needed env env.body r = .ok rows) :
    env.frameRow (e.owner.map (· - env.base.loops)) q + rd ∈ rows := by
  have hsplit : (Check.scope env.table m = none ∧ e.owner = none ∧
        rd = env.row (m - env.base.nodes)) ∨
      (∃ l, Check.scope env.table m = some l ∧ e.owner = some (env.base.loops + l) ∧
        rd = env.row (m - env.base.nodes)) ∨
      (∃ l, Check.scope env.table m = some l ∧ e.owner ≠ some (env.base.loops + l) ∧
        reach env.table env.base env.body e.owner env.table.loops.length l = some rd) := by
    unfold Env.ready at hready
    rw [hscope] at hready
    cases hs : Check.scope env.table m with
    | none =>
      rw [hs] at hready
      cases ho : e.owner with
      | none =>
        simp only [ho, Option.map_none, beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hready
        exact .inl ⟨rfl, rfl, hready.symm⟩
      | some l => simp [ho] at hready
    | some l =>
      rw [hs] at hready
      cases ho : e.owner with
      | none =>
        simp only [ho, Option.map_none] at hready
        have hne : (some l == (none : Option ℕ)) = false := rfl
        simp only [hne, Bool.false_eq_true, ↓reduceIte] at hready
        exact .inr (.inr ⟨l, rfl, by simp, hready⟩)
      | some l' =>
        have hl' := hown l' ho
        by_cases hll : l' = env.base.loops + l
        · subst hll
          simp only [ho, Option.map_some, Nat.add_sub_cancel_left, beq_self_eq_true, ↓reduceIte,
            Option.some.injEq] at hready
          exact .inr (.inl ⟨l, rfl, rfl, hready.symm⟩)
        · have hne : (some l == some (l' - env.base.loops)) = false := by
            simp only [beq_eq_false_iff_ne, ne_eq, Option.some.injEq]
            omega
          simp only [ho, Option.map_some] at hready
          simp only [hne, Bool.false_eq_true, ↓reduceIte, Nat.sub_add_cancel hl'] at hready
          exact .inr (.inr ⟨l, rfl, fun h => hll (Option.some.inj h), hready⟩)
  have hrow : env.frameRow (e.owner.map (· - env.base.loops)) q = it.row := by
    simp only [Env.frameRow, hit, Option.map_some, Option.getD_some]
  rw [hrow]
  have kept : ∀ (p : Iteration → Except Refusal (Option Iteration)) (frames runs : List Iteration),
      p it = .ok (some it) → it ∈ frames → frames.filterMapM p = .ok runs → it ∈ runs :=
    fun p frames runs hp hmem hf => by
      obtain ⟨o, ho, hin⟩ := filterMapM_ok hf it hmem
      rw [hp, Except.ok.injEq] at ho
      exact hin it ho.symm
  have within : ∀ frames : List Iteration,
      (match e.owner with
        | none => (pure [Iteration.top] : Except Refusal (List Iteration))
        | some l =>
          if (decide (env.base.loops ≤ l) && decide (l - env.base.loops < env.frames.its.size)) =
              true then pure (env.frames.list (some (l - env.base.loops)))
          else throw (Refusal.record env.index
            (toString "loop " ++ toString l ++ toString " is not one of its loops"))) =
        .ok frames → it ∈ frames := by
    intro frames hfr
    cases ho : e.owner with
    | none =>
      rw [ho] at hfr hit
      simp only [pure, Except.pure, Except.ok.injEq] at hfr
      subst hfr
      obtain ⟨-, rfl⟩ := at_top hit
      exact List.mem_singleton_self _
    | some l =>
      rw [ho] at hfr hit
      simp only at hfr
      split at hfr
      · simp only [pure, Except.pure, Except.ok.injEq] at hfr
        subst hfr
        exact List.mem_of_getElem? (list_of_at hit)
      · cases hfr
  unfold needed at hn
  rcases hkind with hk | hk <;> simp only [hk, hd, hcx, hhead] at hn <;>
    rcases hsplit with ⟨hs, ho, rfl⟩ | ⟨l, hs, ho, rfl⟩ | ⟨l, hs, ho, hreach⟩
  all_goals first
    | (have hc : e.owner.isNone = true := by simp [ho]
       simp only [hs, hc, ↓reduceIte] at hn)
    | (have hc : (e.owner == some (env.base.loops + l)) = true := by simp [ho]
       simp only [hs, hc, ↓reduceIte] at hn)
    | (have hc : (e.owner == some (env.base.loops + l)) = false := by simp [ho]
       simp only [hs, hc, Bool.false_eq_true, ↓reduceIte, hreach] at hn)
  all_goals
    obtain ⟨ready, hrdy, hn⟩ := bind_ok.mp hn
    obtain ⟨frames, hfr, hn⟩ := bind_ok.mp hn
    obtain ⟨runs, hru, hn⟩ := bind_ok.mp hn
    simp only [pure, Except.pure, Except.ok.injEq] at hrdy hn
    subst hn hrdy
    exact List.mem_map.mpr ⟨it, kept _ frames runs (by simp [hmk, pure, Except.pure])
      (within frames hfr) hru, rfl⟩

/-- A constant `types` reads as a bit and no static integer: G's
run reads it as a bit whose number is the constant's coordinates. -/
theorem const_bit {cx : Context} {consts : List Graph.Constant} (hc : cx.consts = consts.toArray)
    {pl : Graph.Placed} {r : Graph.Run} {c : ℕ}
    (hra : readsAs cx (.word 1) (.const c) = true) (hni : isInt cx (.const c) = false) :
    ∃ kc u, consts[c]? = some kc ∧ Graph.operand consts pl r (.const c) = some (.value u) ∧
      u.scalar = .word 1 ∧ u.number = coordinates kc := by
  have hk : cx.consts[c]? = consts[c]? := by rw [hc]; simp
  cases hkc : consts[c]? with
  | none => simp [readsAs, hk, hkc] at hra
  | some kc =>
    have hni' : ∀ n, kc ≠ .int n := by
      intro n h
      subst h
      simp [isInt, hk, hkc] at hni
    have hra' : ((Graph.Value.ofConstant kc).map (·.scalar == .word 1)).getD false = true := by
      simp only [readsAs, hk, hkc] at hra
      cases kc <;> first | exact absurd rfl (hni' _) | exact hra
    cases hu : Graph.Value.ofConstant kc with
    | none => simp [hu] at hra'
    | some u =>
      simp only [hu, Option.map_some, Option.getD_some, beq_iff_eq] at hra'
      have hop : Graph.operand consts pl r (.const c) = some (.value u) := by
        simp only [Graph.operand, hkc, Option.bind_eq_bind, Option.bind_some]
        cases kc <;> first | exact absurd rfl (hni' _) | simp [hu]
      refine ⟨kc, u, rfl, hop, hra', ?_⟩
      have hargOf : Graph.argOf consts pl r (.word 1) (.const c) = some u := by
        simp [Graph.argOf, hop, Graph.Operand.typed, hra']
      exact argOf_const_number hkc hargOf

namespace Held

variable {H : Held}

theorem forall₂_mono_mem {α β : Type} {R S : α → β → Prop} :
    ∀ {l : List α} {l' : List β}, List.Forall₂ R l l' → (∀ a ∈ l, ∀ b, R a b → S a b) →
      List.Forall₂ S l l'
  | _, _, .nil, _ => .nil
  | _, _, .cons h t, hRS => .cons (hRS _ List.mem_cons_self _ h)
      (forall₂_mono_mem t fun a ha b hb => hRS a (List.mem_cons_of_mem _ ha) b hb)

/-- The step of every effect of a held seat, each publish appending values `spec` holds of
wherever its operands' values are good where they are read live, on the row the publish reads
each, and their faces hold them there. -/
theorem effectStep (hf : H.Facts) {g : Graph} {pl : Graph.Placed}
    {tape : List (Option Graph.Value)} (wf : (H.sim g pl tape).WF) {sc : Option ℕ} {q : ℕ}
    {it : Iteration} (hit : H.env.frames.at sc q = some it) {spec : PublishSpec}
    (hspec : ∀ e ∈ (H.sim g pl tape).effectsOf sc, e.kind = .publish →
      Graph.marks g it.inside e.selector = some true →
      ∀ vs : List Graph.Value, List.Forall₂ (fun a v => ∃ m rd p, a = .node m ∧
          H.env.ready sc (m - H.env.base.nodes) = some rd ∧
          isLive H.lv.live (m - H.env.base.nodes) p = true ∧
          (m - H.env.base.nodes, p, H.env.frameRow sc q + rd) ∈ H.lv.reads.toList ∧
          H.good tape (m - H.env.base.nodes) p v ∧
          Hold (H.view (H.blk * H.h.block + (H.env.frameRow sc q + rd)))
            (H.faces.getD (m - H.env.base.nodes) default) v ∧
          v.scalar = ((H.env.table.nodes[m - H.env.base.nodes]?).map (·.ty)).getD (.int 0))
        e.args vs →
      spec sc q e vs.toArray) :
    (H.sim g pl tape).EffectStep spec sc q it := by
  intro e he r n hmin ha ht
  have htab : pl.table = H.env.table := wf.table
  have hgr : H.env.cx.graph = g := wf.graph
  have hc : H.env.cx.consts = g.consts.toArray := by rw [consts_of hf, hgr]
  have he' := he
  simp only [Sim.effectsOf, sim, List.mem_filter, beq_iff_eq, Sim.owner] at he'
  rw [htab] at he'
  obtain ⟨hmem, hown⟩ := he'
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hmem
  obtain ⟨hownR, hargs⟩ := ordered_effect hf.orderedOk hi
  have hsc : e.owner.map (· - H.env.base.loops) = sc := by
    rw [hown]
    cases sc <;> simp
  obtain ⟨seeds, hseeds, -, hseed, -⟩ := liveness_closed hf.liveOk
  obtain ⟨it', b, hit', hmk, hreads⟩ := seeds_effect hseeds hi (by rw [hsc]; exact at_size hit)
  rw [hsc, hit, Option.some.injEq] at hit'
  subst hit'
  rw [hsc] at hreads
  have hbound : ∀ m, Graph.Arg.node m ∈ e.args → m < H.env.base.nodes + n := by
    intro m hm
    obtain ⟨-, hafter, hnone, hsome⟩ := hargs m hm
    have hhi : m < (H.sim g pl tape).hi sc := by
      cases ho : e.owner with
      | none =>
        have : sc = none := by rw [← hsc, ho]; rfl
        subst this
        exact hnone ho
      | some l =>
        have : sc = some (l - H.env.base.loops) := by rw [← hsc, ho]; rfl
        subst this
        obtain ⟨hl1, hl2⟩ := hownR l ho
        obtain ⟨L, hL⟩ : ∃ L, H.env.table.loops[l - H.env.base.loops]? = some L :=
          ⟨_, List.getElem?_eq_getElem (by omega)⟩
        simp only [Sim.hi, Sim.loops, sim, hL, Option.map_some, Option.getD_some]
        exact hsome l L ho hL
    exact lt_of_lt_of_le (lt_min hafter hhi) hmin
  have hread : ∀ m, Graph.Arg.node m ∈ e.args → b = true → ∃ rd k p v,
      H.env.ready sc (m - H.env.base.nodes) = some rd ∧ k = m - H.env.base.nodes ∧
      H.env.base.nodes ≤ m ∧ k < H.env.table.nodes.length ∧
      isLive H.lv.live k p = true ∧ (k, p, H.env.frameRow sc q + rd) ∈ H.lv.reads.toList ∧
      r.value pl m = some v ∧ v.scalar = (H.sim g pl tape).ty k ∧ H.good tape k p v ∧
      Hold (H.view (H.blk * H.h.block + (H.env.frameRow sc q + rd))) (H.faces.getD k default)
        v := by
    intro m hm hb
    obtain ⟨rd, hrd, hseedmem⟩ := hreads hb m hm
    obtain ⟨t, ht', hall⟩ := hseed _ hseedmem
    obtain ⟨k, p, rfl⟩ := target_some rfl ht'
    obtain ⟨mm, hmm, hk, hlo, hhi, hloc, -⟩ := target_spec ht'
    cases hmm
    obtain ⟨hlive, hrec⟩ := hall k p rfl
    have hkn : k < n := by have := hbound m hm; omega
    obtain ⟨v, hv, hs, hgood⟩ := ha k hkn p hloc hlive
    have hv2 : r.value pl (H.env.base.nodes + k) = some v := hv
    have hbm : H.env.base.nodes + k = m := by omega
    obtain ⟨v', hv', -, -, hhold⟩ := read_hold hf.trace hf.shapes hf.fit hf.pass hf.facesOk
      hf.copiesOk hf.rootsOk hf.inc hf.range hf.count hf.placedSome hf.inside (agrees_reads ha)
      rfl rfl ht' hkn hlive hrec
    rw [hv2, Option.some.injEq] at hv'
    subst hv'
    rw [hbm] at hv2
    exact ⟨rd, k, p, v, hrd, hk, hlo, by omega, hlive, hrec, hv2, hs, hgood, hhold⟩
  rw [hgr] at hmk
  unfold Graph.runEffect
  have hsg : (H.sim g pl tape).scope.graph = g := rfl
  have hst : (H.sim g pl tape).scope.table = pl := rfl
  rw [hsg, hst, hmk]
  cases b with
  | false =>
    refine ⟨#[], by simp, .inr ⟨fun h => ?_, rfl⟩⟩
    have h2 : Graph.marks g it.inside e.selector = some true := h.2
    rw [hmk] at h2
    cases h2
  | true =>
    simp only [Option.bind_eq_bind, Option.bind_some, Bool.not_true, Bool.false_eq_true,
      ↓reduceIte]
    obtain ⟨hint, hassert, hpub⟩ := types_effect hf.typesOk hf.tableAt hi
    rw [← hf.context] at hint hassert
    cases hk : e.kind with
    | publish =>
      have hall : ∀ a ∈ e.args, ∃ v, Graph.argValue g.consts pl r a = some v := by
        intro a ha'
        obtain ⟨m, rfl⟩ := hpub hk a ha'
        obtain ⟨rd, k, p, v, -, -, -, -, -, -, hv, -⟩ := hread m ha' rfl
        exact ⟨v, by simp [Graph.argValue, Graph.operand, hv]⟩
      obtain ⟨vs, hvs⟩ := mapM_of_forall hall
      have hrel : List.Forall₂ (fun a v => ∃ m rd p, a = .node m ∧
          H.env.ready sc (m - H.env.base.nodes) = some rd ∧
          isLive H.lv.live (m - H.env.base.nodes) p = true ∧
          (m - H.env.base.nodes, p, H.env.frameRow sc q + rd) ∈ H.lv.reads.toList ∧
          H.good tape (m - H.env.base.nodes) p v ∧
          Hold (H.view (H.blk * H.h.block + (H.env.frameRow sc q + rd)))
            (H.faces.getD (m - H.env.base.nodes) default) v ∧
          v.scalar = ((H.env.table.nodes[m - H.env.base.nodes]?).map (·.ty)).getD (.int 0))
          e.args vs := by
        refine forall₂_mono_mem (mapM_some hvs) fun a ha v hv => ?_
        obtain ⟨m, rfl⟩ := hpub hk a ha
        obtain ⟨rd, k, p, v', hrd, hkm, -, -, hlive, hrec, hv', hs, hgood, hhold⟩ :=
          hread m ha rfl
        have hvv : v' = v := by
          simp only [Graph.argValue, Graph.operand, hv', Option.map_some] at hv
          exact Option.some.inj hv
        subst hvv hkm
        exact ⟨m, rd, p, rfl, hrd, hlive, hrec, hgood, hhold, hs⟩
      exact ⟨vs.toArray, by simp [hvs], .inl ⟨hk, hmk, hspec e he hk hmk vs hrel⟩⟩
    | assert =>
      obtain ⟨a, hargs1, hra⟩ := hassert hk
      obtain ⟨-, hgroups, hdem⟩ := rooted hf
      have hmk' : Graph.marks H.env.cx.graph it.inside e.selector = some true := by
        rw [hgr]
        exact hmk
      obtain ⟨grp, hgrp, hgd, hgk⟩ := demanded_assert hdem hi hk
        (by rw [hsc]; exact at_size hit) (by rw [hsc]; exact hit) hmk'
      obtain ⟨wants, htpl, w, hw, -, hwv⟩ := hgroups grp hgrp fun m hke _ => by
        rcases hgk with h | h <;> rw [h] at hke <;> cases hke
      have hcx : H.env.cx.effects[H.env.base.effects + i]? = some e := by
        have := context_effects hf.tableAt (List.getElem?_eq_some_iff.mp hi).1
        rw [← hf.context, ← hf.baseOf] at this
        rw [this, (List.getElem?_eq_some_iff.mp hi).2]
      suffices hbit : ∃ bv : BitVec 1, Graph.argValue g.consts pl r a = some (.word 1 bv) ∧
          bv.getLsbD 0 = true by
        obtain ⟨bv, hval, hb⟩ := hbit
        refine ⟨#[], ?_, .inr ⟨fun h => ?_, rfl⟩⟩
        swap
        · have hk' := hk.symm.trans h.1
          cases hk'
        rw [hargs1]
        simp [hval, hb]
      cases a with
      | node m =>
        have hm : Graph.Arg.node m ∈ e.args := by
          rw [hargs1]
          exact List.mem_singleton_self _
        obtain ⟨rd, k, p, v, hrd, hkm, hlo, hkl, hlive, hrec, hv, hs, hgood, hhold⟩ :=
          hread m hm rfl
        have hbk : H.env.base.nodes + k = m := by omega
        have hty : v.scalar = .word 1 := by
          have hcn := context_nodes hf.tableAt hkl
          rw [← hf.context, ← hf.baseOf, hbk] at hcn
          simp only [readsAs, hcn, Option.map_some, Option.getD_some, beq_iff_eq] at hra
          have hs' : v.scalar = H.env.table.nodes[k].ty := by
            rw [hs]
            simp [Sim.ty, sim, List.getElem?_eq_getElem hkl]
          rw [hs', hra]
        obtain ⟨bv, rfl⟩ := scalar_word hty
        refine ⟨bv, by simp [Graph.argValue, Graph.operand, hv], ?_⟩
        have hRlt : H.blk * H.h.block + (H.env.frameRow sc q + rd) < 2 ^ H.nv := by
          have := inBlock_read hf.blockOk hrec
          have hmul := Nat.mul_le_mul_right H.h.block (show H.blk + 1 ≤ H.h.blocks from hf.inside)
          rw [Nat.add_mul, Nat.one_mul] at hmul
          have := hf.fit
          omega
        have hscope : (H.env.scopes[m - H.env.base.nodes]?).getD none =
            Check.scope H.env.table m := by
          have h1 : (H.env.scopes[k]?).getD none = Check.scope H.env.table (H.env.base.nodes + k) :=
            wf.scopes k hkl
          rw [hbk] at h1
          rw [← hkm]
          exact h1
        have hon : ∀ s c, grp.gate = .bit s → Check.control H.env H.o s = .ok c →
            eval (H.view (H.blk * H.h.block + (H.env.frameRow sc q + rd))) c ≠ 0 := by
          intro s c hs' hc'
          have hrow : ∀ rows, needed H.env H.env.body grp = .ok rows →
              H.env.frameRow sc q + rd ∈ rows := fun rows hrows => by
            have := needed_effect hgk hgd hcx (fun l hl => (hownR l hl).1)
              (by rw [hargs1]; rfl) hscope (by rw [hsc]; exact hrd) (by rw [hsc]; exact hit)
              hmk' hrows
            rwa [hsc] at this
          rw [(gate_on hf hgrp (by rcases hgk with h | h <;> rw [h] <;> decide) hs' hrow hc').1]
          exact one_ne_zero
        have hws : ∀ x ∈ w, eval (H.view (H.blk * H.h.block + (H.env.frameRow sc q + rd))) x = 0 :=
          fun x hx => hwv _ hRlt x hx
        rcases hgk with hgk | hgk
        · obtain ⟨a', w', ws, ha', hw', hwants, hgate⟩ := assert_template hgk hgd htpl
          rw [hcx, Option.bind_some, hargs1] at ha'
          simp only [List.head?_cons, Option.some.injEq] at ha'
          subst ha'
          rw [hwants, List.mem_singleton] at hw
          subst hw
          have hhold' : Hold (H.view (H.blk * H.h.block + (H.env.frameRow sc q + rd)))
              (H.faces.getD (m - H.env.base.nodes) default) (.word 1 bv) := by
            rw [← hkm]
            exact hhold
          obtain ⟨ew, pw⟩ := argWord_hold hw' hc (pl := pl) (r := r) (ty := .word 1)
            (by simp [Graph.argOf, Graph.operand, hv, Graph.Operand.typed, Graph.Value.scalar])
            hgood.1 fun m' hm' => by
              cases hm'
              exact ⟨_, hv, hgood.1, hhold'⟩
          obtain ⟨e1, p1⟩ := eval_one (v := H.view (H.blk * H.h.block + (H.env.frameRow sc q + rd)))
          obtain ⟨ea, pa⟩ := add_eval (H.view (H.blk * H.h.block + (H.env.frameRow sc q + rd)))
            p1 pw
          have hz := gated_vanish hgate pa hws hon
          rw [ea, e1, ew] at hz
          have hf1 : face (.word 1 bv) = 1 := (CharTwo.add_eq_zero.mp hz).symm
          have hn : bv.toNat = 1 := by
            have hb2 : bv.toNat < 2 ^ 256 :=
              lt_of_lt_of_le bv.isLt (Nat.pow_le_pow_right (by norm_num) (by norm_num))
            have h1 := congrArg (Coords.toNat (K := GF256)) hf1
            rw [show face (.word 1 bv) = Coords.ofNat bv.toNat from rfl,
              Coords.toNat_ofNat _ hb2, ← coef_one, coef,
              Coords.toNat_ofNat _ (show (1 : ℕ) < 2 ^ 256 by norm_num)] at h1
            exact h1
          simp [BitVec.getLsbD, hn]
        · obtain ⟨m', x, y, wx, wy, ws, ha', hxy, hasserted, hwx, hwy, hwants, hgate⟩ :=
            assertEq_template hgk hgd htpl
          rw [hcx, Option.bind_some, hargs1] at ha'
          simp only [List.head?_cons, Option.some.injEq, Graph.Arg.node.injEq] at ha'
          subst ha'
          rw [hwants, List.mem_singleton] at hw
          subst hw
          have hxy' : (H.env.table.nodes[k]?).map (·.args) = some [x, y] := by
            rw [hkm]
            exact hxy
          have hasserted' : asserted H.env (H.env.base.nodes + k) = true := by
            rw [hbk]
            exact hasserted
          obtain ⟨px, py, htrue⟩ := hgood.2.2.2.2.1 x y wx wy hasserted' hxy' hwx hwy
          obtain ⟨ea, pa⟩ := add_eval (H.view (H.blk * H.h.block + (H.env.frameRow sc q + rd)))
            px py
          have hz := gated_vanish hgate pa hws hon
          rw [ea] at hz
          have heq := CharTwo.add_eq_zero.mp hz
          have hRrow : H.blk * H.h.block + (H.env.frameRow sc q + rd) = H.row k p := by
            have hnone : ∀ p' ∈ H.env.body.faces, p'.index - H.env.base.nodes ≠ k := by
              intro p' hp' hpk
              unfold asserted at hasserted
              simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at hasserted
              have hidx : p'.index = m := by
                have := (hf.range p' hp').1
                omega
              have := List.find?_eq_none.mp hasserted.2 p' hp'
              simp [hidx] at this
            have hrowk := (copies_read hf.copiesOk hrec).2 hnone
            simp only [Held.row]
            rw [← hrowk]
          rw [hRrow] at heq
          have hv1 := htrue heq
          simp only [Graph.Value.ofBool, Graph.Value.word.injEq, heq_iff_eq, true_and] at hv1
          subst hv1
          decide
      | const c =>
        have hc1 : Graph.Arg.const c ∈ e.args := by
          rw [hargs1]
          exact List.mem_singleton_self _
        obtain ⟨kc, u, hkc, hop, hus, hun⟩ := const_bit hc hra (hint _ hc1)
        obtain ⟨bu, rfl⟩ := scalar_word hus
        refine ⟨bu, by unfold Graph.argValue; rw [hop], ?_⟩
        rcases hgk with hgk | hgk
        · obtain ⟨a', w', ws, ha', hw', hwants, hgate⟩ := assert_template hgk hgd htpl
          rw [hcx, Option.bind_some, hargs1] at ha'
          simp only [List.head?_cons, Option.some.injEq] at ha'
          subst ha'
          rw [hwants, List.mem_singleton] at hw
          subst hw
          have hkc' : H.env.cx.consts[c]? = some kc := by
            rw [hc]
            simpa using hkc
          simp only [argWord, hkc', pure, Except.pure, Except.ok.injEq] at hw'
          subst hw'
          have hlt : coordinates kc < 2 ^ 256 := by
            rw [← hun]
            exact lt_of_lt_of_le bu.isLt (Nat.pow_le_pow_right (by norm_num) (by norm_num))
          have hon : ∀ s c', grp.gate = .bit s → Check.control H.env H.o s = .ok c' →
              eval (H.view 0) c' ≠ 0 := by
            intro s c' hs' _
            exfalso
            obtain ⟨-, -, -, rows, -, -, hrows, -⟩ :=
              gated_group hf.gatedOk hgrp (by rw [hgk]; decide) hs'
            unfold needed at hrows
            simp [hgk, hgd, hcx, hargs1, throw, throwThe, MonadExceptOf.throw] at hrows
          obtain ⟨e1, p1⟩ := eval_one (v := H.view 0)
          obtain ⟨ec, pc⟩ := const_eval (H.view 0) hlt
          obtain ⟨ea, pa⟩ := add_eval (H.view 0) p1 pc
          have hz := gated_vanish hgate pa (fun x hx => hwv 0 (Nat.two_pow_pos _) x hx) hon
          rw [ea, e1, ec] at hz
          have h1 : coef (coordinates kc) = 1 := (CharTwo.add_eq_zero.mp hz).symm
          have hn : coordinates kc = 1 := by
            have := congrArg (Coords.toNat (K := GF256)) h1
            rw [coef, Coords.toNat_ofNat _ hlt, ← coef_one, coef,
              Coords.toNat_ofNat _ (show (1 : ℕ) < 2 ^ 256 by norm_num)] at this
            exact this
          have hbn : bu.toNat = 1 := by
            rw [hn] at hun
            exact hun
          simp [BitVec.getLsbD, hbn]
        · obtain ⟨m', x, y, wx, wy, ws, ha', -⟩ := assertEq_template hgk hgd htpl
          rw [hcx, Option.bind_some, hargs1] at ha'
          simp at ha'

end Held

end Heka.Sound
