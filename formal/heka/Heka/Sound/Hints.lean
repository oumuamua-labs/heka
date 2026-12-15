-- SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
-- SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
-- SPDX-License-Identifier: MIT OR Apache-2.0

module

public import Heka.Sound.Block
public import Heka.Sound.Held.Seat
public import Statement.Theorems

/-!
# A run with no hint takes no choice

The deterministic end theorem asks for a run of a G with no hint that takes no choice. The run the
proof builds takes from its list of choices whatever the trace leaves it. We show that a run of a
G with no hint leaves that list as it found it, and the choices it took are therefore none.

Only a hint takes a choice, and the proof follows G's run down to its steps. A node step of a
table with no hint keeps the choices (`nodeStep_keeps`), and an effect never touches them
(`runEffect_keeps`). A call keeps them wherever its callee's run does (`runCall_keeps`,
`callWith_keeps`), and a loop wherever its body does (`runLoop_keeps`). Every placed table of a G
with no hint is free of hints (`hintFree_placed`). Induction on fuel over a table's run and its
blocks then shows that the whole run keeps the choices (`run_keeps`). The deterministic theorem
follows from the relational one with this fact.
-/

@[expose] public section

namespace Heka.Sound

open Statement Hekate

/-- A placed table with no hint among its nodes. -/
def HintFree (p : Graph.Placed) : Prop := ∀ n ∈ p.table.nodes, n.op ≠ .hint

theorem hints_write (r : Graph.Run) (p : Graph.Placed) (n : ℕ) (v : Option Graph.Value) :
    (r.write p n v).hints = r.hints := by
  unfold Graph.Run.write
  split <;> rfl

theorem hints_foldl {α : Type} {F : Graph.Run → α → Graph.Run}
    (hF : ∀ r x, (F r x).hints = r.hints) :
    ∀ (l : List α) (r : Graph.Run), (l.foldl F r).hints = r.hints
  | [], _ => rfl
  | x :: l, r => by rw [List.foldl_cons, hints_foldl hF l, hF]

theorem hints_clear (r : Graph.Run) (p : Graph.Placed) (n count : ℕ) :
    (r.clear p n count).hints = r.hints :=
  hints_foldl (fun r m => hints_write r p m none) _ r

/-- A fold whose every step keeps an invariant keeps it. -/
theorem foldlM_keeps {α σ : Type} {f : σ → α → Option σ} (P : σ → Prop)
    (hf : ∀ s a s', P s → f s a = some s' → P s') :
    ∀ (l : List α) (init res : σ), P init → l.foldlM f init = some res → P res
  | [], init, res, h, hr => by
    simp only [List.foldlM_nil, Option.pure_def, Option.some.injEq] at hr
    subst hr
    exact h
  | a :: l, init, res, h, hr => by
    rw [List.foldlM_cons] at hr
    obtain ⟨s', hs', hr⟩ := Option.bind_eq_some_iff.mp hr
    exact foldlM_keeps P hf l s' res (hf init a s' h hs') hr

theorem nodeStep_keeps {s : Graph.Scope} (hs : HintFree s.table) {inside : List (ℕ × ℕ)}
    {r r' : Graph.Run} {n : ℕ} (h : Graph.nodeStep s inside r n = some r') :
    r'.hints = r.hints := by
  unfold Graph.nodeStep at h
  split at h
  · cases h
    rfl
  · rename_i node hnode
    have hnh : node.op ≠ .hint := hs node (List.mem_of_getElem? hnode)
    simp only at h
    split at h
    · cases h
    · cases h
      exact hints_write _ _ _ _
    · exact absurd ‹node.op = .hint› hnh
    · cases h
      exact hints_write _ _ _ _
    · cases h
      exact hints_write _ _ _ _
    · split at h
      · cases h
        exact hints_write _ _ _ _
      · cases h
        exact hints_write _ _ _ _
      · cases h

theorem runEffect_keeps {s : Graph.Scope} {inside : List (ℕ × ℕ)} {r r' : Graph.Run}
    {e : Graph.Effect} (h : Graph.runEffect s inside r e = some r') : r'.hints = r.hints := by
  have h2 := runEffect_hints s inside r e r.hints
  rw [show ({ r with hints := r.hints } : Graph.Run) = r from rfl, h, Option.map_some,
    Option.some.injEq] at h2
  rw [h2]

theorem runCall_keeps {s : Graph.Scope} {inside : List (ℕ × ℕ)} {c : Graph.Call}
    {call : List Graph.Operand → Graph.Run → Option (List Graph.Operand × Graph.Run)}
    (hcall : ∀ args r₀ res r₁, call args r₀ = some (res, r₁) → r₁.hints = r₀.hints)
    {r r' : Graph.Run} (h : Graph.runCall s inside c call r = some r') : r'.hints = r.hints := by
  unfold Graph.runCall at h
  split at h
  obtain ⟨m, -, h⟩ := Option.bind_eq_some_iff.mp h
  split at h
  · simp only [Option.pure_def, Option.some.injEq] at h
    subst h
    exact hints_clear _ _ _ _
  · obtain ⟨args, -, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨results, r₁⟩, hc, h⟩ := Option.bind_eq_some_iff.mp h
    simp only at h
    split at h
    · simp only [Option.pure_def, Option.some.injEq] at h
      subst h
      rw [hints_foldl (fun r x => by obtain ⟨o, n⟩ := x; exact hints_write _ _ _ _),
        hcall _ _ _ _ hc]
    · cases h

theorem runLoop_keeps {s : Graph.Scope} {inside : List (ℕ × ℕ)} {l : ℕ} {L : Graph.Loop}
    {body : List (ℕ × ℕ) → Graph.Run → Option Graph.Run}
    (hbody : ∀ inside r₀ r₁, body inside r₀ = some r₁ → r₁.hints = r₀.hints)
    {r r' : Graph.Run} (h : Graph.runLoop s inside l L body r = some r') : r'.hints = r.hints := by
  unfold Graph.runLoop at h
  simp only at h
  obtain ⟨⟨r₁, sts⟩, hfold, h⟩ := Option.bind_eq_some_iff.mp h
  simp only [Option.pure_def, Option.some.injEq] at h
  subst h
  refine foldlM_keeps (fun st : Graph.Run × List (Option Graph.Value) => st.1.hints = r.hints)
    (fun ⟨ra, states⟩ i st' hP hstep => ?_) _ _ _ rfl hfold
  simp only at hP hstep
  obtain ⟨rb, hb, hstep⟩ := Option.bind_eq_some_iff.mp hstep
  have hrb : rb.hints = r.hints := by
    rw [hbody _ _ _ hb, hints_foldl (fun r x => by obtain ⟨st, v⟩ := x; exact hints_write _ _ _ _),
      hP]
  split at hstep
  · obtain ⟨path, -, hstep⟩ := Option.bind_eq_some_iff.mp hstep
    split at hstep
    · simp only [Option.pure_def, Option.some.injEq] at hstep
      subst hstep
      exact hrb
    · cases hstep
  · simp only [Option.pure_def, Option.some.injEq] at hstep
    subst hstep
    exact hrb

theorem callWith_keeps {tables : Array Graph.Placed} {t : ℕ} {args : List Graph.Operand}
    {run : Graph.Placed → List (Option Graph.Value) → Graph.Run →
      Option (List Graph.Operand × Graph.Run)}
    (hrun : ∀ p tape r₀ res r₁, tables[t]? = some p → run p tape r₀ = some (res, r₁) →
      r₁.hints = r₀.hints)
    {r r' : Graph.Run} {res : List Graph.Operand}
    (h : Graph.callWith tables t args run r = some (res, r')) : r'.hints = r.hints := by
  unfold Graph.callWith at h
  obtain ⟨p, hp, h⟩ := Option.bind_eq_some_iff.mp h
  split at h
  · obtain ⟨vs, -, h⟩ := Option.bind_eq_some_iff.mp h
    simp only [Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
    rw [← h.2]
  · obtain ⟨tape, -, h⟩ := Option.bind_eq_some_iff.mp h
    exact hrun p tape r res r' hp h

theorem hintFree_placed {g : Graph} (hg : Hintless g) {p : Graph.Placed}
    (hp : ∃ i : ℕ, g.placed[i]? = some p) : HintFree p := by
  obtain ⟨i, hi⟩ := hp
  have hlt : i < g.tables.length := by
    rw [← placed_size g]
    exact (Array.getElem?_eq_some_iff.mp hi).1
  rw [placed_getElem? g hlt, Option.some.injEq] at hi
  subst hi
  exact hg _ (List.getElem_mem hlt)

/-- A run of G's placed tables, where G has no hint, leaves the choices as it found them. -/
theorem run_keeps {g : Graph} (hg : Hintless g) : ∀ fuel,
    (∀ (p : Graph.Placed) tape (r : Graph.Run) results r', (∃ i : ℕ, g.placed[i]? = some p) →
      Graph.runTable fuel g g.placed p tape r = some (results, r') → r'.hints = r.hints) ∧
    (∀ (p : Graph.Placed) tape inside owner lo hi (r r' : Graph.Run), HintFree p →
      Graph.block fuel ⟨g, g.placed, p, tape⟩ inside owner lo hi r = some r' →
        r'.hints = r.hints)
  | 0 => ⟨fun _ _ _ _ _ _ h => by simp [Graph.runTable] at h,
      fun _ _ _ _ _ _ _ _ _ h => by simp [Graph.block] at h⟩
  | fuel + 1 => by
    obtain ⟨ihT, ihB⟩ := run_keeps hg fuel
    refine ⟨fun p tape r results r' hp h => ?_, fun p tape inside owner lo hi r r' hfree h => ?_⟩
    · unfold Graph.runTable at h
      simp only at h
      obtain ⟨done, hdone, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨res, -, h⟩ := Option.bind_eq_some_iff.mp h
      simp only [Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h
      have hd := ihB p tape [] none _ _ _ done (hintFree_placed hg hp) hdone
      exact hd
    · have hcall : ∀ (c : Graph.Call) r₀ r₁,
          Graph.runCall ⟨g, g.placed, p, tape⟩ inside c
            (fun x1 x2 => Graph.callWith g.placed c.table x1 (Graph.runTable fuel g g.placed) x2)
            r₀ = some r₁ → r₁.hints = r₀.hints :=
        fun c r₀ r₁ hc => runCall_keeps (fun args r₀ res r₁ h => callWith_keeps
          (fun p' tape' r₀ res r₁ hp' hrun => ihT p' tape' r₀ res r₁ ⟨c.table, hp'⟩ hrun) h) hc
      have hcalls : ∀ (cs : List Graph.Call) r₀ r₁,
          cs.foldlM (fun r c => Graph.runCall ⟨g, g.placed, p, tape⟩ inside c
            (fun x1 x2 => Graph.callWith g.placed c.table x1 (Graph.runTable fuel g g.placed) x2)
            r) r₀ = some r₁ → r₁.hints = r₀.hints :=
        fun cs r₀ r₁ hc => foldlM_keeps (fun r => r.hints = r₀.hints)
          (fun r c r' hP hs => (hcall c r r' hs).trans hP) cs r₀ r₁ rfl hc
      have heffs : ∀ (es : List Graph.Effect) r₀ r₁,
          es.foldlM (Graph.runEffect ⟨g, g.placed, p, tape⟩ inside) r₀ = some r₁ →
            r₁.hints = r₀.hints :=
        fun es r₀ r₁ he => foldlM_keeps (fun r => r.hints = r₀.hints)
          (fun r e r' hP hs => (runEffect_keeps hs).trans hP) es r₀ r₁ rfl he
      unfold Graph.block at h
      simp only at h
      obtain ⟨st, hst, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨r1, h1, h⟩ := Option.bind_eq_some_iff.mp h
      rw [heffs _ _ _ h, hcalls _ _ _ h1]
      refine foldlM_keeps
        (fun st : Graph.Run × List Graph.Effect × List Graph.Call × ℕ => st.1.hints = r.hints)
        (fun x n st' hP hstep => ?_) _ _ _ rfl hst
      obtain ⟨ra, ha, hstep⟩ := Option.bind_eq_some_iff.mp hstep
      obtain ⟨rb, hb, hstep⟩ := Option.bind_eq_some_iff.mp hstep
      have hrb : rb.hints = r.hints := (heffs _ _ _ hb).trans ((hcalls _ _ _ ha).trans hP)
      split at hstep
      · simp only [Option.pure_def, Option.some.injEq] at hstep
        subst hstep
        exact hrb
      · obtain ⟨rc, hc, hstep⟩ := Option.bind_eq_some_iff.mp hstep
        have hrc : rc.hints = r.hints := by
          refine (foldlM_keeps (fun r' => r'.hints = rb.hints) (fun r₀ y r₁ hP' hs => ?_) _ _ _
            rfl hc).trans hrb
          obtain ⟨b, -, hs⟩ := Option.bind_eq_some_iff.mp hs
          split at hs
          · exact (runLoop_keeps (fun inside r₀ r₁ hb => ihB p tape inside _ _ _ r₀ r₁ hfree hb)
              hs).trans hP'
          · simp only [Option.pure_def, Option.some.injEq] at hs
            subst hs
            exact (hints_clear _ _ _ _).trans hP'
        split at hstep
        · obtain ⟨rd, hd, hstep⟩ := Option.bind_eq_some_iff.mp hstep
          simp only [Option.pure_def, Option.some.injEq] at hstep
          subst hstep
          exact (nodeStep_keeps hfree hd).trans hrc
        · simp only [Option.pure_def, Option.some.injEq] at hstep
          subst hstep
          exact hrc

end Heka.Sound
