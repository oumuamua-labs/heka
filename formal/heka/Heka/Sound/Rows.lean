-- SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
-- SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
-- SPDX-License-Identifier: MIT OR Apache-2.0

module

public import Heka.Sound.Accept
public import Heka.Sound.Poly

/-!
# Roots on the rows

Every lowering bridge assumes that the node's roots vanish on its row, and that assumption
comes from here. Π holds every root of its arena on every row (`ConstraintAst.Holds`), and
the checker matches each group of roots C names to a template of its demand, as polynomials
in normal form (`roots`). Read on a row (`rowView`), each node's symbol taking the node's
value, every polynomial the checker takes from the arena vanishes (`arena_root_vanishes`),
and with it every template it matched (`compared_iff`). Each node's entry groups, as
many as its entry writes, are matched in order to its holds and its checks, and every
other group to one of its templates. `roots_hold` therefore gives every entry's holds
and checks, and one template of every other group, vanishing on every row of the table.
-/

@[expose] public section

namespace Heka.Sound

open Statement Hekate Heka.Check

/-- The assignment row `row` of a virtual trace `VT` of `height` rows
gives the checker's variables: each column on the row, or on the next,
and each node's symbol, the value of that node of `ast` there. -/
noncomputable def rowView (ast : ConstraintAst GF256) (VT : ℕ → ℕ → GF256) (height row : ℕ) :
    ℕ → GF256 :=
  assign (ProgramCell.read VT height row) (nodeValue ast (ProgramCell.read VT height row))

/-- Under `rowView`, each symbol of the arena of `ast` takes the value of its node's normal form. -/
theorem rowView_form (ast : ConstraintAst GF256) (cap budget least : ℕ) (VT : ℕ → ℕ → GF256)
    (height row : ℕ) {k : ℕ} {q : Poly} (h : (Arena.of ast cap budget least).form k = some q) :
    rowView ast VT height row (3 * k + 2) = eval (rowView ast VT height row) q ∧
      Proper q.terms :=
  symbol_eval ast cap budget least _ h

/-- A root of the arena, as the checker reads it, vanishes on every row of a trace the arena holds on. -/
theorem arena_root_vanishes {ast : ConstraintAst GF256} {VT : ℕ → ℕ → GF256} {height : ℕ}
    (hast : ast.Holds VT height) {cap budget least node : ℕ} (hn : node ∈ ast.roots) {p : Poly}
    (hp : (Arena.of ast cap budget least).form node = some p) {row : ℕ} (hrow : row < height) :
    eval (rowView ast VT height row) p = 0 := by
  rw [← (rowView_form ast cap budget least VT height row hp).1, rowView, assign_sym]
  exact hast row hrow node hn

/-- What `roots` accepts, on a trace Π holds on: `nodePass`'s faces and entries, every
entry's holds and checks vanishing on every row, one template of every other group C names
vanishing on every row, and the groups G's run needs and the committed faces accepted. -/
theorem roots_hold {env : Env} {lv : Liveness} {t : Table} {o : Certificate.Offsets}
    {cap budget least : ℕ} (h : roots env lv t o (Arena.of t.ast cap budget least) = .ok ())
    {VT : ℕ → ℕ → GF256} {height : ℕ} (hast : t.ast.Holds VT height) :
    ∃ (faces : Array Faces) (entries : Array (Option Lowered)),
      nodePass env o (Arena.of t.ast cap budget least) = .ok (faces, entries) ∧
      (∀ (k : ℕ) (low : Lowered), entries[k]? = some (some low) → ∀ row, row < height →
        (∀ p ∈ low.holds, eval (rowView t.ast VT height row) p = 0) ∧
          ∀ p ∈ low.checks, eval (rowView t.ast VT height row) p = 0) ∧
      (∀ r ∈ env.body.roots, (∀ m, r.kind = .entry → r.demand = .node m → False) →
        ∃ wants, groupTemplates env o faces entries r = .ok wants ∧ ∃ w ∈ wants,
          (∀ p ∈ w, Proper p.terms) ∧
            ∀ row, row < height → ∀ p ∈ w, eval (rowView t.ast VT height row) p = 0) ∧
      demanded env lv entries = .ok () ∧ facesHold env t o = .ok () := by
  set ar := Arena.of t.ast cap budget least
  unfold roots at h
  obtain ⟨⟨faces, entries⟩, hpass, h⟩ := bind_ok.mp h
  obtain ⟨_, hloop, h⟩ := bind_ok.mp h
  obtain ⟨_, hcounts, h⟩ := bind_ok.mp h
  obtain ⟨_, hdem, hfh⟩ := bind_ok.mp h
  obtain ⟨_, -, -, -, hstep⟩ := forIn_states (by yields) hloop
  have hform : ∀ row k q, ar.form k = some q →
      rowView t.ast VT height row (3 * k + 2) = eval (rowView t.ast VT height row) q ∧
        Proper q.terms :=
    fun row _ _ hq => rowView_form t.ast cap budget least VT height row hq
  have vanish : ∀ {s : ℕ} {f : ℕ → Except Refusal Poly} {count : ℕ} {got : List Poly},
      (∀ k p, f k = .ok p → ∃ node, t.ast.roots[s + k]? = some node ∧ ar.form node = some p) →
      (List.range count).mapM f = .ok got →
      ∀ p ∈ got, ∀ row, row < height → eval (rowView t.ast VT height row) p = 0 := by
    intro s f count got hf hgot p hp row hrow
    obtain ⟨k, -, hk⟩ := mapM_ok_mem hgot p hp
    obtain ⟨node, hnode, hpoly⟩ := hf k p hk
    exact arena_root_vanishes hast (List.mem_of_getElem? hnode) hpoly hrow
  have readRoot : ∀ (s k : ℕ) (p : Poly) (past beyond : Refusal),
      (match t.ast.roots.toArray[s + k]? with
        | some node =>
          match ar.form node with
          | some p => Except.ok p
          | none => Except.error past
        | none => Except.error beyond) = .ok p →
      ∃ node, t.ast.roots[s + k]? = some node ∧ ar.form node = some p := by
    intro s k p past beyond hk
    split at hk
    · rename_i node hnode
      split at hk
      · rename_i q hq
        cases hk
        exact ⟨node, by simpa using hnode, hq⟩
      · cases hk
    · cases hk
  have hgroup : ∀ i (hi : i < env.body.roots.length),
      (∀ m, env.body.roots[i].kind = .entry → env.body.roots[i].demand = .node m →
        ∃ low w, entries[m - env.base.nodes]? = some (some low) ∧
          (([low.holds, low.checks] : List (List Poly)).filter fun xs => !xs.isEmpty)[
            ((env.body.roots.take i).filter fun s =>
              s.kind == .entry && s.demand == .node m).length]? = some w ∧
          ∀ row, row < height → ∀ p ∈ w, eval (rowView t.ast VT height row) p = 0) ∧
      ((∀ m, env.body.roots[i].kind = .entry → env.body.roots[i].demand = .node m → False) →
        ∃ wants, groupTemplates env o faces entries env.body.roots[i] = .ok wants ∧
          ∃ w ∈ wants, (∀ p ∈ w, Proper p.terms) ∧
            ∀ row, row < height → ∀ p ∈ w, eval (rowView t.ast VT height row) p = 0) := by
    intro i hi
    obtain ⟨s, s', -, -, hf⟩ := hstep i (by simpa using hi)
    simp only [List.getElem_zipIdx, zero_add] at hf
    generalize hr : env.body.roots[i] = r at hf ⊢
    simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at hf
    split at hf
    · rename_i m hk hd
      split at hf
      · rename_i w hw
        split at hf
        · cases hf
        · rename_i got hgot
          split at hf
          · cases hf
          · rename_i hany
            replace hany : w.length = r.count ∧ compared ar unfoldSteps w got = .same := by
              simpa using hany
            have hv := vanish (fun k p hk => readRoot s k p _ _ hk) hgot
            refine ⟨fun m' hk' hd' => ?_, fun hne => absurd hd (hne m hk)⟩
            rw [hd] at hd'
            cases hd'
            rw [hd] at hw
            simp only [Array.getElem?_map] at hw
            rcases he : entries[m - env.base.nodes]? with _ | e
            · rw [he] at hw
              cases hw
            · rw [he] at hw
              cases e with
              | none => simp at hw
              | some low =>
                exact ⟨low, w, rfl, by simpa using hw, fun row hrow =>
                  (compared_iff ar _ (hform row) unfoldSteps hany.2).mpr (hv · · row hrow)⟩
      · cases hf
    · rename_i hne
      split at hf
      · cases hf
      · rename_i wants hwants
        split at hf
        · cases hf
        · rename_i got hgot
          split at hf
          · cases hf
          · rename_i hany
            replace hany : ∃ w ∈ wants, w.length = r.count ∧
                compared ar unfoldSteps w got = .same := by
              simpa using hany
            obtain ⟨w, hw, -, hsame⟩ := hany
            have hv := vanish (fun k p hk => readRoot s k p _ _ hk) hgot
            refine ⟨fun m hk hd => absurd hd (hne m hk), fun _ => ⟨wants, hwants, w, hw,
              (compared_proper ar hsame).1, fun row hrow =>
                (compared_iff ar _ (hform row) unfoldSteps hsame).mpr (hv · · row hrow)⟩⟩
  refine ⟨faces, entries, hpass, fun k low hlow row hrow => ?_, fun r hr hne => ?_, hdem, hfh⟩
  · have hk : k < entries.size := (Array.getElem?_eq_some_iff.mp hlow).1
    rw [← Array.forIn_toList, Array.toList_zipIdx] at hcounts
    have hcount := forIn_each (by yields) hcounts _ (mem_zipIdx_toList (by simpa using hk))
    have held : (env.body.roots.filter fun r => r.kind == .entry &&
        r.demand == .node (env.base.nodes + k)).length =
        (([low.holds, low.checks] : List (List Poly)).filter fun xs => !xs.isEmpty).length := by
      by_contra hne
      simp [require, bind, Except.bind, throw, throwThe, MonadExceptOf.throw,
        Array.getElem_map, (Array.getElem?_eq_some_iff.mp hlow).2, hne] at hcount
    have each : ∀ xs ∈ (([low.holds, low.checks] : List (List Poly)).filter
        fun xs => !xs.isEmpty), ∀ p ∈ xs, eval (rowView t.ast VT height row) p = 0 := by
      intro xs hxs p hp
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hxs
      obtain ⟨i, hi, hpick, hbefore⟩ := exists_filter_index (held ▸ hj)
      simp only [Bool.and_eq_true, beq_iff_eq] at hpick
      obtain ⟨low', w, hlow', hw, hwv⟩ := (hgroup i hi).1 (env.base.nodes + k) hpick.1 hpick.2
      rw [Nat.add_sub_cancel_left, hlow] at hlow'
      cases hlow'
      rw [hbefore, List.getElem?_eq_getElem hj, Option.some.injEq] at hw
      exact hwv row hrow p (hw ▸ hp)
    refine ⟨fun p hp => each low.holds ?_ p hp, fun p hp => each low.checks ?_ p hp⟩
    · exact List.mem_filter.mpr ⟨List.mem_cons_self .., by simp [List.ne_nil_of_mem hp]⟩
    · exact List.mem_filter.mpr ⟨List.mem_cons_of_mem _ (List.mem_singleton_self _),
        by simp [List.ne_nil_of_mem hp]⟩
  · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hr
    exact (hgroup i hi).2 hne

end Heka.Sound
