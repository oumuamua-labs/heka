-- SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
-- SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
-- SPDX-License-Identifier: MIT OR Apache-2.0

module

public import Heka.Sound.Reads
public import Heka.Sound.Schedule

/-!
# Frames and scopes

The run simulation reads each value in the frame where G's run leaves it, which `Frames.locate`
names. We give `locate` its three steps over the loop forest that `ordered` and `iterations` hold
(`Forest`, `ordered_forest`). A loop's chain out to the table's top (`outward`) is its ancestors in
order, at any fuel that covers its depth (`outward_stable`). A chain through a loop is the part
below that loop, then the loop's own chain (`mem_outward`). A frame reads its own scope in itself
(`locate_self`). A frame of a loop reads a scope outside the loop as its parent frame does
(`locate_up`), and a parent frame reads a scope inside a loop through the loop's exit there
(`locate_down`).

Scopes follow the nodes the same way. Two loops that run one node lie on one chain
(`runs_comparable`), because loops beside each other hold no node in common and each loop's nodes
lie inside its parent's. A node's scope, the last loop running it, is then the deepest, under every
loop running the node (`scope_under`), and every loop on its chain runs the node
(`runs_of_scope`). The block and loop proofs locate every value through these steps.
-/

@[expose] public section

namespace Heka.Sound

open Statement Hekate Heka.Check

section Chains

variable {table : Graph.Table} {base : Base}

/-- Every loop's parent an earlier loop. -/
def Earlier (table : Graph.Table) (base : Base) : Prop :=
  ∀ k p, parentOf table base k = some p → p < k

/-- A loop's chain is the same at any fuel past its index. -/
theorem outward_stable (hE : Earlier table base) :
    ∀ k fuel, k < fuel →
      outward table base fuel (some k) = outward table base (k + 1) (some k) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro fuel hk
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    simp only [outward]
    congr 1
    cases hp : parentOf table base k with
    | none => simp [outward]
    | some p =>
      have hpk := hE k p hp
      rw [ih p hpk f (by omega), ih p hpk k hpk]

theorem outward_some (hE : Earlier table base) {F k : ℕ} (hk : k < F) :
    outward table base F (some k) = some k :: outward table base F (parentOf table base k) := by
  obtain ⟨f, rfl⟩ : ∃ f, F = f + 1 := ⟨F - 1, by omega⟩
  simp only [outward, List.cons.injEq, true_and]
  cases hp : parentOf table base k with
  | none => simp [outward]
  | some p =>
    have hpk := hE k p hp
    rw [outward_stable hE p f (by omega), outward_stable hE p (f + 1) (by omega)]

theorem outward_head (fuel : ℕ) (s : Option ℕ) :
    ∃ tl, outward table base fuel s = s :: tl := by
  cases s with
  | none => exact ⟨[], by simp [outward]⟩
  | some k =>
    cases fuel with
    | zero => exact ⟨[], by simp [outward]⟩
    | succ f => exact ⟨_, rfl⟩

/-- A chain through loop `e`: the loops below `e` on it, each deeper than `e`, then `e`'s own. -/
theorem mem_outward (hE : Earlier table base) {F e : ℕ} :
    ∀ k, k < F → some e ∈ outward table base F (some k) →
      ∃ pre, outward table base F (some k) = pre ++ outward table base F (some e) ∧
        ∀ y ∈ pre, ∃ j, y = some j ∧ e < j := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hk hmem
    by_cases hek : e = k
    · subst hek
      exact ⟨[], by simp, by simp⟩
    · rw [outward_some hE hk] at hmem ⊢
      simp only [List.mem_cons, Option.some.injEq, hek, false_or] at hmem
      cases hp : parentOf table base k with
      | none =>
        rw [hp] at hmem
        simp [outward] at hmem
      | some p =>
        rw [hp] at hmem
        have hpk := hE k p hp
        obtain ⟨pre, hpre, hgt⟩ := ih p hpk (by omega) hmem
        have hep : e ≤ p := by
          rcases pre with _ | ⟨y, pre⟩
          · rw [List.nil_append] at hpre
            obtain ⟨tl, htl⟩ := outward_head (table := table) (base := base) F (some p)
            obtain ⟨tl', htl'⟩ := outward_head (table := table) (base := base) F (some e)
            rw [htl, htl'] at hpre
            simp only [List.cons.injEq, Option.some.injEq] at hpre
            omega
          · obtain ⟨tl, htl⟩ := outward_head (table := table) (base := base) F (some p)
            rw [htl, List.cons_append, List.cons.injEq] at hpre
            obtain ⟨j, hj, hej⟩ := hgt y (by simp)
            rw [← hpre.1] at hj
            simp only [Option.some.injEq] at hj
            omega
        refine ⟨some k :: pre, by rw [hpre]; rfl, ?_⟩
        intro y hy
        simp only [List.mem_cons] at hy
        rcases hy with rfl | hy
        · exact ⟨k, rfl, by omega⟩
        · exact hgt y hy

theorem le_of_mem_outward (hE : Earlier table base) {F : ℕ} :
    ∀ j, j < F → ∀ c, some c ∈ outward table base F (some j) → c ≤ j := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro hj c hc
    rw [outward_some hE hj] at hc
    simp only [List.mem_cons, Option.some.injEq] at hc
    rcases hc with rfl | hc
    · exact le_refl _
    · cases hp : parentOf table base j with
      | none => rw [hp] at hc; simp [outward] at hc
      | some p =>
        rw [hp] at hc
        have := hE j p hp
        have := ih p this (by omega) c hc
        omega

theorem none_mem_outward (hE : Earlier table base) {F : ℕ} :
    ∀ j, j < F → (none : Option ℕ) ∈ outward table base F (some j) := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro hj
    rw [outward_some hE hj]
    cases hp : parentOf table base j with
    | none => simp [outward]
    | some p =>
      have := hE j p hp
      exact List.mem_cons_of_mem _ (ih p this (by omega))

end Chains

section Locate

variable {table : Graph.Table} {base : Base}

/-- The top scope's one frame is frame 0, the block. -/
theorem at_top {f : Frames} {q : ℕ} {it : Iteration} (h : f.at none q = some it) :
    q = 0 ∧ it = .top := by
  cases q with
  | zero =>
    simp only [Frames.at, Option.some.injEq] at h
    exact ⟨rfl, h.symm⟩
  | succ q => simp [Frames.at] at h

/-- A frame of a scope stands in the scope's list of frames at its own position. -/
theorem list_of_at {f : Frames} {sc : Option ℕ} {q : ℕ} {it : Iteration}
    (h : f.at sc q = some it) : (f.list sc)[q]? = some it := by
  cases sc with
  | none =>
    obtain ⟨rfl, rfl⟩ := at_top h
    rfl
  | some l =>
    simp only [Frames.at, Option.bind_eq_some_iff] at h
    obtain ⟨arr, harr, hq⟩ := h
    simp only [Frames.list, harr, Option.map_some, Option.getD_some, Array.getElem?_toList]
    exact hq

/-- A frame of a scope lies among the scope's frames. -/
theorem at_size {f : Frames} {sc : Option ℕ} {q : ℕ} {it : Iteration} (h : f.at sc q = some it) :
    q < f.size sc := by
  cases sc with
  | none =>
    obtain ⟨rfl, -⟩ := at_top h
    simp [Frames.size]
  | some l =>
    simp only [Frames.at, Option.bind_eq_some_iff] at h
    obtain ⟨arr, harr, hq⟩ := h
    simp only [Frames.size, harr, Option.map_some, Option.getD_some]
    exact (Array.getElem?_eq_some_iff.mp hq).1

/-- A frame reads its own scope in itself. -/
theorem locate_self (f : Frames) (table : Graph.Table) (base : Base) (s : Option ℕ) (q : ℕ) :
    f.locate table base s q s = some q := by
  unfold Frames.locate
  simp only
  obtain ⟨tl, htl⟩ := outward_head (table := table) (base := base) table.loops.length s
  rw [htl]
  simp [List.forIn_cons, List.takeWhile_cons]

/-- A frame of loop `e` reads a scope outside `e` as its parent frame does. -/
theorem locate_up (hE : Earlier table base) {f : Frames} {e p : ℕ}
    (he : e < table.loops.length) {it : Iteration} (hit : f.at (some e) p = some it)
    {target : Option ℕ} (hnot : some e ∉ outward table base table.loops.length target) :
    f.locate table base (some e) p target =
      f.locate table base (parentOf table base e) (it.parent.getD 0) target := by
  unfold Frames.locate
  simp only
  rw [outward_some hE he]
  have hc : (outward table base table.loops.length target).contains (some e) = false := by
    simpa using hnot
  simp only [List.find?_cons, hc]
  cases hm : (outward table base table.loops.length (parentOf table base e)).find?
      (outward table base table.loops.length target).contains with
  | none => simp
  | some m =>
    have hmD := List.find?_some hm
    have hne : (some e == m) = false := by
      rw [beq_eq_false_iff_ne]
      rintro rfl
      rw [hc] at hmD
      cases hmD
    simp only [Option.bind_eq_bind, Option.bind_some, List.forIn_cons, hne, hit]
    simp

/-- The parent frame of loop `e` reads a scope inside `e` through `e`'s exit there, none where
`e` does not run in it. -/
theorem locate_down (hE : Earlier table base) {f : Frames} {e : ℕ}
    (he : e < table.loops.length) {target : Option ℕ}
    (hmem : ∃ pre, outward table base table.loops.length target =
      pre ++ outward table base table.loops.length (some e) ∧ ∀ y ∈ pre, ∃ j, y = some j ∧ e < j)
    (q : ℕ) :
    f.locate table base (parentOf table base e) q target =
      (f.exitAt e q).bind fun x => f.locate table base (some e) x target := by
  obtain ⟨pre, hD, hpre⟩ := hmem
  have hsc : ∀ y ∈ pre, y ≠ parentOf table base e := by
    intro y hy h
    obtain ⟨j, rfl, hj⟩ := hpre y hy
    have := hE e j h.symm
    omega
  have hee : ∀ y ∈ pre, y ≠ some e := by
    intro y hy h
    obtain ⟨j, rfl, hj⟩ := hpre y hy
    simp only [Option.some.injEq] at h
    omega
  have hpe : some e ≠ parentOf table base e := by
    intro h
    have := hE e e h.symm
    omega
  unfold Frames.locate
  simp only
  rw [hD, outward_some hE he]
  obtain ⟨tl, htl⟩ := outward_head (table := table) (base := base) table.loops.length
    (parentOf table base e)
  rw [htl]
  have hin : (pre ++ some e :: parentOf table base e :: tl).contains (parentOf table base e) =
      true := by simp
  have hin' : (pre ++ some e :: parentOf table base e :: tl).contains (some e) = true := by simp
  have htw : (pre ++ some e :: parentOf table base e :: tl).takeWhile
      (· != parentOf table base e) = pre ++ [some e] := by
    rw [List.takeWhile_append_of_pos (fun a ha => by simpa using hsc a ha)]
    simp [hpe]
  have htw' : (pre ++ some e :: parentOf table base e :: tl).takeWhile (· != some e) = pre := by
    rw [List.takeWhile_append_of_pos (fun a ha => by simpa using hee a ha)]
    simp
  simp only [List.find?_cons, hin, hin', ↓reduceIte, List.forIn_cons, Option.bind_eq_bind,
    Option.bind_some, beq_self_eq_true, Option.pure_def]
  simp only [htw, htw', List.reverse_append, List.reverse_cons,
    List.reverse_nil, List.nil_append, List.singleton_append, List.foldlM_cons]
  rfl

end Locate

section Scopes

variable {table : Graph.Table} {base : Base}

/-- Loop `L` runs node `n`. -/
def Runs (L : Graph.Loop) (n : ℕ) : Prop := L.nodes.1 ≤ n ∧ n < L.nodes.1 + L.nodes.2

/-- G's loops as `ordered` and `iterations` hold them: each loop's parent an earlier loop whose
nodes hold its own, and loops beside each other holding no node in common. -/
structure Forest (table : Graph.Table) (base : Base) : Prop where
  earlier : Earlier table base
  within : ∀ k p, parentOf table base k = some p → ∀ L P, table.loops[k]? = some L →
    table.loops[p]? = some P →
      P.nodes.1 ≤ L.nodes.1 ∧ L.nodes.1 + L.nodes.2 ≤ P.nodes.1 + P.nodes.2
  apart : ∀ j k, j < k → parentOf table base j = parentOf table base k → ∀ M L,
    table.loops[j]? = some M → table.loops[k]? = some L →
      M.nodes.1 + M.nodes.2 ≤ L.nodes.1 ∨ L.nodes.1 + L.nodes.2 ≤ M.nodes.1

theorem parentOf_lt {k p : ℕ} (h : parentOf table base k = some p) :
    k < table.loops.length := by
  unfold parentOf at h
  cases hk : table.loops[k]? with
  | none => rw [hk] at h; cases h
  | some L => exact (List.getElem?_eq_some_iff.mp hk).1

theorem runs_parent (hF : Forest table base) {k p n : ℕ} (hp : parentOf table base k = some p)
    {L : Graph.Loop} (hL : table.loops[k]? = some L) (hn : Runs L n) :
    ∃ P, table.loops[p]? = some P ∧ Runs P n := by
  have hpl : p < table.loops.length := (hF.earlier k p hp).trans (parentOf_lt hp)
  obtain ⟨P, hP⟩ : ∃ P, table.loops[p]? = some P := ⟨_, List.getElem?_eq_getElem hpl⟩
  obtain ⟨h1, h2⟩ := hF.within k p hp L P hL hP
  exact ⟨P, hP, by unfold Runs at *; omega⟩

/-- Every loop on the chain out of a loop running `n` runs it too. -/
theorem runs_chain (hF : Forest table base) {F : ℕ} :
    ∀ k, k < F → ∀ L, table.loops[k]? = some L → ∀ n, Runs L n → ∀ e,
      some e ∈ outward table base F (some k) → ∃ E, table.loops[e]? = some E ∧ Runs E n := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hk L hL n hn e he
    rw [outward_some hF.earlier hk] at he
    simp only [List.mem_cons, Option.some.injEq] at he
    rcases he with rfl | he
    · exact ⟨L, hL, hn⟩
    · cases hp : parentOf table base k with
      | none => rw [hp] at he; simp [outward] at he
      | some p =>
        rw [hp] at he
        obtain ⟨P, hP, hPn⟩ := runs_parent hF hp hL hn
        exact ih p (hF.earlier k p hp) (by have := hF.earlier k p hp; omega) P hP n hPn e he

/-- A strict ancestor `x` on a loop's chain has a child on that chain. -/
theorem child_on_chain (hF : Forest table base) {F : ℕ} :
    ∀ j, j < F → ∀ x, x ∈ outward table base F (some j) → x ≠ some j →
      ∃ c, some c ∈ outward table base F (some j) ∧ parentOf table base c = x := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro hj x hx hne
    rw [outward_some hF.earlier hj] at hx ⊢
    simp only [List.mem_cons, hne, false_or] at hx
    by_cases hpx : parentOf table base j = x
    · exact ⟨j, by simp, hpx⟩
    · cases hp : parentOf table base j with
      | none =>
        rw [hp] at hx hpx
        simp only [outward, List.mem_singleton] at hx
        exact absurd hx.symm hpx
      | some p =>
        rw [hp] at hx hpx
        have hpj := hF.earlier j p hp
        obtain ⟨c, hc, hcx⟩ := ih p hpj (by omega) x hx (Ne.symm hpx)
        exact ⟨c, by simp [hc], hcx⟩

/-- Loops beside each other running one node are one loop. -/
theorem siblings_eq (hF : Forest table base) {c k n : ℕ}
    (hpar : parentOf table base c = parentOf table base k) {C L : Graph.Loop}
    (hC : table.loops[c]? = some C) (hL : table.loops[k]? = some L) (hcn : Runs C n)
    (hkn : Runs L n) : c = k := by
  rcases Nat.lt_trichotomy c k with h | h | h
  · rcases hF.apart c k h hpar C L hC hL with h' | h' <;> unfold Runs at * <;> omega
  · exact h
  · rcases hF.apart k c h hpar.symm L C hL hC with h' | h' <;> unfold Runs at * <;> omega

/-- Two loops running one node lie on one chain, the earlier out from the later. -/
theorem runs_comparable (hF : Forest table base) {F n : ℕ} (hF' : table.loops.length ≤ F) :
    ∀ k, k < table.loops.length → ∀ j, j < k → ∀ M L, table.loops[j]? = some M →
      table.loops[k]? = some L → Runs M n → Runs L n →
        some j ∈ outward table base F (some k) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hk j hjk M L hM hL hMn hLn
    have hjF : j < F := by omega
    have hkF : k < F := by omega
    rw [outward_some hF.earlier hkF]
    cases hp : parentOf table base k with
    | none =>
      exfalso
      obtain ⟨c, hc, hcx⟩ := child_on_chain hF j hjF none
        (none_mem_outward hF.earlier j hjF) (by simp)
      obtain ⟨C, hC, hCn⟩ := runs_chain hF j hjF M hM n hMn c hc
      have hck := siblings_eq hF (hcx.trans hp.symm) hC hL hCn hLn
      have := le_of_mem_outward hF.earlier j hjF c hc
      omega
    | some p =>
      have hpk := hF.earlier k p hp
      obtain ⟨P, hP, hPn⟩ := runs_parent hF hp hL hLn
      apply List.mem_cons_of_mem
      rcases Nat.lt_trichotomy j p with h | rfl | h
      · exact ih p hpk (by omega) j h M P hM hP hMn hPn
      · obtain ⟨tl, htl⟩ := outward_head (table := table) (base := base) F (some j)
        rw [htl]
        exact List.mem_cons_self
      · exfalso
        have hpj := ih j hjk (by omega) p h P M hP hM hPn hMn
        obtain ⟨c, hc, hcx⟩ := child_on_chain hF j hjF (some p) hpj (by simp; omega)
        obtain ⟨C, hC, hCn⟩ := runs_chain hF j hjF M hM n hMn c hc
        have hck := siblings_eq hF (hcx.trans hp.symm) hC hL hCn hLn
        have := le_of_mem_outward hF.earlier j hjF c hc
        omega

theorem zipIdx_sorted {α : Type} : ∀ (l : List α) (k : ℕ),
    (l.zipIdx k).Pairwise (fun a b => a.2 < b.2)
  | [], _ => by simp
  | a :: l, k => by
    rw [List.zipIdx_cons, List.pairwise_cons]
    exact ⟨fun y hy => by have := List.le_snd_of_mem_zipIdx hy; simp only; omega,
      zipIdx_sorted l (k + 1)⟩

/-- The loop `scope` names runs the node, and every loop running it is no later. -/
theorem scope_some {n s : ℕ} (h : scope table n = some s) :
    ∃ L, table.loops[s]? = some L ∧ Runs L n ∧
      ∀ k L', table.loops[k]? = some L' → Runs L' n → k ≤ s := by
  unfold scope at h
  simp only [Option.map_eq_some_iff] at h
  obtain ⟨⟨L, s'⟩, hlast, rfl⟩ := h
  obtain ⟨ys, hys⟩ := List.getLast?_eq_some_iff.mp hlast
  have hmem : (L, s') ∈ table.loops.zipIdx.filter fun (L, _) =>
      L.nodes.1 ≤ n && n < L.nodes.1 + L.nodes.2 := by rw [hys]; simp
  have hsorted := (zipIdx_sorted table.loops 0).filter (fun (L, _) =>
      L.nodes.1 ≤ n && n < L.nodes.1 + L.nodes.2)
  rw [hys, List.pairwise_append] at hsorted
  rw [List.mem_filter] at hmem
  obtain ⟨hz, hp⟩ := hmem
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
  refine ⟨L, List.mem_zipIdx_iff_getElem?.mp hz, hp, fun k L' hk hrun => ?_⟩
  have hk' : (L', k) ∈ table.loops.zipIdx.filter fun (L, _) =>
      L.nodes.1 ≤ n && n < L.nodes.1 + L.nodes.2 := by
    rw [List.mem_filter]
    refine ⟨List.mem_zipIdx_iff_getElem?.mpr hk, ?_⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact hrun
  rw [hys, List.mem_append] at hk'
  rcases hk' with hk' | hk'
  · have := hsorted.2.2 (L', k) hk' (L, s') (List.mem_singleton_self _)
    simp only at this
    omega
  · simp only [List.mem_singleton, Prod.mk.injEq] at hk'
    omega

/-- A node no loop runs sits at table top. -/
theorem scope_none {n : ℕ} (h : scope table n = none) :
    ∀ (k : ℕ) (L : Graph.Loop), table.loops[k]? = some L → ¬ Runs L n := by
  intro k L hk hrun
  unfold scope at h
  simp only [Option.map_eq_none_iff, List.getLast?_eq_none_iff, List.filter_eq_nil_iff] at h
  have := h (L, k) (List.mem_zipIdx_iff_getElem?.mpr hk)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at this
  exact this hrun

/-- A node a loop runs has its scope at that loop or inside it. -/
theorem scope_under (hF : Forest table base) {n e : ℕ} {E : Graph.Loop}
    (hE : table.loops[e]? = some E) (hn : Runs E n) :
    ∃ s, scope table n = some s ∧ some e ∈ outward table base table.loops.length (some s) := by
  cases hs : scope table n with
  | none => exact absurd hn (scope_none hs e E hE)
  | some s =>
    obtain ⟨L, hL, hLn, hmax⟩ := scope_some hs
    have hsl : s < table.loops.length := (List.getElem?_eq_some_iff.mp hL).1
    refine ⟨s, rfl, ?_⟩
    rcases Nat.lt_or_eq_of_le (hmax e E hE hn) with h | rfl
    · exact runs_comparable hF le_rfl s hsl e h E L hE hL hn hLn
    · obtain ⟨tl, htl⟩ := outward_head (table := table) (base := base) table.loops.length (some e)
      rw [htl]
      exact List.mem_cons_self

/-- Every loop on the chain out of a node's scope runs the node. -/
theorem runs_of_scope (hF : Forest table base) {n s e : ℕ} (hs : scope table n = some s)
    (he : some e ∈ outward table base table.loops.length (some s)) :
    ∃ E, table.loops[e]? = some E ∧ Runs E n := by
  obtain ⟨L, hL, hLn, -⟩ := scope_some hs
  exact runs_chain hF s (List.getElem?_eq_some_iff.mp hL).1 L hL n hLn e he

end Scopes

section Accepted

/-- What `ordered` holds of each loop of the table: in a loop of the table or at its top, inside
its parent's nodes, and holding no node of an earlier loop beside it. -/
theorem ordered_loop {index : ℕ} {table : Graph.Table} {base : Base}
    (h : ordered index table base = .ok ()) {L : Graph.Loop} {k : ℕ}
    (hk : table.loops[k]? = some L) :
    (∀ g, L.parent = some g → base.loops ≤ g ∧ ∃ P, table.loops[g - base.loops]? = some P ∧
      P.nodes.1 ≤ L.nodes.1 ∧ L.nodes.1 + L.nodes.2 ≤ P.nodes.1 + P.nodes.2) ∧
    ∀ j M, j < k → table.loops[j]? = some M → M.parent = L.parent →
      M.nodes.1 + M.nodes.2 ≤ L.nodes.1 ∨ L.nodes.1 + L.nodes.2 ≤ M.nodes.1 := by
  unfold ordered at h
  simp only at h
  obtain ⟨⟨⟩, -, h⟩ := bind_ok.mp h
  obtain ⟨⟨⟩, -, h⟩ := bind_ok.mp h
  obtain ⟨⟨⟩, -, h⟩ := bind_ok.mp h
  obtain ⟨⟨⟩, hloop, -⟩ := bind_ok.mp h
  have hx := forIn_each (by yields) hloop (L, k) (List.mem_zipIdx_iff_getElem?.mpr hk)
  simp only at hx
  obtain ⟨⟨⟩, h1, hx⟩ := bind_ok.mp hx
  obtain ⟨⟨⟩, -, hx⟩ := bind_ok.mp hx
  obtain ⟨⟨⟩, -, hx⟩ := bind_ok.mp hx
  obtain ⟨⟨⟩, -, hx⟩ := bind_ok.mp hx
  obtain ⟨⟨⟩, -, hx⟩ := bind_ok.mp hx
  obtain ⟨⟨⟩, h6, hx⟩ := bind_ok.mp hx
  obtain ⟨⟨⟩, h7, -⟩ := bind_ok.mp hx
  rw [require_ok] at h1 h6 h7
  refine ⟨fun g hg => ?_, fun j M hj hM hpar => ?_⟩
  · simp only [hg, Bool.and_eq_true, decide_eq_true_eq] at h1 h6
    cases hP : table.loops[g - base.loops]? with
    | none => rw [hP] at h6; cases h6
    | some P =>
      rw [hP] at h6
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h6
      exact ⟨h1.1.1.1, P, rfl, h6⟩
  · rw [List.all_eq_true] at h7
    have hmem : M ∈ table.loops.take k := by
      have ht : (table.loops.take k)[j]? = some M := by
        rw [List.getElem?_take]
        simp [hj, hM]
      exact List.mem_of_getElem? ht
    have := h7 M hmem
    simp only [hpar, bne_self_eq_false, Bool.false_or, Bool.or_eq_true, decide_eq_true_eq]
      at this
    exact this

/-- The loops of a table `ordered` and `iterations` accept form a forest. -/
theorem ordered_forest {cx : Context} {index : ℕ} {table : Graph.Table} {base : Base}
    {b : Certificate.Body} {frames : Frames} (ho : ordered index table base = .ok ())
    (hi : iterations cx index table base b = .ok frames)
    (hlen : b.loops.length = table.loops.length) : Forest table base := by
  obtain ⟨-, -, hall⟩ := iterations_frames hi hlen
  have hE : Earlier table base := by
    intro k p hp
    have hk := parentOf_lt hp
    obtain ⟨_, _, _, -, hpar, -⟩ := hall k hk
    unfold parentOf at hp
    rw [List.getElem?_eq_getElem hk] at hp
    simp only [Option.bind_some, Option.map_eq_some_iff] at hp
    obtain ⟨g, hg, rfl⟩ := hp
    exact (hpar g hg).2.1
  refine ⟨hE, fun k p hp L P hL hP => ?_, fun j k hjk hpar M L hM hL => ?_⟩
  · obtain ⟨hw, -⟩ := ordered_loop ho hL
    unfold parentOf at hp
    rw [hL] at hp
    simp only [Option.bind_some, Option.map_eq_some_iff] at hp
    obtain ⟨g, hg, rfl⟩ := hp
    obtain ⟨-, P', hP', h⟩ := hw g hg
    rw [hP] at hP'
    cases hP'
    exact h
  · obtain ⟨hwL, hapart⟩ := ordered_loop ho hL
    obtain ⟨hwM, -⟩ := ordered_loop ho hM
    refine hapart j M hjk hM ?_
    unfold parentOf at hpar
    rw [hL, hM] at hpar
    simp only [Option.bind_some] at hpar
    cases hgM : M.parent with
    | none =>
      cases hgL : L.parent with
      | none => rfl
      | some gl => rw [hgM, hgL] at hpar; cases hpar
    | some gm =>
      cases hgL : L.parent with
      | none => rw [hgM, hgL] at hpar; cases hpar
      | some gl =>
        rw [hgM, hgL] at hpar
        simp only [Option.map_some, Option.some.injEq] at hpar
        have h1 := (hwM gm hgM).1
        have h2 := (hwL gl hgL).1
        congr 1
        omega

end Accepted

end Heka.Sound
