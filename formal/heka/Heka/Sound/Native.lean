-- SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
-- SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
-- SPDX-License-Identifier: MIT OR Apache-2.0

module

public import Heka.Sound.Accept
public import Heka.Sound.Poly

/-!
# Natives keep their meaning

A call to a native is answered by the native's table in Π, and the call's step needs that table to
compute the native's meaning. The checker accepts the table only where `sameTable` holds it to the
table its chiplet crate's model defines, and that crate proves its own table computes the meaning.
We carry that proof to Π's table. `sameTable_holds` shows that a table the checker held to its
model holds on exactly the traces the model's table holds on. Their layouts, expander, boundaries
and fixed columns are equal. On every row their roots vanish together, each root's normal form
taking its node's value (`arena_eval`) and the two groups vanishing together (`sameRoots_iff`).

For `heka_std::keccak::F1600`, `keccak_permutes` follows. On every trace Π's table holds on, each
block's lanes on its last row are Keccak-f[1600] of its lanes on its first, which is the meaning
G's run gives the call.
-/

@[expose] public section

namespace Heka.Sound

open Statement Hekate Heka.Check

/-- What the checker's acceptance of table `i` of Π against `ref` gives: equal layouts, expander,
boundaries, fixed columns and endpoints, and normal forms of their roots it calls the same. -/
theorem sameTable_ok {i : ℕ} {t ref : Table} (h : sameTable i t ref = .ok ()) :
    t.layout = ref.layout ∧ t.virtualLayout = ref.virtualLayout ∧ t.expander = ref.expander ∧
      t.boundaries = ref.boundaries ∧ t.fixed = ref.fixed ∧ t.buses = ref.buses ∧
      ∃ got want, rootPolys t = some got ∧ rootPolys ref = some want ∧
        sameRoots want got = true := by
  simp only [sameTable] at h
  cases h₁ : (t.layout == ref.layout && t.virtualLayout == ref.virtualLayout)
  · rw [h₁, require_false_bind] at h
    cases h
  rw [h₁, require_true_bind] at h
  cases h₂ : (t.expander == ref.expander)
  · rw [h₂, require_false_bind] at h
    cases h
  rw [h₂, require_true_bind] at h
  cases h₃ : (t.boundaries == ref.boundaries)
  · rw [h₃, require_false_bind] at h
    cases h
  rw [h₃, require_true_bind] at h
  cases h₄ : (t.fixed == ref.fixed)
  · rw [h₄, require_false_bind] at h
    cases h
  rw [h₄, require_true_bind] at h
  cases h₅ : (t.buses == ref.buses)
  · rw [h₅, require_false_bind] at h
    cases h
  rw [h₅, require_true_bind] at h
  cases hg : rootPolys t with
  | none =>
    rw [hg] at h
    cases h
  | some got =>
    rw [hg] at h
    cases hw : rootPolys ref with
    | none =>
      rw [hw] at h
      cases h
    | some want =>
      rw [hw] at h
      obtain ⟨hl, hv⟩ := Bool.and_eq_true_iff.mp h₁
      exact ⟨beq_iff_eq.mp hl, beq_iff_eq.mp hv, beq_iff_eq.mp h₂, beq_iff_eq.mp h₃,
        beq_iff_eq.mp h₄, beq_iff_eq.mp h₅, got, want, rfl, rfl, require_ok.mp h⟩

/-- A table whose roots have normal forms `ps` holds its roots on a trace exactly where every one
of `ps` vanishes on every row, and each of `ps` has the coefficients of nonzero elements. -/
theorem rootPolys_holds {u : Table} {ps : List Poly} (hps : rootPolys u = some ps)
    (T : ℕ → ℕ → GF256) (height : ℕ) (vals : ℕ → GF256) :
    (u.ast.Holds T height ↔
      ∀ r, r < height → ∀ p ∈ ps, eval (assign (ProgramCell.read T height r) vals) p = 0) ∧
      ∀ p ∈ ps, Proper p.terms := by
  have hall := mapM_some hps
  have key : ∀ (read : ProgramCell → GF256),
      ((∀ i ∈ u.ast.roots, (u.ast.values read)[i]?.getD 0 = 0) ↔
        ∀ p ∈ ps, eval (assign read vals) p = 0) ∧ ∀ p ∈ ps, Proper p.terms := by
    intro read
    clear hps
    generalize u.ast.roots = rs at hall ⊢
    induction hall with
    | nil => simp
    | cons hi _ ih =>
      simp only [Option.map_eq_some_iff, Option.join_eq_some_iff] at hi
      obtain ⟨⟨p, q⟩, hpq, rfl⟩ := hi
      obtain ⟨⟨he, hp⟩, -⟩ := arena_eval u.ast rootCap tableBudget 0 (fun _ => false) read vals
        (fun _ h => by cases h) hpq
      obtain ⟨ih₁, ih₂⟩ := ih
      refine ⟨?_, ?_⟩
      · rw [List.forall_mem_cons, List.forall_mem_cons, ih₁, ← he]
      · exact List.forall_mem_cons.mpr ⟨hp, ih₂⟩
  refine ⟨?_, (key fun _ => 0).2⟩
  exact forall_congr' fun r => imp_congr_right fun _ => (key _).1

/-- A table the checker held to its model holds on exactly the traces the model's table holds
on. -/
theorem sameTable_holds {i : ℕ} {t ref : Table} (h : sameTable i t ref = .ok ())
    (P : ℕ → ℕ → GF256) (n : ℕ) (pub : List GF256) : t.Holds P n pub ↔ ref.Holds P n pub := by
  obtain ⟨hl, hvl, hx, hb, hf, -, got, want, hg, hw, hs⟩ := sameTable_ok h
  obtain ⟨hgh, -⟩ := rootPolys_holds hg (t.virtualTrace P) (2 ^ n) fun _ => 0
  obtain ⟨hwh, -⟩ := rootPolys_holds hw (ref.virtualTrace P) (2 ^ n) fun _ => 0
  have hvt : t.virtualTrace P = ref.virtualTrace P := by
    unfold Table.virtualTrace
    rw [hx]
  rw [hvt] at hgh
  have hast : t.ast.Holds (ref.virtualTrace P) (2 ^ n) ↔
      ref.ast.Holds (ref.virtualTrace P) (2 ^ n) := by
    rw [hgh, hwh]
    exact forall_congr' fun r => imp_congr_right fun _ => (sameRoots_iff _ hs).symm
  obtain ⟨l₁, v₁, x₁, a₁, b₁, f₁, s₁⟩ := t
  obtain ⟨l₂, v₂, x₂, a₂, b₂, f₂, s₂⟩ := ref
  simp only at hl hvl hx hb hf hvt hast
  subst hl hvl hx hb hf
  unfold Table.Holds
  simp only [hvt]
  exact and_congr_right fun _ => and_congr_left fun _ => hast

/-- On every trace Π's table for `heka_std::keccak::F1600` holds on, at a height that keeps its
blocks, each block's lanes on its last row are Keccak-f[1600] of its lanes on its first. -/
theorem keccak_permutes {i blocks n : ℕ} {t : Table} {P : ℕ → ℕ → GF256} {pub : List GF256}
    (h : sameTable i t (HekateKeccak.table blocks) = .ok ()) (ht : t.Holds P n pub)
    (hfit : blocks * HekateKeccak.blockRows ≤ 2 ^ n) {k : ℕ} (hk : k < blocks) :
    HekateKeccak.lanes (t.virtualTrace P) (k * HekateKeccak.blockRows + 24) =
      Keccak.permute (HekateKeccak.lanes (t.virtualTrace P) (k * HekateKeccak.blockRows)) := by
  have href := (sameTable_holds h P n pub).mp ht
  obtain ⟨-, -, hx, -⟩ := sameTable_ok h
  have hvt : t.virtualTrace P = (HekateKeccak.table blocks).virtualTrace P := by
    unfold Table.virtualTrace
    rw [hx]
  rw [hvt, permute_eq]
  exact HekateKeccak.table_permutes href hfit hk

end Heka.Sound
