-- SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
-- SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
-- SPDX-License-Identifier: MIT OR Apache-2.0

module

public import Heka.Check.Roots

/-!
# Normal forms evaluate as the arena

The checker compares roots as polynomials in normal form, and the comparison says something about
traces only where a normal form takes the value of the arena node it came from. We prove that it
does, on every row. A variable is the cell it names (`assign`), a coefficient is the field element
of its tower coordinates (`coef`), and a monomial is the product of its variables.

Each operation of `Heka.Check.Poly` keeps the value. The merge of two normal forms and the
combining of sorted terms sum coefficients by exclusive or, which is the field's sum on
coordinates. A product's coefficient is `mul256`, the field's product on them. Each operation also
keeps every coefficient the coordinates of a nonzero element, which `Poly.monic` needs to scale by
an inverse. On that ground `arena_eval` follows the arena node by node, as `ConstraintAst.values`
does. `sameRoots_iff` then gives the meaning of the checker's comparison: two groups it calls the
same vanish together under every assignment.
-/

@[expose] public section

namespace Heka.Sound

open Hekate Heka.Check

/-- The field element of tower coordinates `c`. -/
def coef (c : ℕ) : GF256 := Coords.ofNat c

/-- The coordinates of a nonzero field element. -/
def Coef (c : ℕ) : Prop := c ≠ 0 ∧ c < 2 ^ Coords.width GF256

/-- Every coefficient of the terms is one of a nonzero element. -/
def Proper (ts : List (Mono × ℕ)) : Prop := ∀ t ∈ ts, Coef t.2

/-- Every coefficient of the terms is one of an element, zero included. -/
def Bounded (ts : List (Mono × ℕ)) : Prop := ∀ t ∈ ts, t.2 < 2 ^ Coords.width GF256

theorem Proper.bounded {ts : List (Mono × ℕ)} (h : Proper ts) : Bounded ts := fun t ht => (h t ht).2

/-- A monomial's value where variable `x` takes `v x`. -/
noncomputable def monoEval (v : ℕ → GF256) (m : Mono) : GF256 := (m.map v).prod

/-- The terms' value where variable `x` takes `v x`. -/
noncomputable def termsEval (v : ℕ → GF256) (ts : List (Mono × ℕ)) : GF256 :=
  (ts.map fun t => coef t.2 * monoEval v t.1).sum

/-- The polynomial's value where variable `x` takes `v x`. -/
noncomputable def eval (v : ℕ → GF256) (p : Poly) : GF256 := termsEval v p.terms

/-- The cell variable `x` names on a row, `read` giving each cell's value there. -/
def assign (read : ProgramCell → GF256) (x : ℕ) : GF256 := read ⟨x / 2, x % 2 == 1⟩

section Coefficients

theorem coef_toNat (x : GF256) : coef (Coords.toNat x) = x := Coords.ofNat_toNat x

theorem toNat_coef {c : ℕ} (hc : c < 2 ^ Coords.width GF256) : Coords.toNat (coef c) = c :=
  Coords.toNat_ofNat c hc

theorem coef_zero : coef 0 = 0 := by
  rw [← Coords.toNat_zero (K := GF256), coef_toNat]

theorem coef_one : coef 1 = 1 := by
  rw [← ColumnType.toNat_one, coef_toNat]

theorem coef_ne_zero {c : ℕ} (hc : Coef c) : coef c ≠ 0 := by
  intro h
  have := toNat_coef hc.2
  rw [h, Coords.toNat_zero] at this
  exact hc.1 this.symm

theorem coef_xor {c d : ℕ} (hc : c < 2 ^ Coords.width GF256) (hd : d < 2 ^ Coords.width GF256) :
    coef (c ^^^ d) = coef c + coef d := by
  apply Coords.toNat_injective
  rw [Coords.toNat_add, toNat_coef hc, toNat_coef hd, toNat_coef (Nat.xor_lt_two_pow hc hd)]

theorem mul256_eq {c d : ℕ} (hc : c < 2 ^ Coords.width GF256) (hd : d < 2 ^ Coords.width GF256) :
    mul256 c d = Coords.toNat (coef c * coef d) := by
  rw [toNat_mul256, toNat_coef hc, toNat_coef hd]

theorem coefMul_lt {c d : ℕ} (hc : c < 2 ^ Coords.width GF256)
    (hd : d < 2 ^ Coords.width GF256) : coefMul c d < 2 ^ Coords.width GF256 := by
  unfold coefMul
  split_ifs
  · exact hd
  · exact hc
  · exact Nat.two_pow_pos _
  · rw [mul256_eq hc hd]
    exact Coords.toNat_lt _

theorem coef_coefMul {c d : ℕ} (hc : c < 2 ^ Coords.width GF256)
    (hd : d < 2 ^ Coords.width GF256) : coef (coefMul c d) = coef c * coef d := by
  unfold coefMul
  split_ifs with h₁ h₂ h₃
  · rw [beq_iff_eq.mp h₁, coef_one, one_mul]
  · rw [beq_iff_eq.mp h₂, coef_one, mul_one]
  · rcases Bool.or_eq_true_iff.mp h₃ with h | h
    · rw [beq_iff_eq.mp h, coef_zero, zero_mul]
    · rw [beq_iff_eq.mp h, coef_zero, mul_zero]
  · rw [mul256_eq hc hd, coef_toNat]

end Coefficients

section Terms

theorem Mono.cmp_eq {m n : Mono} (h : Mono.cmp m n = .eq) : m = n := by
  induction m generalizing n with
  | nil => cases n with
    | nil => rfl
    | cons b bs => simp [Mono.cmp] at h
  | cons a as ih => cases n with
    | nil => simp [Mono.cmp] at h
    | cons b bs =>
      simp only [Mono.cmp] at h
      split at h
      · rename_i hab
        rw [compare_eq_iff_eq.mp hab, ih h]
      · exact absurd h (by assumption)

theorem termsEval_nil (v : ℕ → GF256) : termsEval v [] = 0 := rfl

theorem termsEval_cons (v : ℕ → GF256) (t : Mono × ℕ) (ts : List (Mono × ℕ)) :
    termsEval v (t :: ts) = coef t.2 * monoEval v t.1 + termsEval v ts := by
  simp [termsEval]

theorem termsEval_append (v : ℕ → GF256) (ts us : List (Mono × ℕ)) :
    termsEval v (ts ++ us) = termsEval v ts + termsEval v us := by
  simp [termsEval]

theorem termsEval_reverse (v : ℕ → GF256) (ts : List (Mono × ℕ)) :
    termsEval v ts.reverse = termsEval v ts := by
  simp [termsEval, List.sum_reverse]

theorem termsEval_perm (v : ℕ → GF256) {ts us : List (Mono × ℕ)} (h : ts.Perm us) :
    termsEval v ts = termsEval v us :=
  (h.map _).sum_eq

theorem combine_eval (v : ℕ → GF256) (done ts : List (Mono × ℕ)) (hd : Proper done)
    (ht : Bounded ts) :
    termsEval v (Poly.combine done ts) = termsEval v done + termsEval v ts ∧
      Proper (Poly.combine done ts) := by
  induction ts generalizing done with
  | nil =>
    refine ⟨by rw [Poly.combine, termsEval_reverse, termsEval_nil, add_zero], ?_⟩
    intro t ht'
    exact hd t (List.mem_reverse.mp ht')
  | cons t rest ih =>
    obtain ⟨m, c⟩ := t
    have hc : c < 2 ^ Coords.width GF256 := ht (m, c) List.mem_cons_self
    have hr : Bounded rest := fun u hu => ht u (List.mem_cons_of_mem _ hu)
    match done with
    | (n, d) :: older =>
      have hdn := hd (n, d) List.mem_cons_self
      have ho : Proper older := fun u hu => hd u (List.mem_cons_of_mem _ hu)
      simp only [Poly.combine]
      split
      · rename_i heq
        have hmn := Mono.cmp_eq (beq_iff_eq.mp heq)
        subst hmn
        have hsum : coef (c ^^^ d) = coef c + coef d := coef_xor hc hdn.2
        split
        · rename_i he
          have hz : coef c + coef d = 0 := by rw [← hsum, beq_iff_eq.mp he, coef_zero]
          obtain ⟨hv, hp⟩ := ih older ho hr
          refine ⟨?_, hp⟩
          rw [hv]
          simp only [termsEval_cons]
          linear_combination (-monoEval v m) * hz
        · rename_i he
          have hne : Coef (c ^^^ d) :=
            ⟨fun h => he (beq_iff_eq.mpr h), Nat.xor_lt_two_pow hc hdn.2⟩
          have hd' : Proper ((m, c ^^^ d) :: older) := by
            intro u hu
            rcases List.mem_cons.mp hu with rfl | hu
            · exact hne
            · exact ho u hu
          obtain ⟨hv, hp⟩ := ih _ hd' hr
          refine ⟨?_, hp⟩
          rw [hv]
          simp only [termsEval_cons, hsum]
          ring
      · obtain ⟨hv, hp⟩ := ih (if c == 0 then (n, d) :: older else (m, c) :: (n, d) :: older)
          (by
            split
            · exact hd
            · rename_i hz
              intro u hu
              rcases List.mem_cons.mp hu with rfl | hu
              · exact ⟨fun h => hz (beq_iff_eq.mpr h), hc⟩
              · exact hd u hu) hr
        refine ⟨?_, hp⟩
        rw [hv]
        split
        · rename_i hz
          simp only [termsEval_cons, beq_iff_eq.mp hz, coef_zero, zero_mul, zero_add]
        · simp only [termsEval_cons]
          ring
    | [] =>
      simp only [Poly.combine]
      obtain ⟨hv, hp⟩ := ih (if c == 0 then [] else [(m, c)])
        (by
          split
          · intro u hu
            simp at hu
          · rename_i hz
            intro u hu
            rw [List.mem_singleton.mp hu]
            exact ⟨fun h => hz (beq_iff_eq.mpr h), hc⟩) hr
      refine ⟨?_, hp⟩
      rw [hv]
      split
      · rename_i hz
        simp only [termsEval_cons, termsEval_nil, beq_iff_eq.mp hz, coef_zero, zero_mul,
          zero_add]
      · simp only [termsEval_cons, termsEval_nil]
        ring

theorem merge_eval (v : ℕ → GF256) (done ps qs : List (Mono × ℕ)) (hd : Proper done)
    (hp : Proper ps) (hq : Proper qs) :
    termsEval v (Poly.merge done ps qs) = termsEval v done + termsEval v ps + termsEval v qs ∧
      Proper (Poly.merge done ps qs) := by
  induction done, ps, qs using Poly.merge.induct with
  | case1 done qs =>
    rw [Poly.merge, List.reverseAux_eq]
    refine ⟨by rw [termsEval_append, termsEval_reverse, termsEval_nil, add_zero], ?_⟩
    intro t ht
    rcases List.mem_append.mp ht with ht | ht
    · exact hd t (List.mem_reverse.mp ht)
    · exact hq t ht
  | case2 done ps hne =>
    rw [Poly.merge.eq_2 _ _ hne, List.reverseAux_eq]
    refine ⟨by rw [termsEval_append, termsEval_reverse, termsEval_nil, add_zero], ?_⟩
    intro t ht
    rcases List.mem_append.mp ht with ht | ht
    · exact hd t (List.mem_reverse.mp ht)
    · exact hp t ht
  | case3 done m c ps n d qs hlt ih =>
    have hc := hp (m, c) List.mem_cons_self
    obtain ⟨h₁, h₂⟩ := ih (fun t ht => by
        rcases List.mem_cons.mp ht with rfl | ht
        · exact hc
        · exact hd t ht)
      (fun t ht => hp t (List.mem_cons_of_mem _ ht)) hq
    simp only [Poly.merge, hlt]
    refine ⟨?_, h₂⟩
    rw [h₁]
    simp only [termsEval_cons]
    ring
  | case4 done m c ps n d qs hgt ih =>
    have hd' := hq (n, d) List.mem_cons_self
    obtain ⟨h₁, h₂⟩ := ih (fun t ht => by
        rcases List.mem_cons.mp ht with rfl | ht
        · exact hd'
        · exact hd t ht)
      hp (fun t ht => hq t (List.mem_cons_of_mem _ ht))
    simp only [Poly.merge, hgt]
    refine ⟨?_, h₂⟩
    rw [h₁]
    simp only [termsEval_cons]
    ring
  | case5 done m c ps n d qs heq e ih =>
    have he' : e = c ^^^ d := rfl
    simp only [he'] at ih
    have hc := hp (m, c) List.mem_cons_self
    have hd' := hq (n, d) List.mem_cons_self
    have hmn := Mono.cmp_eq heq
    subst hmn
    have hsum : coef (c ^^^ d) = coef c + coef d := coef_xor hc.2 hd'.2
    have hp' : Proper ps := fun t ht => hp t (List.mem_cons_of_mem _ ht)
    have hq' : Proper qs := fun t ht => hq t (List.mem_cons_of_mem _ ht)
    simp only [Poly.merge, heq]
    split
    · rename_i he
      have hz : coef c + coef d = 0 := by rw [← hsum, beq_iff_eq.mp he, coef_zero]
      simp only [he, ↓reduceDIte] at ih
      obtain ⟨h₁, h₂⟩ := ih hd hp' hq'
      refine ⟨?_, h₂⟩
      rw [h₁]
      simp only [termsEval_cons]
      linear_combination (-monoEval v m) * hz
    · rename_i he
      have hne : Coef (c ^^^ d) :=
        ⟨fun h => he (beq_iff_eq.mpr h), Nat.xor_lt_two_pow hc.2 hd'.2⟩
      simp only [he, Bool.false_eq_true, ↓reduceDIte] at ih
      obtain ⟨h₁, h₂⟩ := ih (fun t ht => by
          rcases List.mem_cons.mp ht with rfl | ht
          · exact hne
          · exact hd t ht) hp' hq'
      refine ⟨?_, h₂⟩
      rw [h₁]
      simp only [termsEval_cons, hsum]
      ring

end Terms

section Polynomials

theorem ofTerms_eval (v : ℕ → GF256) {ts : List (Mono × ℕ)} (ht : Bounded ts) :
    eval v (Poly.ofTerms ts) = termsEval v ts ∧ Proper (Poly.ofTerms ts).terms := by
  have hperm := List.mergeSort_perm ts (fun a b => Mono.cmp a.1 b.1 != .gt)
  obtain ⟨hv, hp⟩ := combine_eval v [] _ (fun _ h => by simp at h)
    (fun t h => ht t (hperm.mem_iff.mp h))
  refine ⟨?_, hp⟩
  rw [eval, Poly.ofTerms, hv, termsEval_nil, zero_add, termsEval_perm v hperm]

theorem add_eval (v : ℕ → GF256) {p q : Poly} (hp : Proper p.terms) (hq : Proper q.terms) :
    eval v (p + q) = eval v p + eval v q ∧ Proper (p + q).terms := by
  obtain ⟨h₁, h₂⟩ := merge_eval v [] p.terms q.terms (fun _ h => by simp at h) hp hq
  refine ⟨?_, h₂⟩
  show termsEval v (Poly.merge [] p.terms q.terms) = _
  rw [h₁, termsEval_nil, zero_add]
  rfl

theorem coefMul_coef {c d : ℕ} (hc : Coef c) (hd : Coef d) : Coef (coefMul c d) := by
  refine ⟨fun h => ?_, coefMul_lt hc.2 hd.2⟩
  have hmul := coef_coefMul hc.2 hd.2
  rw [h, coef_zero] at hmul
  exact mul_ne_zero (coef_ne_zero hc) (coef_ne_zero hd) hmul.symm

theorem monoEval_merge (v : ℕ → GF256) (m n : Mono) :
    monoEval v (m.merge n (· ≤ ·)) = monoEval v m * monoEval v n := by
  rw [monoEval, monoEval, monoEval, ((List.merge_perm_append ..).map v).prod_eq, List.map_append,
    List.prod_append]

theorem termsEval_scaled (v : ℕ → GF256) (m : Mono) {c : ℕ} (hc : Coef c)
    (qs : List (Mono × ℕ)) (hq : Proper qs) :
    termsEval v (Poly.scaled m c qs) = coef c * monoEval v m * termsEval v qs := by
  induction qs with
  | nil => simp [Poly.scaled, termsEval_nil]
  | cons u qs ih =>
    have hd := hq u List.mem_cons_self
    have hrest : Proper qs := fun t ht => hq t (List.mem_cons_of_mem _ ht)
    simp only [Poly.scaled, List.map_cons, termsEval_cons] at ih ⊢
    rw [ih hrest, coef_coefMul hc.2 hd.2, monoEval_merge]
    ring

theorem scaled_bounded (m : Mono) {c : ℕ} (hc : c < 2 ^ Coords.width GF256)
    {qs : List (Mono × ℕ)} (hq : Proper qs) : Bounded (Poly.scaled m c qs) := by
  intro t ht
  simp only [Poly.scaled, List.mem_map] at ht
  obtain ⟨u, hu, rfl⟩ := ht
  exact coefMul_lt hc (hq u hu).2

theorem termsEval_products (v : ℕ → GF256) (ps qs : List (Mono × ℕ)) (hp : Proper ps)
    (hq : Proper qs) : termsEval v (Poly.products ps qs) = termsEval v ps * termsEval v qs := by
  induction ps with
  | nil => simp [Poly.products, termsEval_nil]
  | cons u ps ih =>
    have hrest : Proper ps := fun t ht => hp t (List.mem_cons_of_mem _ ht)
    simp only [Poly.products, List.flatMap_cons] at ih ⊢
    rw [termsEval_append, termsEval_scaled v u.1 (hp u List.mem_cons_self) qs hq, ih hrest,
      termsEval_cons]
    ring

theorem products_bounded {ps qs : List (Mono × ℕ)} (hp : Proper ps) (hq : Proper qs) :
    Bounded (Poly.products ps qs) := by
  intro t ht
  simp only [Poly.products, List.mem_flatMap] at ht
  obtain ⟨u, hu, ht⟩ := ht
  exact scaled_bounded u.1 (hp u hu).2 hq t ht

theorem mul_def (p q : Poly) : p * q = Poly.ofTerms (Poly.products p.terms q.terms) := rfl

theorem mul_eval (v : ℕ → GF256) {p q : Poly} (hp : Proper p.terms) (hq : Proper q.terms) :
    eval v (p * q) = eval v p * eval v q ∧ Proper (p * q).terms := by
  obtain ⟨h₁, h₂⟩ := ofTerms_eval v (products_bounded hp hq)
  rw [mul_def]
  refine ⟨?_, h₂⟩
  rw [h₁, termsEval_products v _ _ hp hq, eval, eval]

theorem const_eval (v : ℕ → GF256) {c : ℕ} (hc : c < 2 ^ Coords.width GF256) :
    eval v (Poly.const c) = coef c ∧ Proper (Poly.const c).terms := by
  obtain ⟨h₁, h₂⟩ := ofTerms_eval v (ts := [([], c)])
    (fun t ht => by rw [List.mem_singleton.mp ht]; exact hc)
  refine ⟨?_, h₂⟩
  rw [Poly.const, h₁]
  simp [termsEval_cons, termsEval_nil, monoEval]

theorem cell_eval (v : ℕ → GF256) (col : ℕ) (next : Bool) :
    eval v (Poly.cell col next) = v (2 * col + if next then 1 else 0) ∧
      Proper (Poly.cell col next).terms := by
  refine ⟨by simp [eval, Poly.cell, termsEval, monoEval, coef_one], ?_⟩
  intro t ht
  simp only [Poly.cell, List.mem_singleton] at ht
  subst ht
  exact ⟨one_ne_zero, Nat.one_lt_two_pow (by decide)⟩

theorem scale_eval (v : ℕ → GF256) {c : ℕ} (hc : c < 2 ^ Coords.width GF256) {p : Poly}
    (hp : Proper p.terms) : eval v (Poly.scale c p) = coef c * eval v p ∧
      Proper (Poly.scale c p).terms := by
  obtain ⟨h₁, h₂⟩ := const_eval v hc
  obtain ⟨h₃, h₄⟩ := mul_eval v h₂ hp
  exact ⟨by rw [Poly.scale, ← h₁]; exact h₃, h₄⟩

theorem foldl_add_eval (v : ℕ → GF256) (ps : List Poly) (acc : Poly) (hacc : Proper acc.terms)
    (hps : ∀ p ∈ ps, Proper p.terms) :
    eval v (ps.foldl (· + ·) acc) = eval v acc + (ps.map (eval v)).sum ∧
      Proper (ps.foldl (· + ·) acc).terms := by
  induction ps generalizing acc with
  | nil => simp [hacc]
  | cons p ps ih =>
    obtain ⟨h₁, h₂⟩ := add_eval v hacc (hps p List.mem_cons_self)
    obtain ⟨h₃, h₄⟩ := ih (acc + p) h₂ (fun q hq => hps q (List.mem_cons_of_mem _ hq))
    refine ⟨?_, h₄⟩
    rw [List.foldl_cons, h₃, h₁, List.map_cons, List.sum_cons]
    ring

end Polynomials

section Arena

theorem assign_cell (read : ProgramCell → GF256) (c : ProgramCell) :
    assign read (2 * c.col + if c.nextRow then 1 else 0) = read c := by
  obtain ⟨col, next⟩ := c
  cases next
  · show read ⟨(2 * col + 0) / 2, (2 * col + 0) % 2 == 1⟩ = read ⟨col, false⟩
    rw [show (2 * col + 0) / 2 = col by omega, show (2 * col + 0) % 2 = 0 by omega]
    rfl
  · show read ⟨(2 * col + 1) / 2, (2 * col + 1) % 2 == 1⟩ = read ⟨col, true⟩
    rw [show (2 * col + 1) / 2 = col by omega, show (2 * col + 1) % 2 = 1 by omega]
    rfl

theorem mapM_some {α β : Type*} {f : α → Option β} :
    ∀ {cs : List α} {ps : List β}, cs.mapM f = some ps →
      List.Forall₂ (fun c p => f c = some p) cs ps
  | [], ps, h => by
    simp only [List.mapM_nil, pure, Option.some.injEq] at h
    subst h
    exact .nil
  | c :: cs, ps, h => by
    rw [List.mapM_cons] at h
    cases hc : f c with
    | none => simp [hc] at h
    | some p =>
      cases hcs : cs.mapM f with
      | none => simp [hc, hcs] at h
      | some qs =>
        simp [hc, hcs] at h
        subst h
        exact .cons hc (mapM_some hcs)

/-- A node with a polynomial has the value of its expression over the arena's values, where every
earlier node with a polynomial has its node's value. -/
theorem nodePoly_eval (cap : ℕ) (read : ProgramCell → GF256) (A : Array (Option Poly))
    (W : Array GF256)
    (hAW : ∀ (j : ℕ) (q : Poly), A[j]? = some (some q) →
      eval (assign read) q = W[j]?.getD 0 ∧ Proper q.terms)
    (e : ConstraintExpr GF256) {p : Poly} (h : nodePoly cap A e = some p) :
    eval (assign read) p = e.eval read W ∧ Proper p.terms := by
  have child : ∀ {j : ℕ} {q : Poly}, (A[j]?).join = some q →
      eval (assign read) q = W[j]?.getD 0 ∧ Proper q.terms :=
    fun hj => hAW _ _ (Option.join_eq_some_iff.mp hj)
  cases e with
  | cell c =>
    simp only [nodePoly, Option.some.injEq] at h
    subst h
    obtain ⟨h₁, h₂⟩ := cell_eval (assign read) c.col c.nextRow
    exact ⟨by rw [h₁, assign_cell]; rfl, h₂⟩
  | const v =>
    simp only [nodePoly, Option.some.injEq] at h
    subst h
    obtain ⟨h₁, h₂⟩ := const_eval (assign read) (Coords.toNat_lt v)
    exact ⟨by rw [h₁, coef_toNat]; rfl, h₂⟩
  | add a b =>
    simp only [nodePoly] at h
    cases ha : (A[a]?).join with
    | none => simp [ha] at h
    | some pa =>
      cases hb : (A[b]?).join with
      | none => simp [ha, hb] at h
      | some pb =>
        simp [ha, hb] at h
        subst h
        obtain ⟨ea, pa'⟩ := child ha
        obtain ⟨eb, pb'⟩ := child hb
        obtain ⟨h₁, h₂⟩ := add_eval (assign read) pa' pb'
        exact ⟨by rw [h₁, ea, eb]; rfl, h₂⟩
  | mul a b =>
    simp only [nodePoly] at h
    cases ha : (A[a]?).join with
    | none => simp [ha] at h
    | some pa =>
      cases hb : (A[b]?).join with
      | none => simp [ha, hb] at h
      | some pb =>
        simp only [ha, hb, Option.bind_eq_bind, Option.bind_some] at h
        split at h
        · simp only [pure, Option.some.injEq] at h
          subst h
          obtain ⟨ea, pa'⟩ := child ha
          obtain ⟨eb, pb'⟩ := child hb
          obtain ⟨h₁, h₂⟩ := mul_eval (assign read) pa' pb'
          exact ⟨by rw [h₁, ea, eb]; rfl, h₂⟩
        · simp at h
  | scale v a =>
    simp only [nodePoly] at h
    cases ha : (A[a]?).join with
    | none => simp [ha] at h
    | some pa =>
      simp [ha] at h
      subst h
      obtain ⟨ea, pa'⟩ := child ha
      obtain ⟨h₁, h₂⟩ := scale_eval (assign read) (Coords.toNat_lt v) pa'
      exact ⟨by rw [h₁, ea, coef_toNat]; rfl, h₂⟩
  | sum cs =>
    simp only [nodePoly] at h
    cases hcs : cs.mapM (fun c => (A[c]?).join) with
    | none => simp [hcs] at h
    | some ps =>
      simp [hcs] at h
      subst h
      have hall := mapM_some hcs
      have hproper : ∀ q ∈ ps, Proper q.terms := by
        clear hcs
        induction hall with
        | nil => exact fun q hq => absurd hq List.not_mem_nil
        | cons hc _ ih =>
          intro q hq
          rcases List.mem_cons.mp hq with rfl | hq
          · exact (child hc).2
          · exact ih q hq
      have hzero : Proper (0 : Poly).terms := fun _ h =>
        absurd (show _ ∈ ([] : List (Mono × ℕ)) from h) List.not_mem_nil
      obtain ⟨h₁, h₂⟩ := foldl_add_eval (assign read) ps 0 hzero hproper
      refine ⟨?_, h₂⟩
      rw [h₁]
      show eval (assign read) 0 + (ps.map (eval (assign read))).sum =
        (cs.map fun c => W[c]?.getD 0).sum
      have hsum : ∀ {cs : List ℕ} {ps : List Poly},
          List.Forall₂ (fun c p => (A[c]?).join = some p) cs ps →
            (ps.map (eval (assign read))).sum = (cs.map fun c => W[c]?.getD 0).sum := by
        intro cs ps hf
        induction hf with
        | nil => rfl
        | cons hc _ ih => rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons,
            (child hc).1, ih]
      rw [hsum hall]
      show termsEval (assign read) [] + _ = _
      rw [termsEval_nil, zero_add]

/-- Every node `arena` gives a polynomial has, on every row, the value `ConstraintAst.values`
gives it there, and its coefficients are those of nonzero elements. -/
theorem arena_eval (ast : ConstraintAst GF256) (cap : ℕ) (read : ProgramCell → GF256) {i : ℕ}
    {p : Poly} (h : (arena ast cap)[i]? = some (some p)) :
    eval (assign read) p = (ast.values read)[i]?.getD 0 ∧ Proper p.terms := by
  have key : ∀ l : List (ConstraintExpr GF256),
      (l.foldl (fun done e => done.push (nodePoly cap done e)) #[]).size =
        (l.foldl (fun done e => done.push (e.eval read done)) (#[] : Array GF256)).size ∧
      ∀ (j : ℕ) (q : Poly),
        (l.foldl (fun done e => done.push (nodePoly cap done e)) #[])[j]? = some (some q) →
        eval (assign read) q =
          (l.foldl (fun done e => done.push (e.eval read done)) (#[] : Array GF256))[j]?.getD 0 ∧
        Proper q.terms := by
    intro l
    induction l using List.reverseRecOn with
    | nil => exact ⟨rfl, fun j q hj => by simp at hj⟩
    | append_singleton l e ih =>
      obtain ⟨hsize, hAW⟩ := ih
      simp only [List.foldl_append, List.foldl_cons, List.foldl_nil]
      refine ⟨by simp [hsize], fun j q hj => ?_⟩
      rw [Array.getElem?_push] at hj
      rw [Array.getElem?_push]
      by_cases hjs : j = (l.foldl (fun done e => done.push (nodePoly cap done e)) #[]).size
      · rw [ite_eq_left hjs, Option.some.injEq] at hj
        rw [ite_eq_left (hsize ▸ hjs), Option.getD_some]
        exact nodePoly_eval cap read _ _ hAW e hj
      · rw [ite_eq_right hjs] at hj
        rw [ite_eq_right (fun h => hjs (hsize ▸ h))]
        exact hAW j q hj
  have hA : arena ast cap =
      ast.arena.toList.foldl (fun done e => done.push (nodePoly cap done e)) #[] := by
    rw [arena, ← Array.foldl_toList]
  have hW : ast.values read =
      ast.arena.toList.foldl (fun done e => done.push (e.eval read done)) #[] := by
    rw [ConstraintAst.values, ← Array.foldl_toList]
  rw [hA] at h
  rw [hW]
  exact (key ast.arena.toList).2 i p h

end Arena

section Roots

theorem coef_inv256 {c : ℕ} (hc : c < 2 ^ Coords.width GF256) : coef (inv256 c) = (coef c)⁻¹ := by
  have h := toNat_inv256 (coef c)
  rw [toNat_coef hc] at h
  rw [← h, coef_toNat]

/-- `monic` keeps the polynomial's zeros and its coefficients those of nonzero elements. -/
theorem monic_eval (v : ℕ → GF256) {p : Poly} (hp : Proper p.terms) :
    (eval v p.monic = 0 ↔ eval v p = 0) ∧ Proper p.monic.terms := by
  unfold Poly.monic
  split
  · exact ⟨Iff.rfl, hp⟩
  · rename_i m c _ hhead
    have hc : Coef c := hp (m, c) (List.mem_of_mem_head? hhead)
    have hinv : inv256 c < 2 ^ Coords.width GF256 := by
      rw [← toNat_coef hc.2, ← toNat_inv256]
      exact Coords.toNat_lt _
    obtain ⟨h₁, h₂⟩ := scale_eval v hinv hp
    refine ⟨?_, h₂⟩
    rw [h₁, coef_inv256 hc.2]
    exact ⟨fun h => (mul_eq_zero.mp h).resolve_left (inv_ne_zero (coef_ne_zero hc)),
      fun h => by rw [h, mul_zero]⟩
  · exact ⟨Iff.rfl, hp⟩

theorem proper_of_normal {p : Poly} (h : p.normal = true) : Proper p.terms := by
  intro ⟨m, c⟩ ht
  have hc := List.all_eq_true.mp h (m, c) ht
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at hc
  exact ⟨hc.1, hc.2⟩

/-- Both groups of roots the checker calls the same are in normal form. -/
theorem sameRoots_proper {want got : List Poly} (h : sameRoots want got = true) :
    (∀ p ∈ want, Proper p.terms) ∧ ∀ p ∈ got, Proper p.terms := by
  simp only [sameRoots, Bool.and_eq_true] at h
  exact ⟨fun p hp => proper_of_normal (List.all_eq_true.mp h.1.1 p hp),
    fun p hp => proper_of_normal (List.all_eq_true.mp h.1.2 p hp)⟩

/-- Two groups of roots the checker calls the same vanish together under every assignment. -/
theorem sameRoots_iff (v : ℕ → GF256) {want got : List Poly} (h : sameRoots want got = true) :
    (∀ p ∈ want, eval v p = 0) ↔ (∀ p ∈ got, eval v p = 0) := by
  obtain ⟨hw, hg⟩ := sameRoots_proper h
  simp only [sameRoots, Bool.and_eq_true] at h
  have heq := beq_iff_eq.mp h.2
  unfold sortedMonic at heq
  have hpw := List.mergeSort_perm (want.map Poly.monic)
    (fun a c => Poly.cmp a.terms c.terms != .gt)
  have hpg := List.mergeSort_perm (got.map Poly.monic)
    (fun a c => Poly.cmp a.terms c.terms != .gt)
  rw [heq] at hpw
  have hperm : (want.map Poly.monic).Perm (got.map Poly.monic) := hpw.symm.trans hpg
  constructor
  · intro hall q hq
    obtain ⟨p, hp, hpq⟩ := List.mem_map.mp (hperm.mem_iff.mpr (List.mem_map_of_mem hq))
    have hzero := (monic_eval v (hw p hp)).1.mpr (hall p hp)
    rw [hpq] at hzero
    exact (monic_eval v (hg q hq)).1.mp hzero
  · intro hall p hp
    obtain ⟨q, hq, hqp⟩ := List.mem_map.mp (hperm.mem_iff.mp (List.mem_map_of_mem hp))
    have hzero := (monic_eval v (hg q hq)).1.mpr (hall q hq)
    rw [hqp] at hzero
    exact (monic_eval v (hw p hp)).1.mp hzero

end Roots

end Heka.Sound
