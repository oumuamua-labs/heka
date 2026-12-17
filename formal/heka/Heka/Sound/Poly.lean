-- SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
-- SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
-- SPDX-License-Identifier: MIT OR Apache-2.0

module

public import Heka.Check.Roots

/-!
# Normal forms evaluate as the arena

The checker compares roots as polynomials in normal form, and the comparison says
something about traces only where a normal form takes the value of the arena node it came
from. We prove that it does, on every row. A variable is the cell it names, or a node's
symbol, which takes the node's value there (`assign`); a coefficient is the field element
of its tower coordinates (`coef`), and a monomial is the product of its variables.

Each operation of `Heka.Check.Poly` keeps the value. The merge of two normal forms and the combining
of sorted terms sum coefficients by exclusive or, which is the field's sum on coordinates.
A product's coefficient is `mul256`, the field's product on them. Each operation also keeps
every coefficient the coordinates of a nonzero element, which `Poly.monic` needs to scale by
an inverse. On that ground `arena_eval` follows the arena node by node, as `ConstraintAst.values`
does, whichever nodes it reads as symbols. `sameRoots_iff` then gives the meaning of the checker's
comparison, two groups it calls the same vanishing together under every assignment, and
`compared_iff` carries it through unfolding, a symbol taking the value its node's normal form takes.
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

/-- The variable `x` names on a row: a cell's value `read`
gives there, or a symbol's, its node's value `vals` gives. -/
def assign (read : ProgramCell → GF256) (vals : ℕ → GF256) (x : ℕ) : GF256 :=
  if x % 3 = 2 then vals (x / 3) else read ⟨x / 3, x % 3 == 1⟩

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
    eval v (Poly.cell col next) = v (3 * col + if next then 1 else 0) ∧
      Proper (Poly.cell col next).terms := by
  refine ⟨by simp [eval, Poly.cell, termsEval, monoEval, coef_one], ?_⟩
  intro t ht
  simp only [Poly.cell, List.mem_singleton] at ht
  subst ht
  exact ⟨one_ne_zero, Nat.one_lt_two_pow (by decide)⟩

theorem sym_eval (v : ℕ → GF256) (k : ℕ) :
    eval v (Poly.sym k) = v (3 * k + 2) ∧ Proper (Poly.sym k).terms := by
  refine ⟨by simp [eval, Poly.sym, termsEval, monoEval, coef_one], ?_⟩
  intro t ht
  simp only [Poly.sym, List.mem_singleton] at ht
  subst ht
  exact ⟨one_ne_zero, Nat.one_lt_two_pow (by decide)⟩

theorem scale_eval (v : ℕ → GF256) {c : ℕ} (hc : c < 2 ^ Coords.width GF256) {p : Poly}
    (hp : Proper p.terms) : eval v (Poly.scale c p) = coef c * eval v p ∧
      Proper (Poly.scale c p).terms := by
  obtain ⟨h₁, h₂⟩ := const_eval v hc
  obtain ⟨h₃, h₄⟩ := mul_eval v h₂ hp
  exact ⟨by rw [Poly.scale, ← h₁]; exact h₃, h₄⟩

theorem sum_eval (v : ℕ → GF256) {ps : List Poly} (hps : ∀ p ∈ ps, Proper p.terms) :
    eval v (Poly.sum ps) = (ps.map (eval v)).sum ∧ Proper (Poly.sum ps).terms := by
  have hb : Bounded (ps.flatMap (·.terms)) := fun t ht => by
    obtain ⟨p, hp, ht⟩ := List.mem_flatMap.mp ht
    exact (hps p hp t ht).2
  obtain ⟨h₁, h₂⟩ := ofTerms_eval v hb
  refine ⟨?_, h₂⟩
  rw [Poly.sum, h₁]
  clear h₁ h₂ hb hps
  induction ps with
  | nil => simp [termsEval_nil]
  | cons p ps ih =>
    rw [List.flatMap_cons, termsEval_append, ih, List.map_cons, List.sum_cons]
    rfl

theorem monoEval_split (v : ℕ → GF256) (x : ℕ) (m : Mono) :
    monoEval v m = monoEval v (m.filter (· != x)) * v x ^ m.count x := by
  induction m with
  | nil => simp [monoEval]
  | cons y m ih =>
    by_cases hy : y = x
    · subst hy
      have hf : (y :: m).filter (· != y) = m.filter (· != y) := by simp
      have hc : (y :: m).count y = m.count y + 1 := by simp
      rw [hf, hc, pow_succ]
      simp only [monoEval, List.map_cons, List.prod_cons] at ih ⊢
      rw [ih]
      ring
    · have hf : (y :: m).filter (· != x) = y :: m.filter (· != x) := by simp [hy]
      have hc : (y :: m).count x = m.count x := by simp [hy]
      rw [hf, hc]
      simp only [monoEval, List.map_cons, List.prod_cons] at ih ⊢
      rw [ih]
      ring

theorem foldl_mul_eval (v : ℕ → GF256) {q : Poly} (hq : Proper q.terms) :
    ∀ (n : ℕ) (acc : Poly), Proper acc.terms →
      eval v ((List.replicate n q).foldl (· * ·) acc) = eval v acc * eval v q ^ n ∧
        Proper ((List.replicate n q).foldl (· * ·) acc).terms
  | 0, acc, h => ⟨by simp, h⟩
  | n + 1, acc, h => by
    obtain ⟨h₁, h₂⟩ := mul_eval v h hq
    obtain ⟨h₃, h₄⟩ := foldl_mul_eval v hq n (acc * q) h₂
    refine ⟨?_, h₄⟩
    rw [List.replicate_succ, List.foldl_cons, h₃, h₁, pow_succ]
    ring

theorem sum_map_eval (v : ℕ → GF256) {α : Type*} (l : List α) (f : α → Poly) (g : α → GF256)
    (hf : ∀ a ∈ l, eval v (f a) = g a ∧ Proper (f a).terms) :
    eval v (Poly.sum (l.map f)) = (l.map g).sum ∧ Proper (Poly.sum (l.map f)).terms := by
  obtain ⟨h₁, h₂⟩ := sum_eval v (ps := l.map f) fun r hr => by
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hr
    exact (hf a ha).2
  refine ⟨?_, h₂⟩
  rw [h₁, List.map_map]
  exact congrArg List.sum (List.map_congr_left fun a ha => (hf a ha).1)

/-- `unfold` keeps the value where the symbol of node `k` takes the value of `q`. -/
theorem unfold_eval (v : ℕ → GF256) {k : ℕ} {q p : Poly} (hq : Proper q.terms)
    (hp : Proper p.terms) (hk : v (3 * k + 2) = eval v q) :
    eval v (Poly.unfold k q p) = eval v p ∧ Proper (Poly.unfold k q p).terms := by
  refine sum_map_eval v p.terms _ (fun t => coef t.2 * monoEval v t.1) ?_
  intro ⟨m, c⟩ ht
  dsimp only
  have hone : Proper (⟨[(m.filter (· != 3 * k + 2), c)]⟩ : Poly).terms := by
    intro u hu
    rw [List.mem_singleton.mp hu]
    exact hp (m, c) ht
  obtain ⟨h₁, h₂⟩ := foldl_mul_eval v hq (m.count (3 * k + 2)) _ hone
  refine ⟨?_, h₂⟩
  rw [h₁, ← hk, monoEval_split v (3 * k + 2) m]
  simp only [eval, termsEval_cons, termsEval_nil, add_zero]
  ring

end Polynomials

section Arena

theorem assign_cell (read : ProgramCell → GF256) (vals : ℕ → GF256) (c : ProgramCell) :
    assign read vals (3 * c.col + if c.nextRow then 1 else 0) = read c := by
  obtain ⟨col, next⟩ := c
  cases next
  · show (if (3 * col + 0) % 3 = 2 then vals ((3 * col + 0) / 3)
      else read ⟨(3 * col + 0) / 3, (3 * col + 0) % 3 == 1⟩) = read ⟨col, false⟩
    rw [ite_eq_right (by omega), show (3 * col + 0) / 3 = col by omega,
      show (3 * col + 0) % 3 = 0 by omega]
    rfl
  · show (if (3 * col + 1) % 3 = 2 then vals ((3 * col + 1) / 3)
      else read ⟨(3 * col + 1) / 3, (3 * col + 1) % 3 == 1⟩) = read ⟨col, true⟩
    rw [ite_eq_right (by omega), show (3 * col + 1) / 3 = col by omega,
      show (3 * col + 1) % 3 = 1 by omega]
    rfl

theorem assign_sym (read : ProgramCell → GF256) (vals : ℕ → GF256) (k : ℕ) :
    assign read vals (3 * k + 2) = vals k := by
  show (if (3 * k + 2) % 3 = 2 then vals ((3 * k + 2) / 3)
    else read ⟨(3 * k + 2) / 3, (3 * k + 2) % 3 == 1⟩) = vals k
  rw [ite_eq_left (by omega), show (3 * k + 2) / 3 = k by omega]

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

/-- A node with a normal form has the value of its expression over the
arena's values, where every earlier node's view has its node's value. -/
theorem nodePoly_eval (cap : ℕ) (read : ProgramCell → GF256) (vals : ℕ → GF256)
    (A : Array (Option (Poly × Poly))) (W : Array GF256)
    (hAW : ∀ (j : ℕ) (q : Poly), viewOf A j = some q →
      eval (assign read vals) q = W[j]?.getD 0 ∧ Proper q.terms)
    (e : ConstraintExpr GF256) {p : Poly} (h : nodePoly cap A e = some p) :
    eval (assign read vals) p = e.eval read W ∧ Proper p.terms := by
  cases e with
  | cell c =>
    simp only [nodePoly, Option.some.injEq] at h
    subst h
    obtain ⟨h₁, h₂⟩ := cell_eval (assign read vals) c.col c.nextRow
    exact ⟨by rw [h₁, assign_cell]; rfl, h₂⟩
  | const v =>
    simp only [nodePoly, Option.some.injEq] at h
    subst h
    obtain ⟨h₁, h₂⟩ := const_eval (assign read vals) (Coords.toNat_lt v)
    exact ⟨by rw [h₁, coef_toNat]; rfl, h₂⟩
  | add a b =>
    simp only [nodePoly] at h
    cases ha : viewOf A a with
    | none => simp [ha] at h
    | some pa =>
      cases hb : viewOf A b with
      | none => simp [ha, hb] at h
      | some pb =>
        simp only [ha, hb, Option.bind_eq_bind, Option.bind_some] at h
        split at h
        · simp only [pure, Option.some.injEq] at h
          subst h
          obtain ⟨ea, pa'⟩ := hAW a pa ha
          obtain ⟨eb, pb'⟩ := hAW b pb hb
          obtain ⟨h₁, h₂⟩ := add_eval (assign read vals) pa' pb'
          exact ⟨by rw [h₁, ea, eb]; rfl, h₂⟩
        · simp at h
  | mul a b =>
    simp only [nodePoly] at h
    cases ha : viewOf A a with
    | none => simp [ha] at h
    | some pa =>
      cases hb : viewOf A b with
      | none => simp [ha, hb] at h
      | some pb =>
        simp only [ha, hb, Option.bind_eq_bind, Option.bind_some] at h
        split at h
        · simp only [pure, Option.some.injEq] at h
          subst h
          obtain ⟨ea, pa'⟩ := hAW a pa ha
          obtain ⟨eb, pb'⟩ := hAW b pb hb
          obtain ⟨h₁, h₂⟩ := mul_eval (assign read vals) pa' pb'
          exact ⟨by rw [h₁, ea, eb]; rfl, h₂⟩
        · simp at h
  | scale v a =>
    simp only [nodePoly] at h
    cases ha : viewOf A a with
    | none => simp [ha] at h
    | some pa =>
      simp [ha] at h
      subst h
      obtain ⟨ea, pa'⟩ := hAW a pa ha
      obtain ⟨h₁, h₂⟩ := scale_eval (assign read vals) (Coords.toNat_lt v) pa'
      exact ⟨by rw [h₁, ea, coef_toNat]; rfl, h₂⟩
  | sum cs =>
    simp only [nodePoly] at h
    cases hcs : cs.mapM (viewOf A) with
    | none => simp [hcs] at h
    | some ps =>
      simp only [hcs, Option.bind_eq_bind, Option.bind_some] at h
      split at h
      · rename_i hcap
        simp only [pure, Option.some.injEq] at h
        subst h
        have hall := mapM_some hcs
        clear hcap
        have hproper : ∀ q ∈ ps, Proper q.terms := by
          clear hcs
          induction hall with
          | nil => exact fun q hq => absurd hq List.not_mem_nil
          | cons hc _ ih =>
            intro q hq
            rcases List.mem_cons.mp hq with rfl | hq
            · exact (hAW _ _ hc).2
            · exact ih q hq
        obtain ⟨h₁, h₂⟩ := sum_eval (assign read vals) hproper
        refine ⟨?_, h₂⟩
        rw [h₁]
        show (ps.map (eval (assign read vals))).sum = (cs.map fun c => W[c]?.getD 0).sum
        have hsum : ∀ {cs : List ℕ} {ps : List Poly},
            List.Forall₂ (fun c p => viewOf A c = some p) cs ps →
              (ps.map (eval (assign read vals))).sum = (cs.map fun c => W[c]?.getD 0).sum := by
          intro cs ps hf
          induction hf with
          | nil => rfl
          | cons hc _ ih => rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons,
              (hAW _ _ hc).1, ih]
        exact hsum hall
      · simp at h

/-- The values `ConstraintAst.values` folds over the nodes `l`. -/
noncomputable def valuesOver (read : ProgramCell → GF256) (l : List (ConstraintExpr GF256)) :
    Array GF256 :=
  l.foldl (fun done e => done.push (e.eval read done)) #[]

/-- The state `arena` folds over the nodes `l`. -/
def stepsOver (cap budget least : ℕ) (shared : ℕ → Bool) (l : List (ConstraintExpr GF256)) :
    Array (Option (Poly × Poly)) × ℕ :=
  l.foldl (arenaStep cap budget least shared) (#[], 0)

/-- One step of `arena` pushes one entry, none or the node's form beside
its view: the form itself, or the node's symbol where `shared` marks it. -/
theorem arenaStep_push (cap budget least : ℕ) (shared : ℕ → Bool)
    (done : Array (Option (Poly × Poly))) (held : ℕ) (e : ConstraintExpr GF256) :
    ∃ entry, (arenaStep cap budget least shared (done, held) e).1 = done.push entry ∧
      ∀ p q, entry = some (p, q) → nodePoly cap done e = some p ∧
        (q = p ∨ (q = Poly.sym done.size ∧ shared done.size = true)) := by
  simp only [arenaStep]
  cases hn : nodePoly cap done e with
  | none => exact ⟨none, rfl, fun _ _ h => by cases h⟩
  | some p₀ =>
    dsimp only
    split
    · refine ⟨_, rfl, ?_⟩
      intro p q hpq
      simp only [Option.some.injEq, Prod.mk.injEq] at hpq
      obtain ⟨rfl, rfl⟩ := hpq
      refine ⟨rfl, ?_⟩
      split
      · rename_i hs
        simp only [Bool.and_eq_true] at hs
        exact .inr ⟨rfl, hs.1⟩
      · exact .inl rfl
    · exact ⟨none, rfl, fun _ _ h => by cases h⟩

/-- Each entry `arena`'s fold gives the nodes `l` takes in its form and its
view, on a row, the value of its node there, where `vals` gives every shared
node its value, and the coefficients of both are those of nonzero elements. -/
theorem arenaFold_eval (cap budget least : ℕ) (shared : ℕ → Bool) (read : ProgramCell → GF256)
    (vals : ℕ → GF256) (l : List (ConstraintExpr GF256)) :
    (stepsOver cap budget least shared l).1.size = (valuesOver read l).size ∧
      ((∀ k, k < (valuesOver read l).size → shared k = true →
          vals k = (valuesOver read l)[k]?.getD 0) →
        ∀ (j : ℕ) (p q : Poly),
          (stepsOver cap budget least shared l).1[j]? = some (some (p, q)) →
          (eval (assign read vals) p = (valuesOver read l)[j]?.getD 0 ∧ Proper p.terms) ∧
          (eval (assign read vals) q = (valuesOver read l)[j]?.getD 0 ∧ Proper q.terms)) := by
  induction l using List.reverseRecOn with
  | nil => exact ⟨rfl, fun _ j p q hj => by simp [stepsOver] at hj⟩
  | append_singleton l e ih =>
    obtain ⟨hsize, hinv⟩ := ih
    have hW : valuesOver read (l ++ [e]) =
        (valuesOver read l).push (e.eval read (valuesOver read l)) := by
      simp [valuesOver, List.foldl_append]
    have hS : stepsOver cap budget least shared (l ++ [e]) =
        arenaStep cap budget least shared (stepsOver cap budget least shared l) e := by
      simp [stepsOver, List.foldl_append]
    rcases hst : stepsOver cap budget least shared l with ⟨done, held⟩
    rw [hst] at hsize hinv
    change done.size = (valuesOver read l).size at hsize
    obtain ⟨entry, hpush, hentry⟩ := arenaStep_push cap budget least shared done held e
    rw [hS, hst, hpush, hW]
    refine ⟨by simp [hsize], fun hpre j p q hj => ?_⟩
    have hprev : ∀ k, k < (valuesOver read l).size → shared k = true →
        vals k = (valuesOver read l)[k]?.getD 0 := by
      intro k hk hs
      have h := hpre k (by simp; omega) hs
      rwa [Array.getElem?_push, ite_eq_right (by omega)] at h
    have hAW : ∀ (j' : ℕ) (q' : Poly), viewOf done j' = some q' →
        eval (assign read vals) q' = (valuesOver read l)[j']?.getD 0 ∧ Proper q'.terms := by
      intro j' q' hj'
      simp only [viewOf, Option.map_eq_some_iff, Option.join_eq_some_iff] at hj'
      obtain ⟨⟨p', q''⟩, hd, rfl⟩ := hj'
      exact (hinv hprev j' p' q'' hd).2
    rw [Array.getElem?_push] at hj
    rw [Array.getElem?_push]
    by_cases hjs : j = done.size
    · rw [ite_eq_left hjs, Option.some.injEq] at hj
      rw [ite_eq_left (hsize ▸ hjs), Option.getD_some]
      obtain ⟨hnode, hview⟩ := hentry p q hj
      have hp := nodePoly_eval cap read vals done (valuesOver read l) hAW e hnode
      refine ⟨hp, ?_⟩
      rcases hview with rfl | ⟨rfl, hshared⟩
      · exact hp
      · obtain ⟨h₁, h₂⟩ := sym_eval (assign read vals) done.size
        refine ⟨?_, h₂⟩
        rw [h₁, assign_sym]
        have h := hpre done.size (by simp; omega) hshared
        rwa [Array.getElem?_push, ite_eq_left (by omega), Option.getD_some] at h
    · rw [ite_eq_right hjs] at hj
      rw [ite_eq_right (fun h => hjs (hsize ▸ h))]
      exact hinv hprev j p q hj

/-- Every node `arena` gives a form and a view has in both, on every row,
the value `ConstraintAst.values` gives it there, where `vals` gives every
shared node that value, and their coefficients are those of nonzero elements. -/
theorem arena_eval (ast : ConstraintAst GF256) (cap budget least : ℕ) (shared : ℕ → Bool)
    (read : ProgramCell → GF256) (vals : ℕ → GF256)
    (hvals : ∀ k, shared k = true → vals k = (ast.values read)[k]?.getD 0) {i : ℕ}
    {p q : Poly} (h : (arena ast cap budget least shared)[i]? = some (some (p, q))) :
    (eval (assign read vals) p = (ast.values read)[i]?.getD 0 ∧ Proper p.terms) ∧
      (eval (assign read vals) q = (ast.values read)[i]?.getD 0 ∧ Proper q.terms) := by
  have hA : arena ast cap budget least shared =
      (stepsOver cap budget least shared ast.arena.toList).1 := by
    rw [arena, stepsOver, ← Array.foldl_toList]
  have hW : ast.values read = valuesOver read ast.arena.toList := by
    rw [ConstraintAst.values, valuesOver, ← Array.foldl_toList]
  rw [hA] at h
  rw [hW] at hvals ⊢
  exact (arenaFold_eval cap budget least shared read vals ast.arena.toList).2
    (fun k _ hk => hvals k hk) i p q h

/-- The value of node `k` of `ast` on a row, `read` giving each cell's value there. -/
noncomputable def nodeValue (ast : ConstraintAst GF256) (read : ProgramCell → GF256) (k : ℕ) :
    GF256 :=
  (ast.values read)[k]?.getD 0

/-- Each node's symbol takes, where symbols take their nodes' values, the value of the node's normal form. -/
theorem symbol_eval (ast : ConstraintAst GF256) (cap budget least : ℕ)
    (read : ProgramCell → GF256) {k : ℕ} {q : Poly}
    (h : (Arena.of ast cap budget least).form k = some q) :
    assign read (nodeValue ast read) (3 * k + 2) = eval (assign read (nodeValue ast read)) q ∧
      Proper q.terms := by
  simp only [Arena.form, Arena.of, Option.map_eq_some_iff, Option.join_eq_some_iff] at h
  obtain ⟨⟨p, view⟩, hk, rfl⟩ := h
  obtain ⟨⟨e₁, e₂⟩, _⟩ :=
    arena_eval ast cap budget least _ read (nodeValue ast read) (fun _ _ => rfl) hk
  exact ⟨by rw [assign_sym, e₁]; rfl, e₂⟩

/-- `symbolOf` keeps the value where each symbol takes the value of its node's normal form. -/
theorem symbolOf_eval (v : ℕ → GF256) (ar : Arena)
    (hform : ∀ k q, ar.form k = some q → v (3 * k + 2) = eval v q) (p : Poly) :
    eval v (ar.symbolOf p) = eval v p := by
  unfold Arena.symbolOf
  split
  · rename_i k _
    split
    · rename_i h
      rw [(sym_eval v k).1, hform k p (beq_iff_eq.mp h)]
    · rfl
  · rfl

/-- `symbolOf` keeps a polynomial's coefficients those of nonzero elements. -/
theorem symbolOf_proper (ar : Arena) {p : Poly} (hp : Proper p.terms) :
    Proper (ar.symbolOf p).terms := by
  unfold Arena.symbolOf
  split
  · split
    · exact (sym_eval (fun _ => 0) _).2
    · exact hp
  · exact hp

/-- A polynomial `symbolOf` reads as a node's symbol is that node's
normal form, whose coefficients are those of nonzero elements. -/
theorem proper_of_symbolOf (ar : Arena) (hform : ∀ k q, ar.form k = some q → Proper q.terms)
    {p : Poly} (h : Proper (ar.symbolOf p).terms) : Proper p.terms := by
  unfold Arena.symbolOf at h
  split at h
  · rename_i k _
    split at h
    · rename_i hk
      exact hform k p (beq_iff_eq.mp hk)
    · exact h
  · exact h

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

theorem sorted_perm {ps qs : List Poly} (h : sorted ps = sorted qs) : ps.Perm qs := by
  have hp := List.mergeSort_perm ps (fun a c => Poly.cmp a.terms c.terms != .gt)
  have hq := List.mergeSort_perm qs (fun a c => Poly.cmp a.terms c.terms != .gt)
  unfold sorted at h
  rw [h] at hp
  exact hp.symm.trans hq

/-- Two groups of roots the checker calls the same vanish together under every assignment. -/
theorem sameRoots_iff (v : ℕ → GF256) {want got : List Poly} (h : sameRoots want got = true) :
    (∀ p ∈ want, eval v p = 0) ↔ (∀ p ∈ got, eval v p = 0) := by
  obtain ⟨hw, hg⟩ := sameRoots_proper h
  simp only [sameRoots, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
  rcases h.2 with heq | heq
  · have hperm := sorted_perm heq
    exact ⟨fun hall p hp => hall p (hperm.mem_iff.mpr hp),
      fun hall p hp => hall p (hperm.mem_iff.mp hp)⟩
  · unfold sortedMonic at heq
    have hperm := sorted_perm heq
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

/-- The next unfolding `unfoldable` gives is of a symbol
whose node has normal form `q`, both groups in normal form. -/
theorem unfoldable_some {ar : Arena} {want got : List Poly} {k : ℕ} {q : Poly}
    (h : unfoldable ar want got = some (k, q)) :
    want.all Poly.normal = true ∧ got.all Poly.normal = true ∧ ar.form k = some q := by
  unfold unfoldable at h
  split at h
  · rename_i hn
    simp only [Bool.and_eq_true] at hn
    simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq] at h
    obtain ⟨_, -, _, hq, rfl, rfl⟩ := h
    exact ⟨hn.1, hn.2, hq⟩
  · cases h

/-- Both groups of roots `compared` calls the same are in normal form. -/
theorem compared_proper (ar : Arena) {steps : ℕ} {want got : List Poly}
    (h : compared ar steps want got = .same) :
    (∀ p ∈ want, Proper p.terms) ∧ ∀ p ∈ got, Proper p.terms := by
  cases steps with
  | zero =>
    rw [compared] at h
    split at h
    · exact sameRoots_proper ‹_›
    · split at h <;> cases h
  | succ steps =>
    rw [compared] at h
    split at h
    · exact sameRoots_proper ‹_›
    · split at h
      · cases h
      · rename_i hu
        obtain ⟨hw, hg, -⟩ := unfoldable_some hu
        exact ⟨fun p hp => proper_of_normal (List.all_eq_true.mp hw p hp),
          fun p hp => proper_of_normal (List.all_eq_true.mp hg p hp)⟩

/-- Two groups of roots `compared` calls the same vanish together under every
assignment giving each symbol the value its node's normal form takes there. -/
theorem compared_iff (ar : Arena) (v : ℕ → GF256)
    (hform : ∀ k q, ar.form k = some q → v (3 * k + 2) = eval v q ∧ Proper q.terms)
    (steps : ℕ) {want got : List Poly} (h : compared ar steps want got = .same) :
    (∀ p ∈ want, eval v p = 0) ↔ (∀ p ∈ got, eval v p = 0) := by
  induction steps generalizing want got with
  | zero =>
    rw [compared] at h
    split at h
    · exact sameRoots_iff v ‹_›
    · split at h <;> cases h
  | succ steps ih =>
    rw [compared] at h
    split at h
    · exact sameRoots_iff v ‹_›
    · split at h
      · cases h
      · rename_i k q hu
        split at h
        · obtain ⟨hw, hg, hq⟩ := unfoldable_some hu
          obtain ⟨hk, hqp⟩ := hform k q hq
          have hmap : ∀ {ps : List Poly}, ps.all Poly.normal = true →
              ((∀ p ∈ ps, eval v p = 0) ↔ ∀ p ∈ ps.map (Poly.unfold k q), eval v p = 0) := by
            intro ps hps
            rw [List.forall_mem_map]
            refine forall₂_congr fun p hp => ?_
            rw [(unfold_eval v hqp (proper_of_normal (List.all_eq_true.mp hps p hp)) hk).1]
          rw [hmap hw, hmap hg]
          exact ih h
        · cases h

end Roots

end Heka.Sound
