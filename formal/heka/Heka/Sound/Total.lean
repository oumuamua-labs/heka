-- SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
-- SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
-- SPDX-License-Identifier: MIT OR Apache-2.0

module

public import Heka.Sound.Local

/-!
# Builtins that cannot refuse

G's run must not refuse at a node the trace leaves unconstrained, and only a builtin can refuse.
G's run refuses a builtin on its operands' values in a few places alone: a checked word sum,
difference, negation or product past its width, and a field quotient or inverse of zero
(`refuses`). Every other builtin whose entry the checker accepts gives a value on operands of the
types its entry reads that fit them (`prim_total`). A builtin left dead where its guard reaches it
therefore never makes G's run refuse.
-/

@[expose] public section

namespace Heka.Sound

open Statement Hekate Heka.Check

/-- An operand matching an input of a word type, or a static integer the entry bounds, read as a
word. -/
theorem word_matches {w : ℕ} {i : Input} {o : Graph.Operand} (hm : Matches i o)
    (hs : (i.scalar.map (· == Graph.Scalar.word w)).getD true = true)
    (hint : ∀ n, i = .int n → n < 2 ^ w) : ∃ x, ReadsWord w x o := by
  cases i with
  | term sc =>
    obtain ⟨val, rfl, hsc⟩ := hm
    have : sc = .word w := by simpa [Input.scalar] using hs
    subst this
    obtain ⟨x, rfl⟩ := scalar_word hsc
    exact ⟨x, rfl⟩
  | constant sc c =>
    obtain ⟨val, rfl, hsc, -⟩ := hm
    have : sc = .word w := by simpa [Input.scalar] using hs
    subst this
    obtain ⟨x, rfl⟩ := scalar_word hsc
    exact ⟨x, rfl⟩
  | int n =>
    simp only [Matches] at hm
    subst hm
    have hn := hint n rfl
    exact ⟨BitVec.ofNat w n, by simp [ReadsWord, Nat.mod_eq_of_lt hn]⟩

/-- An operand matching an input of a field type, fitting where it is a value, or a static
integer the entry bounds, read as an element. -/
theorem field_matches {t : Graph.Tower} {i : Input} {o : Graph.Operand} (hm : Matches i o)
    (hs : (i.scalar.map (· == Graph.Scalar.field t)).getD true = true)
    (hint : ∀ n, i = .int n → n < 2 ^ t.bits) (hfit : ∀ v, o = .value v → Fits v) :
    ∃ c, c < 2 ^ t.bits ∧ ReadsElement t c o := by
  cases i with
  | term sc =>
    obtain ⟨val, rfl, hsc⟩ := hm
    have : sc = .field t := by simpa [Input.scalar] using hs
    subst this
    obtain ⟨c, rfl⟩ := scalar_field hsc
    have hf := (hfit _ rfl).1
    simp only [Graph.Value.number, Graph.Value.width] at hf
    exact ⟨c, hf, rfl⟩
  | constant sc c' =>
    obtain ⟨val, rfl, hsc, -⟩ := hm
    have : sc = .field t := by simpa [Input.scalar] using hs
    subst this
    obtain ⟨c, rfl⟩ := scalar_field hsc
    have hf := (hfit _ rfl).1
    simp only [Graph.Value.number, Graph.Value.width] at hf
    exact ⟨c, hf, rfl⟩
  | int n =>
    simp only [Matches] at hm
    subst hm
    exact ⟨n, hint n rfl, rfl⟩

theorem sliceOf_total {ty : Graph.Scalar} {inputs : List Input} {lw : Lowering} {k : ℕ}
    (h : sliceOf ty inputs = some (lw, k)) :
    ∃ scalars, (inputs.take (inputs.length - 2)).mapM Input.scalar = some scalars ∧
      ∃ start stop, lw = .index (.slice start stop (scalars.map scalarBits).sum) := by
  unfold sliceOf at h
  dsimp only at h
  split at h
  · rename_i start stop scalars hstart hstop hscalars
    split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      exact ⟨scalars, hscalars, start, stop, h.1.symm⟩
    · cases h
  · cases h

/-- Values matching inputs of types: their widths add up as their types' bits do. -/
theorem widths_of_matches : ∀ {inputs : List Input} {vals : List Graph.Value}
    {scalars : List Graph.Scalar}, List.Forall₂ Matches inputs (vals.map .value) →
      inputs.mapM Input.scalar = some scalars →
      (scalars.map scalarBits).sum = (vals.map Graph.Value.width).sum
  | [], [], scalars, _, hs => by simp at hs; subst hs; rfl
  | [], _ :: _, _, h, _ => by cases h
  | _ :: _, [], _, h, _ => by cases h
  | i :: inputs, v :: vals, scalars, h, hs => by
    rw [List.map_cons, List.forall₂_cons] at h
    obtain ⟨hm, h⟩ := h
    simp only [List.mapM_cons, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at hs
    obtain ⟨sc, hsc, rest, hrest, rfl⟩ := hs
    have hv : v.scalar = sc := by
      cases i with
      | term sc' =>
        obtain ⟨u, hu, hus⟩ := hm
        simp only [Graph.Operand.value.injEq] at hu
        subst hu
        simp only [Input.scalar, Option.some.injEq] at hsc
        rw [hus, hsc]
      | constant sc' c =>
        obtain ⟨u, hu, hus, -⟩ := hm
        simp only [Graph.Operand.value.injEq] at hu
        subst hu
        simp only [Input.scalar, Option.some.injEq] at hsc
        rw [hus, hsc]
      | int n => simp [Input.scalar] at hsc
    simp only [List.map_cons, List.sum_cons, widths_of_matches h hrest, width_of_scalar hv]

/-- `slice` from a static start to a static stop the type's width on, inside its pieces: G's run
gives a value. -/
theorem slice_total {vals : List Graph.Value} {a b : ℕ} (hab : a < b)
    (hb : b ≤ (vals.map Graph.Value.width).sum) {ty : Graph.Scalar} (hty : b - a = scalarBits ty)
    (harith : arithmetic ty = true) :
    ∃ out, Graph.prim "slice".toList ty (vals.map .value ++ [.int a, .int b]) = some out := by
  have run : ∀ out : Graph.Value, Graph.Value.ofNumber ty
      (slice (vals.map fun u => ⟨u.width, BitVec.ofNat u.width u.number⟩) a (b - a)).toNat =
        some out → out.width = b - a →
      Graph.prim "slice".toList ty (vals.map .value ++ [.int a, .int b]) = some out := by
    intro out hout hwidth
    have hm : ∀ l : List Graph.Value, l.mapM (fun u => some u) = some l := by
      intro l
      induction l with
      | nil => rfl
      | cons x xs ih => simp [List.mapM_cons, ih]
    simp [Graph.prim, Graph.slicePrim, List.mapM_map, Function.comp_def, hab, hm, hb, hout,
      hwidth]
  cases ty with
  | word w =>
    simp only [scalarBits] at hty
    set bits := slice (vals.map fun u => ⟨u.width, BitVec.ofNat u.width u.number⟩) a (b - a)
    have hlt : bits.toNat < 2 ^ w := hty ▸ bits.isLt
    exact ⟨_, run (.word w (BitVec.ofNat w bits.toNat)) (by simp [Graph.Value.ofNumber, hlt])
      (by simp [Graph.Value.width, hty])⟩
  | field t =>
    simp only [scalarBits, towerBits_eq] at hty
    set bits := slice (vals.map fun u => ⟨u.width, BitVec.ofNat u.width u.number⟩) a (b - a)
    have hlt : bits.toNat < 2 ^ t.bits := hty ▸ bits.isLt
    exact ⟨_, run (.field t bits.toNat) (by simp [Graph.Value.ofNumber, hlt])
      (by simp [Graph.Value.width, hty])⟩
  | int _ => simp [arithmetic] at harith

/-- A builtin that cannot refuse on its operands' values never refuses on operands of its types
that fit them: G's run gives it a value. -/
theorem prim_total {name : List Char} {ty : Graph.Scalar} {inputs : List Input} {e : Entry}
    (hentry : entryOf (.prim name) ty inputs = some e) {os : List Graph.Operand}
    (hmatch : List.Forall₂ Matches inputs os) (hfit : ∀ v, Graph.Operand.value v ∈ os → Fits v)
    {node : Graph.Node} (hop : node.op = .prim name) (hty : node.ty = ty)
    (hnr : refuses node = false) :
    ∃ out, Graph.prim name ty os = some out := by
  obtain ⟨operand, hopd, hlow, harith, hall, hrule, -, -, hwidths, hints⟩ := entryOf_prim hentry
  have hterm := operandOf_term hopd
  have hoparith := operandOf_arith hopd hall
  have hbound : ∀ k n, k < e.operands → k < 3 → inputs[k]? = some (.int n) →
      n < 2 ^ scalarBits operand := by
    intro k n hk h3 hin
    have := (hints k n hk hin).2
    rw [hwidths] at this
    simpa [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_take, h3, hin,
      Input.scalar] using this
  unfold refuses at hnr
  rw [hop, hty] at hnr
  have hname : (String.ofList name).toList = name := String.toList_ofList
  rw [← hname] at hnr ⊢
  generalize String.ofList name = nm at hlow hnr ⊢
  rcases loweringOf_cases hlow with ⟨rfl, hslice⟩ | ⟨hns, hsame, hc⟩
  · obtain ⟨start, stop, total, he, hk, h3, hlt, hle, htyb, hstart, hstop, hscalar⟩ :=
      sliceOf_spec hslice
    obtain ⟨scalars, hscalars, start', stop', he'⟩ := sliceOf_total hslice
    rw [he] at he'
    simp only [Lowering.index.injEq, Index.slice.injEq] at he'
    obtain ⟨-, -, htotal⟩ := he'
    have hlos : os.length = inputs.length := hmatch.length_eq.symm
    have hall : ∀ o ∈ os.take e.operands, ∃ u, o = .value u := by
      intro o ho
      rw [List.mem_iff_getElem] at ho
      obtain ⟨j, hj, rfl⟩ := ho
      rw [List.length_take] at hj
      have hji : j < inputs.length := by omega
      have hin : inputs[j] ∈ inputs.take e.operands := by
        have := List.getElem_mem (show j < (inputs.take e.operands).length by
          rw [List.length_take]
          omega)
        rwa [List.getElem_take] at this
      have hs := hscalar _ hin
      obtain ⟨o, ho, hm⟩ := forall₂_getElem? hmatch (List.getElem?_eq_getElem hji)
      rw [List.getElem_take]
      rw [List.getElem?_eq_some_iff] at ho
      obtain ⟨_, rfl⟩ := ho
      generalize inputs[j] = ij at hm hs
      cases ij with
      | term _ =>
        obtain ⟨u, hu, -⟩ := hm
        exact ⟨u, hu⟩
      | constant _ _ =>
        obtain ⟨u, hu, -⟩ := hm
        exact ⟨u, hu⟩
      | int _ => simp [Input.scalar] at hs
    obtain ⟨vals, hvals⟩ := values_of hall
    have hint : ∀ j n, intAt inputs j = some n → os[j]? = some (.int n) := by
      intro j n h
      obtain ⟨o, ho, hm⟩ := forall₂_getElem? hmatch (intAt_some h)
      simp only [Matches] at hm
      rw [ho, hm]
    have hdrop : os.drop e.operands = [.int start, .int stop] := by
      apply List.ext_getElem?
      intro i
      rw [List.getElem?_drop]
      match i with
      | 0 => simpa [hk] using hint _ _ hstart
      | 1 => simpa [hk] using hint _ _ hstop
      | i + 2 =>
        simp only [List.getElem?_cons_succ, List.getElem?_nil]
        exact List.getElem?_eq_none (by omega)
    have hos : os = vals.map .value ++ [.int start, .int stop] := by
      rw [← List.take_append_drop e.operands os, hvals, hdrop]
    have hwidth : (vals.map Graph.Value.width).sum = total := by
      rw [htotal]
      have hm := List.forall₂_take e.operands hmatch
      rw [hvals] at hm
      rw [hk] at hm
      exact (widths_of_matches hm hscalars).symm
    rw [hos]
    exact slice_total hlt (hwidth ▸ hle) htyb harith
  have hsame' := List.all_eq_true.mp hsame
  rcases hc with ⟨w, rfl, hl, hc⟩ | ⟨w, rfl, hl, hc⟩ | ⟨t, rfl, hl, hc⟩ | ⟨t, rfl, hl, hc⟩
  · obtain ⟨i0, i1, rfl⟩ := List.length_eq_two.mp hl
    obtain ⟨o0, o1, rfl⟩ : ∃ o0 o1, os = [o0, o1] :=
      List.length_eq_two.mp (by rw [← hmatch.length_eq]; rfl)
    simp only [List.forall₂_cons, List.Forall₂.nil, and_true] at hmatch
    obtain ⟨hm0, hm1⟩ := hmatch
    have hs0 := hsame' i0 (by simp)
    have hs1 := hsame' i1 (by simp)
    have hw64 : 1 ≤ w ∧ w ≤ 64 := by
      simpa [arithmetic] using hoparith
    have hv : IsValue o0 ∨ IsValue o1 := by
      obtain ⟨sc, hsc⟩ := hterm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hsc
      rcases hsc with rfl | rfl
      · obtain ⟨_, rfl, -⟩ := hm0
        exact .inl trivial
      · obtain ⟨_, rfl, -⟩ := hm1
        exact .inr trivial
    have word0 : 0 < e.operands → ∃ x, ReadsWord w x o0 := fun hk =>
      word_matches hm0 hs0 fun n hn => hbound 0 n hk (by omega) (by simp [hn])
    have word1 : 1 < e.operands → ∃ y, ReadsWord w y o1 := fun hk =>
      word_matches hm1 hs1 fun n hn => hbound 1 n hk (by omega) (by simp [hn])
    have value0 : ∀ a, i1 = .int a → ∃ x, o0 = .value (.word w x) := fun a hi1 => by
      have hi0 : ∃ sc, i0 = .term sc := by
        obtain ⟨sc, hsc⟩ := hterm
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hsc
        rcases hsc with h0 | h1
        · exact ⟨sc, h0.symm⟩
        · rw [hi1] at h1
          cases h1
      obtain ⟨sc, rfl⟩ := hi0
      have hsc := same_term hs0
      subst hsc
      obtain ⟨val, rfl, hvs⟩ := hm0
      obtain ⟨x, rfl⟩ := scalar_word hvs
      exact ⟨x, rfl⟩
    rcases hc with ⟨hq, hquot⟩ | ⟨hb, hbit⟩ | ⟨move, a, hmove, ha, hlw, hk⟩ | ⟨hpair, hk⟩
    · unfold quotientOf at hquot
      split at hquot
      · rename_i d hd
        split at hquot
        · cases hquot
        · rename_i hfit'
          have hfit'' : d >>> w = 0 := by simpa using hfit'
          obtain ⟨-, hread⟩ := divisor_reads hd hm1 hs1 hfit'' hw64.2
          have hk1 : 0 < e.operands := by
            split at hquot <;> simp only [Option.some.injEq, Prod.mk.injEq] at hquot <;> omega
          obtain ⟨x, hrx⟩ := word0 hk1
          exact ⟨_, prim_quotient hq ty hrx hread hv⟩
      · simp only [Option.some.injEq, Prod.mk.injEq] at hquot
        obtain ⟨x, hrx⟩ := word0 (by omega)
        obtain ⟨y, hry⟩ := word1 (by omega)
        exact ⟨_, prim_quotient hq ty hrx hry hv⟩
    · obtain ⟨place, hplace, hlt, he, hk⟩ := bitOf_lowering hbit
      have hi1 := intAt_one hplace
      obtain ⟨x, rfl⟩ := value0 place hi1
      subst hi1
      simp only [Matches] at hm1
      subst hm1
      subst hb
      exact ⟨.ofBool (x.getLsbD place), by rw [prim_bit ty x place]; simp [hlt]⟩
    · have hi1 := intAt_one ha
      obtain ⟨x, rfl⟩ := value0 a hi1
      subst hi1
      simp only [Matches] at hm1
      subst hm1
      simp only [wordMoves, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hmove
      rcases hmove with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩
      · exact ⟨_, prim_shl ty x (by simp) a⟩
      · exact ⟨_, prim_shl ty x (by simp) a⟩
      · exact ⟨_, prim_shr ty x (by simp) a⟩
      · exact ⟨_, prim_shr ty x (by simp) a⟩
      · exact ⟨_, prim_rotl ty x a⟩
      · exact ⟨_, prim_rotr ty x a⟩
    · obtain ⟨x, hrx⟩ := word0 (by omega)
      obtain ⟨y, hry⟩ := word1 (by omega)
      rw [prim_wordPair hpair ty hrx hry hv]
      simp only [wordPairs, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hpair
      rcases hpair with ⟨rfl, hlw⟩ | ⟨rfl, hlw⟩ | ⟨rfl, hlw⟩ | ⟨rfl, hlw⟩ | ⟨rfl, hlw⟩ |
          ⟨rfl, hlw⟩ | ⟨rfl, hlw⟩ | ⟨rfl, hlw⟩ | ⟨rfl, hlw⟩ | ⟨rfl, hlw⟩ | ⟨rfl, hlw⟩ |
          ⟨rfl, hlw⟩ | ⟨rfl, hlw⟩ | ⟨rfl, hlw⟩ | ⟨rfl, hlw⟩ | ⟨rfl, hlw⟩ | ⟨rfl, hlw⟩ |
          ⟨rfl, hlw⟩ | ⟨rfl, hlw⟩ | ⟨rfl, hlw⟩ | ⟨rfl, hlw⟩ <;>
        rw [hlw] at hrule ⊢ <;> simp only [ResultRule] at hrule <;>
        first
          | exact ⟨_, rfl⟩
          | (subst hrule; simp at hnr)
  · obtain ⟨i0, rfl⟩ := List.length_eq_one_iff.mp hl
    obtain ⟨sc, rfl⟩ := term_of_single hterm
    obtain ⟨o0, rfl⟩ : ∃ o0, os = [o0] :=
      List.length_eq_one_iff.mp (by rw [← hmatch.length_eq]; rfl)
    simp only [List.forall₂_cons, List.Forall₂.nil, and_true] at hmatch
    have hsc := same_term (hsame' (Input.term sc) (by simp))
    subst hsc
    obtain ⟨val, rfl, hvs⟩ := hmatch
    obtain ⟨x, rfl⟩ := scalar_word hvs
    rcases hc with ⟨rfl, ha⟩ | ⟨hmem, hk⟩
    · obtain ⟨he, -, hcase⟩ := asOf_lowering ha
      rcases hcase with ⟨a, b, ha', rfl, hab⟩ | ⟨a, b, ha', -, -⟩
      · cases ha'
        exact ⟨_, prim_widen x hab⟩
      · cases ha'
    · simp only [wordSingles, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hmem
      rcases hmem with ⟨rfl, -⟩ | ⟨rfl, hlw⟩ | ⟨rfl, -⟩
      · exact ⟨_, prim_wrapping_neg ty x⟩
      · rw [hlw] at hrule
        simp only [ResultRule] at hrule
        subst hrule
        simp at hnr
      · exact ⟨_, prim_not ty x⟩
  · obtain ⟨i0, i1, rfl⟩ := List.length_eq_two.mp hl
    obtain ⟨o0, o1, rfl⟩ : ∃ o0 o1, os = [o0, o1] :=
      List.length_eq_two.mp (by rw [← hmatch.length_eq]; rfl)
    simp only [List.forall₂_cons, List.Forall₂.nil, and_true] at hmatch
    obtain ⟨hm0, hm1⟩ := hmatch
    have hs0 := hsame' i0 (by simp)
    have hs1 := hsame' i1 (by simp)
    have hfit0 : ∀ v, o0 = .value v → Fits v := fun v hv => hfit v (by simp [hv])
    have hfit1 : ∀ v, o1 = .value v → Fits v := fun v hv => hfit v (by simp [hv])
    rcases hc with ⟨hb, hbit⟩ | ⟨hpair, hk⟩
    · obtain ⟨place, hplace, hlt, he, hk⟩ := bitOf_lowering hbit
      have hi1 := intAt_one hplace
      subst hi1
      simp only [Matches] at hm1
      subst hm1
      have hi0 : ∃ sc, i0 = .term sc := by
        obtain ⟨sc, hsc⟩ := hterm
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hsc
        rcases hsc with h0 | h1
        · exact ⟨sc, h0.symm⟩
        · cases h1
      obtain ⟨sc, rfl⟩ := hi0
      have hsc := same_term hs0
      subst hsc
      obtain ⟨val, rfl, hvs⟩ := hm0
      obtain ⟨c, rfl⟩ := scalar_field hvs
      subst hb
      rw [towerBits_eq] at hlt
      have hbitv : Graph.prim "bit".toList ty [.value (.field t c), .int place] =
          some (.ofBool ((Graph.Value.field t c).number.testBit place)) := by
        simp [Graph.prim, Graph.bitPrim, Graph.Value.width, hlt]
      exact ⟨_, hbitv⟩
    · have hv : IsValue o0 ∨ IsValue o1 := by
        obtain ⟨sc, hsc⟩ := hterm
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hsc
        rcases hsc with rfl | rfl
        · obtain ⟨_, rfl, -⟩ := hm0
          exact .inl trivial
        · obtain ⟨_, rfl, -⟩ := hm1
          exact .inr trivial
      have hb' : scalarBits (.field t) = t.bits := by simp [scalarBits, towerBits_eq]
      obtain ⟨c, hc, hrc⟩ := field_matches hm0 hs0
        (fun n hn => hb' ▸ hbound 0 n (by omega) (by omega) (by simp [hn])) hfit0
      obtain ⟨d, hd, hrd⟩ := field_matches hm1 hs1
        (fun n hn => hb' ▸ hbound 1 n (by omega) (by omega) (by simp [hn])) hfit1
      rw [prim_fieldPair hpair ty hc hd hrc hrd hv]
      simp only [fieldPairs, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hpair
      rcases hpair with ⟨rfl, hlw⟩ | ⟨rfl, hlw⟩ | ⟨rfl, hlw⟩ | ⟨rfl, hlw⟩ | ⟨rfl, hlw⟩ |
          ⟨rfl, hlw⟩ | ⟨rfl, hlw⟩ | ⟨rfl, hlw⟩ | ⟨rfl, hlw⟩ | ⟨rfl, hlw⟩ | ⟨rfl, hlw⟩ |
          ⟨rfl, hlw⟩ <;>
        rw [hlw] at hrule ⊢ <;> simp only [ResultRule] at hrule <;>
        first
          | exact ⟨_, rfl⟩
          | (subst hrule; simp at hnr)
  · obtain ⟨i0, rfl⟩ := List.length_eq_one_iff.mp hl
    obtain ⟨sc, rfl⟩ := term_of_single hterm
    obtain ⟨o0, rfl⟩ : ∃ o0, os = [o0] :=
      List.length_eq_one_iff.mp (by rw [← hmatch.length_eq]; rfl)
    simp only [List.forall₂_cons, List.Forall₂.nil, and_true] at hmatch
    have hsc := same_term (hsame' (Input.term sc) (by simp))
    subst hsc
    obtain ⟨val, rfl, hvs⟩ := hmatch
    obtain ⟨c, rfl⟩ := scalar_field hvs
    have hcl : c < 2 ^ t.bits := by
      have hf := (hfit (.field t c) (by simp)).1
      simpa [Graph.Value.number, Graph.Value.width, towerBits_eq] using hf
    rcases hc with ⟨rfl, ha⟩ | ⟨hmem, hk⟩
    · obtain ⟨he, -, hcase⟩ := asOf_lowering ha
      rcases hcase with ⟨a, b, ha', -, -⟩ | ⟨a, b, ha', rfl, hab⟩
      · cases ha'
      · cases ha'
        rw [towerBits_eq, towerBits_eq] at hab
        have hc' : c < 2 ^ b.bits := lt_of_lt_of_le hcl (Nat.pow_le_pow_right (by norm_num) hab)
        exact ⟨.field b c, by simp [Graph.prim, Graph.asPrim, Graph.Value.ofNumber,
          Graph.Value.number, Graph.Value.width, Graph.sameKind, hc', hab]⟩
    · have hl1 : Graph.level [Graph.Operand.value (.field t c)] = some t := rfl
      simp only [fieldSingles, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hmem
      rcases hmem with ⟨rfl, hlw⟩ | ⟨rfl, -⟩
      · rw [hlw] at hrule
        simp only [ResultRule] at hrule
        subst hrule
        simp at hnr
      · exact ⟨.field t ((fun y => t.mul y y)^[t.bits - 1] c), by simp [Graph.prim,
          Graph.fieldPrim, Graph.named, Graph.elements1, hl1, Graph.Operand.element]⟩

end Heka.Sound
