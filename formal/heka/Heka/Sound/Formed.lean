-- SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
-- SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
-- SPDX-License-Identifier: MIT OR Apache-2.0

module

public import Heka.Sound.Local

/-!
# Faces in normal form on every row

A select reads the faces of both its arms and the value of one. G's run evaluates
the arm the select's bit picks and may give the other arm no value on that row,
where no theorem of a row speaks of its faces. The select's template still adds and
multiplies those faces, and reading a row carries a sum or a product over to the field
only for polynomials in normal form (`add_eval`, `mul_eval`). The proof therefore
needs every face the checker builds in normal form with no row read at all (`Formed`).

The checker builds every face from cells and constants by sums, products and the generic
functions of its templates, and each step keeps the normal form. Cells and constants
have it (`proper_column`, `proper_const`). Sums, products and the generic functions
keep it (`proper_add` to `proper_digits`). Every lowering builds its result's faces from
its operands' faces and its cells by those functions alone (`lower_formed`). On a table
with the shape facts a seat's checks give (`Shaped`), every face the node pass builds is
therefore in normal form, whatever trace is read (`nodeFaces_formed`, `nodePass_formed`).
The step of a select takes from that the normal form of the arm its bit does not pick.
-/

@[expose] public section

namespace Heka.Sound

open Statement Hekate Heka.Check

section Forms

theorem proper_zero : Proper (0 : Poly).terms := (eval_zero fun _ => 0).2

theorem proper_one : Proper (1 : Poly).terms := (eval_one fun _ => 0).2

theorem proper_add {p q : Poly} (hp : Proper p.terms) (hq : Proper q.terms) :
    Proper (p + q).terms := (add_eval (fun _ => 0) hp hq).2

theorem proper_mul {p q : Poly} (hp : Proper p.terms) (hq : Proper q.terms) :
    Proper (p * q).terms := (mul_eval (fun _ => 0) hp hq).2

theorem proper_const {c w : ℕ} (hc : c < 2 ^ w) (hw : w ≤ 256) : Proper (Poly.const c).terms :=
  (const_eval (fun _ => 0) (lt_width_of_lt hc hw)).2

theorem proper_bitConst (b : Bool) : Proper (Poly.const (if b then 1 else 0)).terms := by
  cases b
  · exact (const_eval (fun _ => 0) (Nat.two_pow_pos _)).2
  · exact (const_eval (fun _ => 0) one_lt_width).2

theorem proper_column (o : Certificate.Offsets) (c : ℕ) (next : Bool) :
    Proper (column o c next).terms := (cell_eval (fun _ => 0) _ next).2

theorem proper_whole (o : Certificate.Offsets) (c : ℕ) (ty : Graph.Scalar) (next : Bool) :
    Proper (whole o c ty next).terms := by
  unfold whole
  split
  · exact proper_add (proper_column o c next)
      (scale_eval (fun _ => 0) (two_pow_lt_width (by norm_num)) (proper_column o (c + 1) next)).2
  · exact proper_column o c next

theorem proper_sum {ps : List Poly} (h : ∀ p ∈ ps, Proper p.terms) : Proper (Poly.sum ps).terms :=
  (sum_eval (fun _ => 0) h).2

theorem proper_pack {bs : List Poly} (hlen : bs.length ≤ 256) (h : ∀ b ∈ bs, Proper b.terms) :
    Proper (Check.pack bs).terms := (eval_pack (fun _ => 0) bs hlen h).2

theorem proper_choose {c x y : Poly} (hc : Proper c.terms) (hx : Proper x.terms)
    (hy : Proper y.terms) : Proper (choose c x y).terms := (eval_choose (fun _ => 0) hc hx hy).2

theorem proper_topChain {x y cells : List Poly} (borrow : Bool) (hx : ∀ p ∈ x, Proper p.terms)
    (hy : ∀ p ∈ y, Proper p.terms) (hc : ∀ p ∈ cells, Proper p.terms) :
    Proper (topChain x y cells borrow).terms := by
  unfold topChain
  exact (eval_chainStep (fun _ => 0) borrow cells.getLast? (proper_getD hx _) (proper_getD hy _)
    fun p hp => hc p (List.mem_of_getLast? hp)).2

theorem proper_chainWord {words cells : List Poly} (hw : ∀ p ∈ words, Proper p.terms)
    (hc : ∀ p ∈ cells, Proper p.terms) (hlen : cells.length < 256) :
    Proper (chainWord words cells).terms := (eval_chainWord (fun _ => 0) hw hc hlen).2

theorem proper_digits {y cells : List Poly} (x : Option (List Poly))
    (hx : ∀ l ∈ x, ∀ p ∈ l, Proper p.terms) (hy : ∀ p ∈ y, Proper p.terms)
    (hc : ∀ p ∈ cells, Proper p.terms) : ∀ p ∈ digits x y cells, Proper p.terms := by
  intro p hp
  simp only [digits, List.mem_map] at hp
  obtain ⟨⟨b, k⟩, hbk, rfl⟩ := hp
  have hb : Proper b.terms := hy b (List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp hbk))
  refine (eval_digit (fun _ => 0) _ ?_ (proper_chainIn (proper_getD hc) k)).2
  cases x with
  | none => exact hb
  | some l => exact proper_add (proper_getD (hx l rfl) k) hb

theorem proper_zeroTest {diff : Poly} {cells : List Poly} (width : ℕ) (hd : Proper diff.terms)
    (hc : ∀ p ∈ cells, Proper p.terms) : Proper (zeroTest diff cells width).2.terms := by
  unfold zeroTest
  split
  · exact proper_add proper_one hd
  · exact proper_getD hc 1

theorem mask_lt (w : ℕ) : mask w < 2 ^ 128 := by
  unfold mask
  split
  · have h := Nat.pow_le_pow_right (show 0 < 2 by norm_num) (show w ≤ 128 by omega)
    have := Nat.two_pow_pos w
    omega
  · exact Nat.sub_lt (Nat.two_pow_pos _) Nat.one_pos

/-- Pairs of two lists' polynomials joined by `f` are each in normal
form where `f` keeps it, no more of them than the first list holds. -/
theorem proper_zipped {f : Poly × Poly → Poly} {l₁ l₂ : List Poly}
    (h : ∀ a ∈ l₁, ∀ b ∈ l₂, Proper (f (a, b)).terms) :
    (∀ p ∈ (l₁.zip l₂).map f, Proper p.terms) ∧ ((l₁.zip l₂).map f).length ≤ l₁.length := by
  refine ⟨fun p hp => ?_, by rw [List.length_map, List.length_zip]; exact Nat.min_le_left _ _⟩
  obtain ⟨⟨a, b⟩, hab, rfl⟩ := List.mem_map.mp hp
  exact h a (List.of_mem_zip hab).1 b (List.of_mem_zip hab).2

end Forms

section Built

theorem formed_none : Formed ⟨none, []⟩ := by
  refine ⟨fun _ h => ?_, fun _ h => ?_, Nat.zero_le _⟩ <;> cases h

/-- Faces that a lowering gives its readers hold its word and its bits, each where it is read.
They are in normal form where the word and the bits they hold are, the bits at most 256 of them. -/
theorem formed_faces {nw nb : Bool} {w : Poly} {bits : List Poly}
    (hw : nw = true → Proper w.terms)
    (hb : nb = true → (∀ p ∈ bits, Proper p.terms) ∧ bits.length ≤ 256) :
    Formed ⟨if nw then some w else none, if nb then bits else []⟩ := by
  refine ⟨fun p hp => ?_, fun p hp => ?_, ?_⟩
  · cases nw
    · simp at hp
    · simp only [↓reduceIte, Option.mem_def, Option.some.injEq] at hp
      exact hp ▸ hw rfl
  · cases nb
    · simp at hp
    · exact (hb rfl).1 p (by simpa using hp)
  · cases nb
    · simp
    · simpa using (hb rfl).2

theorem formed_word {nw : Bool} {w : Poly} (hw : nw = true → Proper w.terms) :
    Formed ⟨if nw then some w else none, []⟩ := by
  refine ⟨fun p hp => ?_, fun _ h => ?_, Nat.zero_le _⟩
  · cases nw
    · simp at hp
    · simp only [↓reduceIte, Option.mem_def, Option.some.injEq] at hp
      exact hp ▸ hw rfl
  · cases h

theorem formed_give (s : Site) {bits : List Poly} (hb : ∀ p ∈ bits, Proper p.terms)
    (hlen : bits.length ≤ 256) : Formed (s.give bits) :=
  formed_faces (fun _ => proper_pack hlen hb) fun _ => ⟨hb, hlen⟩

theorem formed_giveBit (s : Site) {b : Poly} (hb : Proper b.terms) : Formed (s.giveBit b) :=
  formed_faces (fun _ => hb) fun _ =>
    ⟨fun p hp => by rw [List.mem_singleton.mp hp]; exact hb, by simp⟩

theorem formed_op {s : Site} (h : ∀ f ∈ s.operands, Formed f) (k : ℕ) : Formed (s.op k) := by
  unfold Site.op
  rw [List.getD_eq_getElem?_getD]
  cases hk : s.operands[k]? with
  | none => exact formed_none
  | some f => exact h f (List.mem_of_getElem? hk)

/-- Result of a quotient, taken from the cells of its quotient
or of its remainder, is in normal form where its cells are. -/
theorem formed_taken (s : Site) {n : ℕ} (remainder : Bool) (hn : n ≤ 256)
    (hc : ∀ p ∈ s.cells, Proper p.terms) :
    Formed (s.give (if remainder then (s.cells.drop n).take n else s.cells.take n)) := by
  cases remainder <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · exact formed_give s (fun p hp => hc p (List.mem_of_mem_take hp))
      ((List.length_take_le _ _).trans hn)
  · exact formed_give s (fun p hp => hc p (List.mem_of_mem_drop (List.mem_of_mem_take hp)))
      ((List.length_take_le _ _).trans hn)

/-- Result of a move of bits, each place a bit of the operand
or zero, is in normal form where each place is. -/
theorem formed_moved (s : Site) {n : ℕ} {f : ℕ → Poly} (hn : n ≤ 256)
    (hf : ∀ j, Proper (f j).terms) : Formed (s.give ((List.range n).map f)) := by
  refine formed_give s (fun p hp => ?_) (by rw [List.length_map, List.length_range]; exact hn)
  obtain ⟨j, -, rfl⟩ := List.mem_map.mp hp
  exact hf j

end Built

section Products

theorem splits_rest_mem (ws : List ℕ) : ∀ (l : List Poly), ∀ p ∈ (splits ws l).2, p ∈ l := by
  induction ws with
  | nil => exact fun _ _ hp => hp
  | cons w ws ih =>
    intro l p hp
    simp only [splits] at hp
    exact List.mem_of_mem_drop (ih _ p hp)

/-- Each of `product`'s product cells is one of the cells it cuts. -/
theorem product_full_mem (x y cells : List Poly) : ∀ p ∈ (product x y cells).2.1, p ∈ cells := by
  intro p hp
  simp only [product] at hp
  exact List.mem_of_mem_drop (splits_rest_mem _ _ p (splits_rest_mem _ _ p
    (List.mem_of_mem_take hp)))

theorem stageStep_acc (bit : Poly) (place n : ℕ) (carries roots acc : List Poly)
    (carry : Option Poly) (sum operand : Poly) (p : ℕ) :
    (stageStep bit place n carries (roots, acc, carry) ((sum, operand), p)).2.1 =
      acc.set (place + p) sum := by
  simp only [stageStep]
  split <;> rfl

/-- `stage`'s fold keeps its running sum in normal form and of the length
it found it at, where every sum cell it writes is in normal form. -/
theorem proper_stageStep (bit : Poly) (place n : ℕ) (carries : List Poly) :
    ∀ (l : List ((Poly × Poly) × ℕ)) (st : List Poly × List Poly × Option Poly),
      (∀ e ∈ l, Proper e.1.1.terms) → (∀ p ∈ st.2.1, Proper p.terms) →
      (∀ p ∈ (l.foldl (stageStep bit place n carries) st).2.1, Proper p.terms) ∧
        (l.foldl (stageStep bit place n carries) st).2.1.length = st.2.1.length
  | [], _, _, ha => ⟨ha, rfl⟩
  | e :: l, st, hl, ha => by
    obtain ⟨roots, acc, carry⟩ := st
    obtain ⟨⟨sum, operand⟩, p⟩ := e
    rw [List.foldl_cons]
    obtain ⟨h1, h2⟩ := proper_stageStep bit place n carries l
      (stageStep bit place n carries (roots, acc, carry) ((sum, operand), p))
      (fun e' he' => hl e' (List.mem_cons_of_mem _ he')) (by
        rw [stageStep_acc]
        exact fun q hq => (List.mem_or_eq_of_mem_set hq).elim (ha q)
          fun h => h ▸ hl _ List.mem_cons_self)
    exact ⟨h1, by rw [h2, stageStep_acc, List.length_set]⟩

theorem proper_stage {x acc sums : List Poly} (bit : Poly) (place : ℕ) (carries : List Poly)
    (ha : ∀ p ∈ acc, Proper p.terms) (hs : ∀ p ∈ sums, Proper p.terms) :
    (∀ p ∈ (stage x bit place acc sums carries).2, Proper p.terms) ∧
      (stage x bit place acc sums carries).2.length = acc.length := by
  rw [stage_fold]
  refine proper_stageStep bit place acc.length carries _ ([], acc, none) (fun e he => ?_) ha
  obtain ⟨⟨sum, operand⟩, p⟩ := e
  exact hs sum (List.of_mem_zip (List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp he))).1

/-- `lower`'s `truncated` fold keeps its running sum in normal form and of the length
it found it at, where the operands' bits and the cells left are in normal form. -/
theorem proper_truncStep {xs ys : List Poly} (n : ℕ) (hx : ∀ p ∈ xs, Proper p.terms)
    (hy : ∀ p ∈ ys, Proper p.terms) :
    ∀ (l : List ℕ) (st : List Poly × List Poly × List Poly),
      (∀ p ∈ st.2.1, Proper p.terms) → (∀ p ∈ st.2.2, Proper p.terms) →
      (∀ p ∈ (l.foldl (truncStep xs ys n) st).2.1, Proper p.terms) ∧
        (l.foldl (truncStep xs ys n) st).2.1.length = st.2.1.length
  | [], _, ha, _ => ⟨ha, rfl⟩
  | i :: l, st, ha, hr => by
    obtain ⟨holds, acc, rest⟩ := st
    rw [List.foldl_cons]
    have step : (∀ p ∈ (truncStep xs ys n (holds, acc, rest) i).2.1, Proper p.terms) ∧
        (truncStep xs ys n (holds, acc, rest) i).2.1.length = acc.length ∧
        ∀ p ∈ (truncStep xs ys n (holds, acc, rest) i).2.2, Proper p.terms := by
      simp only [truncStep]
      split
      · obtain ⟨h1, h2⟩ := proper_stage (x := xs) (ys.getD (i + 1) 0) (i + 1)
          ((rest.drop (n - (i + 1))).take (n - (i + 1) - 1)) ha
          (fun p hp => hr p (List.mem_of_mem_take hp))
        exact ⟨h1, h2, fun p hp => hr p (List.mem_of_mem_drop (List.mem_of_mem_drop hp))⟩
      · refine ⟨fun p hp => ?_, List.length_set .., hr⟩
        rcases List.mem_or_eq_of_mem_set hp with h | rfl
        · exact ha p h
        · exact proper_add (proper_getD ha _) (proper_mul (proper_getD hy _) (proper_getD hx _))
    obtain ⟨h1, h2⟩ := proper_truncStep n hx hy l _ step.1 step.2.2
    exact ⟨h1, h2.trans step.2.1⟩

end Products

section Lowerings

/-- Every lowering's result faces are in normal form where its operands' faces and
its cells are, its cells as many as its groups count and its widths at most 256. -/
theorem lower_formed {e : Entry} {s : Site} (hops : ∀ f ∈ s.operands, Formed f)
    (hcells : ∀ c ∈ s.cells, Proper c.terms)
    (hlen : s.cells.length = ((cellsOf e.lowering e.width).map Cell.size).sum)
    (hw : e.width ≤ 256) (hr : scalarBits e.result ≤ 256)
    (hwiden : ∀ m, e.lowering = .widen m → m ≤ 256)
    (hslice : ∀ a b t, e.lowering = .index (.slice a b t) → b - a ≤ 256) :
    Formed (lower e s).out := by
  have fx := formed_op hops 0
  have fy := formed_op hops 1
  obtain ⟨-, xb, xl⟩ := id fx
  obtain ⟨-, yb, yl⟩ := id fy
  have chained : (∃ c, e.lowering = .add c) ∨ (∃ c, e.lowering = .sub c) ∨
      e.lowering = .negate false → s.cells.length < 256 := by
    intro h
    rw [hlen]
    rcases h with ⟨c, h⟩ | ⟨c, h⟩ | h <;> rw [h] <;> simp only [cellsOf] <;> split <;>
      simp [Cell.size] <;> omega
  have sums : s.cells.length < 256 → Formed
      ⟨if s.needWord then some (chainWord [(s.op 0).wordOf, (s.op 1).wordOf] s.cells) else none,
        if s.needBits then digits (some (s.op 0).bits) (s.op 1).bits s.cells else []⟩ := fun hc =>
    formed_faces
      (fun _ => proper_chainWord (fun p hp => by
        rcases List.mem_cons.mp hp with rfl | hp
        · exact fx.wordOf
        · rw [List.mem_singleton.mp hp]
          exact fy.wordOf) hcells hc)
      fun _ => ⟨proper_digits _ (by rintro l ⟨⟩; exact xb) yb hcells, by simpa [digits] using yl⟩
  cases hl : e.lowering with
  | add checked =>
    simp only [lower, hl]
    exact sums (chained (.inl ⟨checked, hl⟩))
  | sub checked =>
    simp only [lower, hl]
    exact sums (chained (.inr (.inl ⟨checked, hl⟩)))
  | negate checked =>
    cases checked with
    | true =>
      simp only [lower, hl]
      exact formed_faces (fun _ => proper_zero) fun _ =>
        ⟨fun p hp => by rw [List.eq_of_mem_replicate hp]; exact proper_zero, by simpa using hw⟩
    | false =>
      simp only [lower, hl]
      exact formed_faces
        (fun _ => proper_chainWord (fun p hp => by
          rw [List.mem_singleton.mp hp]
          exact fx.wordOf) hcells (chained (.inr (.inr hl))))
        fun _ => ⟨proper_digits _ (by rintro l ⟨⟩) xb hcells, by simpa [digits] using xl⟩
  | mul checked =>
    cases checked with
    | true =>
      simp only [lower, hl]
      exact formed_give s
        (fun p hp => hcells p (product_full_mem (s.op 0).bits (s.op 1).bits s.cells p
          (List.mem_of_mem_take hp)))
        ((List.length_take_le _ _).trans xl)
    | false =>
      rw [lower_truncated e s hl]
      obtain ⟨h1, h2⟩ := proper_truncStep (s.op 0).bits.length xb yb
        (List.range ((s.op 0).bits.length - 1))
        (((s.cells.take (s.op 0).bits.length).zip (s.op 0).bits).map
            (fun (c, a) => c + (s.op 1).bits.getD 0 0 * a),
          s.cells.take (s.op 0).bits.length, s.cells.drop (s.op 0).bits.length)
        (fun p hp => hcells p (List.mem_of_mem_take hp))
        (fun p hp => hcells p (List.mem_of_mem_drop hp))
      exact formed_give s h1 (h2.trans_le ((List.length_take_le _ _).trans xl))
  | below swap flip =>
    simp only [lower, hl]
    refine formed_giveBit s ?_
    have top : Proper (topChain (if swap then (s.op 1, s.op 0) else (s.op 0, s.op 1)).1.bits
        (if swap then (s.op 1, s.op 0) else (s.op 0, s.op 1)).2.bits s.cells true).terms := by
      cases swap
      · exact proper_topChain true xb yb hcells
      · exact proper_topChain true yb xb hcells
    cases flip
    · exact top
    · exact proper_add proper_one top
  | extreme greatest =>
    simp only [lower, hl]
    have less := proper_topChain true xb yb hcells
    cases greatest
    · obtain ⟨h1, h2⟩ := proper_zipped (f := fun (a, b) =>
        choose (topChain (s.op 0).bits (s.op 1).bits s.cells true) a b)
        fun a ha b hb => proper_choose less (xb a ha) (yb b hb)
      exact formed_faces (fun _ => proper_choose less fx.wordOf fy.wordOf)
        fun _ => ⟨h1, h2.trans xl⟩
    · obtain ⟨h1, h2⟩ := proper_zipped (f := fun (a, b) =>
        choose (topChain (s.op 0).bits (s.op 1).bits s.cells true) a b)
        fun a ha b hb => proper_choose less (yb a ha) (xb b hb)
      exact formed_faces (fun _ => proper_choose less fy.wordOf fx.wordOf)
        fun _ => ⟨h1, h2.trans yl⟩
  | equal =>
    simp only [lower, hl]
    exact formed_giveBit s (proper_zeroTest _ (proper_add fx.wordOf fy.wordOf) hcells)
  | gate kind =>
    cases kind with
    | xor =>
      simp only [lower, hl]
      obtain ⟨h1, h2⟩ := proper_zipped (f := fun (a, b) => a + b)
        fun a ha b hb => proper_add (xb a ha) (yb b hb)
      exact formed_faces (fun _ => proper_add fx.wordOf fy.wordOf) fun _ => ⟨h1, h2.trans xl⟩
    | and =>
      simp only [lower, hl]
      obtain ⟨h1, h2⟩ := proper_zipped (f := fun (a, b) => a * b)
        fun a ha b hb => proper_mul (xb a ha) (yb b hb)
      exact formed_give s h1 (h2.trans xl)
    | or =>
      simp only [lower, hl]
      obtain ⟨h1, h2⟩ := proper_zipped (f := fun (a, b) => a + b + a * b)
        fun a ha b hb => proper_add (proper_add (xb a ha) (yb b hb))
          (proper_mul (xb a ha) (yb b hb))
      exact formed_give s h1 (h2.trans xl)
  | not =>
    simp only [lower, hl]
    exact formed_faces
      (fun _ => proper_add fx.wordOf (proper_const (mask_lt e.width) (by norm_num)))
      fun _ => ⟨fun p hp => by
        obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
        exact proper_add proper_one (xb q hq), by rw [List.length_map]; exact xl⟩
  | index i =>
    cases i with
    | shl k =>
      simp only [lower, hl]
      exact formed_moved s xl fun j => by
        split
        · exact proper_getD xb _
        · exact proper_zero
    | shr k =>
      simp only [lower, hl]
      exact formed_moved s xl fun j => proper_getD xb _
    | rotl k =>
      simp only [lower, hl]
      exact formed_moved s xl fun j => proper_getD xb _
    | rotr k =>
      simp only [lower, hl]
      exact formed_moved s xl fun j => proper_getD xb _
    | bit p =>
      simp only [lower, hl]
      exact formed_give s (fun q hq => by rw [List.mem_singleton.mp hq]; exact proper_getD xb p)
        (by simp)
    | low b =>
      simp only [lower, hl]
      exact formed_moved s xl fun j => by
        split
        · exact proper_getD xb _
        · exact proper_zero
    | slice a b t =>
      simp only [lower, hl]
      refine formed_give s (fun p hp => ?_) ((List.length_take_le _ _).trans (hslice a b t hl))
      obtain ⟨f, hf, hp⟩ := List.mem_flatMap.mp (List.mem_of_mem_drop (List.mem_of_mem_take hp))
      obtain ⟨-, fb, -⟩ := hops f hf
      exact fb p hp
  | widen width =>
    simp only [lower, hl]
    exact formed_faces (fun _ => fx.wordOf) fun _ => ⟨fun p hp => by
      rcases List.mem_append.mp hp with hp | hp
      · exact xb p hp
      · rw [List.eq_of_mem_replicate hp]
        exact proper_zero, by
      have := hwiden width hl
      rw [List.length_append, List.length_replicate]
      omega⟩
  | select =>
    simp only [lower, hl]
    have fa := formed_op hops 1
    have fb := formed_op hops 2
    exact formed_faces (fun _ => proper_choose fx.wordOf fa.wordOf fb.wordOf) fun _ =>
      ⟨fun p hp => by
        obtain ⟨k, -, rfl⟩ := List.mem_map.mp hp
        exact proper_choose fx.wordOf (fa.bit k) (fb.bit k), by
        rw [List.length_map, List.length_range]
        exact hr⟩
  | fieldAdd =>
    simp only [lower, hl]
    exact formed_word fun _ => proper_add fx.wordOf fy.wordOf
  | fieldMul =>
    simp only [lower, hl]
    exact formed_word fun _ => proper_mul fx.wordOf fy.wordOf
  | inverse =>
    simp only [lower, hl]
    exact formed_word fun _ => proper_getD hcells 0
  | divide =>
    simp only [lower, hl]
    exact formed_word fun _ => proper_mul fx.wordOf (proper_getD hcells 0)
  | quotient remainder =>
    rw [lower_quotient_eq e s hl]
    exact formed_taken s remainder hw hcells
  | quotientBy remainder d =>
    cases d with
    | zero =>
      simp only [lower, hl]
      cases remainder <;> simp only [Bool.false_eq_true, ↓reduceIte]
      · exact formed_give s (fun p hp => by rw [List.eq_of_mem_replicate hp]; exact proper_one)
          (by simpa using hw)
      · exact formed_faces (fun _ => fx.wordOf) fun _ => ⟨xb, xl⟩
    | succ d =>
      rw [lower_quotient_by_eq e s hl (Nat.succ_ne_zero d)]
      exact formed_taken s remainder hw hcells
  | root =>
    simp only [lower, hl]
    exact formed_word fun _ => proper_getD hcells 0

end Lowerings

section Entries

theorem arith_bits_le {sc : Graph.Scalar} (h : arithmetic sc = true) : scalarBits sc ≤ 256 := by
  cases sc with
  | word w =>
    simp only [arithmetic, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [scalarBits]
    omega
  | field t => cases t <;> decide
  | int i => simp [arithmetic] at h

theorem ofNumber_lt {ty : Graph.Scalar} {n : ℕ}
    (h : (Graph.Value.ofNumber ty n).isSome = true) : n < 2 ^ scalarBits ty := by
  cases ty with
  | word w =>
    simp only [Graph.Value.ofNumber] at h
    split at h
    · assumption
    · cases h
  | field t =>
    simp only [Graph.Value.ofNumber] at h
    split at h
    · rwa [scalarBits, towerBits_eq]
    · cases h
  | int i => cases h

/-- Constant that is a value of its type has coordinates below 2²⁵⁶
where a word's width is at most 256, as an arithmetic type's is. -/
theorem ofConstant_lt {k : Graph.Constant} (h : (Graph.Value.ofConstant k).isSome = true)
    (hw : ∀ w v, k = .word w v → w ≤ 256) : coordinates k < 2 ^ 256 := by
  cases k with
  | int n => cases h
  | bool b => cases b <;> simp [coordinates]
  | word w v =>
    exact lt_of_lt_of_le (ofNumber_lt (ty := .word w) h)
      (Nat.pow_le_pow_right (by norm_num) (hw w v rfl))
  | field t v =>
    exact lt_of_lt_of_le (ofNumber_lt (ty := .field t) h)
      (Nat.pow_le_pow_right (by norm_num) (arith_bits_le (sc := .field t) rfl))

/-- Constant that G's run reads as a value of an arithmetic type has coordinates below 2²⁵⁶. -/
theorem readsAs_const {cx : Context} {ty : Graph.Scalar} {c : ℕ} {k : Graph.Constant}
    (h : readsAs cx ty (.const c) = true) (hty : arithmetic ty = true)
    (hk : cx.consts[c]? = some k) : coordinates k < 2 ^ 256 := by
  have hbits := arith_bits_le hty
  cases k with
  | int n =>
    simp only [readsAs, hk] at h
    exact lt_of_lt_of_le (ofNumber_lt h) (Nat.pow_le_pow_right (by norm_num) hbits)
  | bool b => cases b <;> simp [coordinates]
  | word w v =>
    simp only [readsAs, hk, Graph.Value.ofConstant, Graph.Value.ofNumber] at h
    split at h
    · rename_i hlt
      simp only [Option.map_some, Option.getD_some, beq_iff_eq, Graph.Value.scalar] at h
      subst h
      exact lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by norm_num) hbits)
    · simp at h
  | field t v =>
    simp only [readsAs, hk, Graph.Value.ofConstant, Graph.Value.ofNumber] at h
    split at h
    · rename_i hlt
      exact lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by norm_num)
        ((towerBits_eq t).symm.trans_le (arith_bits_le (sc := .field t) rfl)))
    · simp at h

theorem selectOf_lowering {ty : Graph.Scalar} {inputs : List Input} {lw : Lowering} {k : ℕ}
    (h : selectOf ty inputs = some (lw, k)) : lw = .select := by
  unfold selectOf at h
  split at h
  · dsimp only at h
    split at h
    · cases h
      rfl
    · cases h
  · cases h

/-- `loweringOf` gives a widening the width of its
result, and a slice as many bits as its result has. -/
theorem loweringOf_widths {name : String} {ty operand : Graph.Scalar} {inputs : List Input}
    {lw : Lowering} {k : ℕ} (h : loweringOf name ty operand inputs = some (lw, k)) :
    (∀ m, lw = .widen m → m = scalarBits ty) ∧
      ∀ a b t, lw = .index (.slice a b t) → b - a = scalarBits ty := by
  refine ⟨fun m hm => ?_, fun a b t hs => ?_⟩
  · subst hm
    rcases loweringOf_cases h with ⟨-, hs⟩ | ⟨-, -, hc⟩
    · obtain ⟨_, _, _, he, -⟩ := sliceOf_spec hs
      cases he
    · rcases hc with ⟨w, -, -, ⟨-, hq⟩ | ⟨-, hb⟩ | ⟨move, _, hmove, -, he, -⟩ | ⟨hp, -⟩⟩ |
          ⟨w, -, -, ⟨-, ha⟩ | ⟨hp, -⟩⟩ | ⟨t, -, -, ⟨-, hb⟩ | ⟨hp, -⟩⟩ |
          ⟨t, -, -, ⟨-, ha⟩ | ⟨hp, -⟩⟩
      · rcases quotientOf_lowering hq with ⟨he, -⟩ | ⟨_, he, -⟩ | ⟨_, he, -⟩ <;> cases he
      · obtain ⟨_, -, -, he, -⟩ := bitOf_lowering hb
        cases he
      · cases he
      · simp [wordPairs] at hp
      · obtain ⟨he, -⟩ := asOf_lowering ha
        exact Lowering.widen.inj he
      · simp [wordSingles] at hp
      · obtain ⟨_, -, -, he, -⟩ := bitOf_lowering hb
        cases he
      · simp [fieldPairs] at hp
      · obtain ⟨he, -⟩ := asOf_lowering ha
        exact Lowering.widen.inj he
      · simp [fieldSingles] at hp
  · subst hs
    by_cases hn : name = "slice"
    · rcases loweringOf_cases h with ⟨-, hs⟩ | ⟨hne, -⟩
      · obtain ⟨start, stop, total, he, -, -, -, -, hty, -⟩ := sliceOf_spec hs
        cases he
        exact hty
      · exact (hne hn).elim
    · exact (loweringOf_ne_slice h hn a b t rfl).elim

/-- Where `entryOf` gives an entry, its widths are at most 256 bits, its inputs are of
arithmetic types, and each static integer among its operands lies inside its width. -/
theorem entryOf_shape {op : Graph.Op} {ty : Graph.Scalar} {inputs : List Input} {e : Entry}
    (h : entryOf op ty inputs = some e) :
    e.width ≤ 256 ∧ scalarBits e.result ≤ 256 ∧ (∀ k, e.widths.getD k 0 ≤ 256) ∧
      (∀ i ∈ inputs, ∀ sc, i.scalar = some sc → arithmetic sc = true) ∧
      (∀ k n, k < e.operands → inputs[k]? = some (.int n) → n < 2 ^ e.widths.getD k 0) ∧
      (∀ m, e.lowering = .widen m → m ≤ 256) ∧
      ∀ a b t, e.lowering = .index (.slice a b t) → b - a ≤ 256 := by
  unfold entryOf at h
  cases op
  case prim _ | select =>
    simp only [bind, Option.bind_eq_some_iff, guard] at h
    obtain ⟨_, h1, operand, hop, ⟨lw, k⟩, hlow, _, -, _, h3, he⟩ := h
    have hl : (∀ m, lw = .widen m → m = scalarBits ty) ∧
        ∀ a b t, lw = .index (.slice a b t) → b - a = scalarBits ty := by
      first
        | exact loweringOf_widths hlow
        | (rw [selectOf_lowering hlow]
           exact ⟨fun m hm => (by cases hm), fun a b t hs => (by cases hs)⟩)
    have g1 := guard_some h1
    have g3 := guard_some h3
    have he' := Option.some.inj he
    subst he'
    simp only [Bool.and_eq_true] at g1
    have hin : ∀ i ∈ inputs, ∀ sc, i.scalar = some sc → arithmetic sc = true := by
      intro i hi sc hsc
      have := List.all_eq_true.mp g1.1 i hi
      rw [hsc] at this
      simpa using this
    have hopd : scalarBits operand ≤ 256 := arith_bits_le (operandOf_arith hop g1.1)
    have hty : scalarBits ty ≤ 256 := arith_bits_le g1.2
    refine ⟨hopd, hty, fun j => ?_, hin, fun j n hj hn => ?_, fun m hm => ?_,
      fun a b t hs => ?_⟩
    · simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
      cases hi : (inputs.take 3)[j]? with
      | none => simp
      | some i =>
        simp only [Option.map_some, Option.getD_some]
        cases hsc : i.scalar with
        | none =>
          simp only [Option.map_none, Option.getD_none]
          split <;> assumption
        | some sc =>
          simp only [Option.map_some, Option.getD_some]
          exact arith_bits_le (hin i (List.mem_of_mem_take (List.mem_of_getElem? hi)) sc hsc)
    · simp only at hj
      rw [List.getElem?_eq_some_iff] at hn
      obtain ⟨hjl, hjv⟩ := hn
      have hmem : (inputs[j], j) ∈ (inputs.take k).zipIdx := by
        rw [List.mem_iff_getElem]
        refine ⟨j, by rw [List.length_zipIdx, List.length_take]; omega, ?_⟩
        rw [List.getElem_zipIdx, List.getElem_take, zero_add]
      have hall := List.all_eq_true.mp g3 _ hmem
      rw [hjv] at hall
      dsimp only at hall
      split at hall
      · cases hall
      · rename_i w hw hns
        cases hw
        simpa using hall
      · rename_i hno _
        exact (hno n rfl).elim
    · simp only at hm
      rw [hl.1 m hm]
      exact hty
    · simp only at hs
      rw [hl.2 a b t hs]
      exact hty
  all_goals
    simp only [bind, Option.bind_eq_some_iff, guard] at h
    obtain ⟨_, -, _, -, _, hlow, -⟩ := h
    cases hlow

end Entries

section Nodes

/-- What the normal form of a table's faces rests on, with no row read. C's placements
take at most 256 bits and each of its one-hot values is two limbs below 2¹²⁸,
G's constants are static integers or values of their types, and its nodes are of
arithmetic types, each item of a gather and of a commit read as the node's type. -/
structure Shaped (env : Env) : Prop where
  faces : ∀ p ∈ env.body.faces, p.count ≤ 256
  columns : ∀ p ∈ env.body.columns, p.count ≤ 256
  hots : ∀ h ∈ env.body.hots, ∀ v ∈ h.values, v.1 < 2 ^ 128 ∧ v.2 < 2 ^ 128
  consts : ∀ k ∈ env.cx.consts, (∃ n, k = .int n) ∨ (Graph.Value.ofConstant k).isSome = true
  types : ∀ node ∈ env.table.nodes, arithmetic node.ty = true
  gathers : ∀ node ∈ env.table.nodes, node.op = .gather →
    ∀ a ∈ node.args.tail, readsAs env.cx node.ty a = true
  commits : ∀ node ∈ env.table.nodes, node.op = .commit →
    ∀ a ∈ node.args, readsAs env.cx node.ty a = true

theorem limbs_lt {low high : ℕ} (hl : low < 2 ^ 128) (hh : high < 2 ^ 128) :
    low + high * 2 ^ 128 < 2 ^ 256 :=
  calc low + high * 2 ^ 128 < 2 ^ 128 + high * 2 ^ 128 := Nat.add_lt_add_right hl _
    _ = (high + 1) * 2 ^ 128 := by ring
    _ ≤ 2 ^ 128 * 2 ^ 128 := Nat.mul_le_mul_right _ hh
    _ = 2 ^ 256 := by norm_num

theorem formed_ofConst {v w : ℕ} (hv : v < 2 ^ 256) (hw : w ≤ 256) :
    Formed (Faces.ofConst v w) := by
  refine ⟨fun p hp => ?_, fun p hp => ?_, by simpa [Faces.ofConst] using hw⟩
  · simp only [Faces.ofConst, Option.mem_def, Option.some.injEq] at hp
    subst hp
    exact proper_const hv le_rfl
  · simp only [Faces.ofConst, List.mem_map, List.mem_range] at hp
    obtain ⟨k, -, rfl⟩ := hp
    exact proper_bitConst _

theorem formed_placed (o : Certificate.Offsets) {p : Certificate.Place} (ty : Graph.Scalar)
    (hc : p.count ≤ 256) : Formed (placed o p ty false) := by
  refine ⟨fun q hq => ?_, fun q hq => ?_, by simpa [placed] using hc⟩
  · simp only [placed, Option.mem_def, Option.map_eq_some_iff] at hq
    obtain ⟨w, -, rfl⟩ := hq
    exact proper_whole o w ty false
  · simp only [placed, List.mem_map, List.mem_range] at hq
    obtain ⟨k, -, rfl⟩ := hq
    exact proper_column o _ false

/-- Faces of a fixed column are in normal form. They are its placement's, or sums over
its one-hot bits, each bit a cell and each value the two limbs of a number below 2²⁵⁶. -/
theorem formed_columnFaces (env : Env) (o : Certificate.Offsets) (c : ℕ) {ty : Graph.Scalar}
    (needWord needBits : Bool) (hty : scalarBits ty ≤ 256)
    (hcols : ∀ p ∈ env.body.columns, p.count ≤ 256)
    (hhots : ∀ h ∈ env.body.hots, ∀ v ∈ h.values, v.1 < 2 ^ 128 ∧ v.2 < 2 ^ 128) :
    Formed (columnFaces env o c ty needWord needBits) := by
  unfold columnFaces
  dsimp only
  cases hh : env.body.hots.find? (·.column == c) with
  | none =>
    cases hf : env.body.columns.find? (·.index == c) with
    | none => exact formed_none
    | some p => exact formed_placed o ty (hcols p (List.mem_of_find?_eq_some hf))
  | some h =>
    dsimp only
    split
    · have hmem := List.mem_of_find?_eq_some hh
      refine formed_faces (fun _ => proper_sum fun p hp => ?_) fun _ => ⟨fun p hp => ?_, ?_⟩
      · obtain ⟨⟨v, cell⟩, hvc, rfl⟩ := List.mem_map.mp hp
        obtain ⟨hv, hcell⟩ := List.of_mem_zip (List.mem_filter.mp hvc).1
        obtain ⟨⟨low, high⟩, hlh, rfl⟩ := List.mem_map.mp hv
        obtain ⟨j, -, rfl⟩ := List.mem_map.mp hcell
        obtain ⟨hl, hu⟩ := hhots h hmem (low, high) hlh
        exact (scale_eval (fun _ => 0) (lt_width_of_lt (limbs_lt hl hu) le_rfl)
          (proper_column o _ false)).2
      · obtain ⟨j, -, rfl⟩ := List.mem_map.mp hp
        refine proper_sum fun q hq => ?_
        obtain ⟨⟨v, cell⟩, hvc, rfl⟩ := List.mem_map.mp hq
        obtain ⟨-, hcell⟩ := List.of_mem_zip (List.mem_filter.mp hvc).1
        obtain ⟨i, -, rfl⟩ := List.mem_map.mp hcell
        exact proper_column o _ false
      · rw [List.length_map, List.length_range]
        exact hty
    · cases hf : env.body.columns.find? (·.index == c) with
      | none => exact formed_none
      | some p => exact formed_placed o ty (hcols p (List.mem_of_find?_eq_some hf))

theorem argWord_proper {env : Env} {pre : Array Faces} {a : Graph.Arg} {w : Poly}
    (h : argWord env pre a = .ok w) (hpre : ∀ f ∈ pre, Formed f)
    (hconst : ∀ (c : ℕ) (k : Graph.Constant), a = .const c → env.cx.consts[c]? = some k →
      coordinates k < 2 ^ 256) : Proper w.terms := by
  cases a with
  | node m =>
    simp only [argWord] at h
    split at h
    · rename_i f hf
      split at h
      · simp only [pure, Except.pure, Except.ok.injEq] at h
        subst h
        exact (hpre f (Array.mem_of_getElem? hf)).wordOf
      · cases h
    · cases h
  | const c =>
    simp only [argWord] at h
    split at h
    · rename_i k hk
      simp only [pure, Except.pure, Except.ok.injEq] at h
      subst h
      exact proper_const (hconst c k rfl hk) le_rfl
    · cases h

theorem argBit_proper {env : Env} {pre : Array Faces} {a : Graph.Arg} {j : ℕ} {b : Poly}
    (h : argBit env pre a j = .ok b) (hpre : ∀ f ∈ pre, Formed f) : Proper b.terms := by
  cases a with
  | node m =>
    simp only [argBit] at h
    split at h
    · rename_i b' hb
      simp only [pure, Except.pure, Except.ok.injEq] at h
      subst h
      obtain ⟨f, hf, hbj⟩ := Option.bind_eq_some_iff.mp hb
      obtain ⟨-, fb, -⟩ := hpre f (Array.mem_of_getElem? hf)
      exact fb _ (List.mem_of_getElem? hbj)
    · cases h
  | const c =>
    simp only [argBit] at h
    split at h
    · simp only [pure, Except.pure, Except.ok.injEq] at h
      subst h
      exact proper_bitConst _
    · cases h

/-- Faces of a gather, sums of its items' faces each times a one-hot cell, are in normal
form where the faces before it are and its constant items have coordinates below 2²⁵⁶. -/
theorem gatherFaces_formed {env : Env} {o : Certificate.Offsets} {faces : Array Faces} {m : ℕ}
    {node : Graph.Node} {nw nb : Bool} {out : Faces}
    (h : gatherFaces env o faces m node nw nb = .ok out)
    (hpre : ∀ f ∈ faces, Formed f) (hty : scalarBits node.ty ≤ 256)
    (hconst : ∀ (c : ℕ) (k : Graph.Constant), Graph.Arg.const c ∈ node.args.tail →
      env.cx.consts[c]? = some k → coordinates k < 2 ^ 256) : Formed out := by
  unfold gatherFaces at h
  simp only at h
  split at h
  · rename_i i elements hargs
    simp only [pure_bind] at h
    rw [hargs, List.tail_cons] at hconst
    split at h
    · rename_i first hfirst
      split at h
      · split at h
        · obtain ⟨picked, hpicked, h⟩ := bind_ok.mp h
          have hpick : ∀ x ∈ picked, Proper x.1.terms ∧ x.2 ∈ elements := by
            intro x hx
            obtain ⟨⟨⟨low, high⟩, k⟩, -, hf⟩ := mapM_ok_mem hpicked x hx
            simp only at hf
            split at hf
            · rename_i a ha
              simp only [pure, Except.pure, Except.ok.injEq] at hf
              subst hf
              split at ha
              · exact ⟨proper_column o _ false, List.mem_of_getElem? ha⟩
              · cases ha
            · cases hf
          have hfm : first ∈ elements := List.mem_of_mem_head? hfirst
          have hword : ∀ a ∈ elements, ∀ w, argWord env faces a = .ok w → Proper w.terms :=
            fun a ha w hw => argWord_proper hw hpre fun c k hc hk => hconst c k (hc ▸ ha) hk
          have hbitsOf : ∀ bs, (List.range (scalarBits node.ty)).mapM (fun j => do
              let f ← argBit env faces first j
              let terms ← picked.mapM fun (x : Poly × Graph.Arg) => do
                pure (x.1 * ((← argBit env faces x.2 j) + f))
              pure (Poly.sum (f :: terms))) = .ok bs →
              (∀ p ∈ bs, Proper p.terms) ∧ bs.length ≤ 256 := by
            intro bs hbs
            refine ⟨fun p hp => ?_, by rw [(mapM_ok_getElem hbs).1, List.length_range]; exact hty⟩
            obtain ⟨j, -, hj⟩ := mapM_ok_mem hbs p hp
            obtain ⟨f, hf, hj⟩ := bind_ok.mp hj
            obtain ⟨terms, hterms, hj⟩ := bind_ok.mp hj
            simp only [pure, Except.pure, Except.ok.injEq] at hj
            subst hj
            have pf := argBit_proper hf hpre
            refine proper_sum fun q hq => ?_
            rcases List.mem_cons.mp hq with rfl | hq
            · exact pf
            · obtain ⟨⟨on, a⟩, hx, hfx⟩ := mapM_ok_mem hterms q hq
              dsimp only at hfx
              obtain ⟨ba, hba, hfx⟩ := bind_ok.mp hfx
              simp only [pure, Except.pure, Except.ok.injEq] at hfx
              subst hfx
              exact proper_mul (hpick (on, a) hx).1 (proper_add (argBit_proper hba hpre) pf)
          split at h
          · obtain ⟨f, hf, h⟩ := bind_ok.mp h
            obtain ⟨terms, hterms, h⟩ := bind_ok.mp h
            have pf := hword first hfm f hf
            have hw : ∀ p ∈ some (Poly.sum (f :: terms)), Proper p.terms := fun p hp => by
              simp only [Option.mem_def, Option.some.injEq] at hp
              subst hp
              refine proper_sum fun q hq => ?_
              rcases List.mem_cons.mp hq with rfl | hq
              · exact pf
              · obtain ⟨⟨on, a⟩, hx, hfx⟩ := mapM_ok_mem hterms q hq
                dsimp only at hfx
                obtain ⟨wa, hwa, hfx⟩ := bind_ok.mp hfx
                simp only [pure, Except.pure, Except.ok.injEq] at hfx
                subst hfx
                obtain ⟨pon, ha⟩ := hpick (on, a) hx
                exact proper_mul pon (proper_add (hword a ha wa hwa) pf)
            split at h
            · obtain ⟨bs, hbs, h⟩ := bind_ok.mp h
              simp only [pure, Except.pure, Except.ok.injEq] at h
              subst h
              obtain ⟨hp, hl⟩ := hbitsOf bs hbs
              exact ⟨hw, hp, hl⟩
            · simp only [pure, Except.pure, Except.ok.injEq] at h
              subst h
              exact ⟨hw, (fun p hp => by cases hp), Nat.zero_le _⟩
          · split at h
            · obtain ⟨bs, hbs, h⟩ := bind_ok.mp h
              simp only [pure, Except.pure, Except.ok.injEq] at h
              subst h
              obtain ⟨hp, hl⟩ := hbitsOf bs hbs
              exact ⟨(fun p hp => by cases hp), hp, hl⟩
            · simp only [pure, Except.pure, Except.ok.injEq] at h
              subst h
              exact formed_none
        · cases h
      · cases h
    · cases h
  · cases h

theorem formed_getD {pre : Array Faces} (hpre : ∀ f ∈ pre, Formed f) (i : ℕ) :
    Formed (pre.getD i default) := by
  rw [Array.getD_eq_getD_getElem?]
  cases h : pre[i]? with
  | none => exact formed_none
  | some f => exact hpre f (Array.mem_of_getElem? h)

/-- Faces that an entry reads of its operands are in normal form where the faces before them
are, a constant's by G's typing and a static integer's by the width its entry reads it at. -/
theorem operandFaces_formed {env : Env} {pre : Array Faces} {op : Graph.Op} {ty : Graph.Scalar}
    {inputs : List Input} {e : Entry} {args : List Graph.Arg}
    (hen : entryOf op ty inputs = some e) (hin : args.mapM (inputOf env.cx) = some inputs)
    (hpre : ∀ f ∈ pre, Formed f)
    (hconsts : ∀ k ∈ env.cx.consts,
      (∃ n, k = .int n) ∨ (Graph.Value.ofConstant k).isSome = true) :
    ∀ f ∈ operandFaces env pre e args, Formed f := by
  obtain ⟨-, -, hwid, harith, hint, -, -⟩ := entryOf_shape hen
  intro f hf
  simp only [operandFaces, List.mem_map] at hf
  obtain ⟨⟨a, k⟩, hak, rfl⟩ := hf
  have hk := List.mem_zipIdx_iff_getElem?.mp hak
  rw [List.getElem?_take] at hk
  split at hk
  · rename_i hko
    obtain ⟨i, hi, hai⟩ := mapM_getElem? hin k a hk
    cases a with
    | node m => exact formed_getD hpre _
    | const c =>
      dsimp only
      cases hc : env.cx.consts[c]? with
      | none => exact formed_none
      | some kc =>
        have hsc : ∀ sc, i.scalar = some sc → scalarBits sc ≤ 256 := fun sc hsc =>
          arith_bits_le (harith i (List.mem_of_getElem? hi) sc hsc)
        cases kc with
        | int n =>
          simp only [inputOf, hc, Option.map_some, Option.some.injEq] at hai
          subst hai
          exact formed_ofConst (lt_of_lt_of_le (hint k n hko hi)
            (Nat.pow_le_pow_right (by norm_num) (hwid k))) (hwid k)
        | bool b => exact formed_ofConst (by cases b <;> norm_num) (by norm_num)
        | word w v =>
          simp only [inputOf, hc, Option.map_some, Option.some.injEq] at hai
          subst hai
          have hw : w ≤ 256 := hsc (.word w) rfl
          rcases hconsts _ (Array.mem_of_getElem? hc) with ⟨n, hn⟩ | hsome
          · cases hn
          · exact formed_ofConst (ofConstant_lt hsome fun w' v' h => by cases h; exact hw) hw
        | field t v =>
          simp only [inputOf, hc, Option.map_some, Option.some.injEq] at hai
          subst hai
          rcases hconsts _ (Array.mem_of_getElem? hc) with ⟨n, hn⟩ | hsome
          · cases hn
          · exact formed_ofConst (ofConstant_lt hsome fun w' v' h => by cases h)
              (hsc (.field t) rfl)
  · cases hk

theorem ownFaces_formed {env : Env} (hfaces : ∀ p ∈ env.body.faces, p.count ≤ 256)
    {o : Certificate.Offsets} {m : ℕ} {ty : Graph.Scalar} {f : Faces}
    (h : ownFaces env o m ty = some f) : Formed f := by
  unfold ownFaces at h
  obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.mp h
  exact formed_placed o ty (hfaces p (List.mem_of_find?_eq_some hp))

theorem formed_own {env : Env} (hfaces : ∀ p ∈ env.body.faces, p.count ≤ 256)
    (o : Certificate.Offsets) (m : ℕ) (ty : Graph.Scalar) {f : Faces} (hf : Formed f) :
    Formed ((ownFaces env o m ty).getD f) := by
  cases h : ownFaces env o m ty with
  | none => exact hf
  | some g => exact ownFaces_formed hfaces h

/-- On a table whose faces rest on `Shaped`, the faces `nodeFaces` builds for
one node are in normal form where the faces of the nodes before it are. -/
theorem nodeFaces_formed {env : Env} (hs : Shaped env) {o : Certificate.Offsets} {cap : ℕ}
    {pre : Array Faces} {node : Graph.Node} {k : ℕ} {face : Faces} {entry : Option Lowered}
    (h : nodeFaces env o cap pre node k = .ok (face, entry)) (hnode : node ∈ env.table.nodes)
    (hpre : ∀ f ∈ pre, Formed f) : Formed face := by
  have hty := hs.types node hnode
  have hbits := arith_bits_le hty
  have hown : ∀ {f : Faces}, Formed f →
      Formed ((ownFaces env o (env.base.nodes + k) node.ty).getD f) := fun hf =>
    formed_own hs.faces o _ _ hf
  by_cases hlow : (∃ name, node.op = .prim name) ∨ node.op = .select
  · cases hna : asserted env (env.base.nodes + k) with
    | false =>
      obtain ⟨inputs, e, s, hin, hen, hops, -, -, -, -, hcells, -, hface, -⟩ :=
        nodeFaces_lowered h hlow hna
      obtain ⟨hw, hr, -, -, -, hwiden, hslice⟩ := entryOf_shape hen
      obtain ⟨hlen, hprop, -⟩ := cellsFor_spec hcells fun w hw => by
        obtain ⟨f, hf, rfl⟩ := Option.map_eq_some_iff.mp hw
        exact (ownFaces_formed hs.faces hf).wordOf
      rw [hface]
      refine hown (lower_formed ?_ hprop hlen hw hr hwiden hslice)
      rw [hops]
      exact operandFaces_formed hen hin hpre hs.consts
    | true =>
      unfold nodeFaces at h
      rcases hlow with ⟨name, hn⟩ | hn <;>
        simp only [hn, hna, Env.faceAt_eq, Bool.or_true, ↓reduceIte, pure, Except.pure,
          Except.ok.injEq, Prod.mk.injEq] at h <;>
        rw [← h.1] <;>
        exact hown formed_none
  · unfold nodeFaces at h
    cases hop : node.op with
    | column c =>
      simp only [hop, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
      rw [← h.1]
      exact formed_columnFaces env o c _ _ hbits hs.columns hs.hots
    | gather =>
      simp only [hop, Env.faceAt_eq] at h
      obtain ⟨_, -, h⟩ := bind_ok.mp h
      obtain ⟨out, hout, h⟩ := bind_ok.mp h
      simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
      rw [← h.1]
      exact hown (gatherFaces_formed hout hpre hbits fun c kc hc hk =>
        readsAs_const (hs.gathers node hnode hop _ hc) hty hk)
    | commit =>
      simp only [hop, Env.faceAt_eq] at h
      split at h
      · rename_i a ha
        obtain ⟨w, hw, h⟩ := bind_ok.mp h
        simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
        rw [← h.1]
        have pw : Proper w.terms := argWord_proper hw hpre fun c kc hc hk => by
          subst hc
          exact readsAs_const (hs.commits node hnode hop _ (List.mem_of_mem_head? ha)) hty hk
        refine hown ⟨fun p hp => ?_, (fun p hp => by cases hp), Nat.zero_le _⟩
        simp only [Option.mem_def, Option.some.injEq] at hp
        exact hp ▸ pw
      · cases h
    | prim name => exact absurd (.inl ⟨name, hop⟩) hlow
    | select => exact absurd (.inr hop) hlow
    | _ =>
      simp only [hop, Env.faceAt_eq, Bool.false_or, Bool.not_false, Bool.true_or, ↓reduceIte,
        pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
      rw [← h.1]
      exact hown formed_none

/-- Every face the node pass builds is in normal form, whatever trace is read. Each node's faces
are built on those of the nodes before it (`nodeFaces_formed`) and read through the arena. -/
theorem nodePass_formed {env : Env} (hs : Shaped env) {o : Certificate.Offsets} {ar : Arena}
    {faces : Array Faces} {entries : Array (Option Lowered)}
    (h : nodePass env o ar = .ok (faces, entries)) : ∀ f ∈ faces, Formed f := by
  obtain ⟨hfs, hes, hsteps⟩ := nodePass_steps h
  have key : ∀ (i : ℕ) (f : Faces), faces[i]? = some f → Formed f := by
    intro i
    induction i using Nat.strong_induction_on with
    | _ i ih =>
      intro f hf
      obtain ⟨hi, rfl⟩ := Array.getElem?_eq_some_iff.mp hf
      obtain ⟨face, hnf, hview⟩ := hsteps i hi (by omega) (by omega)
      rw [hview]
      refine (nodeFaces_formed hs hnf (List.getElem_mem _) fun g hg => ?_).through ar
      obtain ⟨j, hg⟩ := Array.mem_iff_getElem?.mp hg
      rw [Array.getElem?_extract] at hg
      split at hg
      · rename_i hj
        have hle := Nat.min_le_left i faces.size
        rw [Nat.zero_add] at hg
        exact ih j (by omega) g hg
      · cases hg
  intro f hf
  obtain ⟨i, hi⟩ := Array.mem_iff_getElem?.mp hf
  exact key i f hi

end Nodes

end Heka.Sound
