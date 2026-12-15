-- SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
-- SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
-- SPDX-License-Identifier: MIT OR Apache-2.0

module

public import Heka.Prim.Quotient
public import Heka.Sound.Lower.Mul

/-!
# Quotients, on a row

The node step of `quot`, `rem` and `mod` of two words needs the trace to hold the quotient and the
remainder G's run computes. The lowering commits the quotient `q` and the remainder `r` as bit
cells, the cells of q·y's `schoolbook_mul`, the carries of q·y + r, the borrows of r − y and the
zero test of `y`. `Heka.Prim.Quotient` proves that their holds pin `q` and `r` to the quotient and
the remainder (`QuotientHolds`, `quotient_cells`).

Read on a row, `lower`'s holds give each part of `QuotientHolds`. The product comes through
`product_spec`, with its high half packed at zero. The chains come through `defineChain_roots`,
`eval_topChain` and `eval_chainWord`, and the zero test comes as `=` reads it. The bridge assumes
that the quotient's and the remainder's cells read as bits, as cells of `Bit` columns do, and
`exists_bitvec` gathers them into words.
-/

@[expose] public section

namespace Heka.Sound

open Statement Hekate Heka.Check

variable (v : ℕ → GF256)

/-- Values that are each the face of a bit, at every place below `n`, are the bit faces of one
word. -/
theorem exists_bitvec {n : ℕ} {f : ℕ → GF256} (h : ∀ k, k < n → ∃ b, f k = bit b) :
    ∃ w : BitVec n, ∀ k, k < n → f k = bit (w.getLsbD k) := by
  induction n with
  | zero => exact ⟨0, fun k hk => absurd hk (Nat.not_lt_zero k)⟩
  | succ n ih =>
    obtain ⟨w, hw⟩ := ih fun k hk => h k (by omega)
    obtain ⟨b, hb⟩ := h n (by omega)
    refine ⟨BitVec.cons b w, fun k hk => ?_⟩
    rw [BitVec.getLsbD_cons]
    by_cases hkn : k = n
    · subst hkn
      simp [hb]
    · simp only [hkn, ↓reduceIte]
      exact hw k (by omega)

/-- A list cut from the cells at `start`: its entry `k` is the cells' entry `start + k`. -/
theorem getD_take_drop (cells : List Poly) {start m k : ℕ} (hk : k < m) :
    ((cells.drop start).take m).getD k 0 = cells.getD (start + k) 0 := by
  simp [List.getD_eq_getElem?_getD, hk, List.getElem?_drop]

/-- `lower`'s `quotient`: the quotient's and the remainder's cells first, then q·y's `product` on
the cells after them, its packed high half, the chain of q·y + r with its top carry and its word
against `x`, the chain of r − y, the zero test of `y`, and the two roots that close the
division. -/
theorem lower_quotient_eq (e : Entry) (s : Site) {remainder : Bool}
    (he : e.lowering = .quotient remainder) :
    lower e s =
      { holds := (product (s.cells.take e.width) (s.op 1).bits (s.cells.drop (2 * e.width))).1 ++
          [Check.pack ((product (s.cells.take e.width) (s.op 1).bits
            (s.cells.drop (2 * e.width))).2.1.drop e.width)] ++
          defineChain ((product (s.cells.take e.width) (s.op 1).bits
              (s.cells.drop (2 * e.width))).2.1.take e.width)
            ((s.cells.drop e.width).take e.width)
            ((product (s.cells.take e.width) (s.op 1).bits
              (s.cells.drop (2 * e.width))).2.2.take (e.width - 1)) false ++
          [topChain ((product (s.cells.take e.width) (s.op 1).bits
                (s.cells.drop (2 * e.width))).2.1.take e.width)
              ((s.cells.drop e.width).take e.width)
              ((product (s.cells.take e.width) (s.op 1).bits
                (s.cells.drop (2 * e.width))).2.2.take (e.width - 1)) false,
            chainWord [Check.pack ((product (s.cells.take e.width) (s.op 1).bits
                (s.cells.drop (2 * e.width))).2.1.take e.width),
              Check.pack ((s.cells.drop e.width).take e.width), (s.op 0).wordOf]
              ((product (s.cells.take e.width) (s.op 1).bits
                (s.cells.drop (2 * e.width))).2.2.take (e.width - 1))] ++
          defineChain ((s.cells.drop e.width).take e.width) (s.op 1).bits
            (((product (s.cells.take e.width) (s.op 1).bits
              (s.cells.drop (2 * e.width))).2.2.drop (e.width - 1)).take (e.width - 1)) true ++
          (zeroTest (s.op 1).wordOf ((product (s.cells.take e.width) (s.op 1).bits
            (s.cells.drop (2 * e.width))).2.2.drop (2 * (e.width - 1))) e.width).1 ++
          [(1 + (zeroTest (s.op 1).wordOf ((product (s.cells.take e.width) (s.op 1).bits
                (s.cells.drop (2 * e.width))).2.2.drop (2 * (e.width - 1))) e.width).2) *
              (1 + topChain ((s.cells.drop e.width).take e.width) (s.op 1).bits
                (((product (s.cells.take e.width) (s.op 1).bits
                  (s.cells.drop (2 * e.width))).2.2.drop (e.width - 1)).take (e.width - 1)) true),
            (zeroTest (s.op 1).wordOf ((product (s.cells.take e.width) (s.op 1).bits
                (s.cells.drop (2 * e.width))).2.2.drop (2 * (e.width - 1))) e.width).2 *
              (Check.pack (s.cells.take e.width) + Poly.const (mask e.width))]
        checks := []
        out := s.give (if remainder then (s.cells.drop e.width).take e.width
          else s.cells.take e.width) } := by
  simp only [lower, he]

/-- `quot`, `rem` and `mod` of two words (`quotient`): where the holds vanish on a row, the
operands' faces hold `x` and `y`, and the quotient's and the remainder's cells read as bits, the
result's faces hold the quotient, or the remainder for `rem` and `mod`. -/
theorem lower_quotient {e : Entry} {s : Site} {remainder : Bool}
    (he : e.lowering = .quotient remainder) {n : ℕ} (hn : n ≤ 64) (hn0 : 0 < n)
    (hw : e.width = n) {x y : BitVec n} (hx : Hold v (s.op 0) (.word n x))
    (rx : (s.op 0).word.isSome ∨ (s.op 0).bits.length = n) (hy : Hold v (s.op 1) (.word n y))
    (ly : (s.op 1).bits.length = n)
    (lc : 2 * n + (n + ((List.range (n - 2)).map (n + · + 2)).sum +
      ((List.range (n - 1)).map (n + · + 2)).sum + 2 * n) + 2 * (n - 1) +
        (if 1 < n then 2 else 0) ≤ s.cells.length)
    (pcs : ∀ p ∈ s.cells, Proper p.terms)
    (hbits : ∀ k, k < 2 * n → ∃ b, eval v (s.cells.getD k 0) = bit b)
    (holds : ∀ p ∈ (lower e s).holds, eval v p = 0) :
    Hold v (lower e s).out (.word n (if remainder then rem x y else quot x y)) := by
  have h256 : n ≤ 256 := by omega
  rw [lower_quotient_eq e s he, hw] at holds ⊢
  simp only [List.forall_mem_append, List.forall_mem_cons, List.not_mem_nil, false_implies,
    implies_true, and_true] at holds
  obtain ⟨⟨⟨⟨⟨⟨hP, hH⟩, hD⟩, hT, hCW⟩, hB⟩, hZt⟩, hE1, hE2⟩ := holds
  set Q := s.cells.take n with hQ
  set R := (s.cells.drop n).take n with hR
  set Y := (s.op 1).bits
  have hQk : ∀ k, k < n → Q.getD k 0 = s.cells.getD k 0 := fun k hk => by
    simp [hQ, List.getD_eq_getElem?_getD, hk]
  have hRk : ∀ k, k < n → R.getD k 0 = s.cells.getD (n + k) 0 := fun k hk =>
    getD_take_drop s.cells hk
  obtain ⟨q, hq⟩ := exists_bitvec (n := n) (f := fun k => eval v (Q.getD k 0)) fun k hk => by
    rw [hQk k hk]; exact hbits k (by omega)
  obtain ⟨r, hr⟩ := exists_bitvec (n := n) (f := fun k => eval v (R.getD k 0)) fun k hk => by
    rw [hRk k hk]; exact hbits (n + k) (by omega)
  have pQs : ∀ p ∈ Q, Proper p.terms := fun p hp => pcs p (List.mem_of_mem_take hp)
  have pRs : ∀ p ∈ R, Proper p.terms := fun p hp =>
    pcs p (List.mem_of_mem_drop (List.mem_of_mem_take hp))
  have pYs : ∀ p ∈ Y, Proper p.terms := hy.2.1
  have lQ : Q.length = n := by rw [hQ, List.length_take]; omega
  have lR : R.length = n := by rw [hR, List.length_take, List.length_drop]; omega
  have hQb : ∀ k, k < n → eval v (Q.getD k 0) = bit (q.getLsbD k) ∧ Proper (Q.getD k 0).terms :=
    fun k hk => ⟨hq k hk, proper_getD pQs k⟩
  have hYb : ∀ k, k < n → eval v (Y.getD k 0) = bit (y.getLsbD k) ∧ Proper (Y.getD k 0).terms :=
    fun k hk => bitD_of_ready v hy ly hk
  obtain ⟨lf, mem_full, ⟨pp0, sums, carries, hSH⟩, hrest⟩ :=
    product_spec v (cells := s.cells.drop (2 * n)) lQ ly (by rw [List.length_drop]; omega)
      (fun p hp => pcs p (List.mem_of_mem_drop hp)) hQb hYb hP
  set pr := product Q Y (s.cells.drop (2 * n))
  set full := pr.2.1
  set rest := pr.2.2
  set C := rest.take (n - 1) with hC
  set W := (rest.drop (n - 1)).take (n - 1) with hW
  set Z := rest.drop (2 * (n - 1)) with hZ
  set zt := zeroTest (s.op 1).wordOf Z n with hzt
  have pFs : ∀ p ∈ full, Proper p.terms := fun p hp => pcs p (List.mem_of_mem_drop (mem_full p hp))
  have mem_rest : ∀ q ∈ rest, q ∈ s.cells := fun q hq => by
    rw [hrest] at hq
    exact List.mem_of_mem_drop (List.mem_of_mem_drop hq)
  have lrest : 2 * (n - 1) + (if 1 < n then 2 else 0) ≤ rest.length := by
    rw [hrest, List.length_drop, List.length_drop]; omega
  have pCs : ∀ p ∈ C, Proper p.terms := fun p hp => pcs p (mem_rest p (List.mem_of_mem_take hp))
  have pWs : ∀ p ∈ W, Proper p.terms := fun p hp =>
    pcs p (mem_rest p (List.mem_of_mem_drop (List.mem_of_mem_take hp)))
  have pZ : ∀ k, Proper (Z.getD k 0).terms :=
    proper_getD fun p hp => pcs p (mem_rest p (List.mem_of_mem_drop hp))
  have lC : C.length = n - 1 := by rw [hC, List.length_take]; omega
  have lW : W.length = n - 1 := by rw [hW, List.length_take, List.length_drop]; omega
  set productF : ℕ → GF256 := fun k => eval v (full.getD k 0) with hproductF
  have hlow : ∀ k, k < n → eval v ((full.take n).getD k 0) = productF k := fun k hk => by
    simp [hproductF, List.getD_eq_getElem?_getD, hk]
  have pLow : ∀ p ∈ full.take n, Proper p.terms := fun p hp => pFs p (List.mem_of_mem_take hp)
  have pHigh : ∀ p ∈ full.drop n, Proper p.terms := fun p hp => pFs p (List.mem_of_mem_drop hp)
  obtain ⟨ey, py⟩ := word_of_ready v hy h256 hn0 (.inr ly)
  obtain ⟨ex, px⟩ := word_of_ready v hx h256 hn0 rx
  have hmask : mask n = (BitVec.allOnes n).toNat := by
    simp [mask, BitVec.toNat_allOnes, show n < 128 by omega]
  have hmaskw : mask n < 2 ^ Coords.width GF256 := by
    rw [hmask, ← toNat_word h256]
    exact Coords.toNat_lt _
  have epLow : eval v (Check.pack (full.take n)) = Statement.pack n productF := by
    rw [(eval_pack v (full.take n) (by rw [List.length_take]; omega) pLow).1,
      List.length_take, lf, show min n (2 * n) = n by omega]
    exact pack_congr fun k hk => hlow k hk
  have epHigh : eval v (Check.pack (full.drop n)) =
      Statement.pack n (fun k => productF (n + k)) := by
    rw [(eval_pack v (full.drop n) (by rw [List.length_drop, lf]; omega) pHigh).1,
      List.length_drop, lf, show 2 * n - n = n by omega]
    refine pack_congr fun k _ => ?_
    simp [hproductF, List.getD_eq_getElem?_getD]
  have epR : eval v (Check.pack R) = Statement.pack n (fun k => bit (r.getLsbD k)) := by
    rw [(eval_pack v R (by omega) pRs).1, lR]
    exact pack_congr fun k hk => hr k hk
  have epQ : eval v (Check.pack Q) = Statement.pack n (fun k => bit (q.getLsbD k)) := by
    rw [(eval_pack v Q (by omega) pQs).1, lQ]
    exact pack_congr fun k hk => hq k hk
  have hzero : eval v zt.2 = zeroBit n (word y) (eval v (Z.getD 1 0)) ∧ Proper zt.2.terms := by
    rw [hzt]
    unfold zeroTest zeroBit
    by_cases h1 : n = 1
    · subst h1
      simp only [beq_self_eq_true, ↓reduceIte, lt_irrefl]
      obtain ⟨e₁, p₁⟩ := add_eval v (eval_one v).2 py
      exact ⟨by rw [e₁, (eval_one v).1, ey], p₁⟩
    · have hne : (n == 1) = false := by simp [h1]
      simp only [hne, Bool.false_eq_true, ↓reduceIte, show 1 < n by omega]
      exact ⟨trivial, pZ 1⟩
  have hQH : QuotientHolds x y q r pp0 sums carries productF (fun k => eval v (C.getD k 0))
      (fun k => eval v (W.getD k 0)) (eval v (Z.getD 0 0)) (eval v (Z.getD 1 0)) := by
    refine ⟨hSH, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rwa [epHigh] at hH
    · intro k hk
      have h₀ := defineChain_roots v pLow pRs pCs hD (k := k) (by omega)
      simp only [Bool.false_eq_true, ↓reduceIte] at h₀
      rwa [hlow k (by omega), hr k (by omega)] at h₀
    · obtain ⟨et, _⟩ := eval_topChain v (borrow := false) lR lC pLow pRs pCs
      rw [et] at hT
      simp only [Bool.false_eq_true, ↓reduceIte] at hT
      rwa [hlow (n - 1) (by omega), hr (n - 1) (by omega)] at hT
    · obtain ⟨ew, _⟩ := eval_chainWord v
        (words := [Check.pack (full.take n), Check.pack R, (s.op 0).wordOf])
        (by simp [(eval_pack v (full.take n) (by rw [List.length_take]; omega) pLow).2,
          (eval_pack v R (by omega) pRs).2, px]) pCs (by omega)
      rw [ew, lC] at hCW
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
        ← add_assoc, epLow, epR, ex] at hCW
      exact hCW
    · intro k hk
      have h₀ := defineChain_roots v pRs pYs pWs hB (k := k) (by omega)
      simp only [↓reduceIte] at h₀
      rwa [hr k (by omega), (hYb k (by omega)).1] at h₀
    · intro h1
      have hne : (n == 1) = false := by simp; omega
      obtain ⟨e₁, p₁⟩ := mul_eval v py (pZ 0)
      obtain ⟨e₂, p₂⟩ := add_eval v p₁ (eval_one v).2
      obtain ⟨e₃, _⟩ := add_eval v p₂ (pZ 1)
      obtain ⟨e₄, _⟩ := mul_eval v py (pZ 1)
      obtain ⟨e₅, _⟩ := mul_eval v (pZ 0) (pZ 1)
      have htests : zt.1 = [(s.op 1).wordOf * Z.getD 0 0 + 1 + Z.getD 1 0,
          (s.op 1).wordOf * Z.getD 1 0, Z.getD 0 0 * Z.getD 1 0] := by
        rw [hzt]
        simp [zeroTest, hne]
      rw [htests] at hZt
      simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
        at hZt
      obtain ⟨h₁, h₂, h₃⟩ := hZt
      rw [e₃, e₂, e₁, (eval_one v).1, ey] at h₁
      rw [e₄, ey] at h₂
      rw [e₅] at h₃
      exact ⟨h₁, h₂, h₃⟩
    · obtain ⟨et, pt⟩ := eval_topChain v (borrow := true) ly lW pRs pYs pWs
      obtain ⟨e₁, p₁⟩ := add_eval v (eval_one v).2 hzero.2
      obtain ⟨e₂, p₂⟩ := add_eval v (eval_one v).2 pt
      obtain ⟨e₃, _⟩ := mul_eval v p₁ p₂
      rw [e₃, e₁, e₂, (eval_one v).1, hzero.1, et] at hE1
      simp only [↓reduceIte] at hE1
      rwa [hr (n - 1) (by omega), (hYb (n - 1) (by omega)).1] at hE1
    · obtain ⟨ec, pc⟩ := const_eval v hmaskw
      obtain ⟨e₁, p₁⟩ := add_eval v (eval_pack v Q (by omega) pQs).2 pc
      obtain ⟨e₂, _⟩ := mul_eval v hzero.2 p₁
      rw [e₂, e₁, epQ, ec, hzero.1] at hE2
      have hall : coef (mask n) = word (BitVec.allOnes n) := by rw [hmask]; rfl
      rwa [hall] at hE2
  obtain ⟨hqeq, hreq, -⟩ :=
    (quotient_cells hn0 h256 x y q r pp0 sums carries productF _ _ _ _).mp hQH
  cases remainder with
  | true =>
    simp only [↓reduceIte]
    apply hold_give v h256 lR
    intro k hk
    rw [← hreq]
    have hk' := hr k (by omega)
    have pk := proper_getD pRs k
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some] at hk' pk
    exact ⟨hk', pk⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    apply hold_give v h256 lQ
    intro k hk
    rw [← hqeq]
    have hk' := hq k (by omega)
    have pk := proper_getD pQs k
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some] at hk' pk
    exact ⟨hk', pk⟩

section QuotientBy

/-- `quotient_by`'s copy of the quotient's cells `q` shifted onto the divisor's bit `place`: `q`
at k − place in position `k` below `n`, zero below `place`. -/
def shiftedCells (n : ℕ) (q : List Poly) (place : ℕ) : List Poly :=
  (List.range n).map fun k => if place ≤ k then q.getD (k - place) 0 else 0

/-- `quotient_by`'s step at a set bit of the divisor above the lowest: the carries of the running
product plus the shifted copy and its top carry, the digits of the sum, and the cells after the
carries. -/
def byStep (n : ℕ) (q : List Poly) (st : List Poly × List Poly × List Poly) (place : ℕ) :
    List Poly × List Poly × List Poly :=
  match st with
  | (holds, prod, rest) =>
    let term := shiftedCells n q place
    let carries := rest.take (n - 1)
    (holds ++ defineChain prod term carries false ++ [topChain prod term carries false],
      digits (some prod) term carries, rest.drop (n - 1))

/-- `quotient_by`'s fold over the divisor's set bits above the lowest, from the packed top bits
of `q` that the copy shifted onto the highest set bit would drop and the copy shifted onto the
lowest set bit. -/
def byFold (n d : ℕ) (cells : List Poly) : List Poly × List Poly × List Poly :=
  (((List.range (Nat.log2 d + 1)).filter d.testBit).drop 1).foldl (byStep n (cells.take n))
    ([Check.pack ((cells.take n).drop (n - Nat.log2 d))],
      shiftedCells n (cells.take n) (((List.range (Nat.log2 d + 1)).filter d.testBit).headD 0),
      cells.drop (2 * n))

/-- `lower`'s `quotient_by` for a nonzero divisor `d`: the quotient's and the remainder's cells
first, the fold of the product q·d, the chain of q·d + r with its top carry and its word against
`x`, the chain of r − d against `d`'s bits, and one plus its top borrow. -/
theorem lower_quotient_by_eq (e : Entry) (s : Site) {remainder : Bool} {d : ℕ}
    (he : e.lowering = .quotientBy remainder d) (hd0 : d ≠ 0) :
    lower e s =
      { holds := (byFold e.width d s.cells).1 ++
          defineChain (byFold e.width d s.cells).2.1 ((s.cells.drop e.width).take e.width)
            ((byFold e.width d s.cells).2.2.take (e.width - 1)) false ++
          [topChain (byFold e.width d s.cells).2.1 ((s.cells.drop e.width).take e.width)
              ((byFold e.width d s.cells).2.2.take (e.width - 1)) false,
            chainWord [Check.pack (byFold e.width d s.cells).2.1,
                Check.pack ((s.cells.drop e.width).take e.width), (s.op 0).wordOf]
              ((byFold e.width d s.cells).2.2.take (e.width - 1))] ++
          defineChain ((s.cells.drop e.width).take e.width)
            ((List.range e.width).map fun k => Poly.const (if d.testBit k then 1 else 0))
            ((byFold e.width d s.cells).2.2.drop (e.width - 1)) true ++
          [1 + topChain ((s.cells.drop e.width).take e.width)
            ((List.range e.width).map fun k => Poly.const (if d.testBit k then 1 else 0))
            ((byFold e.width d s.cells).2.2.drop (e.width - 1)) true]
        checks := []
        out := s.give (if remainder then (s.cells.drop e.width).take e.width
          else s.cells.take e.width) } := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd0
  simp only [lower, he]
  rfl

/-- `quotient_by`'s step at a set bit of the divisor: the copy shifted onto the lowest set bit,
then `byStep` at each later one. -/
def bySet (n : ℕ) (q : List Poly) (st : List Poly × Option (List Poly) × List Poly)
    (place : ℕ) : List Poly × Option (List Poly) × List Poly :=
  match st.2.1 with
  | none => (st.1, some (shiftedCells n q place), st.2.2)
  | some prod =>
    ((byStep n q (st.1, prod, st.2.2) place).1, some (byStep n q (st.1, prod, st.2.2) place).2.1,
      (byStep n q (st.1, prod, st.2.2) place).2.2)

/-- `quotient_by`'s fold before the divisor's bit `p`: its holds, its running product, none
below the lowest set bit, and the cells left. -/
def byAt (n d : ℕ) (cells : List Poly) (p : ℕ) : List Poly × Option (List Poly) × List Poly :=
  (List.range p).foldl
    (fun st place => if d.testBit place then bySet n (cells.take n) st place else st)
    ([Check.pack ((cells.take n).drop (n - Nat.log2 d))], none, cells.drop (2 * n))

theorem byAt_succ (n d : ℕ) (cells : List Poly) (p : ℕ) :
    byAt n d cells (p + 1) =
      if d.testBit p then bySet n (cells.take n) (byAt n d cells p) p else byAt n d cells p := by
  simp only [byAt, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]

/-- Past the divisor's highest set bit, the fold before each bit is `byFold`, its running product
present. -/
theorem byAt_top (n : ℕ) {d : ℕ} (cells : List Poly) (hd0 : d ≠ 0) :
    byAt n d cells (Nat.log2 d + 1) =
      ((byFold n d cells).1, some (byFold n d cells).2.1, (byFold n d cells).2.2) := by
  have hstep : ∀ (ps : List ℕ) (H P R : List Poly),
      ps.foldl (bySet n (cells.take n)) (H, some P, R) =
        ((ps.foldl (byStep n (cells.take n)) (H, P, R)).1,
          some (ps.foldl (byStep n (cells.take n)) (H, P, R)).2.1,
          (ps.foldl (byStep n (cells.take n)) (H, P, R)).2.2) := by
    intro ps
    induction ps with
    | nil => intro H P R; rfl
    | cons p ps ih => intro H P R; exact ih _ _ _
  have hmem : Nat.log2 d ∈ (List.range (Nat.log2 d + 1)).filter d.testBit :=
    List.mem_filter.mpr ⟨List.mem_range.mpr (Nat.lt_succ_self _), Nat.testBit_log2 hd0⟩
  obtain ⟨p₀, ps, hps⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_mem hmem)
  unfold byAt byFold
  rw [← List.foldl_filter, hps]
  exact hstep ps _ _ _

/-- Before the divisor's bit `p`, the running product is missing exactly where no bit below `p`
is set, and the cells left follow one run of `n - 1` for each set bit past the lowest. -/
theorem byAt_rest (n d : ℕ) (cells : List Poly) (p : ℕ) :
    ((byAt n d cells p).2.1 = none ↔ ((List.range p).filter d.testBit).length = 0) ∧
      (byAt n d cells p).2.2 =
        (cells.drop (2 * n)).drop ((((List.range p).filter d.testBit).length - 1) * (n - 1)) := by
  induction p with
  | zero => simp [byAt]
  | succ p ih =>
    rw [byAt_succ, List.range_succ, List.filter_append, List.length_append]
    cases hb : d.testBit p with
    | false => simpa [hb] using ih
    | true =>
      simp only [↓reduceIte, List.filter_cons, hb, List.filter_nil, List.length_singleton]
      cases hP : (byAt n d cells p).2.1 with
      | none =>
        have h0 := ih.1.mp hP
        simp [bySet, hP, h0, ih.2]
      | some prod =>
        have h0 : ((List.range p).filter d.testBit).length ≠ 0 := fun h => by
          rw [ih.1.mpr h] at hP
          cases hP
        obtain ⟨c, hc⟩ := Nat.exists_eq_succ_of_ne_zero h0
        refine ⟨by simp [bySet, hP], ?_⟩
        simp only [bySet, hP, byStep]
        rw [ih.2, hc]
        simp only [List.drop_drop, Nat.succ_eq_add_one, Nat.add_sub_cancel]
        congr 1
        ring

theorem byAt_holds_mono (n d : ℕ) (cells : List Poly) {p p' : ℕ} (h : p ≤ p') :
    ∀ x ∈ (byAt n d cells p).1, x ∈ (byAt n d cells p').1 := by
  induction h with
  | refl => exact fun x hx => hx
  | step _ ih =>
    intro x hx
    have hx' := ih x hx
    rw [byAt_succ]
    split
    · simp only [bySet]
      split
      · exact hx'
      · simp [byStep, hx']
    · exact hx'

/-- At a set bit `p` of the divisor above the lowest, the fold's holds take the chain of the
running product plus the copy shifted onto `p`, over the next `n - 1` cells. -/
theorem byAt_stage (n d : ℕ) (cells : List Poly) {p : ℕ} (hb : d.testBit p = true)
    {prod : List Poly} (hP : (byAt n d cells p).2.1 = some prod) :
    (∀ x ∈ defineChain prod (shiftedCells n (cells.take n) p)
        ((byAt n d cells p).2.2.take (n - 1)) false, x ∈ (byAt n d cells (p + 1)).1) ∧
      topChain prod (shiftedCells n (cells.take n) p) ((byAt n d cells p).2.2.take (n - 1))
        false ∈ (byAt n d cells (p + 1)).1 := by
  rw [byAt_succ, ite_eq_left hb]
  simp only [bySet, hP, byStep]
  exact ⟨fun x hx => by simp [hx], by simp⟩

theorem length_shiftedCells (n : ℕ) (q : List Poly) (place : ℕ) :
    (shiftedCells n q place).length = n := by
  simp [shiftedCells]

theorem getD_shiftedCells (n : ℕ) (q : List Poly) (place : ℕ) {k : ℕ} (hk : k < n) :
    (shiftedCells n q place).getD k 0 = if place ≤ k then q.getD (k - place) 0 else 0 := by
  simp [shiftedCells, List.getD_eq_getElem?_getD, hk]

theorem proper_shiftedCells {n : ℕ} {q : List Poly} (pq : ∀ p ∈ q, Proper p.terms)
    (place : ℕ) : ∀ p ∈ shiftedCells n q place, Proper p.terms := by
  intro p hp
  simp only [shiftedCells, List.mem_map, List.mem_range] at hp
  obtain ⟨k, _, rfl⟩ := hp
  split
  · exact proper_getD pq _
  · exact fun _ h => by cases h

theorem getD_digits (prod term carries : List Poly) {k : ℕ} (hk : k < term.length) :
    (digits (some prod) term carries).getD k 0 =
      digit (prod.getD k 0 + term.getD k 0) (chainIn (carries.getD · 0) k) := by
  have hl : k < (digits (some prod) term carries).length := by simpa [digits] using hk
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl, Option.getD_some,
    List.getD_eq_getElem?_getD (l := term), List.getElem?_eq_getElem hk, Option.getD_some]
  simp only [digits, List.getElem_map, List.getElem_zipIdx, Option.map_some, Option.getD_some,
    zero_add]

theorem eval_shiftedCells {n : ℕ} {q : List Poly} {qb : BitVec n}
    (hq : ∀ k, k < n → eval v (q.getD k 0) = bit (qb.getLsbD k)) (place : ℕ) {k : ℕ}
    (hk : k < n) :
    eval v ((shiftedCells n q place).getD k 0) =
      shifted (fun k => bit (qb.getLsbD k)) place k := by
  rw [getD_shiftedCells n q place hk, shifted]
  split
  · exact hq _ (by omega)
  · exact (eval_zero v).1

/-- Before the divisor's bit `p`, the fold's running product, read on a row where the quotient's
cells are `q`'s bits, is `byProduct`'s over the carries the fold reads at each bit: `n` cells in
normal form, each the product's value at its place. -/
theorem byAt_prod {n d : ℕ} {cells : List Poly} {q : BitVec n}
    (pcs : ∀ p ∈ cells, Proper p.terms)
    (hq : ∀ k, k < n → eval v ((cells.take n).getD k 0) = bit (q.getLsbD k)) (p : ℕ) :
    Option.Rel (fun prod acc => prod.length = n ∧ (∀ x ∈ prod, Proper x.terms) ∧
        ∀ k, k < n → eval v (prod.getD k 0) = acc k)
      (byAt n d cells p).2.1
      (byProduct d (fun k => bit (q.getLsbD k))
        (fun p k => eval v (((byAt n d cells p).2.2.take (n - 1)).getD k 0)) p) := by
  have pq : ∀ x ∈ cells.take n, Proper x.terms := fun x hx => pcs x (List.mem_of_mem_take hx)
  induction p with
  | zero => exact .none
  | succ p ih =>
    have pc : ∀ x ∈ (byAt n d cells p).2.2.take (n - 1), Proper x.terms := fun x hx => by
      rw [(byAt_rest n d cells p).2] at hx
      exact pcs x (List.mem_of_mem_drop (List.mem_of_mem_drop (List.mem_of_mem_take hx)))
    rw [byAt_succ]
    simp only [byProduct]
    cases hb : d.testBit p with
    | false => simpa only [Bool.false_eq_true, ↓reduceIte] using ih
    | true =>
      simp only [↓reduceIte]
      rcases hP : (byAt n d cells p).2.1 with _ | prod <;>
        rcases hA : byProduct d (fun k => bit (q.getLsbD k))
          (fun p k => eval v (((byAt n d cells p).2.2.take (n - 1)).getD k 0)) p with _ | acc <;>
        rw [hP, hA] at ih <;> cases ih
      · simp only [bySet, hP]
        exact .some ⟨length_shiftedCells n _ p, proper_shiftedCells pq p,
          fun k hk => eval_shiftedCells v hq p hk⟩
      · rename_i hrel
        obtain ⟨_, pp, ep⟩ := hrel
        have pS := proper_shiftedCells (n := n) pq p
        have lS := length_shiftedCells n (cells.take n) p
        simp only [bySet, hP, byStep]
        refine .some ⟨by simp [digits, lS], fun x hx => ?_, fun k hk => ?_⟩
        · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hx
          have hk' : k < n := by simpa [digits, lS] using hk
          have hd := getD_digits prod (shiftedCells n (cells.take n) p)
            ((byAt n d cells p).2.2.take (n - 1)) (k := k) (by rw [lS]; exact hk')
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some] at hd
          rw [hd]
          obtain ⟨_, ps⟩ := add_eval v (proper_getD pp k) (proper_getD pS k)
          exact (eval_digit v _ ps (proper_chainIn (proper_getD pc) k)).2
        · rw [getD_digits _ _ _ (by rw [lS]; exact hk)]
          obtain ⟨es, ps⟩ := add_eval v (proper_getD pp k) (proper_getD pS k)
          obtain ⟨ed, _⟩ := eval_digit v _ ps (proper_chainIn (proper_getD pc) k)
          rw [ed, es, ep k hk, eval_shiftedCells v hq p hk, map_chainIn]

/-- `quotient_by`'s fold, read on a row where its holds vanish and the quotient's cells are `q`'s
bits: the packed top bits of `q` vanish, every stage of the product holds over the carries the
fold reads, the final running product is `n` cells in normal form whose values are `byFinal`'s,
and the cells left are two runs of `n - 1`. -/
theorem byFold_spec {n d : ℕ} (hn : n ≤ 64) (hd0 : d ≠ 0) (hd : d < 2 ^ n) {cells : List Poly}
    (lc : cells.length = 2 * n + (popcount d + 1) * (n - 1))
    (pcs : ∀ p ∈ cells, Proper p.terms) {q : BitVec n}
    (hq : ∀ k, k < n → eval v ((cells.take n).getD k 0) = bit (q.getLsbD k))
    (h : ∀ p ∈ (byFold n d cells).1, eval v p = 0) :
    ∃ stages : ℕ → ℕ → GF256,
      pack (Nat.log 2 d) (fun j => bit (q.getLsbD (n - Nat.log 2 d + j))) = 0 ∧
      (∀ p, p ≤ Nat.log 2 d → ByStage n d (fun k => bit (q.getLsbD k)) stages p) ∧
      (byFold n d cells).2.1.length = n ∧ (∀ p ∈ (byFold n d cells).2.1, Proper p.terms) ∧
      (∀ k, k < n → eval v ((byFold n d cells).2.1.getD k 0) =
        byFinal d (fun k => bit (q.getLsbD k)) stages k) ∧
      (byFold n d cells).2.2.length = 2 * (n - 1) ∧
      ∀ p ∈ (byFold n d cells).2.2, p ∈ cells := by
  have hlog : Nat.log2 d = Nat.log 2 d := Nat.log2_eq_log_two
  have hhn : Nat.log2 d < n := (Nat.log2_lt hd0).mpr hd
  have htop := byAt_top n cells hd0
  have hmem : Nat.log2 d ∈ (List.range (Nat.log2 d + 1)).filter d.testBit :=
    List.mem_filter.mpr ⟨List.mem_range.mpr (Nat.lt_succ_self _), Nat.testBit_log2 hd0⟩
  have hcount : ((List.range (Nat.log2 d + 1)).filter d.testBit).length = popcount d := by
    have h64 : List.range 64 = List.range (Nat.log2 d + 1) ++
        (List.range (64 - (Nat.log2 d + 1))).map (Nat.log2 d + 1 + ·) := by
      rw [← List.range_add]
      congr 1
      omega
    have hnil : ((List.range (64 - (Nat.log2 d + 1))).map (Nat.log2 d + 1 + ·)).filter
        d.testBit = [] := by
      rw [List.filter_eq_nil_iff]
      intro a ha
      simp only [List.mem_map, List.mem_range] at ha
      obtain ⟨i, _, rfl⟩ := ha
      rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le Nat.lt_log2_self
        (Nat.pow_le_pow_right (by norm_num) (by omega)))]
      simp
    rw [popcount, h64, List.filter_append, hnil, List.append_nil]
  have hpop : 1 ≤ popcount d := hcount ▸ List.length_pos_of_mem hmem
  have hpop2 : (popcount d + 1) * (n - 1) = (popcount d - 1) * (n - 1) + 2 * (n - 1) := by
    obtain ⟨c, hc⟩ := Nat.exists_eq_add_of_le hpop
    rw [hc, Nat.add_sub_cancel_left]
    ring
  have hrestlen : ∀ p, p ≤ Nat.log2 d + 1 → 2 * (n - 1) ≤ (byAt n d cells p).2.2.length := by
    intro p hp
    have hc : ((List.range p).filter d.testBit).length ≤ popcount d :=
      hcount ▸ ((List.range_sublist.mpr hp).filter _).length_le
    have hle : (((List.range p).filter d.testBit).length - 1) * (n - 1) ≤
        (popcount d - 1) * (n - 1) := Nat.mul_le_mul_right _ (by omega)
    rw [(byAt_rest n d cells p).2, List.length_drop, List.length_drop, lc]
    omega
  have hmemR : ∀ p, ∀ x ∈ (byAt n d cells p).2.2, x ∈ cells := fun p x hx => by
    rw [(byAt_rest n d cells p).2] at hx
    exact List.mem_of_mem_drop (List.mem_of_mem_drop hx)
  have pq : ∀ x ∈ cells.take n, Proper x.terms := fun x hx => pcs x (List.mem_of_mem_take hx)
  have hH : ∀ p, p ≤ Nat.log2 d + 1 → ∀ x ∈ (byAt n d cells p).1, eval v x = 0 :=
    fun p hp x hx => by
      have hx' := byAt_holds_mono n d cells hp x hx
      rw [htop] at hx'
      exact h x hx'
  have hfin := byAt_prod v (d := d) pcs hq (Nat.log2 d + 1)
  rw [htop] at hfin
  rcases hA : byProduct d (fun k => bit (q.getLsbD k))
    (fun p k => eval v (((byAt n d cells p).2.2.take (n - 1)).getD k 0))
    (Nat.log2 d + 1) with _ | acc <;> rw [hA] at hfin <;> cases hfin
  rename_i hrel
  obtain ⟨lF, pF, eF⟩ := hrel
  refine ⟨fun p k => eval v (((byAt n d cells p).2.2.take (n - 1)).getD k 0), ?_, ?_, lF, pF,
    fun k hk => ?_, ?_, fun x hx => hmemR (Nat.log2 d + 1) x (by rw [htop]; exact hx)⟩
  · have h0 := hH 0 (Nat.zero_le _) (Check.pack ((cells.take n).drop (n - Nat.log2 d)))
      (by simp [byAt])
    have hlen : ((cells.take n).drop (n - Nat.log2 d)).length = Nat.log2 d := by
      rw [List.length_drop, List.length_take]
      omega
    rw [(eval_pack v _ (by omega) fun x hx => pq x (List.mem_of_mem_drop hx)).1, hlen] at h0
    rw [← hlog]
    refine Eq.trans (pack_congr fun j hj => ?_) h0
    rw [List.getD_eq_getElem?_getD, List.getElem?_drop, ← List.getD_eq_getElem?_getD,
      hq _ (by omega)]
  · intro p hp acc' hb hacc
    have hp' : p + 1 ≤ Nat.log2 d + 1 := by omega
    have hrel := byAt_prod v (d := d) pcs hq p
    rcases hP : (byAt n d cells p).2.1 with _ | prod <;> rw [hP, hacc] at hrel <;> cases hrel
    rename_i hr
    obtain ⟨_, pp, ep⟩ := hr
    obtain ⟨hD, hT⟩ := byAt_stage n d cells hb hP
    have hlenR := hrestlen p (by omega)
    have lC : ((byAt n d cells p).2.2.take (n - 1)).length = n - 1 := by
      rw [List.length_take]
      omega
    have pC : ∀ x ∈ (byAt n d cells p).2.2.take (n - 1), Proper x.terms := fun x hx =>
      pcs x (hmemR p x (List.mem_of_mem_take hx))
    have pS := proper_shiftedCells (n := n) pq p
    have lS := length_shiftedCells n (cells.take n) p
    refine ⟨fun k hk => ?_, ?_⟩
    · have h₀ := defineChain_roots v pp pS pC (fun x hx => hH (p + 1) hp' x (hD x hx)) (k := k)
        (by omega)
      simp only [Bool.false_eq_true, ↓reduceIte] at h₀
      rwa [ep k (by omega), eval_shiftedCells v hq p (by omega)] at h₀
    · obtain ⟨et, _⟩ := eval_topChain v (borrow := false) lS lC pp pS pC
      have h₀ := hH (p + 1) hp' _ hT
      rw [et] at h₀
      simp only [Bool.false_eq_true, ↓reduceIte] at h₀
      rwa [ep (n - 1) (by omega), eval_shiftedCells v hq p (by omega)] at h₀
  · rw [eF k hk, byFinal, ← hlog, hA, Option.getD_some]
  · have hr := (byAt_rest n d cells (Nat.log2 d + 1)).2
    simp only [htop, hcount] at hr
    rw [hr, List.length_drop, List.length_drop, lc]
    omega

/-- `quot`, `rem` and `mod` of a word by a nonzero constant `d` that fits the width
(`quotient_by`): where the holds vanish on a row, the dividend's faces hold `x`, and the
quotient's and the remainder's cells read as bits, the result's faces hold the quotient, or the
remainder for `rem` and `mod`. -/
theorem lower_quotient_by {e : Entry} {s : Site} {remainder : Bool} {d : ℕ}
    (he : e.lowering = .quotientBy remainder d) (hd0 : d ≠ 0) {n : ℕ} (hn : n ≤ 64)
    (hn0 : 0 < n) (hw : e.width = n) (hd : d < 2 ^ n) {x : BitVec n}
    (hx : Hold v (s.op 0) (.word n x)) (rx : (s.op 0).word.isSome ∨ (s.op 0).bits.length = n)
    (lc : s.cells.length = 2 * n + (popcount d + 1) * (n - 1))
    (pcs : ∀ p ∈ s.cells, Proper p.terms)
    (hbits : ∀ k, k < 2 * n → ∃ b, eval v (s.cells.getD k 0) = bit b)
    (holds : ∀ p ∈ (lower e s).holds, eval v p = 0) :
    Hold v (lower e s).out
      (.word n (if remainder then rem x (BitVec.ofNat n d) else quot x (BitVec.ofNat n d))) := by
  have h256 : n ≤ 256 := by omega
  rw [lower_quotient_by_eq e s he hd0, hw] at holds ⊢
  simp only [List.forall_mem_append, List.forall_mem_cons, List.not_mem_nil, false_implies,
    implies_true, and_true] at holds
  obtain ⟨⟨⟨⟨hF, hD⟩, hT, hCW⟩, hB⟩, hE⟩ := holds
  set Q := s.cells.take n with hQ
  set R := (s.cells.drop n).take n with hR
  have hQk : ∀ k, k < n → Q.getD k 0 = s.cells.getD k 0 := fun k hk => by
    simp [hQ, List.getD_eq_getElem?_getD, hk]
  have hRk : ∀ k, k < n → R.getD k 0 = s.cells.getD (n + k) 0 := fun k hk =>
    getD_take_drop s.cells hk
  obtain ⟨q, hq⟩ := exists_bitvec (n := n) (f := fun k => eval v (Q.getD k 0)) fun k hk => by
    rw [hQk k hk]; exact hbits k (by omega)
  obtain ⟨r, hr⟩ := exists_bitvec (n := n) (f := fun k => eval v (R.getD k 0)) fun k hk => by
    rw [hRk k hk]; exact hbits (n + k) (by omega)
  have pQs : ∀ p ∈ Q, Proper p.terms := fun p hp => pcs p (List.mem_of_mem_take hp)
  have pRs : ∀ p ∈ R, Proper p.terms := fun p hp =>
    pcs p (List.mem_of_mem_drop (List.mem_of_mem_take hp))
  have lQ : Q.length = n := by rw [hQ, List.length_take]; omega
  have lR : R.length = n := by rw [hR, List.length_take, List.length_drop]; omega
  obtain ⟨stages, htop, hstages, lF, pF, eF, lrest, memRest⟩ :=
    byFold_spec v hn hd0 hd lc pcs hq hF
  set P := (byFold n d s.cells).2.1
  set rest := (byFold n d s.cells).2.2
  set C := rest.take (n - 1) with hC
  set B := rest.drop (n - 1) with hB'
  set bound := (List.range n).map fun k => Poly.const (if d.testBit k then 1 else 0) with hbound
  have lC : C.length = n - 1 := by rw [hC, List.length_take]; omega
  have lB : B.length = n - 1 := by rw [hB', List.length_drop]; omega
  have pCs : ∀ p ∈ C, Proper p.terms := fun p hp => pcs p (memRest p (List.mem_of_mem_take hp))
  have pBs : ∀ p ∈ B, Proper p.terms := fun p hp => pcs p (memRest p (List.mem_of_mem_drop hp))
  have lbound : bound.length = n := by simp [hbound]
  have ebound : ∀ k, k < n → eval v (bound.getD k 0) = bit (d.testBit k) ∧
      Proper (bound.getD k 0).terms := fun k hk => by
    have hc : (if d.testBit k then 1 else 0) < 2 ^ Coords.width GF256 := by
      split
      · exact one_lt_width
      · exact Nat.two_pow_pos _
    have hget : bound.getD k 0 = Poly.const (if d.testBit k then 1 else 0) := by
      simp [hbound, List.getD_eq_getElem?_getD, hk]
    obtain ⟨ec, pc⟩ := const_eval v hc
    rw [hget]
    refine ⟨?_, pc⟩
    rw [ec]
    cases d.testBit k <;> simp [coef_zero, coef_one, bit]
  have pbound : ∀ p ∈ bound, Proper p.terms := fun p hp => by
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hp
    have := (ebound k (lbound ▸ hk)).2
    rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some] at this
  obtain ⟨ex, px⟩ := word_of_ready v hx h256 hn0 rx
  have epP : eval v (Check.pack P) =
      Statement.pack n (byFinal d (fun k => bit (q.getLsbD k)) stages) := by
    rw [(eval_pack v P (by omega) pF).1, lF]
    exact pack_congr fun k hk => eF k hk
  have epR : eval v (Check.pack R) = Statement.pack n (fun k => bit (r.getLsbD k)) := by
    rw [(eval_pack v R (by omega) pRs).1, lR]
    exact pack_congr fun k hk => hr k hk
  have hQBH : QuotientByHolds d x q r stages (fun k => eval v (C.getD k 0))
      (fun k => eval v (B.getD k 0)) := by
    refine ⟨htop, hstages, ?_, ?_, ?_, ?_, ?_⟩
    · intro k hk
      have h₀ := defineChain_roots v pF pRs pCs hD (k := k) (by omega)
      simp only [Bool.false_eq_true, ↓reduceIte] at h₀
      rwa [eF k (by omega), hr k (by omega)] at h₀
    · obtain ⟨et, _⟩ := eval_topChain v (borrow := false) lR lC pF pRs pCs
      rw [et] at hT
      simp only [Bool.false_eq_true, ↓reduceIte] at hT
      rwa [eF (n - 1) (by omega), hr (n - 1) (by omega)] at hT
    · obtain ⟨ew, _⟩ := eval_chainWord v (words := [Check.pack P, Check.pack R, (s.op 0).wordOf])
        (by simp [(eval_pack v P (by omega) pF).2, (eval_pack v R (by omega) pRs).2, px]) pCs
        (by omega)
      rw [ew, lC] at hCW
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
        ← add_assoc, epP, epR, ex] at hCW
      exact hCW
    · intro k hk
      have h₀ := defineChain_roots v pRs pbound pBs hB (k := k) (by omega)
      simp only [↓reduceIte] at h₀
      rwa [hr k (by omega), (ebound k (by omega)).1] at h₀
    · obtain ⟨et, pt⟩ := eval_topChain v (borrow := true) lbound lB pRs pbound pBs
      obtain ⟨e₁, _⟩ := add_eval v (eval_one v).2 pt
      rw [e₁, (eval_one v).1, et] at hE
      simp only [↓reduceIte] at hE
      rwa [hr (n - 1) (by omega), (ebound (n - 1) (by omega)).1] at hE
  obtain ⟨hqeq, hreq, -⟩ := (quotient_by_cells hn0 h256 hd0 hd x q r stages _ _).mp hQBH
  cases remainder with
  | true =>
    simp only [↓reduceIte]
    apply hold_give v h256 lR
    intro k hk
    rw [← hreq]
    have hk' := hr k (by omega)
    have pk := proper_getD pRs k
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some] at hk' pk
    exact ⟨hk', pk⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    apply hold_give v h256 lQ
    intro k hk
    rw [← hqeq]
    have hk' := hq k (by omega)
    have pk := proper_getD pQs k
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some] at hk' pk
    exact ⟨hk', pk⟩

/-- `quot`, `rem` and `mod` of a word by the constant zero (`quotient_by`, no cell and no hold):
the dividend's faces for `rem` and `mod`, every bit one for `quot`. -/
theorem lower_quotient_by_zero {e : Entry} {s : Site} {remainder : Bool}
    (he : e.lowering = .quotientBy remainder 0) {n : ℕ} (hn : n ≤ 256) (hn0 : 0 < n)
    (hw : e.width = n) {x : BitVec n} (hx : Hold v (s.op 0) (.word n x))
    (rx : remainder = true → Ready (s.needWord, s.needBits) n (s.op 0)) :
    Hold v (lower e s).out (.word n (if remainder then rem x 0 else quot x 0)) := by
  simp only [lower, he, hw]
  cases remainder with
  | true =>
    have rx := rx rfl
    simp only [↓reduceIte, rem_zero]
    apply hold_word
    · intro p hp
      cases hnw : s.needWord with
      | false => simp [hnw] at hp
      | true =>
        simp only [hnw, ↓reduceIte, Option.mem_def, Option.some.injEq] at hp
        subst hp
        exact word_of_ready v hx hn hn0 (rx.2 hnw)
    · cases hnb : s.needBits with
      | false => exact .inl (by simp)
      | true =>
        have lx := rx.1 hnb
        simp only [↓reduceIte]
        exact .inr ⟨lx, fun k hk => bit_of_ready v hx hk⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    apply hold_give v hn (by simp)
    intro k hk
    have hk' : k < n := by simpa using hk
    rw [List.getElem_replicate, quot_zero_bits x hk']
    exact eval_one v

end QuotientBy

end Heka.Sound
