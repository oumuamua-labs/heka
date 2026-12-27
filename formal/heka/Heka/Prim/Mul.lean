-- SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
-- SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
-- SPDX-License-Identifier: MIT OR Apache-2.0

module

public import Heka.Prim.Chain

/-!
# Multiplication

The lowerings of `*` and `*%` commit cells the prover fills, and the theorems here show that their
holds leave the prover no choice. A product of two `n`-bit words is the sum of the partial products
yₛ·x shifted by `s`, and hkc adds them one stage at a time, each stage a carry chain whose digits
are cells. Two lowerings do this,
both in `eval::prim::chain`. Wrapping `*%` is `truncated`, which keeps the low `n` bits: `pp0`
holds y₀·x, stage `s` adds yₛ·x over positions `s` and up with a sum cell at each and a carry cell
below the top, and the last stage adds y_(n-1)·x₀ to the top position without a cell. Checked `*`
is `schoolbook`, which hands the operands to hekate's `int_arith::schoolbook_mul`, whose stage `j`
is an `add_carry_chain` of width `n + j + 1` adding y_j·x shifted by `j`, and then holds the
product's high half at zero.

The proof runs by induction over the stages, with core's `BitVec.mulRec`, the running sum of the
partial products (`mulAddend`), as the invariant. A stage is a carry chain from its first
position, into which no carry comes because the partial product has no bit below it
(`carry_mulAddend`), and its digits are cells too (`stage_cells`). Hence the holds pin every cell
to the honest prover's value (`truncated_cells`, `schoolbook_cells`). With those cells the faces
are the bits of `x * y` (`truncated_face`, `schoolbook_face`), and the high half vanishes exactly
where `*` is defined (`schoolbook_check`).

`schoolbook_mul` reads each stage's input as the result before it padded with zeros, and holds no
stage's top carry at zero. Both are sound only because each stage's result fits its width: x
times the low `j + 1` bits of `y` is below 2^(n+j+1) (`getLsbD_schoolbookRec_of_ge`), and stage
1 reads `pp0`, which is below 2ⁿ (`getLsbD_schoolbookRec_zero_of_ge`).
-/

@[expose] public section

namespace Heka

open Hekate Statement

section Words

variable {n : ℕ}

/-- The partial product stage `s` of `BitVec.mulRec` adds: `x` shifted by `s` where `y` has
bit `s`, and zero where it has not. -/
def mulAddend (x y : BitVec n) (s : ℕ) : BitVec n := if y.getLsbD s then x <<< s else 0

theorem mulRec_zero (x y : BitVec n) : BitVec.mulRec x y 0 = mulAddend x y 0 := rfl

theorem mulRec_succ (x y : BitVec n) (s : ℕ) :
    BitVec.mulRec x y (s + 1) = BitVec.mulRec x y s + mulAddend x y (s + 1) := rfl

theorem mul_eq_mulRec_pred (x y : BitVec n) (hn : 0 < n) :
    x * y = BitVec.mulRec x y (n - 1) := by
  rw [BitVec.mulRec_eq_mul_signExtend_setWidth, Nat.sub_add_cancel hn, BitVec.setWidth_eq,
    BitVec.setWidth_eq]

theorem getLsbD_mulAddend_of_lt (x y : BitVec n) {s k : ℕ} (hk : k < s) :
    (mulAddend x y s).getLsbD k = false := by
  unfold mulAddend
  cases y.getLsbD s <;> simp [BitVec.getLsbD_shiftLeft, hk]

theorem getLsbD_mulAddend (x y : BitVec n) {s p : ℕ} (h : s + p < n) :
    (mulAddend x y s).getLsbD (s + p) = (y.getLsbD s && x.getLsbD p) := by
  unfold mulAddend
  cases y.getLsbD s
  · simp
  · simp only [↓reduceIte]
    rw [BitVec.getLsbD_shiftLeft, decide_eq_true h, decide_eq_false (by omega : ¬s + p < s),
      Nat.add_sub_cancel_left]
    rfl

/-- No carry comes into position `s` of `a + b` when `b` has no bit below `s`. -/
theorem carry_eq_false_of_low_bits (a b : BitVec n) {s : ℕ}
    (hb : ∀ i, i < s → b.getLsbD i = false) : BitVec.carry s a b false = false := by
  induction s with
  | zero => exact BitVec.carry_zero
  | succ s ih =>
    rw [BitVec.carry_succ, ih (fun i hi => hb i (by omega)), hb s (by omega),
      Bool.atLeastTwo_false_right, Bool.and_false]

/-- Adding a word with no bit below `s` leaves every bit below `s`. -/
theorem getLsbD_add_of_low_bits (a b : BitVec n) {s k : ℕ}
    (hb : ∀ i, i < s → b.getLsbD i = false) (hk : k < s) :
    (a + b).getLsbD k = a.getLsbD k := by
  by_cases hkn : k < n
  · rw [BitVec.getLsbD_add hkn, hb k hk,
      carry_eq_false_of_low_bits a b (s := k) (fun i hi => hb i (by omega))]
    simp
  · rw [BitVec.getLsbD_of_ge (a + b) k (by omega), BitVec.getLsbD_of_ge a k (by omega)]

theorem carry_mulAddend (a x y : BitVec n) (s : ℕ) :
    BitVec.carry s a (mulAddend x y s) false = false :=
  carry_eq_false_of_low_bits a _ fun _ hi => getLsbD_mulAddend_of_lt x y hi

theorem getLsbD_mulRec_succ_of_lt (x y : BitVec n) {s k : ℕ} (hk : k < s + 1) :
    (BitVec.mulRec x y (s + 1)).getLsbD k = (BitVec.mulRec x y s).getLsbD k := by
  rw [mulRec_succ]
  exact getLsbD_add_of_low_bits _ _ (fun _ hi => getLsbD_mulAddend_of_lt x y hi) hk

/-- What stage `j` of `schoolbook_mul` has built: `x` times the low `j + 1` bits of `y`, at the
product's width. -/
def schoolbookRec (x y : BitVec n) (j : ℕ) : BitVec (2 * n) :=
  BitVec.mulRec (x.setWidth (2 * n)) (y.setWidth (2 * n)) j

theorem toNat_schoolbookRec (x y : BitVec n) {j : ℕ} (hj : j < n) :
    (schoolbookRec x y j).toNat = x.toNat * (y.toNat % 2 ^ (j + 1)) := by
  have hwide : ∀ {m v : ℕ}, m ≤ 2 * n → v < 2 ^ m → v < 2 ^ (2 * n) := fun hm hv =>
    lt_of_lt_of_le hv (Nat.pow_le_pow_right (by norm_num) hm)
  have hlow : y.toNat % 2 ^ (j + 1) < 2 ^ (j + 1) := Nat.mod_lt _ (Nat.two_pow_pos _)
  have hprod : x.toNat * (y.toNat % 2 ^ (j + 1)) < 2 ^ (n + (j + 1)) :=
    calc x.toNat * (y.toNat % 2 ^ (j + 1)) < 2 ^ n * 2 ^ (j + 1) :=
          Nat.mul_lt_mul_of_lt_of_lt x.isLt hlow
      _ = 2 ^ (n + (j + 1)) := (pow_add 2 n (j + 1)).symm
  unfold schoolbookRec
  rw [BitVec.mulRec_eq_mul_signExtend_setWidth]
  simp only [BitVec.toNat_mul, BitVec.toNat_setWidth]
  rw [Nat.mod_eq_of_lt (hwide (by omega) x.isLt), Nat.mod_eq_of_lt (hwide (by omega) y.isLt),
    Nat.mod_eq_of_lt (hwide (by omega) hlow), Nat.mod_eq_of_lt (hwide (by omega) hprod)]

theorem getLsbD_schoolbookRec_of_ge (x y : BitVec n) {j k : ℕ} (hj : j < n)
    (hk : n + j + 1 ≤ k) : (schoolbookRec x y j).getLsbD k = false := by
  rw [← BitVec.testBit_toNat, toNat_schoolbookRec x y hj]
  apply Nat.testBit_lt_two_pow
  calc x.toNat * (y.toNat % 2 ^ (j + 1)) < 2 ^ n * 2 ^ (j + 1) :=
        Nat.mul_lt_mul_of_lt_of_lt x.isLt (Nat.mod_lt _ (Nat.two_pow_pos _))
    _ = 2 ^ (n + j + 1) := by rw [← pow_add, Nat.add_assoc]
    _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk

/-- Stage 0 is y₀·x, below `2 ^ n`: `pp0` has no bit at `n` or above. -/
theorem getLsbD_schoolbookRec_zero_of_ge (x y : BitVec n) {k : ℕ} (hk : n ≤ k) :
    (schoolbookRec x y 0).getLsbD k = false := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact BitVec.getLsbD_of_ge _ k (by omega)
  rw [← BitVec.testBit_toNat, toNat_schoolbookRec x y hn]
  apply Nat.testBit_lt_two_pow
  calc x.toNat * (y.toNat % 2 ^ (0 + 1)) ≤ x.toNat * 1 :=
        Nat.mul_le_mul_left _ (by omega)
    _ < 2 ^ n := by rw [Nat.mul_one]; exact x.isLt
    _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk

theorem getLsbD_schoolbookRec_zero (x y : BitVec n) {k : ℕ} (hk : k < n) :
    (schoolbookRec x y 0).getLsbD k = (BitVec.mulRec x y 0).getLsbD k := by
  have hwide := getLsbD_mulAddend (x.setWidth (2 * n)) (y.setWidth (2 * n)) (s := 0) (p := k)
    (by omega)
  have hnarrow := getLsbD_mulAddend x y (s := 0) (p := k) (by omega)
  rw [Nat.zero_add] at hwide hnarrow
  unfold schoolbookRec
  rw [mulRec_zero, mulRec_zero, hwide, hnarrow, BitVec.getLsbD_setWidth, BitVec.getLsbD_setWidth,
    decide_eq_true (by omega : 0 < 2 * n), decide_eq_true (by omega : k < 2 * n), Bool.true_and,
    Bool.true_and]

theorem toNat_schoolbookRec_last (x y : BitVec n) (hn : 0 < n) :
    (schoolbookRec x y (n - 1)).toNat = x.toNat * y.toNat := by
  rw [toNat_schoolbookRec x y (by omega), Nat.sub_add_cancel hn, Nat.mod_eq_of_lt y.isLt]

end Words

section Stage

variable {F : Type*} [Field F] [CharP F 2] {n : ℕ}

/-- A stage: a carry chain over positions `lo` to `lo + m - 1` whose digits are cells, with a
carry cell at each of its first `mc` positions. Where the faces `A` and `B` hold the bits of `a`
and `b` and no carry comes into `lo`, its holds pin every digit to the bit of `a + b` and every
carry cell to the carry out of its position. -/
theorem stage_cells (a b : BitVec n) (A B s c : ℕ → F) {lo m mc : ℕ}
    (hm : m ≤ mc + 1) (hmc : mc ≤ m) (hn : lo + m ≤ n)
    (h0 : BitVec.carry lo a b false = false)
    (hA : ∀ k, k < m → A k = bit (a.getLsbD (lo + k)))
    (hB : ∀ k, k < m → B k = bit (b.getLsbD (lo + k))) :
    ((∀ k, k < m → s k + digit (A k + B k) (chainIn c k) = 0) ∧
        ∀ k, k < mc → c k + carryOut (A k) (B k) (chainIn c k) = 0) ↔
      ((∀ k, k < m → s k = bit ((a + b).getLsbD (lo + k))) ∧
        ∀ k, k < mc → c k = bit (BitVec.carry (lo + k + 1) a b false)) := by
  have hcarries : (∀ k, k < mc → c k + carryOut (A k) (B k) (chainIn c k) = 0) ↔
      ∀ k, k < mc → c k = bit (BitVec.carry (lo + k + 1) a b false) := by
    rw [← chain_carries a b c h0]
    constructor
    · intro h k hk
      rw [← hA k (by omega), ← hB k (by omega)]
      exact h k hk
    · intro h k hk
      rw [hA k (by omega), hB k (by omega)]
      exact h k hk
  rw [hcarries]
  have hdigit : ∀ k, k < m → (∀ j, j < mc → c j = bit (BitVec.carry (lo + j + 1) a b false)) →
      digit (A k + B k) (chainIn c k) = bit ((a + b).getLsbD (lo + k)) := by
    intro k hk hc
    rw [hA k hk, hB k hk]
    exact chain_digit a b c (by omega) h0 (fun j hj => hc j (by omega))
  constructor
  · rintro ⟨hs, hc⟩
    refine ⟨fun k hk => ?_, hc⟩
    have h := hs k hk
    rw [hdigit k hk hc] at h
    exact CharTwo.add_eq_zero.mp h
  · rintro ⟨hs, hc⟩
    refine ⟨fun k hk => ?_, hc⟩
    rw [hdigit k hk hc, hs k hk, CharTwo.add_self_eq_zero]

end Stage

section Truncated

variable {F : Type*} [Field F] {n : ℕ}

/-- The bit faces `truncated` holds after stage `s`: `pp0` after stage 0, and after stage `s`
its sums from position `s` up over the faces below. -/
def truncatedAcc (pp0 : ℕ → F) (sums : ℕ → ℕ → F) : ℕ → ℕ → F
  | 0, k => pp0 k
  | s + 1, k => if s + 1 ≤ k then sums (s + 1) (k - (s + 1)) else truncatedAcc pp0 sums s k

/-- The bit faces `truncated` gives: the faces after the last stage with cells, the top
position plus y_(n-1)·x₀. -/
def truncatedFace (x y : BitVec n) (pp0 : ℕ → F) (sums : ℕ → ℕ → F) (k : ℕ) : F :=
  if 2 ≤ n ∧ k + 1 = n then
    truncatedAcc pp0 sums (n - 2) k + bit (y.getLsbD (n - 1)) * bit (x.getLsbD 0)
  else truncatedAcc pp0 sums (n - 2) k

/-- `stage` of `truncated`, stage `s`: each sum cell plus the face below it, yₛ·x at its place
and the carry in; each carry cell below the top plus the atom of its position. -/
def TruncatedStage (x y : BitVec n) (pp0 : ℕ → F) (sums carries : ℕ → ℕ → F) (s : ℕ) : Prop :=
  (∀ p, p < n - s → sums s p +
      digit (truncatedAcc pp0 sums (s - 1) (s + p) + bit (y.getLsbD s) * bit (x.getLsbD p))
        (chainIn (carries s) p) = 0) ∧
    ∀ p, p < n - s - 1 → carries s p +
      carryOut (truncatedAcc pp0 sums (s - 1) (s + p)) (bit (y.getLsbD s) * bit (x.getLsbD p))
        (chainIn (carries s) p) = 0

/-- Every hold `truncated` puts: each `pp0` cell plus y₀·xₖ, then every stage with cells. -/
def TruncatedHolds (x y : BitVec n) (pp0 : ℕ → F) (sums carries : ℕ → ℕ → F) : Prop :=
  (∀ k, k < n → pp0 k + bit (y.getLsbD 0) * bit (x.getLsbD k) = 0) ∧
    ∀ s, 1 ≤ s → s + 1 < n → TruncatedStage x y pp0 sums carries s

/-- Stage `s`'s cells as an honest prover fills them: the bits of `mulRec x y s` from position
`s` up, and the carries of adding the stage's addend to `mulRec x y (s - 1)`. -/
def TruncatedStageHonest (x y : BitVec n) (sums carries : ℕ → ℕ → F) (s : ℕ) : Prop :=
  (∀ p, p < n - s → sums s p = bit ((BitVec.mulRec x y s).getLsbD (s + p))) ∧
    ∀ p, p < n - s - 1 → carries s p =
      bit (BitVec.carry (s + p + 1) (BitVec.mulRec x y (s - 1)) (mulAddend x y s) false)

/-- Every cell of `truncated` as an honest prover fills it. -/
def TruncatedHonest (x y : BitVec n) (pp0 : ℕ → F) (sums carries : ℕ → ℕ → F) : Prop :=
  (∀ k, k < n → pp0 k = bit ((BitVec.mulRec x y 0).getLsbD k)) ∧
    ∀ s, 1 ≤ s → s + 1 < n → TruncatedStageHonest x y sums carries s

theorem truncatedAcc_eq (x y : BitVec n) (pp0 : ℕ → F) (sums : ℕ → ℕ → F) {s k : ℕ}
    (hp : ∀ k, k < n → pp0 k = bit ((BitVec.mulRec x y 0).getLsbD k))
    (hs : ∀ t, 1 ≤ t → t ≤ s → ∀ p, p < n - t →
      sums t p = bit ((BitVec.mulRec x y t).getLsbD (t + p)))
    (hk : k < n) :
    truncatedAcc pp0 sums s k = bit ((BitVec.mulRec x y s).getLsbD k) := by
  induction s with
  | zero => exact hp k hk
  | succ s ih =>
    rw [truncatedAcc]
    split
    · rename_i hle
      rw [hs (s + 1) (by omega) le_rfl (k - (s + 1)) (by omega), Nat.add_sub_cancel' hle]
    · rw [ih (fun t ht hts => hs t ht (by omega)), getLsbD_mulRec_succ_of_lt x y (by omega)]

variable [CharP F 2]

theorem truncated_first (x y : BitVec n) (pp0 : ℕ → F) :
    (∀ k, k < n → pp0 k + bit (y.getLsbD 0) * bit (x.getLsbD k) = 0) ↔
      ∀ k, k < n → pp0 k = bit ((BitVec.mulRec x y 0).getLsbD k) := by
  have h : ∀ k, k < n →
      (bit (y.getLsbD 0) * bit (x.getLsbD k) : F) = bit ((BitVec.mulRec x y 0).getLsbD k) := by
    intro k hk
    have hbit := getLsbD_mulAddend x y (s := 0) (p := k) (by omega)
    rw [Nat.zero_add] at hbit
    rw [bit_mul, mulRec_zero, hbit]
  constructor
  · intro hh k hk
    rw [← h k hk]
    exact CharTwo.add_eq_zero.mp (hh k hk)
  · intro hh k hk
    rw [h k hk, hh k hk, CharTwo.add_self_eq_zero]

theorem truncated_stage (x y : BitVec n) (pp0 : ℕ → F) (sums carries : ℕ → ℕ → F) {s : ℕ}
    (hs1 : 1 ≤ s) (hsn : s + 1 < n)
    (hacc : ∀ k, k < n →
      truncatedAcc pp0 sums (s - 1) k = bit ((BitVec.mulRec x y (s - 1)).getLsbD k)) :
    TruncatedStage x y pp0 sums carries s ↔ TruncatedStageHonest x y sums carries s := by
  have hrec : BitVec.mulRec x y s = BitVec.mulRec x y (s - 1) + mulAddend x y s := by
    obtain ⟨t, rfl⟩ : ∃ t, s = t + 1 := ⟨s - 1, by omega⟩
    exact mulRec_succ x y t
  unfold TruncatedStage TruncatedStageHonest
  rw [hrec]
  exact stage_cells (BitVec.mulRec x y (s - 1)) (mulAddend x y s)
    (fun p => truncatedAcc pp0 sums (s - 1) (s + p))
    (fun p => bit (y.getLsbD s) * bit (x.getLsbD p)) (sums s) (carries s)
    (lo := s) (m := n - s) (mc := n - s - 1) (by omega) (by omega) (by omega)
    (carry_mulAddend _ x y s) (fun p hp => hacc (s + p) (by omega))
    (fun p hp => by rw [bit_mul, getLsbD_mulAddend x y (by omega)])

/-- `Mul` unchecked (`truncated`): the holds vanish exactly where every cell is the honest
prover's. -/
theorem truncated_cells (x y : BitVec n) (pp0 : ℕ → F) (sums carries : ℕ → ℕ → F) :
    TruncatedHolds x y pp0 sums carries ↔ TruncatedHonest x y pp0 sums carries := by
  unfold TruncatedHolds TruncatedHonest
  rw [truncated_first]
  constructor
  · rintro ⟨hp, hst⟩
    refine ⟨hp, fun s => ?_⟩
    induction s using Nat.strong_induction_on with
    | _ s ih =>
      intro hs1 hsn
      have hacc := fun k (hk : k < n) => truncatedAcc_eq x y pp0 sums (s := s - 1) hp
        (fun t ht hts => (ih t (by omega) ht (by omega)).1) hk
      exact (truncated_stage x y pp0 sums carries hs1 hsn hacc).mp (hst s hs1 hsn)
  · rintro ⟨hp, hst⟩
    refine ⟨hp, fun s hs1 hsn => ?_⟩
    have hacc := fun k (hk : k < n) => truncatedAcc_eq x y pp0 sums (s := s - 1) hp
      (fun t ht hts => (hst t ht (by omega)).1) hk
    exact (truncated_stage x y pp0 sums carries hs1 hsn hacc).mpr (hst s hs1 hsn)

/-- `Mul` unchecked (`truncated`): with the honest cells, the bit faces are those of `x * y`. -/
theorem truncated_face (x y : BitVec n) (pp0 : ℕ → F) (sums carries : ℕ → ℕ → F)
    (h : TruncatedHonest x y pp0 sums carries) {k : ℕ} (hk : k < n) :
    truncatedFace x y pp0 sums k = bit ((x * y).getLsbD k) := by
  obtain ⟨hp, hst⟩ := h
  have hacc : ∀ j, j < n →
      truncatedAcc pp0 sums (n - 2) j = bit ((BitVec.mulRec x y (n - 2)).getLsbD j) :=
    fun j hj => truncatedAcc_eq x y pp0 sums hp (fun t ht hts => (hst t ht (by omega)).1) hj
  rw [mul_eq_mulRec_pred x y (by omega)]
  unfold truncatedFace
  split
  · rename_i htop
    have hkn : k = n - 1 := by omega
    subst hkn
    have hrec : BitVec.mulRec x y (n - 1) = BitVec.mulRec x y (n - 2) + mulAddend x y (n - 1) := by
      obtain ⟨t, ht⟩ : ∃ t, n = t + 2 := ⟨n - 2, by omega⟩
      rw [show n - 1 = n - 2 + 1 by omega]
      exact mulRec_succ x y (n - 2)
    have hbit := getLsbD_mulAddend x y (s := n - 1) (p := 0) (by omega)
    rw [Nat.add_zero] at hbit
    rw [hacc (n - 1) hk, bit_mul, bit_add, hrec, BitVec.getLsbD_add hk, hbit,
      carry_mulAddend, Bool.xor_false]
  · rename_i hlow
    rw [hacc k hk]
    by_cases hn2 : 2 ≤ n
    · rw [show n - 1 = n - 2 + 1 by omega, getLsbD_mulRec_succ_of_lt x y (by omega)]
    · rw [show n - 1 = n - 2 by omega]

end Truncated

section Schoolbook

variable {F : Type*} [Field F]

/-- The faces stage `j` of `schoolbook_mul` reads as `a`: the result of stage `j - 1`, `pp0`
before stage 1, and zero past that result's width. -/
def schoolbookIn (n : ℕ) (pp0 : ℕ → F) (sums : ℕ → ℕ → F) (j k : ℕ) : F :=
  if j = 1 then (if k < n then pp0 k else 0) else if k < n + j then sums (j - 1) k else 0

/-- The faces stage `j` of `schoolbook_mul` reads as `b`: y_j·x_(k-j) where `x` has bit `k - j`,
and zero elsewhere. -/
def schoolbookAddend {n : ℕ} (x y : BitVec n) (j k : ℕ) : F :=
  if j ≤ k ∧ k - j < n then bit (y.getLsbD j) * bit (x.getLsbD (k - j)) else 0

/-- The cells stage `j` of `schoolbook_mul` writes: the product at the last stage, the stage's
sums before it. -/
def schoolbookOut (n : ℕ) (product : ℕ → F) (sums : ℕ → ℕ → F) (j k : ℕ) : F :=
  if j + 1 = n then product k else sums j k

/-- `int_arith::add_carry_chain` at stage `j` of `schoolbook_mul`, over its
width `n + j + 1`, as `int_arith::chain` writes it: each result cell plus
`a`, `b` and the carry in, and each carry cell plus the atom of its position. -/
def SchoolbookStage {n : ℕ} (x y : BitVec n) (pp0 : ℕ → F) (sums carries : ℕ → ℕ → F)
    (product : ℕ → F) (j : ℕ) : Prop :=
  (∀ k, k < n + j + 1 → schoolbookOut n product sums j k +
      digit (schoolbookIn n pp0 sums j k + schoolbookAddend x y j k)
        (chainIn (carries j) k) = 0) ∧
    ∀ k, k < n + j + 1 → carries j k +
      carryOut (schoolbookIn n pp0 sums j k) (schoolbookAddend x y j k)
        (chainIn (carries j) k) = 0

/-- Every hold `schoolbook_mul` puts: each `pp0` cell plus y₀·xₖ, at width 1 the product
against `pp0`, and above width 1 every stage. -/
def SchoolbookHolds {n : ℕ} (x y : BitVec n) (pp0 : ℕ → F) (sums carries : ℕ → ℕ → F)
    (product : ℕ → F) : Prop :=
  (∀ k, k < n → pp0 k + bit (y.getLsbD 0) * bit (x.getLsbD k) = 0) ∧
    (n = 1 → ∀ k, k < 2 * n → product k + (if k < n then pp0 k else 0) = 0) ∧
    ∀ j, 1 ≤ j → j < n → SchoolbookStage x y pp0 sums carries product j

/-- Every cell of `schoolbook_mul` as an honest prover fills it. -/
def SchoolbookHonest {n : ℕ} (x y : BitVec n) (pp0 : ℕ → F) (sums carries : ℕ → ℕ → F)
    (product : ℕ → F) : Prop :=
  (∀ k, k < n → pp0 k = bit ((BitVec.mulRec x y 0).getLsbD k)) ∧
    (n = 1 → ∀ k, k < 2 * n → product k = bit ((schoolbookRec x y 0).getLsbD k)) ∧
    ∀ j, 1 ≤ j → j < n →
      (∀ k, k < n + j + 1 →
        schoolbookOut n product sums j k = bit ((schoolbookRec x y j).getLsbD k)) ∧
      ∀ k, k < n + j + 1 → carries j k = bit (BitVec.carry (k + 1) (schoolbookRec x y (j - 1))
        (mulAddend (x.setWidth (2 * n)) (y.setWidth (2 * n)) j) false)

theorem schoolbookAddend_eq {n : ℕ} (x y : BitVec n) {j k : ℕ} (hj : j < n) (hk : k < 2 * n) :
    (schoolbookAddend x y j k : F) =
      bit ((mulAddend (x.setWidth (2 * n)) (y.setWidth (2 * n)) j).getLsbD k) := by
  have hy : (y.setWidth (2 * n)).getLsbD j = y.getLsbD j := by
    rw [BitVec.getLsbD_setWidth, decide_eq_true (by omega : j < 2 * n), Bool.true_and]
  unfold schoolbookAddend mulAddend
  rw [hy]
  cases y.getLsbD j
  · simp [bit]
  · simp only [↓reduceIte, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth,
      decide_eq_true hk, Bool.true_and]
    by_cases hjk : j ≤ k
    · by_cases hkj : k - j < n
      · simp [hjk, hkj, bit_mul, Nat.not_lt.mpr hjk, show k - j < 2 * n by omega]
      · simp [hjk, hkj, Nat.not_lt.mpr hjk, BitVec.getLsbD_of_ge x (k - j) (by omega), bit]
    · simp [hjk, Nat.lt_of_not_le hjk, bit]

theorem schoolbookIn_eq {n : ℕ} (x y : BitVec n) (pp0 : ℕ → F) (sums : ℕ → ℕ → F) {j k : ℕ}
    (hj1 : 1 ≤ j) (hjn : j < n)
    (hp : ∀ k, k < n → pp0 k = bit ((BitVec.mulRec x y 0).getLsbD k))
    (hs : 2 ≤ j → ∀ k, k < n + j →
      sums (j - 1) k = bit ((schoolbookRec x y (j - 1)).getLsbD k)) :
    schoolbookIn n pp0 sums j k = bit ((schoolbookRec x y (j - 1)).getLsbD k) := by
  unfold schoolbookIn
  by_cases h1 : j = 1
  · subst h1
    simp only [↓reduceIte]
    by_cases hk : k < n
    · simp only [hk, ↓reduceIte]
      rw [hp k hk, getLsbD_schoolbookRec_zero x y hk]
    · simp only [hk, ↓reduceIte]
      rw [getLsbD_schoolbookRec_zero_of_ge x y (by omega)]
      simp [bit]
  · simp only [h1, ↓reduceIte]
    by_cases hk : k < n + j
    · simp only [hk, ↓reduceIte]
      rw [hs (by omega) k hk]
    · simp only [hk, ↓reduceIte]
      rw [getLsbD_schoolbookRec_of_ge x y (by omega) (by omega)]
      simp [bit]

omit [Field F] in
theorem schoolbookOut_last {n : ℕ} (product : ℕ → F) (sums : ℕ → ℕ → F) {k : ℕ} (hn : 0 < n) :
    schoolbookOut n product sums (n - 1) k = product k := by
  simp [schoolbookOut, Nat.sub_add_cancel hn]

omit [Field F] in
theorem schoolbookOut_of_lt {n : ℕ} (product : ℕ → F) (sums : ℕ → ℕ → F) {j k : ℕ}
    (hj : j + 1 < n) : schoolbookOut n product sums j k = sums j k := by
  simp [schoolbookOut, show j + 1 ≠ n by omega]

theorem schoolbook_product {n : ℕ} (x y : BitVec n) (pp0 : ℕ → F) (sums carries : ℕ → ℕ → F)
    (product : ℕ → F) (h : SchoolbookHonest x y pp0 sums carries product) (hn : 0 < n) {k : ℕ}
    (hk : k < 2 * n) : product k = bit ((schoolbookRec x y (n - 1)).getLsbD k) := by
  obtain ⟨-, hone, hst⟩ := h
  by_cases h1 : n = 1
  · subst h1
    exact hone rfl k hk
  · have hstage := (hst (n - 1) (by omega) (by omega)).1 k (by omega)
    rwa [schoolbookOut_last product sums hn] at hstage

/-- `Mul` checked (`schoolbook`): with the honest cells, the low half of the product cells is
the bits of `x * y`. -/
theorem schoolbook_face {n : ℕ} (x y : BitVec n) (pp0 : ℕ → F) (sums carries : ℕ → ℕ → F)
    (product : ℕ → F) (h : SchoolbookHonest x y pp0 sums carries product) {k : ℕ}
    (hk : k < n) : product k = bit ((x * y).getLsbD k) := by
  rw [schoolbook_product x y pp0 sums carries product h (by omega) (by omega)]
  congr 1
  rw [← BitVec.testBit_toNat, ← BitVec.testBit_toNat, toNat_schoolbookRec_last x y (by omega),
    BitVec.toNat_mul, Nat.testBit_mod_two_pow, decide_eq_true hk, Bool.true_and]

/-- `Mul` checked (`schoolbook`): with the honest cells, the high half of the product cells
vanishes exactly where `*` is defined. -/
theorem schoolbook_check {n : ℕ} (x y : BitVec n) (pp0 : ℕ → F) (sums carries : ℕ → ℕ → F)
    (product : ℕ → F) (h : SchoolbookHonest x y pp0 sums carries product) :
    (∀ k, n ≤ k → k < 2 * n → product k = 0) ↔ mulChecked x y = some (x * y) := by
  have hbit : ∀ b : Bool, (bit b : F) = 0 ↔ b = false := fun b => by cases b <;> simp [bit]
  have hhigh : (∀ k, n ≤ k → k < 2 * n → product k = 0) ↔
      ∀ k, n ≤ k → k < 2 * n → (x.toNat * y.toNat).testBit k = false := by
    refine forall_congr' fun k => imp_congr_right fun hnk => imp_congr_right fun hk => ?_
    rw [schoolbook_product x y pp0 sums carries product h (by omega) hk, hbit,
      ← BitVec.testBit_toNat, toNat_schoolbookRec_last x y (by omega)]
  rw [hhigh]
  unfold mulChecked
  have hprod : x.toNat * y.toNat < 2 ^ (2 * n) := by
    rw [two_mul, pow_add]
    exact Nat.mul_lt_mul_of_lt_of_lt x.isLt y.isLt
  constructor
  · intro hz
    have hlt : x.toNat * y.toNat < 2 ^ n := Nat.lt_pow_two_of_testBit _ fun i hi => by
      by_cases hi2 : i < 2 * n
      · exact hz i hi hi2
      · exact Nat.testBit_lt_two_pow
          (lt_of_lt_of_le hprod (Nat.pow_le_pow_right (by norm_num) (by omega)))
    simp [hlt]
  · intro hsome k hnk _
    have hlt : x.toNat * y.toNat < 2 ^ n := by
      by_contra hge
      simp [hge] at hsome
    exact Nat.testBit_lt_two_pow
      (lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by norm_num) hnk))

variable [CharP F 2]

theorem schoolbook_single {n : ℕ} (x y : BitVec n) (pp0 product : ℕ → F)
    (hp : ∀ k, k < n → pp0 k = bit ((BitVec.mulRec x y 0).getLsbD k)) :
    (∀ k, k < 2 * n → product k + (if k < n then pp0 k else 0) = 0) ↔
      ∀ k, k < 2 * n → product k = bit ((schoolbookRec x y 0).getLsbD k) := by
  have hv : ∀ k, (if k < n then pp0 k else 0) = bit ((schoolbookRec x y 0).getLsbD k) := by
    intro k
    by_cases hk : k < n
    · simp only [hk, ↓reduceIte]
      rw [hp k hk, getLsbD_schoolbookRec_zero x y hk]
    · simp only [hk, ↓reduceIte]
      rw [getLsbD_schoolbookRec_zero_of_ge x y (by omega)]
      simp [bit]
  constructor
  · intro h k hk
    rw [← hv k]
    exact CharTwo.add_eq_zero.mp (h k hk)
  · intro h k hk
    rw [hv k, h k hk, CharTwo.add_self_eq_zero]

theorem schoolbook_stage {n : ℕ} (x y : BitVec n) (pp0 : ℕ → F) (sums carries : ℕ → ℕ → F)
    (product : ℕ → F) {j : ℕ} (hj1 : 1 ≤ j) (hjn : j < n)
    (hin : ∀ k, k < n + j + 1 →
      schoolbookIn n pp0 sums j k = bit ((schoolbookRec x y (j - 1)).getLsbD k)) :
    SchoolbookStage x y pp0 sums carries product j ↔
      (∀ k, k < n + j + 1 →
        schoolbookOut n product sums j k = bit ((schoolbookRec x y j).getLsbD k)) ∧
      ∀ k, k < n + j + 1 → carries j k = bit (BitVec.carry (k + 1) (schoolbookRec x y (j - 1))
        (mulAddend (x.setWidth (2 * n)) (y.setWidth (2 * n)) j) false) := by
  have hrec : schoolbookRec x y j =
      schoolbookRec x y (j - 1) + mulAddend (x.setWidth (2 * n)) (y.setWidth (2 * n)) j := by
    obtain ⟨t, rfl⟩ : ∃ t, j = t + 1 := ⟨j - 1, by omega⟩
    exact mulRec_succ _ _ t
  have h := stage_cells (schoolbookRec x y (j - 1))
    (mulAddend (x.setWidth (2 * n)) (y.setWidth (2 * n)) j)
    (fun k => schoolbookIn n pp0 sums j k) (fun k => schoolbookAddend x y j k)
    (fun k => schoolbookOut n product sums j k) (carries j)
    (lo := 0) (m := n + j + 1) (mc := n + j + 1) (by omega) le_rfl (by omega) BitVec.carry_zero
    (fun k hk => by rw [Nat.zero_add]; exact hin k hk)
    (fun k hk => by rw [Nat.zero_add]; exact schoolbookAddend_eq x y hjn (by omega))
  simp only [Nat.zero_add] at h
  rw [hrec]
  exact h

/-- `Mul` checked (`schoolbook`, through `schoolbook_mul`): the holds vanish exactly where every
cell is the honest prover's. -/
theorem schoolbook_cells {n : ℕ} (x y : BitVec n) (pp0 : ℕ → F) (sums carries : ℕ → ℕ → F)
    (product : ℕ → F) :
    SchoolbookHolds x y pp0 sums carries product ↔
      SchoolbookHonest x y pp0 sums carries product := by
  unfold SchoolbookHolds SchoolbookHonest
  rw [truncated_first]
  have hin : ∀ j, 1 ≤ j → j < n →
      (∀ k, k < n → pp0 k = bit ((BitVec.mulRec x y 0).getLsbD k)) →
      (∀ t, 1 ≤ t → t < j → ∀ k, k < n + t + 1 →
        schoolbookOut n product sums t k = bit ((schoolbookRec x y t).getLsbD k)) →
      ∀ k, k < n + j + 1 →
        schoolbookIn n pp0 sums j k = bit ((schoolbookRec x y (j - 1)).getLsbD k) :=
    fun j hj1 hjn hp hprev k _ => schoolbookIn_eq x y pp0 sums hj1 hjn hp fun h2 k hk => by
      have := hprev (j - 1) (by omega) (by omega) k (by omega)
      rwa [schoolbookOut_of_lt product sums (by omega)] at this
  constructor
  · rintro ⟨hp, hone, hst⟩
    refine ⟨hp, fun h1 => (schoolbook_single x y pp0 product hp).mp (hone h1), fun j => ?_⟩
    induction j using Nat.strong_induction_on with
    | _ j ih =>
      intro hj1 hjn
      have hj := hin j hj1 hjn hp fun t ht htj => (ih t htj ht (by omega)).1
      exact (schoolbook_stage x y pp0 sums carries product hj1 hjn hj).mp (hst j hj1 hjn)
  · rintro ⟨hp, hone, hst⟩
    refine ⟨hp, fun h1 => (schoolbook_single x y pp0 product hp).mpr (hone h1),
      fun j hj1 hjn => ?_⟩
    have hj := hin j hj1 hjn hp fun t ht htj => (hst t ht (by omega)).1
    exact (schoolbook_stage x y pp0 sums carries product hj1 hjn hj).mpr (hst j hj1 hjn)

end Schoolbook

end Heka
