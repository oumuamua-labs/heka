-- SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
-- SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
-- SPDX-License-Identifier: MIT OR Apache-2.0

module

public import Heka.Face

/-!
# Carry and borrow chains

`+`, `-` and unary `-` on words, `<` with its turns, `max` and `min` all need the carries or the
borrows of an addition or a subtraction. hkc's `eval::prim::chain` commits them as cells, one
below each position but the top, each held to hekate's `int_arith` atom of its position, and
builds the faces of the result from the operands' faces and these cells. A committed carry would
be a free choice of the prover, and a range check on it would cost a constraint per cell. The
holds alone pin every cell to the carry of `a + b` (`add_cells`) or the borrow of `a - b`, unary
`-` the borrow of `0 - x` (`sub_cells`), by induction along the chain from its first position.

Given the cells, the faces follow. The bit face `digits` builds is the result's bits (`add_digit`,
`sub_digit`, `negate_digit`), and the word face `packed` builds is its word (`add_word`,
`sub_word`, `negate_word`). The atom at the top position is the overflow `+` refuses
(`add_overflow`, `add_check`) or the bit of `a < b` (`sub_underflow`). That bit is the underflow
`-` refuses (`sub_check`), the bit `<` gives and `flip` complements (`below_flip`), and the choice
`max` and `min` make (`extreme_max`, `extreme_min`). Checked unary `-` holds its operand at zero
(`negate_check`).

The chain lemmas start at any position into which no carry comes (`carryOut_chain`,
`chain_carries`, `chain_digit`): `Add` starts at position 0, and each stage of `Heka.Prim.Mul`
where its partial product starts.
-/

@[expose] public section

namespace Heka

open Hekate Statement

section Atoms

variable {F : Type*}

/-- hekate's `int_arith::carry_out`: (a + c)·(b + c) + c, or a·b with no carry in. It asks only
for a sum and a product, which lets the checker build it over polynomials. -/
def carryOut [Add F] [Mul F] (a b : F) : Option F → F
  | some c => (a + c) * (b + c) + c
  | none => a * b

/-- hekate's `int_arith::borrow_out`: (1 + a + w)·(b + w) + w, or (1 + a)·b with no borrow in. -/
def borrowOut [Add F] [Mul F] [One F] (a b : F) : Option F → F
  | some w => (1 + a + w) * (b + w) + w
  | none => (1 + a) * b

/-- What comes into position `k` of a chain: cell `k - 1`, and nothing into position 0. -/
def chainIn (c : ℕ → F) : ℕ → Option F
  | 0 => none
  | k + 1 => some (c k)

/-- A position of the bit face `digits` builds: the position's face, plus the cell below it. -/
def digit [Add F] (face : F) : Option F → F
  | none => face
  | some cell => face + cell

variable [Field F]

theorem carryOut_bit_none (p q : Bool) : carryOut (bit p : F) (bit q) none = bit (p && q) := by
  cases p <;> cases q <;> simp [carryOut, bit]

variable [CharP F 2]

theorem carryOut_bit (p q r : Bool) :
    carryOut (bit p : F) (bit q) (some (bit r)) = bit (Bool.atLeastTwo p q r) := by
  cases p <;> cases q <;> cases r <;> simp [carryOut, bit, CharTwo.add_self_eq_zero]

theorem borrowOut_bit_none (p q : Bool) :
    borrowOut (bit p : F) (bit q) none = bit (!p && q) := by
  cases p <;> cases q <;> simp [borrowOut, bit, CharTwo.add_self_eq_zero]

theorem borrowOut_bit (p q r : Bool) :
    borrowOut (bit p : F) (bit q) (some (bit r)) = bit (Bool.atLeastTwo (!p) q r) := by
  cases p <;> cases q <;> cases r <;> simp [borrowOut, bit, CharTwo.add_self_eq_zero]

end Atoms

section Borrow

variable {n : ℕ}

/-- The borrow into position `i` of `a - b`: no carry into position `i` of `a + ~~~b + 1`. -/
def borrow (i : ℕ) (a b : BitVec n) : Bool := !BitVec.carry i a (~~~b) true

theorem borrow_zero (a b : BitVec n) : borrow 0 a b = false := by
  simp [borrow]

theorem borrow_succ {i : ℕ} (hi : i < n) (a b : BitVec n) :
    borrow (i + 1) a b = Bool.atLeastTwo (!a.getLsbD i) (b.getLsbD i) (borrow i a b) := by
  simp only [borrow, BitVec.carry_succ, BitVec.getLsbD_not, hi, decide_true, Bool.true_and]
  cases a.getLsbD i <;> cases b.getLsbD i <;> cases BitVec.carry i a (~~~b) true <;> rfl

theorem getLsbD_sub_borrow {i : ℕ} (hi : i < n) (a b : BitVec n) :
    (a - b).getLsbD i = (a.getLsbD i ^^ (b.getLsbD i ^^ borrow i a b)) := by
  have hone : BitVec.setWidth n (BitVec.ofBool true) = 1#n := by
    apply BitVec.eq_of_toNat_eq
    simp [Nat.mod_eq_of_lt (Nat.one_lt_two_pow (by omega : n ≠ 0))]
  have hsub : a - b = a + ~~~b + BitVec.setWidth n (BitVec.ofBool true) := by
    rw [hone, BitVec.sub_eq_add_neg, BitVec.neg_eq_not_add, BitVec.add_assoc]
  rw [hsub, BitVec.getLsbD_add_add_bool hi, BitVec.getLsbD_not, borrow]
  simp only [hi, decide_true, Bool.true_and]
  cases a.getLsbD i <;> cases b.getLsbD i <;> cases BitVec.carry i a (~~~b) true <;> rfl

theorem borrow_width (a b : BitVec n) : borrow n a b = a.ult b := by
  rw [borrow, ← BitVec.ult_eq_not_carry]

/-- Bit `i` of a ^^^ b ^^^ (a + b) is the carry into position `i` of `a + b`. -/
theorem getLsbD_carries {i : ℕ} (hi : i < n) (a b : BitVec n) :
    (a ^^^ b ^^^ (a + b)).getLsbD i = BitVec.carry i a b false := by
  rw [BitVec.getLsbD_xor, BitVec.getLsbD_xor, BitVec.getLsbD_add hi]
  cases a.getLsbD i <;> cases b.getLsbD i <;> cases BitVec.carry i a b false <;> rfl

/-- Bit `i` of a ^^^ b ^^^ (a - b) is the borrow into position `i` of `a - b`. -/
theorem getLsbD_borrows {i : ℕ} (hi : i < n) (a b : BitVec n) :
    (a ^^^ b ^^^ (a - b)).getLsbD i = borrow i a b := by
  rw [BitVec.getLsbD_xor, BitVec.getLsbD_xor, getLsbD_sub_borrow hi]
  cases a.getLsbD i <;> cases b.getLsbD i <;> cases borrow i a b <;> rfl

end Borrow

section Chains

variable {F : Type*} [Field F] [CharP F 2] {n : ℕ}

/-- Position `k` of a chain from position `lo`, into which no carry comes: the atom is the carry
of `a + b` out of position `lo + k`, given the cells below it are. -/
theorem carryOut_chain (a b : BitVec n) (c : ℕ → F) {lo k : ℕ}
    (h0 : BitVec.carry lo a b false = false)
    (hc : ∀ j, j < k → c j = bit (BitVec.carry (lo + j + 1) a b false)) :
    carryOut (bit (a.getLsbD (lo + k))) (bit (b.getLsbD (lo + k))) (chainIn c k) =
      bit (BitVec.carry (lo + k + 1) a b false) := by
  cases k with
  | zero =>
    rw [chainIn, carryOut_bit_none, Nat.add_zero, BitVec.carry_succ, h0,
      Bool.atLeastTwo_false_right]
  | succ k =>
    rw [chainIn, hc k (Nat.lt_succ_self k), carryOut_bit, ← Nat.add_assoc, ← BitVec.carry_succ]

/-- A chain from position `lo`: its first `m` holds vanish exactly where each cell is the carry
of `a + b` out of its position. -/
theorem chain_carries (a b : BitVec n) (c : ℕ → F) {lo m : ℕ}
    (h0 : BitVec.carry lo a b false = false) :
    (∀ k, k < m →
        c k + carryOut (bit (a.getLsbD (lo + k))) (bit (b.getLsbD (lo + k))) (chainIn c k) = 0) ↔
      ∀ k, k < m → c k = bit (BitVec.carry (lo + k + 1) a b false) := by
  constructor
  · intro h k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro hk
      have hroot := h k hk
      rw [carryOut_chain a b c h0 (fun j hj => ih j hj (by omega))] at hroot
      exact CharTwo.add_eq_zero.mp hroot
  · intro h k hk
    rw [carryOut_chain a b c h0 (fun j hj => h j (by omega)), h k hk, CharTwo.add_self_eq_zero]

/-- Position `k` of a chain from position `lo`: the digit is bit `lo + k` of `a + b`, given the
cells below it are the carries. -/
theorem chain_digit (a b : BitVec n) (c : ℕ → F) {lo k : ℕ} (hk : lo + k < n)
    (h0 : BitVec.carry lo a b false = false)
    (hc : ∀ j, j < k → c j = bit (BitVec.carry (lo + j + 1) a b false)) :
    digit (bit (a.getLsbD (lo + k)) + bit (b.getLsbD (lo + k))) (chainIn c k) =
      bit ((a + b).getLsbD (lo + k)) := by
  rw [BitVec.getLsbD_add hk]
  cases k with
  | zero => rw [chainIn, digit, Nat.add_zero, h0, Bool.xor_false, bit_add]
  | succ k =>
    rw [chainIn, digit, hc k (Nat.lt_succ_self k), bit_add, bit_add, Bool.xor_assoc,
      ← Nat.add_assoc]

theorem borrowOut_chain (a b : BitVec n) (w : ℕ → F) {k : ℕ} (hk : k < n)
    (hw : ∀ j, j < k → w j = bit (borrow (j + 1) a b)) :
    borrowOut (bit (a.getLsbD k)) (bit (b.getLsbD k)) (chainIn w k) =
      bit (borrow (k + 1) a b) := by
  cases k with
  | zero =>
    rw [chainIn, borrowOut_bit_none, borrow_succ hk, borrow_zero, Bool.atLeastTwo_false_right]
  | succ k =>
    rw [chainIn, hw k (Nat.lt_succ_self k), borrowOut_bit, ← borrow_succ hk]

/-- `Add` (`define`): the holds, each cell plus the carry out of its position, vanish exactly
where every cell is the carry of `a + b` out of its position. -/
theorem add_cells (a b : BitVec n) (c : ℕ → F) :
    (∀ k, k + 1 < n →
        c k + carryOut (bit (a.getLsbD k)) (bit (b.getLsbD k)) (chainIn c k) = 0) ↔
      ∀ k, k + 1 < n → c k = bit (BitVec.carry (k + 1) a b false) := by
  have h := chain_carries a b c (lo := 0) (m := n - 1) BitVec.carry_zero
  have hb : ∀ k, k < n - 1 ↔ k + 1 < n := fun k => by omega
  simpa only [Nat.zero_add, hb] using h

/-- `Sub` (`define` on borrows): the holds vanish exactly where every cell is the borrow of
`a - b` out of its position. -/
theorem sub_cells (a b : BitVec n) (w : ℕ → F) :
    (∀ k, k + 1 < n →
        w k + borrowOut (bit (a.getLsbD k)) (bit (b.getLsbD k)) (chainIn w k) = 0) ↔
      ∀ k, k + 1 < n → w k = bit (borrow (k + 1) a b) := by
  constructor
  · intro h k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro hk
      have hroot := h k hk
      rw [borrowOut_chain a b w (by omega) (fun j hj => ih j hj (by omega))] at hroot
      exact CharTwo.add_eq_zero.mp hroot
  · intro h k hk
    rw [borrowOut_chain a b w (by omega) (fun j hj => h j (by omega)), h k hk,
      CharTwo.add_self_eq_zero]

/-- `Add` (`digits`): position `k` of the bit face is bit `k` of `a + b`. -/
theorem add_digit (a b : BitVec n) (c : ℕ → F)
    (hc : ∀ k, k + 1 < n → c k = bit (BitVec.carry (k + 1) a b false)) {k : ℕ} (hk : k < n) :
    digit (bit (a.getLsbD k) + bit (b.getLsbD k)) (chainIn c k) = bit ((a + b).getLsbD k) := by
  have h := chain_digit a b c (lo := 0) (k := k) (by omega) BitVec.carry_zero
    (fun j hj => by simpa using hc j (by omega))
  simpa only [Nat.zero_add] using h

/-- `Sub` (`digits`): position `k` of the bit face is bit `k` of `a - b`. -/
theorem sub_digit (a b : BitVec n) (w : ℕ → F)
    (hw : ∀ k, k + 1 < n → w k = bit (borrow (k + 1) a b)) {k : ℕ} (hk : k < n) :
    digit (bit (a.getLsbD k) + bit (b.getLsbD k)) (chainIn w k) = bit ((a - b).getLsbD k) := by
  rw [getLsbD_sub_borrow hk]
  cases k with
  | zero => rw [chainIn, digit, borrow_zero, Bool.xor_false, bit_add]
  | succ k => rw [chainIn, digit, hw k hk, bit_add, bit_add, Bool.xor_assoc]

/-- `Negate` (`digits` with no minuend): position `k` of the bit face is bit `k` of `0 - x`. -/
theorem negate_digit (x : BitVec n) (w : ℕ → F)
    (hw : ∀ k, k + 1 < n → w k = bit (borrow (k + 1) 0 x)) {k : ℕ} (hk : k < n) :
    digit (bit (x.getLsbD k)) (chainIn w k) = bit ((0 - x).getLsbD k) := by
  have h := sub_digit (0 : BitVec n) x w hw hk
  have h0 : (bit ((0 : BitVec n).getLsbD k) : F) = 0 := by simp [bit]
  rwa [h0, zero_add] at h

/-- `Add` (`top`): the carry out of the top position is the overflow. -/
theorem add_overflow (a b : BitVec n) (c : ℕ → F)
    (hc : ∀ k, k + 1 < n → c k = bit (BitVec.carry (k + 1) a b false)) (hn : 0 < n) :
    carryOut (bit (a.getLsbD (n - 1))) (bit (b.getLsbD (n - 1))) (chainIn c (n - 1)) =
      bit (decide (2 ^ n ≤ a.toNat + b.toNat)) := by
  have h := carryOut_chain a b c (lo := 0) (k := n - 1) BitVec.carry_zero
    (fun j hj => by simpa using hc j (by omega))
  simp only [Nat.zero_add] at h
  rw [h, Nat.sub_add_cancel hn, BitVec.carry_width]
  simp

/-- `Sub`, `Below` and `Extreme` (`top`): the borrow out of the top position is the bit of
`a < b`. -/
theorem sub_underflow (a b : BitVec n) (w : ℕ → F)
    (hw : ∀ k, k + 1 < n → w k = bit (borrow (k + 1) a b)) (hn : 0 < n) :
    borrowOut (bit (a.getLsbD (n - 1))) (bit (b.getLsbD (n - 1))) (chainIn w (n - 1)) =
      bit (a.ult b) := by
  rw [borrowOut_chain a b w (by omega) (fun j hj => hw j (by omega)), Nat.sub_add_cancel hn,
    borrow_width]

/-- `Below` with `flip`: one plus the bit of `a < b` is the bit of `b ≤ a`. With `swap`, which
exchanges the operands, the four settings give `<`, `>`, `>=` and `<=`. -/
theorem below_flip (a b : BitVec n) : (1 + bit (a.ult b) : F) = bit (b.ule a) := by
  rw [one_add_bit]
  congr 1
  unfold BitVec.ult BitVec.ule
  by_cases h : a.toNat < b.toNat
  · simp [h, Nat.not_le.mpr h]
  · simp [h, Nat.le_of_not_lt h]

end Chains

section Checks

variable {F : Type*} [Field F] {n : ℕ}

/-- Checked `Add`: the overflow vanishes exactly where `+` is defined. -/
theorem add_check (a b : BitVec n) :
    (bit (decide (2 ^ n ≤ a.toNat + b.toNat)) : F) = 0 ↔ addChecked a b = some (a + b) := by
  unfold addChecked
  by_cases h : a.toNat + b.toNat < 2 ^ n
  · simp [bit, h, Nat.not_le.mpr h]
  · simp [bit, h, Nat.le_of_not_lt h]

/-- Checked `Sub`: the underflow vanishes exactly where `-` is defined. -/
theorem sub_check (a b : BitVec n) :
    (bit (a.ult b) : F) = 0 ↔ subChecked a b = some (a - b) := by
  unfold subChecked BitVec.ult
  by_cases h : b.toNat ≤ a.toNat
  · simp [bit, h, Nat.not_lt.mpr h]
  · simp [bit, h, Nat.lt_of_not_le h]

end Checks

section Select

variable {α : Type*} {n : ℕ}

/-- `Extreme` with `max` (`extreme`, through `choose`): choosing `b` over `a` on the bit of
`a < b` gives the maximum, on the word face and on each bit. -/
theorem extreme_max (f : BitVec n → α) (a b : BitVec n) :
    select (a.ult b) (f b) (f a) = f (wordMax a b) := by
  unfold select wordMax
  cases a.ult b <;> rfl

/-- `Extreme` without `max`: choosing `a` over `b` on the bit of `a < b` gives the minimum. -/
theorem extreme_min (f : BitVec n → α) (a b : BitVec n) :
    select (a.ult b) (f a) (f b) = f (wordMin a b) := by
  unfold select wordMin
  cases a.ult b <;> rfl

end Select

section Words

variable {n : ℕ}

/-- The cells of a chain as `packed` weighs them, cell `k` by β_(k+1). -/
noncomputable def packedCells : ℕ → (ℕ → GF256) → GF256
  | 0, _ => 0
  | m + 1, c => packedCells m c + basis (m + 1) * c m

theorem packedCells_eq_pack (c : ℕ → GF256) (m : ℕ) :
    packedCells m c = pack (m + 1) (fun k => (chainIn c k).getD 0) := by
  induction m with
  | zero => simp [packedCells, pack, chainIn]
  | succ m ih =>
    rw [packedCells, ih]
    conv_rhs => rw [pack]
    simp [chainIn]

/-- The cells of a chain whose bits, shifted up one position, are those of `v`, packed as
`packed` packs them, are the word face of `v`. -/
theorem packedCells_chain (hn : n ≤ 256) (v : BitVec n) (c : ℕ → GF256)
    (h0 : 0 < n → v.getLsbD 0 = false) (hc : ∀ k, k + 1 < n → c k = bit (v.getLsbD (k + 1))) :
    packedCells (n - 1) c = word v := by
  rw [← pack_bits hn v]
  cases n with
  | zero => rfl
  | succ m =>
    rw [Nat.add_sub_cancel, packedCells_eq_pack]
    apply pack_congr
    intro k hk
    cases k with
    | zero =>
      show (chainIn c 0).getD 0 = bit (v.getLsbD 0)
      rw [h0 hk]
      simp [chainIn, bit]
    | succ k => simp [chainIn, hc k hk]

/-- `Add` (`packed`): the operands' word faces plus the packed carries are the word of
`a + b`. -/
theorem add_word (hn : n ≤ 256) (a b : BitVec n) (c : ℕ → GF256)
    (hc : ∀ k, k + 1 < n → c k = bit (BitVec.carry (k + 1) a b false)) :
    word a + word b + packedCells (n - 1) c = word (a + b) := by
  have h0 : 0 < n → (a ^^^ b ^^^ (a + b)).getLsbD 0 = false := fun hpos => by
    rw [getLsbD_carries hpos, BitVec.carry_zero]
  have hv : ∀ k, k + 1 < n → c k = bit ((a ^^^ b ^^^ (a + b)).getLsbD (k + 1)) :=
    fun k hk => by rw [hc k hk, getLsbD_carries hk]
  rw [packedCells_chain hn _ c h0 hv, word_xor hn, word_xor hn]
  exact CharTwo.add_cancel_left _ _

/-- `Sub` (`packed`): the operands' word faces plus the packed borrows are the word of
`a - b`. -/
theorem sub_word (hn : n ≤ 256) (a b : BitVec n) (w : ℕ → GF256)
    (hw : ∀ k, k + 1 < n → w k = bit (borrow (k + 1) a b)) :
    word a + word b + packedCells (n - 1) w = word (a - b) := by
  have h0 : 0 < n → (a ^^^ b ^^^ (a - b)).getLsbD 0 = false := fun hpos => by
    rw [getLsbD_borrows hpos, borrow_zero]
  have hv : ∀ k, k + 1 < n → w k = bit ((a ^^^ b ^^^ (a - b)).getLsbD (k + 1)) :=
    fun k hk => by rw [hw k hk, getLsbD_borrows hk]
  rw [packedCells_chain hn _ w h0 hv, word_xor hn, word_xor hn]
  exact CharTwo.add_cancel_left _ _

/-- `Negate` (`packed` with no minuend): the operand's word face plus the packed borrows are the
word of `0 - x`. -/
theorem negate_word (hn : n ≤ 256) (x : BitVec n) (w : ℕ → GF256)
    (hw : ∀ k, k + 1 < n → w k = bit (borrow (k + 1) 0 x)) :
    word x + packedCells (n - 1) w = word (0 - x) := by
  rw [← sub_word hn 0 x w hw, word_zero hn, zero_add]

/-- Checked `Negate` (`zero`): the operand's word face vanishes exactly where `-` is defined. -/
theorem negate_check (hn : n ≤ 256) (a : BitVec n) : word a = 0 ↔ negChecked a = some 0 := by
  rw [word_eq_zero hn]
  unfold negChecked
  split <;> simp_all

end Words

end Heka
