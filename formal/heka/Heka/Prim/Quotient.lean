-- SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
-- SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
-- SPDX-License-Identifier: MIT OR Apache-2.0

module

public import Heka.Prim.Inverse
public import Heka.Prim.Linear
public import Heka.Prim.Mul

/-!
# `quot`, `rem` and `mod`

No constraint of low degree divides. hkc's `eval::prim::chain` commits the quotient `q` and the
remainder `r` as bit cells and holds what pins them: q·y fits the width, q·y + r fits it and is
`x`, and r < y for a nonzero divisor. In the naturals that pair is unique (`quot_rem_iff`). A
zero divisor takes the evaluator's answer, all ones and the dividend. The result's bit faces are
the cells themselves and its word face their pack (`pack_bits`).

`quotient` divides by a witness `y`. Its product q·y is `schoolbook_mul`'s (`Heka.Prim.Mul`), the
packed high half of which is held at zero (`schoolbook_high`). The sum q·y + r is a carry chain
whose top carry and whose word against `x` are held at zero (`sum_word_eq`), r < y is the top
borrow of r − y, and the bit `z` of y = 0 comes from the zero test `=` uses (`equal_roots`,
`zeroBit_eq`). The roots (1 + z)·(1 + b) for the top borrow `b` and z·(q + 1…1) close it: the
holds pin every cell to the honest prover's, `q` to `quot x y` and `r` to `rem x y`
(`quotient_cells`).

`quotient_by` divides by a constant `d` and needs no multiplier: q·d is the sum of the copies of
`q` shifted onto `d`'s set bits, each sum past the first a carry chain whose top carry is held at
zero (`byProduct`, `byStage_iff`). A copy is cut at the width, which is why the top bits of `q`
that the copy on `d`'s highest set bit would drop are held at zero (`dropped_iff`). With them the
stages' holds pin their carries and keep each partial sum within the width (`byStages_iff`). The
remainder's chain and r < d against `d`'s bits follow as in `quotient`, and the holds pin every
cell (`quotient_by_cells`). The theorem assumes a divisor below 2ⁿ, which the checker guarantees:
`Heka.Check.quotientOf` refuses a constant divisor of 2ⁿ or more before it picks a move of bits or
`quotientBy`. A zero divisor commits nothing: the quotient's bit faces are ones and the
remainder's faces are the dividend's (`quot_zero_bits`, `rem_zero`).
-/

@[expose] public section

namespace Heka

open Hekate Statement Coords

section Meaning

variable {n : ℕ}

/-- `q` and `r` are the quotient and the remainder exactly where q·y and q·y + r fit the width,
q·y + r = x, r < y for a nonzero divisor, and `q` is all ones for a zero one. -/
theorem quot_rem_iff (x y q r : BitVec n) :
    (q = quot x y ∧ r = rem x y) ↔
      q.toNat * y.toNat < 2 ^ n ∧ (q * y).toNat + r.toNat < 2 ^ n ∧ q * y + r = x ∧
        (y ≠ 0 → r.toNat < y.toNat) ∧ (y = 0 → q = BitVec.allOnes n) := by
  by_cases hy : y = 0
  · subst hy
    rw [quot, rem, ite_eq_left rfl, ite_eq_left rfl]
    constructor
    · rintro ⟨rfl, rfl⟩
      refine ⟨?_, ?_, ?_, fun h => absurd rfl h, fun _ => rfl⟩ <;> simp [BitVec.isLt]
    · rintro ⟨-, -, hsum, -, hall⟩
      exact ⟨hall rfl, by simpa using hsum⟩
  · have hpos : 0 < y.toNat :=
      Nat.pos_of_ne_zero fun h => hy (BitVec.eq_of_toNat_eq (by simpa using h))
    rw [quot, rem, ite_eq_right hy, ite_eq_right hy]
    constructor
    · rintro ⟨rfl, rfl⟩
      have hle : (x / y).toNat * y.toNat ≤ x.toNat := by
        rw [BitVec.toNat_udiv]
        exact Nat.div_mul_le_self _ _
      have hmul : (x / y * y).toNat = (x / y).toNat * y.toNat := by
        rw [BitVec.toNat_mul, Nat.mod_eq_of_lt (lt_of_le_of_lt hle x.isLt)]
      have hsum : (x / y * y).toNat + (x % y).toNat = x.toNat := by
        rw [hmul, BitVec.toNat_udiv, BitVec.toNat_umod, Nat.div_add_mod']
      refine ⟨lt_of_le_of_lt hle x.isLt, by rw [hsum]; exact x.isLt, ?_, fun _ => ?_,
        fun h => absurd h hy⟩
      · apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_add, hsum, Nat.mod_eq_of_lt x.isLt]
      · rw [BitVec.toNat_umod]
        exact Nat.mod_lt _ hpos
    · rintro ⟨hlt, hfit, hsum, hult, -⟩
      have hmul : (q * y).toNat = q.toNat * y.toNat := by
        rw [BitVec.toNat_mul, Nat.mod_eq_of_lt hlt]
      have hnat : q.toNat * y.toNat + r.toNat = x.toNat := by
        have h := congrArg BitVec.toNat hsum
        rwa [BitVec.toNat_add, Nat.mod_eq_of_lt hfit, hmul] at h
      have hunique : r.toNat + y.toNat * q.toNat = x.toNat ∧ r.toNat < y.toNat := by
        rw [Nat.mul_comm, Nat.add_comm]
        exact ⟨hnat, hult hy⟩
      obtain ⟨hd, hm⟩ := (Nat.div_mod_unique hpos).mpr hunique
      exact ⟨BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_udiv, hd]),
        BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_umod, hm])⟩

end Meaning

section Quotient

variable {n : ℕ}

/-- The bit `inverse::zero` gives for d = 0: its cell `e` above width 1, where `quotient` commits
the cells `t` and `e`, and 1 + d at width 1, where it commits none. -/
def zeroBit (n : ℕ) (d e : GF256) : GF256 := if 1 < n then e else 1 + d

theorem zeroBit_eq (hn0 : 0 < n) (hn : n ≤ 256) (y : BitVec n) {t e : GF256}
    (h : 1 < n → e = eq (word y) 0 ∧ t = (word y)⁻¹) :
    zeroBit n (word y) e = bit (decide (y = 0)) := by
  unfold zeroBit
  split
  · rename_i h1
    rw [(h h1).1, eq]
    simp only [word_eq_zero hn]
  · obtain rfl : n = 1 := by omega
    have hy : y = 0 ∨ y = 1 := by
      have hlt : y.toNat < 2 := by simpa using y.isLt
      rcases (by omega : y.toNat = 0 ∨ y.toNat = 1) with h0 | h1
      · exact Or.inl (BitVec.eq_of_toNat_eq (by simpa using h0))
      · exact Or.inr (BitVec.eq_of_toNat_eq (by simpa using h1))
    rcases hy with rfl | rfl
    · rw [word_zero hn, add_zero]
      simp [bit]
    · have hone : word (1 : BitVec 1) = 1 := by
        apply toNat_injective
        rw [toNat_word hn, toNat_one]
        rfl
      rw [hone, CharTwo.add_self_eq_zero]
      simp [bit]

/-- With the honest cells of `schoolbook_mul`, the packed high half of the product vanishes
exactly where x·y fits the width. -/
theorem schoolbook_high (hn0 : 0 < n) (hn : n ≤ 256) (x y : BitVec n) {pp0 : ℕ → GF256}
    {sums carries : ℕ → ℕ → GF256} {product : ℕ → GF256}
    (h : SchoolbookHonest x y pp0 sums carries product) :
    pack n (fun k => product (n + k)) = 0 ↔ x.toNat * y.toNat < 2 ^ n := by
  have hbits : ∀ k, k < n →
      product (n + k) = bit ((schoolbookRec x y (n - 1)).getLsbD (n + k)) :=
    fun k hk => schoolbook_product x y pp0 sums carries product h hn0 (by omega)
  have hfits : mulChecked x y = some (x * y) ↔ x.toNat * y.toNat < 2 ^ n := by
    unfold mulChecked
    split <;> simp_all
  rw [pack_eq_zero_iff hn hbits, ← hfits, ← schoolbook_check x y pp0 sums carries product h]
  constructor
  · intro hz k hnk hk
    have h' := hz (k - n) (by omega)
    rwa [Nat.add_sub_cancel' hnk] at h'
  · intro hz k hk
    exact hz (n + k) (by omega) (by omega)

/-- The word root of a sum against `x`: with the carries of a + b, it holds exactly where
a + b = x. -/
theorem sum_word_eq (hn : n ≤ 256) (a b x : BitVec n) (c : ℕ → GF256)
    (hc : ∀ k, k + 1 < n → c k = bit (BitVec.carry (k + 1) a b false)) :
    word a + word b + word x + packedCells (n - 1) c = 0 ↔ a + b = x := by
  rw [add_right_comm, add_word hn a b c hc, CharTwo.add_eq_zero, word_inj hn]

/-- Every hold `quotient` puts, the cells of the quotient `q` and the remainder `r` read as bits:
`schoolbook_mul` on `q` and `y` over cells `pp0`, `sums`, `carries` and `product`, the packed high
half of the product, the carries `c` of q·y + r and its top carry, the word of q·y + r against
`x`, the borrows `w` of r − y, the zero test of `y` over `t` and `e` above width 1, then
(1 + z)·(1 + b) and z·(q + 1…1) for the zero bit `z` and the top borrow `b`. -/
def QuotientHolds (x y q r : BitVec n) (pp0 : ℕ → GF256) (sums carries : ℕ → ℕ → GF256)
    (product c w : ℕ → GF256) (t e : GF256) : Prop :=
  SchoolbookHolds q y pp0 sums carries product ∧
    pack n (fun k => product (n + k)) = 0 ∧
    (∀ k, k + 1 < n → c k + carryOut (product k) (bit (r.getLsbD k)) (chainIn c k) = 0) ∧
    carryOut (product (n - 1)) (bit (r.getLsbD (n - 1))) (chainIn c (n - 1)) = 0 ∧
    pack n product + pack n (fun k => bit (r.getLsbD k)) + word x + packedCells (n - 1) c = 0 ∧
    (∀ k, k + 1 < n →
      w k + borrowOut (bit (r.getLsbD k)) (bit (y.getLsbD k)) (chainIn w k) = 0) ∧
    (1 < n → word y * t + 1 + e = 0 ∧ word y * e = 0 ∧ t * e = 0) ∧
    (1 + zeroBit n (word y) e) *
        (1 + borrowOut (bit (r.getLsbD (n - 1))) (bit (y.getLsbD (n - 1)))
          (chainIn w (n - 1))) = 0 ∧
    zeroBit n (word y) e * (pack n (fun k => bit (q.getLsbD k)) + word (BitVec.allOnes n)) = 0

/-- Every cell of `quotient` as an honest prover fills it: the quotient and the remainder, the
cells of `schoolbook_mul`, the carries of q·y + r, the borrows of r − y, and above width 1 the
bit of y = 0 and the inverse of `y`'s word. -/
def QuotientHonest (x y q r : BitVec n) (pp0 : ℕ → GF256) (sums carries : ℕ → ℕ → GF256)
    (product c w : ℕ → GF256) (t e : GF256) : Prop :=
  q = quot x y ∧ r = rem x y ∧ SchoolbookHonest q y pp0 sums carries product ∧
    (∀ k, k + 1 < n → c k = bit (BitVec.carry (k + 1) (q * y) r false)) ∧
    (∀ k, k + 1 < n → w k = bit (borrow (k + 1) r y)) ∧
    (1 < n → e = eq (word y) 0 ∧ t = (word y)⁻¹)

/-- `quot`, `rem` and `mod` by a witness (`quotient`): the holds pin every cell to the honest
prover's, which makes `q` and `r` the quotient and the remainder. -/
theorem quotient_cells (hn0 : 0 < n) (hn : n ≤ 256) (x y q r : BitVec n) (pp0 : ℕ → GF256)
    (sums carries : ℕ → ℕ → GF256) (product c w : ℕ → GF256) (t e : GF256) :
    QuotientHolds x y q r pp0 sums carries product c w t e ↔
      QuotientHonest x y q r pp0 sums carries product c w t e := by
  have hlast : n - 1 < n := by omega
  have hzero : (word y * t + 1 + e = 0 ∧ word y * e = 0 ∧ t * e = 0) ↔
      (e = eq (word y) 0 ∧ t = (word y)⁻¹) := by
    simpa only [add_zero] using equal_roots (word y) 0 t e
  constructor
  · rintro ⟨hS, hO, hC, hT, hB, hW, hZ, hI, hJ⟩
    have hSH := (schoolbook_cells q y pp0 sums carries product).mp hS
    have hlow : ∀ k, k < n → product k = bit ((q * y).getLsbD k) :=
      fun k hk => schoolbook_face q y pp0 sums carries product hSH hk
    have hc : ∀ k, k + 1 < n → c k = bit (BitVec.carry (k + 1) (q * y) r false) := by
      rw [← add_cells (q * y) r c]
      intro k hk
      rw [← hlow k (by omega)]
      exact hC k hk
    have hw := (sub_cells r y w).mp hW
    have hz : 1 < n → e = eq (word y) 0 ∧ t = (word y)⁻¹ := fun h1 => hzero.mp (hZ h1)
    have hfit : (q * y).toNat + r.toNat < 2 ^ n := by
      rw [hlow _ hlast, add_overflow (q * y) r c hc hn0, bit_eq_zero,
        decide_eq_false_iff_not] at hT
      omega
    have hsum : q * y + r = x := by
      rw [pack_congr hlow, pack_bits hn, pack_bits hn] at hB
      exact (sum_word_eq hn _ _ x c hc).mp hB
    rw [zeroBit_eq hn0 hn y hz, sub_underflow r y w hw hn0, one_add_bit, one_add_bit, bit_mul,
      bit_eq_zero] at hI
    rw [zeroBit_eq hn0 hn y hz, pack_bits hn, bit_mul_eq_zero] at hJ
    have hult : y ≠ 0 → r.toNat < y.toNat := by
      simpa [BitVec.ult] using hI
    have hall : y = 0 → q = BitVec.allOnes n := fun hy =>
      (word_inj hn).mp (CharTwo.add_eq_zero.mp (hJ (decide_eq_true hy)))
    obtain ⟨hq, hr⟩ := (quot_rem_iff x y q r).mpr
      ⟨(schoolbook_high hn0 hn q y hSH).mp hO, hfit, hsum, hult, hall⟩
    exact ⟨hq, hr, hSH, hc, hw, hz⟩
  · rintro ⟨hq, hr, hSH, hc, hw, hz⟩
    obtain ⟨hmul, hfit, hsum, hult, hall⟩ := (quot_rem_iff x y q r).mp ⟨hq, hr⟩
    have hlow : ∀ k, k < n → product k = bit ((q * y).getLsbD k) :=
      fun k hk => schoolbook_face q y pp0 sums carries product hSH hk
    refine ⟨(schoolbook_cells q y pp0 sums carries product).mpr hSH,
      (schoolbook_high hn0 hn q y hSH).mpr hmul, fun k hk => ?_, ?_, ?_,
      (sub_cells r y w).mpr hw, fun h1 => hzero.mpr (hz h1), ?_, ?_⟩
    · rw [hlow k (by omega)]
      exact (add_cells (q * y) r c).mpr hc k hk
    · rw [hlow _ hlast, add_overflow (q * y) r c hc hn0, bit_eq_zero, decide_eq_false_iff_not]
      omega
    · rw [pack_congr hlow, pack_bits hn, pack_bits hn]
      exact (sum_word_eq hn _ _ x c hc).mpr hsum
    · rw [zeroBit_eq hn0 hn y hz, sub_underflow r y w hw hn0, one_add_bit, one_add_bit, bit_mul,
        bit_eq_zero]
      simpa [BitVec.ult] using hult
    · rw [zeroBit_eq hn0 hn y hz, pack_bits hn, bit_mul_eq_zero]
      intro hy
      rw [hall (of_decide_eq_true hy), CharTwo.add_self_eq_zero]

end Quotient

section QuotientBy

variable {n : ℕ}

/-- `quot` by the constant zero (`quotient_by`, no cell): every bit one. -/
theorem quot_zero_bits (x : BitVec n) {k : ℕ} (hk : k < n) :
    (bit ((quot x 0).getLsbD k) : GF256) = 1 := by
  simp [quot, hk, bit]

/-- `rem` and `mod` by the constant zero (`quotient_by`, no cell): the dividend. -/
theorem rem_zero (x : BitVec n) : rem x 0 = x := by
  rw [rem, ite_eq_left rfl]

theorem mod_two_pow_succ_add (d p : ℕ) :
    d % 2 ^ (p + 1) = d % 2 ^ p + if d.testBit p then 2 ^ p else 0 := by
  rw [Nat.mod_pow_succ, Nat.testBit_eq_decide_div_mod_eq]
  rcases Nat.mod_two_eq_zero_or_one (d / 2 ^ p) with h | h <;> simp [h]

/-- The copy of the bit faces `qf` that `quotient_by` shifts onto the divisor's bit `p`: `qf` at
k − p in position `k`, zero below `p`. -/
def shifted (qf : ℕ → GF256) (p k : ℕ) : GF256 := if p ≤ k then qf (k - p) else 0

theorem shifted_bits (q : BitVec n) (p : ℕ) {k : ℕ} (hk : k < n) :
    shifted (fun k => bit (q.getLsbD k)) p k = bit ((q <<< p).getLsbD k) := by
  rw [shifted, shl_bits q p k hk]
  by_cases h : p ≤ k <;> simp [h, bit]

/-- The bit faces of the product `quotient_by` builds from the bit faces `qf` of `q`, before the
divisor's bit `p`: none below its lowest set bit, the copy shifted onto that bit, then at each
later set bit the digits of the sum with the copy shifted onto it, over that bit's carries. -/
def byProduct (d : ℕ) (qf : ℕ → GF256) (stages : ℕ → ℕ → GF256) : ℕ → Option (ℕ → GF256)
  | 0 => none
  | p + 1 =>
    if d.testBit p then
      match byProduct d qf stages p with
      | none => some (shifted qf p)
      | some acc => some fun k => digit (acc k + shifted qf p k) (chainIn (stages p) k)
    else byProduct d qf stages p

/-- The bit faces of the product `quotient_by` adds the remainder to: the running product past
the divisor's highest set bit. -/
def byFinal (d : ℕ) (qf : ℕ → GF256) (stages : ℕ → ℕ → GF256) : ℕ → GF256 :=
  (byProduct d qf stages (Nat.log 2 d + 1)).getD fun _ => 0

/-- The holds of the divisor's bit `p` where it is set above the lowest: the carries of the
running product plus the shifted copy, and the top carry. -/
def ByStage (n d : ℕ) (qf : ℕ → GF256) (stages : ℕ → ℕ → GF256) (p : ℕ) : Prop :=
  ∀ acc, d.testBit p = true → byProduct d qf stages p = some acc →
    (∀ k, k + 1 < n →
      stages p k + carryOut (acc k) (shifted qf p k) (chainIn (stages p) k) = 0) ∧
    carryOut (acc (n - 1)) (shifted qf p (n - 1)) (chainIn (stages p) (n - 1)) = 0

/-- The honest running product before the divisor's bit `p`: q·(d mod 2^p), wrapped. -/
def byAcc (d : ℕ) (q : BitVec n) (p : ℕ) : BitVec n := BitVec.ofNat n (q.toNat * (d % 2 ^ p))

/-- The carries an honest prover commits at the divisor's bit `p` where it is set above the
lowest. -/
def ByStageHonest (n d : ℕ) (q : BitVec n) (stages : ℕ → ℕ → GF256) (p : ℕ) : Prop :=
  d.testBit p = true → d % 2 ^ p ≠ 0 → ∀ k, k + 1 < n →
    stages p k = bit (BitVec.carry (k + 1) (byAcc d q p) (q <<< p) false)

theorem toNat_byAcc {d p : ℕ} {q : BitVec n} (h : q.toNat * (d % 2 ^ p) < 2 ^ n) :
    (byAcc d q p).toNat = q.toNat * (d % 2 ^ p) := by
  rw [byAcc, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

theorem byAcc_succ {d p : ℕ} (hp : d.testBit p = true) (q : BitVec n) :
    byAcc d q (p + 1) = byAcc d q p + q <<< p := by
  apply BitVec.eq_of_toNat_eq
  rw [byAcc, byAcc, mod_two_pow_succ_add, ite_eq_left hp, BitVec.toNat_add, BitVec.toNat_ofNat,
    BitVec.toNat_ofNat, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mul_add, ← Nat.add_mod]

theorem byAcc_succ_clear {d p : ℕ} (hp : d.testBit p = false) (q : BitVec n) :
    byAcc d q (p + 1) = byAcc d q p := by
  rw [byAcc, byAcc, mod_two_pow_succ_add, hp]
  simp

/-- With honest carries below the divisor's bit `p`, the running product exists exactly where
`d` has a set bit below `p`, and its bit faces are those of q·(d mod 2^p), wrapped. -/
theorem byProduct_faces (q : BitVec n) (d : ℕ) (stages : ℕ → ℕ → GF256) :
    ∀ p, (∀ p', p' < p → ByStageHonest n d q stages p') →
      (byProduct d (fun k => bit (q.getLsbD k)) stages p = none ↔ d % 2 ^ p = 0) ∧
        ∀ acc, byProduct d (fun k => bit (q.getLsbD k)) stages p = some acc →
          ∀ k, k < n → acc k = bit ((byAcc d q p).getLsbD k)
  | 0, _ => by
    have hmod : d % 2 ^ 0 = 0 := by
      rw [Nat.pow_zero, Nat.mod_one]
    rw [hmod]
    simp [byProduct]
  | p + 1, hH => by
    obtain ⟨hnone, hsome⟩ := byProduct_faces q d stages p fun p' hp' => hH p' (by omega)
    cases hp : d.testBit p with
    | false =>
      have hmod : d % 2 ^ (p + 1) = d % 2 ^ p := by
        rw [mod_two_pow_succ_add, hp]
        simp
      simp only [byProduct, hp, Bool.false_eq_true, ↓reduceIte, byAcc_succ_clear hp, hmod]
      exact ⟨hnone, hsome⟩
    | true =>
      have hmod : d % 2 ^ (p + 1) = d % 2 ^ p + 2 ^ p := by
        rw [mod_two_pow_succ_add, hp]
        simp
      cases hb : byProduct d (fun k => bit (q.getLsbD k)) stages p with
      | none =>
        have hz : d % 2 ^ p = 0 := hnone.mp hb
        simp only [byProduct, ite_eq_left hp, hb]
        refine ⟨by simp [hmod, hz], ?_⟩
        intro acc hacc k hk
        obtain rfl := Option.some.inj hacc
        have hzero : byAcc d q p = 0 := by
          simp [byAcc, hz]
        rw [shifted_bits q p hk, byAcc_succ hp, hzero]
        simp
      | some acc =>
        have hz : d % 2 ^ p ≠ 0 := fun h => by
          rw [hnone.mpr h] at hb
          cases hb
        have hc := hH p (by omega) hp hz
        have hacc := hsome acc hb
        simp only [byProduct, ite_eq_left hp, hb]
        refine ⟨by simp [hmod], ?_⟩
        intro acc' hacc' k hk
        obtain rfl := Option.some.inj hacc'
        dsimp only
        rw [hacc k hk, shifted_bits q p hk, add_digit (byAcc d q p) (q <<< p) (stages p) hc hk,
          byAcc_succ hp]

/-- At a set bit of the divisor where the running product has the bit faces of q·(d mod 2^p),
the stage's holds pin its carries to the honest ones and hold its sum within the width. -/
theorem byStage_iff (hn0 : 0 < n) (q : BitVec n) {d p : ℕ} {acc : ℕ → GF256}
    (stages : ℕ → ℕ → GF256) (hacc : ∀ k, k < n → acc k = bit ((byAcc d q p).getLsbD k)) :
    ((∀ k, k + 1 < n → stages p k +
        carryOut (acc k) (shifted (fun k => bit (q.getLsbD k)) p k) (chainIn (stages p) k) = 0) ∧
      carryOut (acc (n - 1)) (shifted (fun k => bit (q.getLsbD k)) p (n - 1))
        (chainIn (stages p) (n - 1)) = 0) ↔
      (∀ k, k + 1 < n →
        stages p k = bit (BitVec.carry (k + 1) (byAcc d q p) (q <<< p) false)) ∧
        (byAcc d q p).toNat + (q <<< p).toNat < 2 ^ n := by
  have hlast : n - 1 < n := by omega
  have hcells : (∀ k, k + 1 < n → stages p k +
        carryOut (acc k) (shifted (fun k => bit (q.getLsbD k)) p k) (chainIn (stages p) k) = 0) ↔
      ∀ k, k + 1 < n → stages p k + carryOut (bit ((byAcc d q p).getLsbD k))
        (bit ((q <<< p).getLsbD k)) (chainIn (stages p) k) = 0 :=
    forall_congr' fun k => imp_congr_right fun hk => by
      rw [hacc k (by omega), shifted_bits q p (by omega)]
  rw [hcells, add_cells, hacc _ hlast, shifted_bits q p hlast]
  constructor
  · rintro ⟨hc, hT⟩
    rw [add_overflow _ _ _ hc hn0, bit_eq_zero, decide_eq_false_iff_not] at hT
    exact ⟨hc, by omega⟩
  · rintro ⟨hc, hfit⟩
    refine ⟨hc, ?_⟩
    rw [add_overflow _ _ _ hc hn0, bit_eq_zero, decide_eq_false_iff_not]
    omega

/-- With `q`'s copy shifted onto the divisor's highest set bit inside the width, the stages'
holds below `p` pin their carries to the honest ones exactly where q·(d mod 2^p) fits the
width. -/
theorem byStages_iff (hn0 : 0 < n) (q : BitVec n) {d : ℕ} (stages : ℕ → ℕ → GF256)
    (hq : q.toNat * 2 ^ Nat.log 2 d < 2 ^ n) :
    ∀ p, p ≤ Nat.log 2 d + 1 →
      ((∀ p', p' < p → ByStage n d (fun k => bit (q.getLsbD k)) stages p') ↔
        (∀ p', p' < p → ByStageHonest n d q stages p') ∧ q.toNat * (d % 2 ^ p) < 2 ^ n)
  | 0, _ => by
    have hmod : d % 2 ^ 0 = 0 := by
      rw [Nat.pow_zero, Nat.mod_one]
    rw [hmod]
    simp
  | p + 1, hp => by
    have ih := byStages_iff hn0 q stages hq p (by omega)
    have hpow : q.toNat * 2 ^ p < 2 ^ n :=
      lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (by omega))) hq
    have hshl : (q <<< p).toNat = q.toNat * 2 ^ p := by
      rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt hpow]
    have hsplit : ∀ P : ℕ → Prop, (∀ p', p' < p + 1 → P p') ↔ (∀ p', p' < p → P p') ∧ P p :=
      fun P => ⟨fun h => ⟨fun p' hp' => h p' (by omega), h p (by omega)⟩,
        fun h p' hp' => (Nat.lt_succ_iff_lt_or_eq.mp hp').elim (h.1 p') fun he => he ▸ h.2⟩
    rw [hsplit, hsplit, ih, mod_two_pow_succ_add]
    constructor
    · rintro ⟨⟨hH, hlt⟩, hS⟩
      have hfaces := byProduct_faces q d stages p hH
      cases hbit : d.testBit p with
      | false =>
        refine ⟨⟨hH, fun h => by simp [hbit] at h⟩, ?_⟩
        simpa using hlt
      | true =>
        by_cases hz : d % 2 ^ p = 0
        · refine ⟨⟨hH, fun _ hne => absurd hz hne⟩, ?_⟩
          simpa [hz] using hpow
        · obtain ⟨acc, hacc⟩ :
              ∃ acc, byProduct d (fun k => bit (q.getLsbD k)) stages p = some acc := by
            cases h : byProduct d (fun k => bit (q.getLsbD k)) stages p with
            | none => exact absurd (hfaces.1.mp h) hz
            | some acc => exact ⟨acc, rfl⟩
          obtain ⟨hc, hfit⟩ := (byStage_iff hn0 q stages (hfaces.2 acc hacc)).mp (hS acc hbit hacc)
          refine ⟨⟨hH, fun _ _ => hc⟩, ?_⟩
          rw [toNat_byAcc hlt, hshl] at hfit
          simpa [Nat.mul_add] using hfit
    · rintro ⟨⟨hH, hHp⟩, hlt⟩
      have hlt' : q.toNat * (d % 2 ^ p) < 2 ^ n :=
        lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.le_add_right _ _)) hlt
      refine ⟨⟨hH, hlt'⟩, fun acc hbit hacc => ?_⟩
      have hfaces := byProduct_faces q d stages p hH
      have hz : d % 2 ^ p ≠ 0 := fun h => by
        rw [hfaces.1.mpr h] at hacc
        cases hacc
      refine (byStage_iff hn0 q stages (hfaces.2 acc hacc)).mpr ⟨hHp hbit hz, ?_⟩
      rw [toNat_byAcc hlt', hshl]
      simpa [hbit, Nat.mul_add] using hlt

/-- The packed top `m` bits of `q` vanish exactly where q·2^m fits the width. -/
theorem dropped_iff (hn : n ≤ 256) (q : BitVec n) {m : ℕ} (hm : m ≤ n) :
    pack m (fun j => bit (q.getLsbD (n - m + j))) = 0 ↔ q.toNat * 2 ^ m < 2 ^ n := by
  have hsplit : 2 ^ n = 2 ^ (n - m) * 2 ^ m := by
    rw [← Nat.pow_add, Nat.sub_add_cancel hm]
  rw [hsplit, Nat.mul_lt_mul_right (Nat.two_pow_pos m)]
  constructor
  · intro h
    have hbits := pack_bit_eq_zero (by omega) h
    apply Nat.lt_pow_two_of_testBit
    intro i hi
    by_cases hin : i < n
    · have hb := hbits (i - (n - m)) (by omega)
      rw [Nat.add_sub_cancel' hi] at hb
      rwa [BitVec.testBit_toNat]
    · exact Nat.testBit_lt_two_pow
        (lt_of_lt_of_le q.isLt (Nat.pow_le_pow_right (by norm_num) (by omega)))
  · intro h
    have hzero : ∀ j, j < m →
        (bit (q.getLsbD (n - m + j)) : GF256) = bit ((0 : BitVec m).getLsbD j) := fun j hj => by
      rw [← BitVec.testBit_toNat, Nat.testBit_lt_two_pow
        (lt_of_lt_of_le h (Nat.pow_le_pow_right (by norm_num) (by omega)))]
      simp
    rw [pack_congr hzero, pack_bits (by omega), word_zero (by omega)]

/-- Every hold `quotient_by` puts for a nonzero constant divisor `d`, the cells of the quotient
`q` and the remainder `r` read as bits: `q`'s top bits that the copy shifted onto `d`'s highest
set bit would drop, packed, the stages of the product, the carries `c` of q·d + r and its top
carry, the word of q·d + r against `x`, the borrows `w` of r − d against `d`'s bits, and one plus
the top borrow. -/
def QuotientByHolds (d : ℕ) (x q r : BitVec n) (stages : ℕ → ℕ → GF256) (c w : ℕ → GF256) :
    Prop :=
  pack (Nat.log 2 d) (fun j => bit (q.getLsbD (n - Nat.log 2 d + j))) = 0 ∧
    (∀ p, p ≤ Nat.log 2 d → ByStage n d (fun k => bit (q.getLsbD k)) stages p) ∧
    (∀ k, k + 1 < n → c k + carryOut (byFinal d (fun k => bit (q.getLsbD k)) stages k)
      (bit (r.getLsbD k)) (chainIn c k) = 0) ∧
    carryOut (byFinal d (fun k => bit (q.getLsbD k)) stages (n - 1)) (bit (r.getLsbD (n - 1)))
      (chainIn c (n - 1)) = 0 ∧
    pack n (byFinal d (fun k => bit (q.getLsbD k)) stages) +
      pack n (fun k => bit (r.getLsbD k)) + word x + packedCells (n - 1) c = 0 ∧
    (∀ k, k + 1 < n →
      w k + borrowOut (bit (r.getLsbD k)) (bit (d.testBit k)) (chainIn w k) = 0) ∧
    1 + borrowOut (bit (r.getLsbD (n - 1))) (bit (d.testBit (n - 1))) (chainIn w (n - 1)) = 0

/-- Every cell of `quotient_by` as an honest prover fills it: the quotient and the remainder, the
carries of each stage of the product, the carries of q·d + r and the borrows of r − d. -/
def QuotientByHonest (d : ℕ) (x q r : BitVec n) (stages : ℕ → ℕ → GF256) (c w : ℕ → GF256) :
    Prop :=
  q = quot x (BitVec.ofNat n d) ∧ r = rem x (BitVec.ofNat n d) ∧
    (∀ p, p ≤ Nat.log 2 d → ByStageHonest n d q stages p) ∧
    (∀ k, k + 1 < n →
      c k = bit (BitVec.carry (k + 1) (BitVec.ofNat n (q.toNat * d)) r false)) ∧
    (∀ k, k + 1 < n → w k = bit (borrow (k + 1) r (BitVec.ofNat n d)))

/-- `quot`, `rem` and `mod` by a nonzero constant `d` that fits the width (`quotient_by`): the
holds pin every cell to the honest prover's, which makes `q` and `r` the quotient and the
remainder. -/
theorem quotient_by_cells (hn0 : 0 < n) (hn : n ≤ 256) {d : ℕ} (hd0 : d ≠ 0) (hd : d < 2 ^ n)
    (x q r : BitVec n) (stages : ℕ → ℕ → GF256) (c w : ℕ → GF256) :
    QuotientByHolds d x q r stages c w ↔ QuotientByHonest d x q r stages c w := by
  have hlast : n - 1 < n := by omega
  have hLn : Nat.log 2 d < n := Nat.log_lt_of_lt_pow hd0 hd
  have hdL : d % 2 ^ (Nat.log 2 d + 1) = d :=
    Nat.mod_eq_of_lt (Nat.lt_pow_succ_log_self (by norm_num) d)
  have hdv : (BitVec.ofNat n d).toNat = d := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hd]
  have hdne : BitVec.ofNat n d ≠ 0 := fun h => hd0 (by rw [← hdv, h]; simp)
  have hmulBV : q * BitVec.ofNat n d = BitVec.ofNat n (q.toNat * d) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_mul, hdv, BitVec.toNat_ofNat]
  have hbound : ∀ k, k < n →
      (bit (d.testBit k) : GF256) = bit ((BitVec.ofNat n d).getLsbD k) := fun k hk => by
    rw [BitVec.getLsbD_ofNat, decide_eq_true hk, Bool.true_and]
  have hfinal : (∀ p, p ≤ Nat.log 2 d → ByStageHonest n d q stages p) → ∀ k, k < n →
      byFinal d (fun k => bit (q.getLsbD k)) stages k =
        bit ((BitVec.ofNat n (q.toNat * d)).getLsbD k) := by
    intro hH k hk
    have hfaces := byProduct_faces q d stages (Nat.log 2 d + 1) fun p' hp' => hH p' (by omega)
    rw [hdL] at hfaces
    cases h : byProduct d (fun k => bit (q.getLsbD k)) stages (Nat.log 2 d + 1) with
    | none => exact absurd (hfaces.1.mp h) hd0
    | some acc =>
      rw [byFinal, h, Option.getD_some, hfaces.2 acc h k hk, byAcc, hdL]
  constructor
  · rintro ⟨hD, hS, hC, hT, hB, hW, hI⟩
    have hq := (dropped_iff hn q hLn.le).mp hD
    obtain ⟨hH, hlt⟩ := (byStages_iff hn0 q stages hq (Nat.log 2 d + 1) le_rfl).mp
      fun p' hp' => hS p' (by omega)
    have hH' : ∀ p, p ≤ Nat.log 2 d → ByStageHonest n d q stages p :=
      fun p hp => hH p (by omega)
    rw [hdL] at hlt
    have hfaces := hfinal hH'
    have hc : ∀ k, k + 1 < n →
        c k = bit (BitVec.carry (k + 1) (BitVec.ofNat n (q.toNat * d)) r false) := by
      rw [← add_cells]
      intro k hk
      rw [← hfaces k (by omega)]
      exact hC k hk
    have hw : ∀ k, k + 1 < n → w k = bit (borrow (k + 1) r (BitVec.ofNat n d)) := by
      rw [← sub_cells]
      intro k hk
      rw [← hbound k (by omega)]
      exact hW k hk
    have hfit : (BitVec.ofNat n (q.toNat * d)).toNat + r.toNat < 2 ^ n := by
      rw [hfaces _ hlast, add_overflow _ r c hc hn0, bit_eq_zero, decide_eq_false_iff_not] at hT
      omega
    have hsum : BitVec.ofNat n (q.toNat * d) + r = x := by
      rw [pack_congr hfaces, pack_bits hn, pack_bits hn] at hB
      exact (sum_word_eq hn _ _ x c hc).mp hB
    rw [hbound _ hlast, sub_underflow r _ w hw hn0, one_add_bit, bit_eq_zero] at hI
    have hult : r.toNat < d := by
      simpa [BitVec.ult, hdv] using hI
    obtain ⟨hq', hr'⟩ := (quot_rem_iff x (BitVec.ofNat n d) q r).mpr
      ⟨by rw [hdv]; exact hlt, by rw [hmulBV]; exact hfit, by rw [hmulBV]; exact hsum,
        fun _ => by rw [hdv]; exact hult, fun h => absurd h hdne⟩
    exact ⟨hq', hr', hH', hc, hw⟩
  · rintro ⟨hq', hr', hH', hc, hw⟩
    obtain ⟨hmul, hfit, hsum, hult, -⟩ := (quot_rem_iff x (BitVec.ofNat n d) q r).mp ⟨hq', hr'⟩
    rw [hdv] at hmul hult
    rw [hmulBV] at hfit hsum
    have hq : q.toNat * 2 ^ Nat.log 2 d < 2 ^ n :=
      lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.pow_log_le_self 2 hd0)) hmul
    have hfaces := hfinal hH'
    have hS := (byStages_iff hn0 q stages hq (Nat.log 2 d + 1) le_rfl).mpr
      ⟨fun p' hp' => hH' p' (by omega), by rw [hdL]; exact hmul⟩
    refine ⟨(dropped_iff hn q hLn.le).mpr hq, fun p hp => hS p (by omega), fun k hk => ?_, ?_, ?_,
      fun k hk => ?_, ?_⟩
    · rw [hfaces k (by omega)]
      exact (add_cells _ r c).mpr hc k hk
    · rw [hfaces _ hlast, add_overflow _ r c hc hn0, bit_eq_zero, decide_eq_false_iff_not]
      omega
    · rw [pack_congr hfaces, pack_bits hn, pack_bits hn]
      exact (sum_word_eq hn _ _ x c hc).mpr hsum
    · rw [hbound k (by omega)]
      exact (sub_cells r _ w).mpr hw k hk
    · rw [hbound _ hlast, sub_underflow r _ w hw hn0, one_add_bit, bit_eq_zero]
      simpa [BitVec.ult, hdv] using hult hdne

end QuotientBy

end Heka
