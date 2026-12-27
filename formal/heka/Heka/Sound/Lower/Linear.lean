-- SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
-- SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
-- SPDX-License-Identifier: MIT OR Apache-2.0

module

public import Heka.Prim.Linear
public import Heka.Run
public import Heka.Sound.Faces

/-!
# The lowerings without cells, on a row

Some lowerings commit no cell and hold no root, and their node steps rest on expressions alone.
`lower` builds the result's faces as expressions in the operands' faces, and `Heka.Prim.Linear`
proves each expression the face of the operation's value. We read those expressions on a row.
Where the operands' faces hold their values, as the checker's `validates` passes them (`Ready`),
the result's faces hold the value the operation gives: `lower_xor` for `xor`, and its like for each
lowering of this kind.

A select reads the value of the arm its bit picks alone (`lower_select`). G's run may leave
the other arm unevaluated on that row, and of its faces the select needs the normal form (`Formed`).

A word value's faces are read off validated faces by `word_of_ready` and `bit_of_ready`, and
`hold_word` gathers a word result's faces into `Hold`.
-/

@[expose] public section

namespace Heka.Sound

open Statement Hekate Heka.Check

variable (v : ℕ → GF256)

section Words

/-- Operand faces as `validates` passes them to a lowering that reads `reads = (word, bits)` of an
operand `width` bits wide: every bit where it reads bits, and the word or every bit where it reads
the word. -/
def Ready (reads : Bool × Bool) (width : ℕ) (f : Faces) : Prop :=
  (reads.2 = true → f.bits.length = width) ∧
    (reads.1 = true → f.word.isSome ∨ f.bits.length = width)

theorem fits_word {n : ℕ} (hn : n ≤ 256) (x : BitVec n) : Fits (.word n x) := ⟨x.isLt, hn⟩

/-- Bit `k` of a word, read off faces that give bits. -/
theorem bit_of_ready {f : Faces} {n : ℕ} {x : BitVec n} (h : Hold v f (.word n x)) {k : ℕ}
    (hk : k < f.bits.length) :
    eval v f.bits[k] = bit (x.getLsbD k) ∧ Proper f.bits[k].terms := by
  obtain ⟨_, hp, hb⟩ := h
  refine ⟨?_, hp _ (List.getElem_mem hk)⟩
  rcases hb with hb | ⟨_, hb⟩
  · simp [hb] at hk
  · rw [hb k hk]
    simp [Graph.Value.number, BitVec.testBit_toNat]

/-- Bit `k` of a word, read off faces that give every bit, by `getD` as the templates index it. -/
theorem bitD_of_ready {f : Faces} {n : ℕ} {x : BitVec n} (h : Hold v f (.word n x))
    (hlen : f.bits.length = n) {k : ℕ} (hk : k < n) :
    eval v (f.bits.getD k 0) = bit (x.getLsbD k) ∧ Proper (f.bits.getD k 0).terms := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hlen ▸ hk), Option.getD_some]
  exact bit_of_ready v h (hlen ▸ hk)

/-- Past a word's width its faces give no bit: the templates read zero there, the bit face of the
word's bit there. -/
theorem bitD_of_ready_ge {f : Faces} {n : ℕ} {x : BitVec n} (hlen : f.bits.length = n) {k : ℕ}
    (hk : n ≤ k) :
    eval v (f.bits.getD k 0) = bit (x.getLsbD k) ∧ Proper (f.bits.getD k 0).terms := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (hlen ▸ hk), Option.getD_none,
    BitVec.getLsbD_of_ge x k hk]
  exact ⟨(eval_zero v).1.trans (by simp [bit]), (eval_zero v).2⟩

/-- A word's word face, read off faces that give the word or every bit. -/
theorem word_of_ready {f : Faces} {n : ℕ} {x : BitVec n} (h : Hold v f (.word n x))
    (hn : n ≤ 256) (hn0 : 0 < n) (hw : f.word.isSome ∨ f.bits.length = n) :
    eval v f.wordOf = word x ∧ Proper f.wordOf.terms := by
  refine eval_wordOf v h (fits_word hn x) ?_
  rcases hw with hw | hw
  · exact .inl hw
  · right
    intro hnil
    rw [hnil, List.length_nil] at hw
    omega

/-- Faces of a word result: a word that reads the word's face wherever the faces give one, and
where they give bits, one per place, each reading the word's bit. -/
theorem hold_word {f : Faces} {n : ℕ} {r : BitVec n}
    (hw : ∀ p ∈ f.word, eval v p = word r ∧ Proper p.terms)
    (hb : f.bits = [] ∨ f.bits.length = n ∧
      ∀ k (hk : k < f.bits.length), eval v f.bits[k] = bit (r.getLsbD k) ∧ Proper f.bits[k].terms) :
    Hold v f (.word n r) := by
  refine ⟨hw, ?_, ?_⟩
  · intro p hp
    rcases hb with hb | ⟨_, hb⟩
    · rw [hb] at hp
      cases hp
    · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hp
      exact (hb k hk).2
  · rcases hb with hb | ⟨hlen, hb⟩
    · exact .inl hb
    · refine .inr ⟨hlen, fun k hk => ?_⟩
      rw [(hb k hk).1]
      simp [Graph.Value.number, BitVec.testBit_toNat]

/-- `xor` (`gate`, `Xor`): the sum of the word faces and of each pair of bit faces. -/
theorem lower_xor {e : Entry} {s : Site} (he : e.lowering = .gate .xor) {n : ℕ} (hn : n ≤ 256)
    (hn0 : 0 < n) {x y : BitVec n} (hx : Hold v (s.op 0) (.word n x))
    (hy : Hold v (s.op 1) (.word n y)) (rx : Ready (s.needWord, s.needBits) n (s.op 0))
    (ry : Ready (s.needWord, s.needBits) n (s.op 1)) :
    Hold v (lower e s).out (.word n (x ^^^ y)) := by
  simp only [lower, he]
  apply hold_word
  · intro p hp
    cases hw : s.needWord with
    | false => simp [hw] at hp
    | true =>
      simp only [hw, ↓reduceIte, Option.mem_def, Option.some.injEq] at hp
      subst hp
      obtain ⟨ex, px⟩ := word_of_ready v hx hn hn0 (rx.2 hw)
      obtain ⟨ey, py⟩ := word_of_ready v hy hn hn0 (ry.2 hw)
      obtain ⟨e, p⟩ := add_eval v px py
      exact ⟨by rw [e, ex, ey, word_xor hn], p⟩
  · cases hb : s.needBits with
    | false => exact .inl (by simp)
    | true =>
      have lx := rx.1 hb
      have ly := ry.1 hb
      simp only [↓reduceIte]
      refine .inr ⟨by simp [lx, ly], fun k hk => ?_⟩
      have hk' : k < n := by simpa [lx, ly] using hk
      obtain ⟨ex, px⟩ := bit_of_ready v hx (lx ▸ hk')
      obtain ⟨ey, py⟩ := bit_of_ready v hy (ly ▸ hk')
      obtain ⟨e, p⟩ := add_eval v px py
      simp only [List.getElem_map, List.getElem_zip]
      exact ⟨by rw [e, ex, ey, xor_bit], p⟩

/-- `give`'s faces of a word result: its bits, and their word packed, each where the readers take
it. -/
theorem hold_give {s : Site} {n : ℕ} (hn : n ≤ 256) {r : BitVec n} {bits : List Poly}
    (hlen : bits.length = n)
    (hb : ∀ k (hk : k < bits.length), eval v bits[k] = bit (r.getLsbD k) ∧ Proper bits[k].terms) :
    Hold v (s.give bits) (.word n r) := by
  have hp : ∀ p ∈ bits, Proper p.terms := by
    intro p hp
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hp
    exact (hb k hk).2
  apply hold_word
  · intro p hp'
    simp only [Site.give] at hp'
    split at hp'
    · cases hp'
      obtain ⟨e, pr⟩ := eval_pack v bits (hlen ▸ hn) hp
      refine ⟨?_, pr⟩
      rw [e, hlen, ← pack_bits hn r]
      apply pack_congr
      intro k hk
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hlen ▸ hk), Option.getD_some]
      exact (hb k (hlen ▸ hk)).1
    · cases hp'
  · simp only [Site.give]
    split
    · exact .inr ⟨hlen, hb⟩
    · exact .inl rfl

/-- The bits of a word result built place by place, each a function of its place. -/
theorem hold_give_range {s : Site} {n : ℕ} (hn : n ≤ 256) {r : BitVec n} (f : ℕ → Poly)
    (hf : ∀ k, k < n → eval v (f k) = bit (r.getLsbD k) ∧ Proper (f k).terms) :
    Hold v (s.give ((List.range n).map f)) (.word n r) := by
  apply hold_give v hn (by simp)
  intro k hk
  have hk' : k < n := by simpa using hk
  simpa using hf k hk'

/-- `and` (`gate`, `And`): the product of each pair of bit faces. -/
theorem lower_and {e : Entry} {s : Site} (he : e.lowering = .gate .and) {n : ℕ} (hn : n ≤ 256)
    {x y : BitVec n} (hx : Hold v (s.op 0) (.word n x)) (hy : Hold v (s.op 1) (.word n y))
    (lx : (s.op 0).bits.length = n) (ly : (s.op 1).bits.length = n) :
    Hold v (lower e s).out (.word n (x &&& y)) := by
  simp only [lower, he]
  apply hold_give v hn (by simp [lx, ly])
  intro k hk
  have hk' : k < n := by simpa [lx, ly] using hk
  obtain ⟨ex, px⟩ := bit_of_ready v hx (lx ▸ hk')
  obtain ⟨ey, py⟩ := bit_of_ready v hy (ly ▸ hk')
  obtain ⟨e, p⟩ := mul_eval v px py
  simp only [List.getElem_map, List.getElem_zip]
  exact ⟨by rw [e, ex, ey, and_bit], p⟩

/-- `or` (`gate`, `Or`): a + b + a·b of each pair of bit faces. -/
theorem lower_or {e : Entry} {s : Site} (he : e.lowering = .gate .or) {n : ℕ} (hn : n ≤ 256)
    {x y : BitVec n} (hx : Hold v (s.op 0) (.word n x)) (hy : Hold v (s.op 1) (.word n y))
    (lx : (s.op 0).bits.length = n) (ly : (s.op 1).bits.length = n) :
    Hold v (lower e s).out (.word n (x ||| y)) := by
  simp only [lower, he]
  apply hold_give v hn (by simp [lx, ly])
  intro k hk
  have hk' : k < n := by simpa [lx, ly] using hk
  obtain ⟨ex, px⟩ := bit_of_ready v hx (lx ▸ hk')
  obtain ⟨ey, py⟩ := bit_of_ready v hy (ly ▸ hk')
  obtain ⟨e₁, p₁⟩ := add_eval v px py
  obtain ⟨e₂, p₂⟩ := mul_eval v px py
  obtain ⟨e₃, p₃⟩ := add_eval v p₁ p₂
  simp only [List.getElem_map, List.getElem_zip]
  exact ⟨by rw [e₃, e₁, e₂, ex, ey, or_bit], p₃⟩

/-- A move of bits alone (`index`): the result's bit at each place is a bit of the operand or
zero, read off the operand's faces by `getD`. -/
theorem lower_moved {s : Site} {n : ℕ} (hn : n ≤ 256) {x r : BitVec n}
    (hx : Hold v (s.op 0) (.word n x)) (lx : (s.op 0).bits.length = n) (f : ℕ → Poly)
    (hf : ∀ k, k < n → (∃ j, f k = (s.op 0).bits.getD j 0 ∧ r.getLsbD k = x.getLsbD j) ∨
      (f k = 0 ∧ r.getLsbD k = false)) :
    Hold v (s.give ((List.range n).map f)) (.word n r) := by
  apply hold_give_range v hn f
  intro k hk
  rcases hf k hk with ⟨j, hj, hr⟩ | ⟨hj, hr⟩
  · rw [hj, hr]
    rcases Nat.lt_or_ge j n with h | h
    · exact bitD_of_ready v hx lx h
    · exact bitD_of_ready_ge v lx h
  · rw [hj, hr]
    exact ⟨(eval_zero v).1.trans (by simp [bit]), (eval_zero v).2⟩

/-- `shl` by `a` (`index`, `Shl`). -/
theorem lower_shl {e : Entry} {s : Site} {a : ℕ} (he : e.lowering = .index (.shl a)) {n : ℕ}
    (hn : n ≤ 256) {x : BitVec n} (hx : Hold v (s.op 0) (.word n x))
    (lx : (s.op 0).bits.length = n) :
    Hold v (lower e s).out (.word n (x <<< a)) := by
  simp only [lower, he, lx]
  apply lower_moved v hn hx lx
  intro k hk
  rw [shl_bits x a k hk]
  split
  · exact .inl ⟨k - a, rfl, rfl⟩
  · exact .inr ⟨rfl, rfl⟩

/-- `shr` by `a` (`index`, `Shr`). -/
theorem lower_shr {e : Entry} {s : Site} {a : ℕ} (he : e.lowering = .index (.shr a)) {n : ℕ}
    (hn : n ≤ 256) {x : BitVec n} (hx : Hold v (s.op 0) (.word n x))
    (lx : (s.op 0).bits.length = n) :
    Hold v (lower e s).out (.word n (x >>> a)) := by
  simp only [lower, he, lx]
  apply lower_moved v hn hx lx
  intro k _
  exact .inl ⟨k + a, rfl, shr_bits x a k⟩

/-- `rotl` by `a` below the width (`index`, `Rotl`). -/
theorem lower_rotl {e : Entry} {s : Site} {a : ℕ} (he : e.lowering = .index (.rotl a)) {n : ℕ}
    (hn : n ≤ 256) (ha : a < n) {x : BitVec n} (hx : Hold v (s.op 0) (.word n x))
    (lx : (s.op 0).bits.length = n) :
    Hold v (lower e s).out (.word n (x.rotateLeft a)) := by
  simp only [lower, he, lx]
  apply lower_moved v hn hx lx
  intro k hk
  exact .inl ⟨(k + n - a) % n, rfl, rotl_bits x ha hk⟩

/-- `rotr` by `a` below the width (`index`, `Rotr`). -/
theorem lower_rotr {e : Entry} {s : Site} {a : ℕ} (he : e.lowering = .index (.rotr a)) {n : ℕ}
    (hn : n ≤ 256) (ha : a < n) {x : BitVec n} (hx : Hold v (s.op 0) (.word n x))
    (lx : (s.op 0).bits.length = n) :
    Hold v (lower e s).out (.word n (x.rotateRight a)) := by
  simp only [lower, he, lx]
  apply lower_moved v hn hx lx
  intro k hk
  exact .inl ⟨(k + a) % n, rfl, rotr_bits x ha hk⟩

/-- `rem` and `mod` by 2^b, `b` below the width (`index`, `Low`). -/
theorem lower_low {e : Entry} {s : Site} {b : ℕ} (he : e.lowering = .index (.low b)) {n : ℕ}
    (hn : n ≤ 256) (hb : b < n) {x : BitVec n} (hx : Hold v (s.op 0) (.word n x))
    (lx : (s.op 0).bits.length = n) :
    Hold v (lower e s).out (.word n (rem x (BitVec.ofNat n (2 ^ b)))) := by
  simp only [lower, he, lx]
  apply lower_moved v hn hx lx
  intro k _
  rw [low_bits hb x k]
  split
  · exact .inl ⟨k, rfl, by simp_all⟩
  · exact .inr ⟨rfl, by simp_all⟩

/-- `not` (`not`): one plus each bit face, and the word face plus the all-ones word. -/
theorem lower_not {e : Entry} {s : Site} (he : e.lowering = .not) {n : ℕ} (hn : n ≤ 64)
    (hn0 : 0 < n) (hw : e.width = n) {x : BitVec n} (hx : Hold v (s.op 0) (.word n x))
    (rx : Ready (s.needWord, s.needBits) n (s.op 0)) :
    Hold v (lower e s).out (.word n (~~~x)) := by
  have h256 : n ≤ 256 := by omega
  simp only [lower, he, hw]
  apply hold_word
  · intro p hp
    cases hnw : s.needWord with
    | false => simp [hnw] at hp
    | true =>
      simp only [hnw, ↓reduceIte, Option.mem_def, Option.some.injEq] at hp
      subst hp
      have hmask : mask n = (BitVec.allOnes n).toNat := by
        simp [mask, BitVec.toNat_allOnes, show n < 128 by omega]
      have hlt : mask n < 2 ^ Coords.width GF256 := by
        rw [hmask, ← toNat_word h256]
        exact Coords.toNat_lt _
      obtain ⟨ex, px⟩ := word_of_ready v hx h256 hn0 (rx.2 hnw)
      obtain ⟨ec, pc⟩ := const_eval v hlt
      obtain ⟨e, p⟩ := add_eval v px pc
      refine ⟨?_, p⟩
      rw [e, ex, ec, ← not_word h256]
      congr 1
      rw [hmask]
      rfl
  · cases hnb : s.needBits with
    | false => exact .inl (by simp)
    | true =>
      have lx := rx.1 hnb
      simp only [↓reduceIte]
      refine .inr ⟨by simp [lx], fun k hk => ?_⟩
      have hk' : k < (s.op 0).bits.length := by simpa using hk
      obtain ⟨ex, px⟩ := bit_of_ready v hx hk'
      obtain ⟨e₁, p₁⟩ := add_eval v (eval_one v).2 px
      simp only [List.getElem_map]
      refine ⟨?_, p₁⟩
      rw [e₁, (eval_one v).1, ex, one_add_bit, BitVec.getLsbD_not]
      simp [show k < n by omega]

/-- Widening to `m` bits (`widen`): the same word face, and the bits padded with zeros. -/
theorem lower_widen {e : Entry} {s : Site} {m : ℕ} (he : e.lowering = .widen m) {n : ℕ}
    (hnm : n ≤ m) (hm : m ≤ 256) (hn0 : 0 < n) {x : BitVec n}
    (hx : Hold v (s.op 0) (.word n x)) (rx : Ready (s.needWord, s.needBits) n (s.op 0)) :
    Hold v (lower e s).out (.word m (x.setWidth m)) := by
  have hn : n ≤ 256 := le_trans hnm hm
  simp only [lower, he]
  apply hold_word
  · intro p hp
    cases hnw : s.needWord with
    | false => simp [hnw] at hp
    | true =>
      simp only [hnw, ↓reduceIte, Option.mem_def, Option.some.injEq] at hp
      subst hp
      obtain ⟨ex, px⟩ := word_of_ready v hx hn hn0 (rx.2 hnw)
      exact ⟨by rw [ex, widen_word hnm hm], px⟩
  · cases hnb : s.needBits with
    | false => exact .inl (by simp)
    | true =>
      have lx := rx.1 hnb
      simp only [↓reduceIte, lx]
      refine .inr ⟨by simp; omega, fun k hk => ?_⟩
      have hkm : k < m := by simp at hk; omega
      rw [widen_bits x k hkm]
      rcases Nat.lt_or_ge k n with h | h
      · rw [List.getElem_append_left (by simpa [lx] using h)]
        simp only [h, ↓reduceIte]
        exact bit_of_ready v hx (lx ▸ h)
      · rw [List.getElem_append_right (by simpa [lx] using h)]
        simp only [List.getElem_replicate, show ¬k < n by omega, ↓reduceIte]
        exact ⟨(eval_zero v).1.trans (by simp [bit]), (eval_zero v).2⟩

end Words

section Values

theorem bits_le (t : Graph.Tower) : t.bits ≤ 256 := by cases t <;> decide

theorem bits_pos (t : Graph.Tower) : 0 < t.bits := by cases t <;> decide

theorem lt_width_of_lt {c w : ℕ} (hc : c < 2 ^ w) (hw : w ≤ 256) :
    c < 2 ^ Coords.width GF256 := by
  rw [level_gf256.width]
  exact lt_of_lt_of_le hc (Nat.pow_le_pow_right (by norm_num) hw)

theorem fits_field {t : Graph.Tower} {c : ℕ} (hc : c < 2 ^ t.bits) : Fits (.field t c) :=
  ⟨hc, bits_le t⟩

theorem face_field (t : Graph.Tower) (c : ℕ) : face (.field t c) = coef c := rfl

/-- A one-bit word's face is the face of its one bit. -/
theorem word_one (b : BitVec 1) : word b = bit (b.getLsbD 0) := by
  rw [← BitVec.testBit_toNat]
  rcases (by omega : b.toNat = 0 ∨ b.toNat = 1) with h | h
  · rw [word, h]
    exact coef_zero.trans (by simp [bit])
  · rw [word, h]
    exact coef_one.trans (by simp [bit])

/-- A product on the coordinates of a level whose field lifts into GF(2²⁵⁶) keeping coordinates
is GF(2²⁵⁶)'s product of the elements of those coordinates. -/
theorem coef_lift_mul {K : Type*} [Add K] [Mul K] [Coords K] (f : K → GF256)
    (hf : ∀ x, Coords.toNat (f x) = Coords.toNat x) (hmul : ∀ x y, f (x * y) = f x * f y)
    (mul : ℕ → ℕ → ℕ) (hm : ∀ x y : K, Coords.toNat (x * y) = mul (Coords.toNat x) (Coords.toNat y))
    {c d : ℕ} (hc : c < 2 ^ Coords.width K) (hd : d < 2 ^ Coords.width K) :
    coef (mul c d) = coef c * coef d := by
  have lift : ∀ x : K, coef (Coords.toNat x) = f x := fun x => by rw [← hf x, coef_toNat]
  have ec : Coords.toNat (Coords.ofNat c : K) = c := Coords.toNat_ofNat c hc
  have ed : Coords.toNat (Coords.ofNat d : K) = d := Coords.toNat_ofNat d hd
  rw [← ec, ← ed, ← hm, lift, lift, lift, hmul]

/-- Each level's product on coordinates, `Tower.mul`, is GF(2²⁵⁶)'s product of the lifts. -/
theorem coef_mul_level (t : Graph.Tower) {c d : ℕ} (hc : c < 2 ^ t.bits) (hd : d < 2 ^ t.bits) :
    coef (t.mul c d) = coef c * coef d := by
  cases t with
  | gf8 =>
    exact coef_lift_mul GF8.toGF256 GF8.toNat_toGF256 GF8.toGF256_mul mul8 toNat_mul8
      (by rw [level_gf8.width]; exact hc) (by rw [level_gf8.width]; exact hd)
  | gf16 =>
    exact coef_lift_mul GF16.toGF256 GF16.toNat_toGF256 GF16.toGF256_mul mul16 toNat_mul16
      (by rw [level_gf16.width]; exact hc) (by rw [level_gf16.width]; exact hd)
  | gf32 =>
    exact coef_lift_mul GF32.toGF256 GF32.toNat_toGF256 GF32.toGF256_mul mul32 toNat_mul32
      (by rw [level_gf32.width]; exact hc) (by rw [level_gf32.width]; exact hd)
  | gf64 =>
    exact coef_lift_mul GF64.toGF256 GF64.toNat_toGF256 GF64.toGF256_mul mul64 toNat_mul64
      (by rw [level_gf64.width]; exact hc) (by rw [level_gf64.width]; exact hd)
  | gf128 =>
    exact coef_lift_mul GF128.toGF256 GF128.toNat_toGF256 GF128.toGF256_mul mul128 toNat_mul128
      (by rw [level_gf128.width]; exact hc) (by rw [level_gf128.width]; exact hd)
  | gf256 =>
    have hc' : c < 2 ^ Coords.width GF256 := by rw [level_gf256.width]; exact hc
    have hd' : d < 2 ^ Coords.width GF256 := by rw [level_gf256.width]; exact hd
    exact (congrArg coef (mul256_eq hc' hd')).trans (coef_toNat _)

/-- Bit `k` of any value, read off faces that give every bit, by `getD` as the templates index
it. -/
theorem bitD_of_hold {f : Faces} {val : Graph.Value} (h : Hold v f val)
    (hlen : f.bits.length = val.width) {k : ℕ} (hk : k < val.width) :
    eval v (f.bits.getD k 0) = bit (val.number.testBit k) ∧ Proper (f.bits.getD k 0).terms := by
  obtain ⟨_, hp, hb⟩ := h
  have hk' : k < f.bits.length := hlen ▸ hk
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk', Option.getD_some]
  refine ⟨?_, hp _ (List.getElem_mem hk')⟩
  rcases hb with hb | ⟨_, hb⟩
  · simp [hb] at hk'
  · exact hb k hk'

/-- Faces of a value that give its word alone. -/
theorem hold_word_only {f : Faces} {val : Graph.Value} (hb : f.bits = [])
    (hw : ∀ p ∈ f.word, eval v p = face val ∧ Proper p.terms) : Hold v f val :=
  ⟨hw, by simp [hb], .inl hb⟩

/-- `bit` at `p` inside the value (`index`, `Bit`): the operand's bit face there, read as a word
of one bit. -/
theorem lower_bit {e : Entry} {s : Site} {p : ℕ} (he : e.lowering = .index (.bit p))
    {val : Graph.Value} (hx : Hold v (s.op 0) val) (lx : (s.op 0).bits.length = val.width)
    (hp : p < val.width) :
    Hold v (lower e s).out (.ofBool (val.number.testBit p)) := by
  simp only [lower, he]
  apply hold_give v (by norm_num) (by simp)
  intro k hk
  have hk0 : k = 0 := by simpa using hk
  subst hk0
  simp only [List.getElem_cons_zero, BitVec.getLsbD_ofBool]
  exact bitD_of_hold v hx lx hp

/-- A result built from bits alone holds any value whose bits they are, a word or a tower
element. -/
theorem hold_give_value {s : Site} {val : Graph.Value} (hv : Fits val) {bits : List Poly}
    (hlen : bits.length = val.width)
    (hb : ∀ k (hk : k < bits.length),
      eval v bits[k] = bit (val.number.testBit k) ∧ Proper bits[k].terms) :
    Hold v (s.give bits) val := by
  have hp : ∀ p ∈ bits, Proper p.terms := by
    intro p hp
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hp
    exact (hb k hk).2
  refine ⟨fun p hp' => ?_, fun p hp' => ?_, ?_⟩
  · simp only [Site.give] at hp'
    split at hp'
    · cases hp'
      obtain ⟨e, pr⟩ := eval_pack v bits (hlen ▸ hv.2) hp
      refine ⟨?_, pr⟩
      rw [e, hlen, face, ← pack_testBit hv.2 hv.1]
      apply pack_congr
      intro k hk
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hlen ▸ hk), Option.getD_some]
      exact (hb k (hlen ▸ hk)).1
    · cases hp'
  · simp only [Site.give] at hp'
    split at hp'
    · exact hp p hp'
    · cases hp'
  · simp only [Site.give]
    split
    · exact .inr ⟨hlen, fun k hk => (hb k hk).1⟩
    · exact .inl rfl

/-- The operands' bit faces laid end to end, the first lowest, are the bits of `concat` of their
values. -/
theorem flat_bits {fs : List Faces} {vals : List Graph.Value}
    (h : List.Forall₂ (fun f val => Hold v f val ∧ f.bits.length = val.width) fs vals) :
    (fs.flatMap fun f : Faces => f.bits).length = (vals.map Graph.Value.width).sum ∧
      ∀ j, j < (vals.map Graph.Value.width).sum →
        eval v ((fs.flatMap fun f : Faces => f.bits).getD j 0) = bit ((concat (vals.map fun u =>
          ⟨u.width, BitVec.ofNat u.width u.number⟩)).2.getLsbD j) ∧
        Proper ((fs.flatMap fun f : Faces => f.bits).getD j 0).terms := by
  induction h with
  | nil => exact ⟨rfl, fun j hj => absurd hj (by simp)⟩
  | @cons f val fs vals hfv _ ih =>
    obtain ⟨hl, hb⟩ := ih
    obtain ⟨hold, lf⟩ := hfv
    refine ⟨by simp [hl, lf], fun j hj => ?_⟩
    simp only [List.map_cons, List.sum_cons] at hj
    have hcat : (concat ((val :: vals).map fun u =>
        (⟨u.width, BitVec.ofNat u.width u.number⟩ : Σ w, BitVec w))).2.getLsbD j =
        if j < val.width then (BitVec.ofNat val.width val.number).getLsbD j
        else (concat (vals.map fun u =>
          (⟨u.width, BitVec.ofNat u.width u.number⟩ : Σ w, BitVec w))).2.getLsbD
            (j - val.width) :=
      BitVec.getLsbD_append
    simp only [List.flatMap_cons]
    rw [hcat]
    rcases Nat.lt_or_ge j val.width with h | h
    · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by rw [lf]; exact h),
        ← List.getD_eq_getElem?_getD, ite_eq_left h, BitVec.getLsbD_ofNat, decide_eq_true h,
        Bool.true_and]
      exact bitD_of_hold v hold lf h
    · rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [lf]; exact h),
        ← List.getD_eq_getElem?_getD, lf, ite_eq_right (by omega : ¬j < val.width)]
      exact hb (j - val.width) (by omega)

/-- `slice` (`index`, `Slice`): bits `start` up to `stop` of the operands' bit faces laid end to
end, the first lowest, hold any value whose bits are the slice of the operands' values. -/
theorem lower_slice {e : Entry} {s : Site} {a b total : ℕ}
    (he : e.lowering = .index (.slice a b total)) {vals : List Graph.Value}
    (hops : List.Forall₂ (fun f val => Hold v f val ∧ f.bits.length = val.width) s.operands
      vals)
    (hb : b ≤ (vals.map Graph.Value.width).sum) {val : Graph.Value} (hv : Fits val)
    (hvw : val.width = b - a)
    (hval : val.number = (slice (vals.map fun u => ⟨u.width, BitVec.ofNat u.width u.number⟩) a
      (b - a)).toNat) :
    Hold v (lower e s).out val := by
  simp only [lower, he]
  obtain ⟨hlen, hbits⟩ := flat_bits v hops
  apply hold_give_value v hv (by rw [List.length_take, List.length_drop, hlen, hvw]; omega)
  intro k hk
  have hk' : k < b - a := by
    rw [List.length_take, List.length_drop, hlen] at hk
    omega
  have hj : a + k < (s.operands.flatMap (·.bits)).length := by rw [hlen]; omega
  rw [List.getElem_take, List.getElem_drop]
  obtain ⟨e₁, p₁⟩ := hbits (a + k) (by omega)
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some] at e₁ p₁
  refine ⟨?_, p₁⟩
  rw [e₁, hval, BitVec.testBit_toNat, slice, BitVec.getLsbD_extractLsb', decide_eq_true hk',
    Bool.true_and]

/-- Widening a tower element to a wider level (`widen`): the same word face, the element's
coordinates read at the wider level, and the bits padded with zeros. -/
theorem lower_widen_field {e : Entry} {s : Site} {m : ℕ} (he : e.lowering = .widen m)
    {t t' : Graph.Tower} (htt : t.bits ≤ t'.bits) (hm : m = t'.bits) {c : ℕ}
    (hc : c < 2 ^ t.bits) (hx : Hold v (s.op 0) (.field t c))
    (rx : Ready (s.needWord, s.needBits) t.bits (s.op 0)) :
    Hold v (lower e s).out (.field t' c) := by
  simp only [lower, he]
  obtain ⟨hw, hp, hb⟩ := hx
  refine ⟨fun p hp' => ?_, fun p hp' => ?_, ?_⟩
  · cases hnw : s.needWord with
    | false => simp [hnw] at hp'
    | true =>
      simp only [hnw, ↓reduceIte, Option.mem_def, Option.some.injEq] at hp'
      subst hp'
      have hne : (s.op 0).word.isSome ∨ (s.op 0).bits ≠ [] := by
        rcases rx.2 hnw with h | h
        · exact .inl h
        · exact .inr fun hnil => by
            rw [hnil] at h
            have := bits_pos t
            simp at h
            omega
      exact eval_wordOf v (val := .field t c) ⟨hw, hp, hb⟩ (fits_field hc) hne
  · cases hnb : s.needBits with
    | false => simp [hnb] at hp'
    | true =>
      simp only [hnb, ↓reduceIte, List.mem_append, List.mem_replicate] at hp'
      rcases hp' with hp' | ⟨-, rfl⟩
      · exact hp p hp'
      · exact (eval_zero v).2
  · cases hnb : s.needBits with
    | false => exact .inl (by simp)
    | true =>
      have lx := rx.1 hnb
      simp only [↓reduceIte]
      refine .inr ⟨by simp [lx, Graph.Value.width]; omega, fun k hk => ?_⟩
      have hbits := hb.resolve_left fun hnil => by
        rw [hnil] at lx
        have := bits_pos t
        simp at lx
        omega
      rcases Nat.lt_or_ge k t.bits with h | h
      · rw [List.getElem_append_left (by simpa [lx] using h)]
        exact hbits.2 k (by simpa [lx] using h)
      · rw [List.getElem_append_right (by simpa [lx] using h)]
        simp only [List.getElem_replicate]
        rw [(eval_zero v).1, Graph.Value.number, Nat.testBit_lt_two_pow
          (lt_of_lt_of_le hc (Nat.pow_le_pow_right (by norm_num) h))]
        simp [bit]

/-- `+` and its like on tower elements (`fieldAdd`): the sum of the word faces. -/
theorem lower_fieldAdd {e : Entry} {s : Site} (he : e.lowering = .fieldAdd) {t : Graph.Tower}
    {c d : ℕ} (hc : c < 2 ^ t.bits) (hd : d < 2 ^ t.bits)
    (hx : Hold v (s.op 0) (.field t c)) (hy : Hold v (s.op 1) (.field t d))
    (rx : (s.op 0).word.isSome ∨ (s.op 0).bits ≠ [])
    (ry : (s.op 1).word.isSome ∨ (s.op 1).bits ≠ []) :
    Hold v (lower e s).out (.field t (c ^^^ d)) := by
  simp only [lower, he]
  apply hold_word_only v rfl
  intro q hq
  cases hnw : s.needWord with
  | false => simp [hnw] at hq
  | true =>
    simp only [hnw, ↓reduceIte, Option.mem_def, Option.some.injEq] at hq
    subst hq
    obtain ⟨ex, px⟩ := eval_wordOf v hx (fits_field hc) rx
    obtain ⟨ey, py⟩ := eval_wordOf v hy (fits_field hd) ry
    obtain ⟨e, p⟩ := add_eval v px py
    refine ⟨?_, p⟩
    rw [e, ex, ey, face_field, face_field, face_field]
    exact (coef_xor (lt_width_of_lt hc (bits_le t)) (lt_width_of_lt hd (bits_le t))).symm

/-- `*` on tower elements (`fieldMul`): the product of the word faces. -/
theorem lower_fieldMul {e : Entry} {s : Site} (he : e.lowering = .fieldMul) {t : Graph.Tower}
    {c d : ℕ} (hc : c < 2 ^ t.bits) (hd : d < 2 ^ t.bits)
    (hx : Hold v (s.op 0) (.field t c)) (hy : Hold v (s.op 1) (.field t d))
    (rx : (s.op 0).word.isSome ∨ (s.op 0).bits ≠ [])
    (ry : (s.op 1).word.isSome ∨ (s.op 1).bits ≠ []) :
    Hold v (lower e s).out (.field t (t.mul c d)) := by
  simp only [lower, he]
  apply hold_word_only v rfl
  intro q hq
  cases hnw : s.needWord with
  | false => simp [hnw] at hq
  | true =>
    simp only [hnw, ↓reduceIte, Option.mem_def, Option.some.injEq] at hq
    subst hq
    obtain ⟨ex, px⟩ := eval_wordOf v hx (fits_field hc) rx
    obtain ⟨ey, py⟩ := eval_wordOf v hy (fits_field hd) ry
    obtain ⟨e, p⟩ := mul_eval v px py
    refine ⟨?_, p⟩
    rw [e, ex, ey, face_field, face_field, face_field]
    exact (coef_mul_level t hc hd).symm

/-- On a row where its condition reads a bit, `choose` reads
the arm the bit picks, whatever the other arm reads on that row. -/
theorem eval_pick {c x y : Poly} {b : Bool} (hc : Proper c.terms) (ec : eval v c = bit b)
    (hx : Proper x.terms) (hy : Proper y.terms) :
    eval v (choose c x y) = eval v (if b then x else y) ∧ Proper (choose c x y).terms := by
  obtain ⟨e, p⟩ := eval_choose v hc hx hy
  refine ⟨?_, p⟩
  rw [e, ec, select_face]
  cases b <;> rfl

/-- `if` on a bit (`select`): y + c·(x + y) of the arms' word faces and of each pair of their bit
faces, the face of the arm the bit picks. Of the other arm it takes the normal form alone. -/
theorem lower_select {e : Entry} {s : Site} (he : e.lowering = .select) {cb : BitVec 1}
    {val : Graph.Value} (hc : Hold v (s.op 0) (.word 1 cb))
    (rc : (s.op 0).word.isSome ∨ (s.op 0).bits.length = 1)
    (hp : Hold v (s.op (if cb.getLsbD 0 then 1 else 2)) val) (fp : Fits val)
    (wp : val.width = scalarBits e.result) (w0 : 0 < scalarBits e.result)
    (rp : Ready (s.needWord, s.needBits) val.width (s.op (if cb.getLsbD 0 then 1 else 2)))
    (ho : Formed (s.op (if cb.getLsbD 0 then 2 else 1))) :
    Hold v (lower e s).out val := by
  obtain ⟨ec, pc⟩ := word_of_ready v hc (by norm_num) (by norm_num) rc
  rw [word_one] at ec
  have words : s.needWord = true →
      Proper (s.op 1).wordOf.terms ∧ Proper (s.op 2).wordOf.terms ∧
        eval v (if cb.getLsbD 0 then (s.op 1).wordOf else (s.op 2).wordOf) = face val := by
    intro hnw
    have hne : (s.op (if cb.getLsbD 0 then 1 else 2)).word.isSome ∨
        (s.op (if cb.getLsbD 0 then 1 else 2)).bits ≠ [] := by
      rcases rp.2 hnw with h | h
      · exact .inl h
      · right
        intro hnil
        rw [hnil, List.length_nil] at h
        omega
    obtain ⟨ep, pp⟩ := eval_wordOf v hp fp hne
    cases hbit : cb.getLsbD 0 <;> simp only [hbit, ↓reduceIte, Bool.false_eq_true] at ep pp ho ⊢
    · exact ⟨ho.wordOf, pp, ep⟩
    · exact ⟨pp, ho.wordOf, ep⟩
  have bits : s.needBits = true → ∀ k, k < scalarBits e.result →
      Proper ((s.op 1).bits.getD k 0).terms ∧ Proper ((s.op 2).bits.getD k 0).terms ∧
        eval v (if cb.getLsbD 0 then (s.op 1).bits.getD k 0 else (s.op 2).bits.getD k 0) =
          bit (val.number.testBit k) := by
    intro hnb k hk
    obtain ⟨ep, pp⟩ := bitD_of_hold v hp (rp.1 hnb) (wp ▸ hk)
    cases hbit : cb.getLsbD 0 <;> simp only [hbit, ↓reduceIte, Bool.false_eq_true] at ep pp ho ⊢
    · exact ⟨ho.bit k, pp, ep⟩
    · exact ⟨pp, ho.bit k, ep⟩
  simp only [lower, he]
  refine ⟨?_, ?_, ?_⟩
  · intro q hq
    cases hnw : s.needWord with
    | false => simp [hnw] at hq
    | true =>
      simp only [hnw, ↓reduceIte, Option.mem_def, Option.some.injEq] at hq
      subst hq
      obtain ⟨pa, pb, ep⟩ := words hnw
      obtain ⟨e, p⟩ := eval_pick v pc ec pa pb
      exact ⟨e.trans ep, p⟩
  · cases hnb : s.needBits with
    | false => simp
    | true =>
      intro q hq
      simp only [↓reduceIte, List.mem_map, List.mem_range] at hq
      obtain ⟨k, hk, rfl⟩ := hq
      obtain ⟨pa, pb, -⟩ := bits hnb k hk
      exact (eval_choose v pc pa pb).2
  · cases hnb : s.needBits with
    | false => exact .inl (by simp)
    | true =>
      simp only [↓reduceIte]
      refine .inr ⟨by rw [List.length_map, List.length_range, wp], fun k hk => ?_⟩
      have hk' : k < scalarBits e.result := by simpa using hk
      obtain ⟨pa, pb, ep⟩ := bits hnb k hk'
      simp only [List.getElem_map, List.getElem_range]
      exact (eval_pick v pc ec pa pb).1.trans ep

end Values

end Heka.Sound
