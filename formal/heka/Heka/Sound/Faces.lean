-- SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
-- SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
-- SPDX-License-Identifier: MIT OR Apache-2.0

module

public import Heka.Face
public import Heka.Sound.Poly

/-!
# Faces on a row

Each lowering's theorem in `Heka.Prim` speaks of field elements, while the checker holds Π to
polynomials it builds from templates (`Heka.Check.Roots`). The proof needs the two to meet, and
they meet on a row. Reading a row is a ring homomorphism on every polynomial the checker builds
(`add_eval`, `mul_eval`). Each template is made of six generic functions the theorems reason
about, `carryOut`, `borrowOut`, `chainIn`, `digit`, `choose` and `pack`. Reading a row carries
each of them over the polynomials to the same function over the field (`eval_carryOut` to
`eval_pack`), and a theorem of `Heka.Prim` then applies to the cells as they stand on the row.

A value stands in constraints by its faces (`Heka.Face`): its word face, the element whose
tower coordinates are its bits (`face`), and the faces of its bits. `Hold` says that the faces
the checker gives a value take that value's faces on a row. Each lowering's theorem assumes it
of its operands and proves it of its result. `wordOf` reads the word face whichever way the faces
give it (`eval_wordOf`). Faces read through the table's arena hold the same values wherever
each symbol takes the value of its node's normal form (`hold_through`, `eval_wordOf_through`).

A select also reads the faces of the arm its bit does not pick, whose value G's run may never
give. Of those faces a template needs the normal form alone (`Formed`). Faces that hold a value
have it (`Hold.formed`), and reading them through the arena keeps it (`Formed.through`).
-/

@[expose] public section

namespace Heka.Sound

open Statement Hekate Heka.Check

section Transport

variable (v : ℕ → GF256)

theorem one_lt_width : 1 < 2 ^ Coords.width GF256 := by
  rw [← ColumnType.toNat_one]
  exact Coords.toNat_lt _

theorem two_pow_lt_width {k : ℕ} (hk : k < 256) : 2 ^ k < 2 ^ Coords.width GF256 := by
  rw [← toNat_basis hk]
  exact Coords.toNat_lt _

theorem coef_two_pow (k : ℕ) : coef (2 ^ k) = basis k := rfl

theorem eval_zero : eval v 0 = 0 ∧ Proper (0 : Poly).terms :=
  ⟨termsEval_nil v, fun _ h => by cases h⟩

theorem eval_one : eval v 1 = 1 ∧ Proper (1 : Poly).terms := by
  obtain ⟨e, p⟩ := const_eval v one_lt_width
  exact ⟨e.trans coef_one, p⟩

theorem eval_carryOut {a b : Poly} (c : Option Poly) (ha : Proper a.terms) (hb : Proper b.terms)
    (hc : ∀ x ∈ c, Proper x.terms) :
    eval v (carryOut a b c) = carryOut (eval v a) (eval v b) (c.map (eval v)) ∧
      Proper (carryOut a b c).terms := by
  cases c with
  | none => exact mul_eval v ha hb
  | some c =>
    have hc := hc c rfl
    obtain ⟨e₁, p₁⟩ := add_eval v ha hc
    obtain ⟨e₂, p₂⟩ := add_eval v hb hc
    obtain ⟨e₃, p₃⟩ := mul_eval v p₁ p₂
    obtain ⟨e₄, p₄⟩ := add_eval v p₃ hc
    exact ⟨by simp only [carryOut, Option.map_some, e₄, e₃, e₁, e₂], p₄⟩

theorem eval_borrowOut {a b : Poly} (c : Option Poly) (ha : Proper a.terms) (hb : Proper b.terms)
    (hc : ∀ x ∈ c, Proper x.terms) :
    eval v (borrowOut a b c) = borrowOut (eval v a) (eval v b) (c.map (eval v)) ∧
      Proper (borrowOut a b c).terms := by
  obtain ⟨o₁, q₁⟩ := eval_one v
  obtain ⟨e₁, p₁⟩ := add_eval v q₁ ha
  cases c with
  | none =>
    obtain ⟨e₂, p₂⟩ := mul_eval v p₁ hb
    exact ⟨by simp only [borrowOut, Option.map_none, e₂, e₁, o₁], p₂⟩
  | some c =>
    have hc := hc c rfl
    obtain ⟨e₂, p₂⟩ := add_eval v p₁ hc
    obtain ⟨e₃, p₃⟩ := add_eval v hb hc
    obtain ⟨e₄, p₄⟩ := mul_eval v p₂ p₃
    obtain ⟨e₅, p₅⟩ := add_eval v p₄ hc
    exact ⟨by simp only [borrowOut, Option.map_some, e₅, e₄, e₂, e₃, e₁, o₁], p₅⟩

theorem eval_digit {face : Poly} (c : Option Poly) (hf : Proper face.terms)
    (hc : ∀ x ∈ c, Proper x.terms) :
    eval v (digit face c) = digit (eval v face) (c.map (eval v)) ∧
      Proper (digit face c).terms := by
  cases c with
  | none => exact ⟨rfl, hf⟩
  | some c =>
    obtain ⟨e, p⟩ := add_eval v hf (hc c rfl)
    exact ⟨by simp only [digit, Option.map_some, e], p⟩

theorem map_chainIn (c : ℕ → Poly) (k : ℕ) :
    (chainIn c k).map (eval v) = chainIn (fun j => eval v (c j)) k := by
  cases k <;> rfl

theorem proper_chainIn {c : ℕ → Poly} (hc : ∀ j, Proper (c j).terms) (k : ℕ) :
    ∀ x ∈ chainIn c k, Proper x.terms := by
  cases k with
  | zero => intro x hx; cases hx
  | succ k => intro x hx; cases hx; exact hc k

theorem proper_getD {l : List Poly} (h : ∀ p ∈ l, Proper p.terms) (k : ℕ) :
    Proper (l.getD k 0).terms := by
  rw [List.getD_eq_getElem?_getD]
  cases hk : l[k]? with
  | none => exact fun _ hm => by cases hm
  | some p => exact h p (List.mem_of_getElem? hk)

theorem eval_choose {c x y : Poly} (hc : Proper c.terms) (hx : Proper x.terms)
    (hy : Proper y.terms) :
    eval v (choose c x y) = eval v y + eval v c * (eval v x + eval v y) ∧
      Proper (choose c x y).terms := by
  obtain ⟨e₁, p₁⟩ := add_eval v hx hy
  obtain ⟨e₂, p₂⟩ := mul_eval v hc p₁
  obtain ⟨e₃, p₃⟩ := add_eval v hy p₂
  exact ⟨by simp only [choose, e₃, e₂, e₁], p₃⟩

theorem sum_zipIdx_pack (bs : List Poly) :
    (bs.zipIdx.map fun (b, k) => basis k * eval v b).sum =
      Statement.pack bs.length (fun k => eval v (bs.getD k 0)) := by
  induction bs using List.reverseRecOn with
  | nil => rfl
  | append_singleton l x ih =>
    rw [List.zipIdx_append, List.map_append, List.sum_append, ih, List.length_append,
      List.length_singleton, Statement.pack, zero_add, List.zipIdx_singleton]
    congr 1
    · apply pack_congr
      intro k hk
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left hk]
    · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
        List.getD_eq_getElem?_getD, List.getElem?_concat_length, Option.getD_some]

theorem eval_pack (bs : List Poly) (hlen : bs.length ≤ 256)
    (hbs : ∀ b ∈ bs, Proper b.terms) :
    eval v (Check.pack bs) = Statement.pack bs.length (fun k => eval v (bs.getD k 0)) ∧
      Proper (Check.pack bs).terms := by
  rw [← sum_zipIdx_pack]
  refine sum_map_eval v bs.zipIdx _ (fun (b, k) => basis k * eval v b) ?_
  intro ⟨b, k⟩ hm
  dsimp only
  obtain ⟨hk, hb⟩ := List.mem_zipIdx' hm
  rw [← coef_two_pow]
  exact scale_eval v (two_pow_lt_width (by omega)) (hbs b (hb ▸ List.getElem_mem hk))

end Transport

section Holding

/-- The element that stands for a value in constraints: the field element whose tower coordinates
are its bits, a word's bits or an element's own coordinates. -/
def face (val : Graph.Value) : GF256 := Coords.ofNat val.number

/-- The faces `f` the checker gives a value take its faces on the row `v` reads, each polynomial
in normal form: the word face where `f` gives one, and where it gives bits, one per place of the
value, each the face of the value's bit there. -/
def Hold (v : ℕ → GF256) (f : Faces) (val : Graph.Value) : Prop :=
  (∀ p ∈ f.word, eval v p = face val ∧ Proper p.terms) ∧
    (∀ p ∈ f.bits, Proper p.terms) ∧
    (f.bits = [] ∨ f.bits.length = val.width ∧
      ∀ k (hk : k < f.bits.length), eval v f.bits[k] = bit (val.number.testBit k))

/-- The value's bits fit its width, at most 256. -/
def Fits (val : Graph.Value) : Prop := val.number < 2 ^ val.width ∧ val.width ≤ 256

theorem Fits.fits {val : Graph.Value} (h : Fits val) : val.fits = true := decide_eq_true h.1

theorem pack_testBit {n c : ℕ} (hn : n ≤ 256) (hc : c < 2 ^ n) :
    Statement.pack n (fun k => bit (c.testBit k)) = Coords.ofNat c := by
  have := pack_bits hn (BitVec.ofNat n c)
  simp only [BitVec.getLsbD_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc, word] at this
  rw [← this]
  apply pack_congr
  intro k hk
  simp [hk]

/-- `wordOf` reads the value's word face, from the word where the
faces give one and from the bits packed where they give bits alone. -/
theorem eval_wordOf (v : ℕ → GF256) {f : Faces} {val : Graph.Value} (h : Hold v f val)
    (hv : Fits val) (hne : f.word.isSome ∨ f.bits ≠ []) :
    eval v f.wordOf = face val ∧ Proper f.wordOf.terms := by
  obtain ⟨hw, hb, hbits⟩ := h
  cases hword : f.word with
  | some p =>
    have := hw p (by rw [hword]; rfl)
    simpa [Faces.wordOf, hword] using this
  | none =>
    have hne : f.bits ≠ [] := by
      rcases hne with hne | hne
      · rw [hword] at hne; cases hne
      · exact hne
    obtain ⟨hlen, hk⟩ := hbits.resolve_left hne
    obtain ⟨e, p⟩ := eval_pack v f.bits (hlen ▸ hv.2) hb
    refine ⟨?_, by simpa [Faces.wordOf, hword] using p⟩
    simp only [Faces.wordOf, hword, Option.getD_none, e, face]
    rw [← pack_testBit hv.2 hv.1, hlen]
    apply pack_congr
    intro k hk'
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hlen ▸ hk'), Option.getD_some,
      hk k (hlen ▸ hk')]

/-- Faces in normal form whatever row reads them, each of their polynomials, with at most 256
bits. A template asks no more of faces whose value it does not read on the row it stands on. -/
def Formed (f : Faces) : Prop :=
  (∀ p ∈ f.word, Proper p.terms) ∧ (∀ p ∈ f.bits, Proper p.terms) ∧ f.bits.length ≤ 256

theorem Hold.formed {v : ℕ → GF256} {f : Faces} {val : Graph.Value} (h : Hold v f val)
    (hv : Fits val) : Formed f := by
  obtain ⟨hw, hb, hbits⟩ := h
  refine ⟨fun p hp => (hw p hp).2, hb, ?_⟩
  rcases hbits with h0 | ⟨hlen, -⟩
  · rw [h0]
    exact Nat.zero_le _
  · exact hlen ▸ hv.2

theorem Formed.wordOf {f : Faces} (h : Formed f) : Proper f.wordOf.terms := by
  obtain ⟨hw, hb, hlen⟩ := h
  cases hword : f.word with
  | some p => simpa [Faces.wordOf, hword] using hw p (by rw [hword]; rfl)
  | none => simpa [Faces.wordOf, hword] using (eval_pack (fun _ => 0) f.bits hlen hb).2

theorem Formed.bit {f : Faces} (h : Formed f) (k : ℕ) : Proper (f.bits.getD k 0).terms := by
  obtain ⟨-, hb, -⟩ := h
  exact proper_getD hb k

theorem Formed.through {f : Faces} (h : Formed f) (ar : Arena) : Formed (f.through ar) := by
  obtain ⟨hw, hb, hlen⟩ := h
  refine ⟨fun p hp => ?_, fun p hp => ?_, by simpa [Faces.through] using hlen⟩
  · obtain ⟨q, hq, rfl⟩ := Option.mem_map.mp hp
    exact symbolOf_proper ar (hw q hq)
  · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    exact symbolOf_proper ar (hb q hq)

/-- Faces hold a value read through the arena exactly where they hold it,
on a row where each symbol takes the value of its node's normal form. -/
theorem hold_through (v : ℕ → GF256) {ar : Arena}
    (hform : ∀ k q, ar.form k = some q → v (3 * k + 2) = eval v q ∧ Proper q.terms)
    {f : Faces} {val : Graph.Value} : Hold v (f.through ar) val ↔ Hold v f val := by
  have he : ∀ p, eval v (ar.symbolOf p) = eval v p :=
    symbolOf_eval v ar fun k q hq => (hform k q hq).1
  have hp : ∀ p, Proper (ar.symbolOf p).terms ↔ Proper p.terms := fun p =>
    ⟨proper_of_symbolOf ar (fun k q hq => (hform k q hq).2), symbolOf_proper ar⟩
  constructor
  · rintro ⟨hw, hb, hbits⟩
    refine ⟨fun p hp' => ?_, fun p hp' => (hp p).mp (hb _ (List.mem_map_of_mem hp')), ?_⟩
    · obtain ⟨e, pq⟩ := hw (ar.symbolOf p) (Option.mem_map_of_mem _ hp')
      exact ⟨by rw [← he, e], (hp p).mp pq⟩
    · rcases hbits with h0 | ⟨hlen, hk⟩
      · exact .inl (List.map_eq_nil_iff.mp h0)
      · refine .inr ⟨by simpa [Faces.through] using hlen, fun k hk' => ?_⟩
        have := hk k (by simpa [Faces.through] using hk')
        simpa [Faces.through, he] using this
  · rintro ⟨hw, hb, hbits⟩
    refine ⟨fun p hp' => ?_, fun p hp' => ?_, ?_⟩
    · obtain ⟨q, hq, rfl⟩ := Option.mem_map.mp hp'
      obtain ⟨e, pq⟩ := hw q hq
      exact ⟨by rw [he, e], (hp q).mpr pq⟩
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp'
      exact (hp q).mpr (hb q hq)
    · rcases hbits with h0 | ⟨hlen, hk⟩
      · exact .inl (by simp [Faces.through, h0])
      · refine .inr ⟨by simp [Faces.through, hlen], fun k hk' => ?_⟩
        simp only [Faces.through, List.getElem_map]
        rw [he]
        exact hk k (by simpa [Faces.through] using hk')

/-- The word faces read through the arena give takes the value of the word they
give, on a row where each symbol takes the value of its node's normal form. -/
theorem eval_wordOf_through (v : ℕ → GF256) {ar : Arena}
    (hform : ∀ k q, ar.form k = some q → v (3 * k + 2) = eval v q ∧ Proper q.terms)
    {f : Faces} (hb : ∀ p ∈ f.bits, Proper p.terms) (hlen : f.bits.length ≤ 256) :
    eval v (f.through ar).wordOf = eval v f.wordOf := by
  have he : ∀ p, eval v (ar.symbolOf p) = eval v p :=
    symbolOf_eval v ar fun k q hq => (hform k q hq).1
  unfold Faces.wordOf Faces.through
  cases f.word with
  | some w => exact he w
  | none =>
    simp only [Option.map_none, Option.getD_none]
    have hb' : ∀ p ∈ f.bits.map ar.symbolOf, Proper p.terms := fun p hp => by
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
      exact symbolOf_proper ar (hb q hq)
    rw [(eval_pack v _ (by simpa using hlen) hb').1, (eval_pack v _ hlen hb).1, List.length_map]
    apply pack_congr
    intro k hk
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_getElem hk, Option.map_some, Option.getD_some, Option.getD_some, he]

end Holding

end Heka.Sound
