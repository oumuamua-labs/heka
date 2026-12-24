-- SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
-- SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
-- SPDX-License-Identifier: MIT OR Apache-2.0

module

public import Heka.Check
public import Heka.Sound.Faces
public import Heka.Sound.Rows

/-!
# Committed cells

A step can read a committed value off the trace only if the faces C places it with hold some value
of its type on every row. The first obstacle is the cells themselves. `Sat` holds each physical
cell in its column's field, while the constraints read the virtual trace the expander makes of
them. Each virtual cell lies in the type the virtual layout states, once the layout is the one the
expander gives, which `program` requires (`cell_contains`). A bit an entry expands, or a control
bit, reads 0 or 1, and a column an entry passes through is a physical cell of the entry's storage,
which `WellFormed` gives its column.

With the cells typed, the faces hold a value of the node's type on every row (`placed_hold`), in
each shape `facesHold` admits. Bits alone read a word's bits. A word alone on a column as wide as
the value reads its coordinates, and a `gf256` on two `B128` columns reads its halves side by side
(`whole_gf256`). A word with bits reads the word its bits make, tied to them by `packed` roots or
read off the word's own column, with the bits above held at zero by tails or zero columns. A tail
holds its cells at zero where its template vanishes (`tail_zero`). The template's normal form has
each cell once, with its place's power of two (`pack_cells_terms`), which bounds it to 256 bits,
and bits that pack to zero are each zero. Later layers read every committed value through
`placed_hold`.
-/

@[expose] public section

namespace Heka.Sound

open Statement Hekate Heka.Check

section Layout

theorem flatMap_getElem? {α β γ : Type} {f : α → List β} {g : α → List γ}
    (hfg : ∀ a, (f a).length = (g a).length) :
    ∀ {l : List α} {v : ℕ} {y : γ}, (l.flatMap g)[v]? = some y →
      ∃ a ∈ l, ∃ j : ℕ, (l.flatMap f)[v]? = (f a)[j]? ∧ (g a)[j]? = some y
  | [], v, y, h => by simp at h
  | a :: l, v, y, h => by
    rw [List.flatMap_cons] at h ⊢
    by_cases hv : v < (g a).length
    · rw [List.getElem?_append_left hv] at h
      refine ⟨a, List.mem_cons_self, v, ?_, h⟩
      rw [List.getElem?_append_left (by rw [hfg]; exact hv)]
    · rw [Nat.not_lt] at hv
      rw [List.getElem?_append_right hv] at h
      obtain ⟨b, hb, j, h1, h2⟩ := flatMap_getElem? hfg h
      refine ⟨b, List.mem_cons_of_mem _ hb, j, ?_, h2⟩
      rw [List.getElem?_append_right (by rw [hfg]; exact hv), hfg]
      exact h1

theorem contains_zero (ty : ColumnType) : ty.Contains 0 := by
  simp only [ColumnType.Contains, Coords.toNat_zero]
  exact Nat.two_pow_pos _

theorem contains_bit {ty : ColumnType} {x : GF256} (h : x = 0 ∨ x = 1) : ty.Contains x := by
  rcases h with rfl | rfl
  · exact contains_zero ty
  · simp only [ColumnType.Contains, ColumnType.toNat_one]
    exact Nat.one_lt_two_pow_iff.mpr (by cases ty <;> decide)

/-- Every virtual cell of a table on a row of the trace lies in the type its virtual layout
states, where that layout is the one the table's layout and expander give. -/
theorem cell_contains {t : Table} {P : ℕ → ℕ → GF256} {n : ℕ} {pub : List GF256}
    (hP : t.Holds P n pub) (hx : t.ExpanderFits) (hl : t.virtualLayout = expandedLayout t)
    {v : ℕ} {ty : ColumnType} (hv : t.virtualLayout[v]? = some ty) {r : ℕ} (hr : r < 2 ^ n) :
    ty.Contains (t.virtualTrace P v r) := by
  rw [hl] at hv
  unfold expandedLayout at hv
  unfold Table.virtualTrace
  cases hexp : t.expander with
  | none =>
    rw [hexp] at hv
    obtain ⟨hlt, heq⟩ := List.getElem?_eq_some_iff.mp hv
    exact heq ▸ hP.1 v hlt r hr
  | some x =>
    rw [hexp] at hv
    have hwf : x.WellFormed t.layout := by simpa [Table.ExpanderFits, hexp] using hx
    obtain ⟨e, he, j, hsrc, hty⟩ := flatMap_getElem? (f := ExpansionEntry.sources) (fun e => by
      obtain ⟨start, kind, reuse⟩ := e
      cases kind <;> simp [ExpansionEntry.sources]) hv
    simp only [Expander.virtualTrace, Expander.sources, hsrc]
    obtain ⟨hend, hstore⟩ := (hwf.2.1 e he)
    obtain ⟨start, kind, reuse⟩ := e
    cases kind with
    | expandBits count storage =>
      simp only [List.getElem?_replicate] at hty
      split at hty
      · cases hty
        split
        · rename_i s hs
          have hmem := List.mem_of_getElem? hs
          simp only [ExpansionEntry.sources, List.mem_flatMap, List.mem_range, List.mem_map] at hmem
          obtain ⟨i, -, k, -, rfl⟩ := hmem
          exact contains_bit (Source.read_bit P r _ k)
        · exact contains_zero _
      · cases hty
    | passThrough count storage =>
      simp only [List.getElem?_replicate] at hty
      split at hty
      · rename_i hj
        have hts : storage = ty := Option.some.inj hty
        subst hts
        have hs : (ExpansionEntry.sources ⟨start, .passThrough count storage, reuse⟩)[j]? =
            some (.whole (start + j)) := by
          simp [ExpansionEntry.sources, hj]
        rw [hs]
        have hlay := hstore j hj
        simp only [EntryKind.storage] at hlay
        obtain ⟨hlt, heq⟩ := List.getElem?_eq_some_iff.mp hlay
        rw [← heq]
        exact hP.1 _ hlt r hr
      · cases hty
    | controlBits count =>
      simp only [List.getElem?_replicate] at hty
      split at hty
      · cases hty
        split
        · rename_i s hs
          have hmem := List.mem_of_getElem? hs
          simp only [ExpansionEntry.sources, List.mem_map, List.mem_range] at hmem
          obtain ⟨i, -, rfl⟩ := hmem
          exact contains_bit (Source.read_bit P r _ 0)
        · exact contains_zero _
      · cases hty

end Layout

section Cells

theorem virtualTrace_source {t : Table} {v : ℕ} {s : Source} (h : sourceOf t v = some s)
    (P : ℕ → ℕ → GF256) (r : ℕ) : t.virtualTrace P v r = s.read P r := by
  unfold sourceOf at h
  unfold Table.virtualTrace
  cases hexp : t.expander with
  | none =>
    rw [hexp] at h
    cases h
    rfl
  | some x =>
    rw [hexp] at h
    simp [Expander.virtualTrace, h]

/-- `facesHold`'s sources read off `expanded` are `sourceOf`'s. -/
theorem sourceIn_expanded (t : Table) (v : ℕ) : sourceIn (expanded t) v = sourceOf t v := by
  unfold sourceIn expanded sourceOf
  cases t.expander <;> simp

theorem virtualTrace_virtualOf {t : Table} {s : Source} {v : ℕ} (h : virtualOf t s = some v)
    (P : ℕ → ℕ → GF256) (r : ℕ) : t.virtualTrace P v r = s.read P r := by
  unfold virtualOf at h
  unfold Table.virtualTrace
  cases hexp : t.expander with
  | none =>
    rw [hexp] at h
    cases s with
    | whole c =>
      cases h
      rfl
    | bit c k => cases h
  | some x =>
    rw [hexp] at h
    obtain ⟨hlt, heq, -⟩ := List.findIdx?_eq_some_iff_getElem.mp h
    simp only [beq_iff_eq] at heq
    simp [Expander.virtualTrace, List.getElem?_eq_getElem hlt, heq]

/-- Column `c` of the table read on row `r`. -/
theorem eval_column {ast : ConstraintAst GF256} (VT : ℕ → ℕ → GF256) (height r : ℕ)
    (o : Certificate.Offsets) (c : ℕ) :
    eval (rowView ast VT height r) (column o c false) = VT (o.columns + c) r ∧
      Proper (column o c false).terms := by
  obtain ⟨e, p⟩ := cell_eval (rowView ast VT height r) (o.columns + c) false
  refine ⟨?_, p⟩
  rw [column, e, rowView, assign_cell (ProgramCell.read VT height r) _ ⟨o.columns + c, false⟩]
  simp [ProgramCell.read]

theorem zero_of_toNat {x : GF256} (h : Coords.toNat x = 0) : x = 0 :=
  Heka.toNat_injective (h.trans Heka.toNat_zero.symm)

theorem getD_zero {vs : List GF256} (h : vs.all (Coords.toNat · == 0) = true) (i : ℕ) :
    vs.getD i 0 = 0 := by
  rw [List.getD_eq_getElem?_getD]
  cases hv : vs[i]? with
  | none => rfl
  | some x =>
    have := List.all_eq_true.mp h x (List.mem_of_getElem? hv)
    simpa using zero_of_toNat (by simpa using this)

theorem cadence_zero {vs : List GF256} (h : vs.all (Coords.toNat · == 0) = true)
    (row stride count origin : ℕ) : cadenceValueAt row stride count origin vs = 0 := by
  unfold cadenceValueAt
  split
  · rfl
  · split
    · rfl
    · exact getD_zero h _

/-- A column Π fixes to a shape `zeroShape` passes holds zero on every row. -/
theorem zero_pinned {t : Table} {VT : ℕ → ℕ → GF256} {n : ℕ}
    (hfix : List.Forall (fun f => f.Holds VT n) t.fixed)
    (hshapes : (t.fixed.all fun f => !(f.shape matches .lastRow | .custom _)) = true)
    {c : ℕ} {shape : FixedShape} (hpin : t.pin c = some shape) (hz : zeroShape shape = true)
    {r : ℕ} (hr : r < 2 ^ n) : VT c r = 0 := by
  unfold Table.pin at hpin
  obtain ⟨f, hf, rfl⟩ := Option.map_eq_some_iff.mp hpin
  have hmem := List.mem_of_find?_eq_some hf
  have hcol : f.col = c := by simpa using List.find?_some hf
  have hval := (List.forall_iff_forall_mem.mp hfix) f hmem r hr
  have hkind := List.all_eq_true.mp hshapes f hmem
  rw [hcol] at hval
  rw [hval]
  obtain ⟨col, shape⟩ := f
  cases shape with
  | lastRow => simp [zeroShape] at hz
  | firstRow => simp [zeroShape] at hz
  | custom bits => simp at hkind
  | periodic period vs => exact getD_zero hz _
  | sparse es =>
    simp only [FixedShape.valueAtRow]
    apply List.sum_eq_zero
    intro x hx
    simp only [List.mem_map, List.mem_filter] at hx
    obtain ⟨e, ⟨he, -⟩, rfl⟩ := hx
    have := List.all_eq_true.mp hz e he
    exact zero_of_toNat (by simpa using this)
  | dense vs => exact getD_zero hz _
  | cadence stride count origin vs => exact cadence_zero hz _ _ _ _
  | segments segs =>
    simp only [FixedShape.valueAtRow]
    split
    · rename_i s hs
      have hmem := (List.takeWhile_sublist _).subset (List.mem_of_getLast? hs)
      exact cadence_zero (List.all_eq_true.mp hz s hmem) _ _ _ _
    · rfl

theorem source_whole_lt {t : Table} (hx : t.ExpanderFits) (hl : t.virtualLayout = expandedLayout t)
    {v phys : ℕ} (hs : sourceOf t v = some (.whole phys)) (hv : (t.virtualLayout[v]?).isSome) :
    phys < t.layout.length := by
  unfold sourceOf at hs
  cases hexp : t.expander with
  | none =>
    rw [hexp] at hs
    cases hs
    rw [hl] at hv
    unfold expandedLayout at hv
    rw [hexp] at hv
    simpa using hv
  | some x =>
    rw [hexp] at hs
    have hwf : x.WellFormed t.layout := by simpa [Table.ExpanderFits, hexp] using hx
    exact Expander.source_lt hwf (List.mem_of_getElem? hs)

theorem contains_lt {t : Table} {P : ℕ → ℕ → GF256} {nv : ℕ} {pub : List GF256}
    (hP : t.Holds P nv pub) {phys : ℕ} (hphys : phys < t.layout.length) {r : ℕ}
    (hr : r < 2 ^ nv) :
    Coords.toNat (P phys r) < 2 ^ ((t.layout[phys]?.map ColumnType.width).getD 0) := by
  have := hP.1 phys hphys r hr
  rw [List.getElem?_eq_getElem hphys]
  exact this

end Cells

section Halves

theorem toNat_one128 : Coords.toNat (1 : GF128) = 1 := by decide +kernel

theorem mul128_zero_left {h : ℕ} (hh : h < 2 ^ 128) : mul128 0 h = 0 := by
  have := toNat_mul128 (0 : GF128) (Coords.ofNat h)
  rw [zero_mul, Coords.toNat_zero, Coords.toNat_ofNat _ hh] at this
  exact this.symm

theorem mul128_one_left {h : ℕ} (hh : h < 2 ^ 128) : mul128 1 h = h := by
  have := toNat_mul128 (1 : GF128) (Coords.ofNat h)
  rw [one_mul, Coords.toNat_ofNat _ hh, toNat_one128] at this
  exact this.symm

/-- The element of coordinates 2¹²⁸ times one of GF(2¹²⁸) is its high half. -/
theorem mul256_high {h : ℕ} (hh : h < 2 ^ 128) : mul256 (2 ^ 128) h = 2 ^ 128 * h := by
  have hw : Coords.width GF128 = 128 := rfl
  simp only [mul256, mulStep, hw, Nat.mod_self, Nat.div_self (Nat.two_pow_pos 128),
    Nat.mod_eq_of_lt hh, Nat.div_eq_of_lt hh, Nat.zero_xor, Nat.xor_zero, mul128_zero,
    mul128_zero_left hh, mul128_one_left hh, Nat.add_zero]

theorem xor_two_pow_mul {a b k : ℕ} (ha : a < 2 ^ k) : a ^^^ 2 ^ k * b = 2 ^ k * b + a := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_xor, Nat.testBit_two_pow_mul_add b ha]
  have h0 := Nat.testBit_two_pow_mul_add b (Nat.two_pow_pos k) j
  rw [Nat.add_zero] at h0
  rw [h0]
  split
  · simp
  · rename_i hj
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by norm_num) (by omega)))]
    simp

/-- A `gf256` value read whole off two `B128` cells, the low one plus 2¹²⁸'s element times the
high one, has the halves' coordinates side by side. -/
theorem whole_gf256 {lo hi : GF256} (hlo : ColumnType.b128.Contains lo)
    (hhi : ColumnType.b128.Contains hi) :
    lo + coef (2 ^ 128) * hi = Coords.ofNat (Coords.toNat lo + 2 ^ 128 * Coords.toNat hi) := by
  have hl : Coords.toNat lo < 2 ^ 128 := hlo
  have hh : Coords.toNat hi < 2 ^ 128 := hhi
  apply Heka.toNat_injective
  have hw : Coords.width GF256 = 256 := rfl
  rw [Coords.toNat_add, toNat_mul256, coef, Coords.toNat_ofNat _ (by rw [hw]; norm_num),
    mul256_high hh, xor_two_pow_mul hl, Coords.toNat_ofNat _ (by
      have : 2 ^ 128 * Coords.toNat hi < 2 ^ 128 * 2 ^ 128 :=
        Nat.mul_lt_mul_of_pos_left hh (Nat.two_pow_pos 128)
      rw [hw]
      omega)]
  ring

end Halves

section Values

variable (V : ℕ → GF256)

/-- Faces reading a bit each read the bits of one word. -/
theorem bits_word {bs : List Poly} (hb : ∀ k (hk : k < bs.length), ∃ b, eval V bs[k] = bit b) :
    ∃ x : BitVec bs.length, ∀ k (hk : k < bs.length), eval V bs[k] = bit (x.getLsbD k) := by
  let β : ℕ → Bool := fun k => decide (eval V (bs.getD k 0) = 1)
  refine ⟨(BitVec.ofBoolListLE (List.ofFn fun k : Fin bs.length => β k)).cast List.length_ofFn,
    fun k hk => ?_⟩
  rw [BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE, List.getD_eq_getElem?_getD,
    List.getElem?_ofFn]
  obtain ⟨b, hbk⟩ := hb k hk
  simp only [β, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some, hbk,
    hk, dite_true, Option.getD_some]
  cases b <;> simp [bit]

/-- The value of type `ty` whose bits read as `n`; an integer type has none, and a word of no bits
stands for it. -/
def valueOf : Graph.Scalar → ℕ → Graph.Value
  | .word w, n => .word w (BitVec.ofNat w n)
  | .field t, n => .field t n
  | .int _, _ => .word 0 0

theorem valueOf_spec {ty : Graph.Scalar} (hty : ∀ i, ty ≠ .int i) {n : ℕ}
    (hn : n < 2 ^ scalarBits ty) :
    (valueOf ty n).scalar = ty ∧ (valueOf ty n).number = n ∧
      (valueOf ty n).width = scalarBits ty := by
  cases ty with
  | word w =>
    simp only [scalarBits] at hn
    simp [valueOf, Graph.Value.scalar, Graph.Value.number, Graph.Value.width, scalarBits,
      Nat.mod_eq_of_lt hn]
  | field t =>
    refine ⟨rfl, rfl, ?_⟩
    cases t <;> rfl
  | int i => exact absurd rfl (hty i)

theorem ofNat_bit (b : Bool) : (Coords.ofNat b.toNat : GF256) = bit b := by
  apply Heka.toNat_injective
  cases b
  · rw [Bool.toNat_false, Coords.toNat_ofNat _ (Nat.two_pow_pos _)]
    simp [bit, Heka.toNat_zero]
  · rw [Bool.toNat_true, Coords.toNat_ofNat _ Sound.one_lt_width]
    simp [bit, Heka.toNat_one]

theorem limbs_pos (ty : Graph.Scalar) : 0 < limbs ty := by
  unfold limbs
  split <;> decide

theorem limbs_two {ty : Graph.Scalar} (h : (limbs ty == 2) = true) : ty = .field .gf256 := by
  cases ty with
  | field t => cases t <;> simp_all [limbs]
  | word w => simp [limbs] at h
  | int i => simp [limbs] at h

/-- A placement holds a value of its type where its word reads the value's word face and its
bits, if it has any, each read one of the value's. -/
theorem placed_holds {o : Certificate.Offsets} {p : Certificate.Place} {ty : Graph.Scalar}
    {val : Graph.Value} (hwid : val.width = scalarBits ty)
    (hword : ∀ w, p.word = some w →
      eval V (whole o w ty false) = face val ∧ Proper (whole o w ty false).terms)
    (hbits : p.count = 0 ∨ (p.count = scalarBits ty ∧
      ∀ k, k < p.count → eval V (column o (p.first + k) false) = bit (val.number.testBit k))) :
    Hold V (placed o p ty false) val := by
  refine ⟨?_, ?_, ?_⟩
  · intro q hq
    simp only [placed, Option.mem_def, Option.map_eq_some_iff] at hq
    obtain ⟨w, hw, rfl⟩ := hq
    exact hword w hw
  · intro q hq
    simp only [placed, List.mem_map, List.mem_range] at hq
    obtain ⟨k, -, rfl⟩ := hq
    exact (cell_eval V _ false).2
  · rcases hbits with h0 | ⟨hc, hk⟩
    · left
      simp [placed, h0]
    · right
      refine ⟨by simp [placed, hc, hwid], fun k hk' => ?_⟩
      simp only [placed, List.length_map, List.length_range] at hk'
      simp only [placed, List.getElem_map, List.getElem_range]
      exact hk k hk'

/-- A placement holds the value of type `ty` whose bits read as `n` where its word reads `n`'s
coordinates and its bits, if it has any, each read one of `n`'s. -/
theorem hold_placed {o : Certificate.Offsets} {p : Certificate.Place} {ty : Graph.Scalar}
    (hty : ∀ i, ty ≠ .int i) {n : ℕ} (hn : n < 2 ^ scalarBits ty)
    (hword : ∀ w, p.word = some w →
      eval V (whole o w ty false) = Coords.ofNat n ∧ Proper (whole o w ty false).terms)
    (hbits : p.count = 0 ∨ (p.count = scalarBits ty ∧
      ∀ k, k < p.count → eval V (column o (p.first + k) false) = bit (n.testBit k))) :
    ∃ val : Graph.Value, val.scalar = ty ∧ val.number < 2 ^ val.width ∧
      Hold V (placed o p ty false) val := by
  obtain ⟨hs, hnum, hwid⟩ := valueOf_spec hty hn
  refine ⟨valueOf ty n, hs, by rw [hnum, hwid]; exact hn, placed_holds V hwid ?_ ?_⟩
  · intro w hw
    rw [face, hnum]
    exact hword w hw
  · rw [hnum]
    exact hbits

/-- A whole column read on a row: a `gf256`'s two halves, any other value's one column. -/
theorem whole_eval (o : Certificate.Offsets) (w : ℕ) (ty : Graph.Scalar)
    {ast : ConstraintAst GF256} (VT : ℕ → ℕ → GF256) (height r : ℕ)
    (hV : V = rowView ast VT height r) :
    eval V (whole o w ty false) =
      (if limbs ty == 2 then VT (o.columns + w) r + coef (2 ^ 128) * VT (o.columns + (w + 1)) r
        else VT (o.columns + w) r) ∧ Proper (whole o w ty false).terms := by
  subst hV
  obtain ⟨e₀, p₀⟩ := eval_column (ast := ast) VT height r o w
  obtain ⟨e₁, p₁⟩ := eval_column (ast := ast) VT height r o (w + 1)
  unfold whole
  split
  · obtain ⟨es, ps⟩ := scale_eval (rowView ast VT height r) (c := 2 ^ 128) (by
      have hw : Coords.width GF256 = 256 := rfl
      rw [hw]
      norm_num) p₁
    obtain ⟨ea, pa⟩ := add_eval (rowView ast VT height r) p₀ ps
    exact ⟨by rw [ea, es, e₀, e₁], pa⟩
  · exact ⟨e₀, p₀⟩

end Values

section Tails

theorem scale_cell_terms {v : ℕ} (hv : v ≠ 0) (c : ℕ) :
    (Poly.scale v (Poly.cell c false)).terms = [([3 * c], v)] := by
  have hc : coefMul v 1 = v := by
    unfold coefMul
    split <;> simp_all
  simp [Poly.scale, Poly.mul, Poly.const, Poly.ofTerms, Poly.combine, Poly.products,
    Poly.scaled, Poly.cell, hc, hv]

theorem cmp_single {a b : ℕ} (h : a < b) : Mono.cmp [a] [b] = .lt := by
  simp [Mono.cmp, compare_lt_iff_lt.mpr h]

theorem cmp_single_gt {a b : ℕ} (h : a < b) : Mono.cmp [b] [a] = .gt := by
  simp [Mono.cmp, compare_gt_iff_gt.mpr h]

/-- `combine` onto `prev` keeps terms of nonzero coefficients
whose monomials differ from each other and from `prev`'s. -/
theorem combine_distinct : ∀ (L : List (Mono × ℕ)) (prev : Mono × ℕ) (older : List (Mono × ℕ)),
    (∀ t ∈ L, t.2 ≠ 0) → (∀ t ∈ L, Mono.cmp t.1 prev.1 ≠ .eq) →
      L.Pairwise (fun a b => Mono.cmp b.1 a.1 ≠ .eq) →
      Poly.combine (prev :: older) L = (prev :: older).reverse ++ L
  | [], _, _, _, _, _ => by simp [Poly.combine]
  | (m, c) :: rest, (n, d), older, hc, hprev, hpw => by
    have hm : Mono.cmp m n ≠ .eq := hprev (m, c) List.mem_cons_self
    have hc0 : c ≠ 0 := hc (m, c) List.mem_cons_self
    obtain ⟨hhead, hrest⟩ := List.pairwise_cons.mp hpw
    have ih := combine_distinct rest (m, c) ((n, d) :: older)
      (fun t ht => hc t (List.mem_cons_of_mem _ ht)) hhead hrest
    simp only [Poly.combine, beq_iff_eq, hm, hc0, ↓reduceIte]
    rw [ih]
    simp

/-- `combine` keeps terms of nonzero coefficients whose monomials differ from each other. -/
theorem combine_nil_distinct (L : List (Mono × ℕ)) (hc : ∀ t ∈ L, t.2 ≠ 0)
    (hpw : L.Pairwise fun a b => Mono.cmp b.1 a.1 ≠ .eq) : Poly.combine [] L = L := by
  cases L with
  | nil => rfl
  | cons x rest =>
    obtain ⟨m, c⟩ := x
    obtain ⟨hhead, hrest⟩ := List.pairwise_cons.mp hpw
    have hc0 : c ≠ 0 := hc (m, c) List.mem_cons_self
    simp only [Poly.combine, beq_iff_eq, hc0, ↓reduceIte]
    rw [combine_distinct rest (m, c) [] (fun t ht => hc t (List.mem_cons_of_mem _ ht)) hhead
      hrest]
    rfl

/-- `pack` of cells of increasing columns, in normal form: each
cell once, the power of two of its place its coefficient. -/
theorem pack_cells_terms (o : Certificate.Offsets) (first count : ℕ) :
    (Check.pack ((List.range count).map fun j => column o (first + j) false)).terms =
      (List.range count).map fun j => ([3 * (o.columns + (first + j))], 2 ^ j) := by
  have hflat : ∀ n, (((List.range n).map fun j => column o (first + j) false).zipIdx.map
        fun (b, k) => Poly.scale (2 ^ k) b).flatMap (·.terms) =
      (List.range n).map fun j => ([3 * (o.columns + (first + j))], 2 ^ j) := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [List.range_succ, List.map_append, List.zipIdx_append, List.map_append,
        List.flatMap_append, ih, List.map_append]
      simp [column, scale_cell_terms (Nat.two_pow_pos n).ne']
  have hpw : ((List.range count).map fun j =>
      (([3 * (o.columns + (first + j))], 2 ^ j) : Mono × ℕ)).Pairwise
        fun a b => Mono.cmp a.1 b.1 ≠ .gt ∧ Mono.cmp b.1 a.1 ≠ .eq := by
    rw [List.pairwise_map]
    exact List.pairwise_lt_range.imp fun hij => by
      rw [cmp_single (by omega), cmp_single_gt (by omega)]
      exact ⟨by decide, by decide⟩
  show Poly.combine [] (List.mergeSort _ _) = _
  rw [hflat, List.mergeSort_of_pairwise (hpw.imp fun h => by simpa using h.1)]
  exact combine_nil_distinct _ (fun t ht => by
      obtain ⟨j, -, rfl⟩ := List.mem_map.mp ht
      exact (Nat.two_pow_pos j).ne')
    (hpw.imp fun h => h.2)

/-- A tail whose template vanishes on a row holds its cells at zero there: they are bits, at most
256 of them, which the template's normal form gives, and they pack to zero. -/
theorem tail_zero {t : Table} {P : ℕ → ℕ → GF256} {nv : ℕ} {pub : List GF256}
    (hP : t.Holds P nv pub) (hx : t.ExpanderFits) (hl : t.virtualLayout = expandedLayout t)
    {o : Certificate.Offsets} {first count : ℕ}
    (hbits : ∀ j, j < count → t.virtualLayout[o.columns + (first + j)]? = some .bit)
    (hproper : Proper
      (Check.pack ((List.range count).map fun j => column o (first + j) false)).terms)
    {r : ℕ} (hr : r < 2 ^ nv)
    (hzero : eval (rowView t.ast (t.virtualTrace P) (2 ^ nv) r)
      (Check.pack ((List.range count).map fun j => column o (first + j) false)) = 0) :
    ∀ j, j < count → t.virtualTrace P (o.columns + (first + j)) r = 0 := by
  have h256 : count ≤ 256 := by
    rcases Nat.eq_zero_or_pos count with h0 | hpos
    · omega
    · rw [pack_cells_terms] at hproper
      have hc := (hproper ([3 * (o.columns + (first + (count - 1)))], 2 ^ (count - 1))
        (List.mem_map.mpr ⟨count - 1, List.mem_range.mpr (by omega), rfl⟩)).2
      have hw : Coords.width GF256 = 256 := rfl
      rw [hw] at hc
      have := (Nat.pow_lt_pow_iff_right (by norm_num)).mp hc
      omega
  set V := rowView t.ast (t.virtualTrace P) (2 ^ nv) r
  set bs := (List.range count).map fun j => column o (first + j) false with hbs
  have hbslen : bs.length = count := by simp [bs]
  have hpb : ∀ b ∈ bs, Proper b.terms := by
    intro b hb
    simp only [bs, List.mem_map, List.mem_range] at hb
    obtain ⟨k, -, rfl⟩ := hb
    exact (eval_column (ast := t.ast) (t.virtualTrace P) (2 ^ nv) r o _).2
  obtain ⟨ep, -⟩ := eval_pack V bs (by rw [hbslen]; exact h256) hpb
  rw [ep, hbslen] at hzero
  have hcell : ∀ j, j < count →
      eval V (bs.getD j 0) = t.virtualTrace P (o.columns + (first + j)) r := by
    intro j hj
    simp only [bs, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj,
      Option.map_some, Option.getD_some]
    exact (eval_column (t.virtualTrace P) (2 ^ nv) r o _).1
  have hbit : ∀ j, j < count → ∃ b, eval V (bs.getD j 0) = bit b := by
    intro j hj
    rw [hcell j hj]
    exact Heka.bit_of_contains (cell_contains hP hx hl (hbits j hj) hr)
  choose β hβ using hbit
  let b : ℕ → Bool := fun j => if h : j < count then β j h else false
  have hf : ∀ k, k < count → eval V (bs.getD k 0) = bit (b k) := by
    intro k hk
    simp only [b, hk, dite_true]
    exact hβ k hk
  intro j hj
  rw [← hcell j hj]
  exact (Heka.pack_eq_zero_iff h256 hf).mp hzero j hj

end Tails

section Committed

/-- The faces C places a committed value with hold a value of its type on every row of a trace
Π's table holds, where `facesHold` accepts them, the placement's types are its claims' and every
tail cell is zero: read off its bits, its word, or both where `packed` roots or the word's own
column tie them. -/
theorem placed_hold {env : Env} {t : Table} {o : Certificate.Offsets} {P : ℕ → ℕ → GF256}
    {nv : ℕ} {pub : List GF256} (hP : t.Holds P nv pub) (hx : t.ExpanderFits)
    (hl : t.virtualLayout = expandedLayout t)
    (hshapes : (t.fixed.all fun f => !(f.shape matches .lastRow | .custom _)) = true)
    (hfh : facesHold env t o = .ok ())
    {p : Certificate.Place} (hp : p ∈ env.body.faces) {node : Graph.Node}
    (hnode : env.table.nodes[p.index - env.base.nodes]? = some node)
    (hty : ∀ i, node.ty ≠ .int i)
    (hbits : ∀ k, k < p.count → t.virtualLayout[o.columns + (p.first + k)]? = some .bit)
    (hword : ∀ w, p.word = some w → ∀ k, k < limbs node.ty →
      ∃ cty, t.virtualLayout[o.columns + (w + k)]? = some cty ∧
        (wordFit node.ty).accepts cty = true)
    (hpacked : ∀ w, p.word = some w →
      (env.body.roots.any fun r => r.kind == .packed && r.demand == .node p.index) = true →
      ∀ r, r < 2 ^ nv → eval (rowView t.ast (t.virtualTrace P) (2 ^ nv) r)
        (whole o w node.ty false +
          pack ((List.range p.count).map fun j => column o (p.first + j) false)) = 0)
    {r : ℕ} (hr : r < 2 ^ nv)
    (htails : ∀ z ∈ env.body.tails, ∀ j, j < z.2 →
      t.virtualTrace P (o.columns + (z.1 + j)) r = 0) :
    ∃ val : Graph.Value, val.scalar = node.ty ∧ val.number < 2 ^ val.width ∧
      Hold (rowView t.ast (t.virtualTrace P) (2 ^ nv) r) (placed o p node.ty false) val := by
  set VT := t.virtualTrace P with hVT
  set V := rowView t.ast VT (2 ^ nv) r with hV
  have colv : ∀ c, eval V (column o c false) = VT (o.columns + c) r :=
    fun c => (eval_column VT _ r o c).1
  have bitc : ∀ k, k < p.count → ∃ b, eval V (column o (p.first + k) false) = bit b :=
    fun k hk => by
      rw [colv]
      exact Heka.bit_of_contains (cell_contains hP hx hl (hbits k hk) hr)
  set bs := (List.range p.count).map fun j => column o (p.first + j) false with hbs
  have hbslen : bs.length = p.count := by simp [bs]
  have hbw : ∃ x : BitVec p.count, ∀ k (hk : k < p.count),
      eval V (column o (p.first + k) false) = bit (x.getLsbD k) := by
    obtain ⟨x, hx'⟩ := bits_word V (bs := bs) (fun k hk => by
      simpa [bs] using bitc k (by simpa [bs] using hk))
    refine ⟨x.cast hbslen, fun k hk => ?_⟩
    have := hx' k (by rw [hbslen]; exact hk)
    simpa [bs] using this
  have packedWord : ∀ w, p.word = some w →
      (env.body.roots.any fun r => r.kind == .packed && r.demand == .node p.index) = true →
      p.count = scalarBits node.ty → scalarBits node.ty ≤ 256 →
      ∃ val : Graph.Value, val.scalar = node.ty ∧ val.number < 2 ^ val.width ∧
        Hold V (placed o p node.ty false) val := by
    intro w hw hpk hn h256
    obtain ⟨x, hxk⟩ := hbw
    have hroot := hpacked w hw hpk r hr
    obtain ⟨ew, pw⟩ := whole_eval V o w node.ty VT (2 ^ nv) r hV
    have hpb : ∀ b ∈ bs, Proper b.terms := by
      intro b hb
      simp only [bs, List.mem_map, List.mem_range] at hb
      obtain ⟨k, -, rfl⟩ := hb
      exact (eval_column (ast := t.ast) VT (2 ^ nv) r o _).2
    obtain ⟨ep, pp⟩ := eval_pack V bs (by rw [hbslen, hn]; exact h256) hpb
    obtain ⟨es, -⟩ := add_eval V pw pp
    rw [es] at hroot
    have heq : eval V (whole o w node.ty false) = eval V (pack bs) :=
      CharTwo.add_eq_zero.mp hroot
    have hpk' : eval V (pack bs) = word x := by
      rw [ep, hbslen, ← pack_bits (by rw [hn]; exact h256) x]
      apply pack_congr
      intro k hk
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hbslen]; exact hk),
        Option.getD_some]
      simpa [bs] using hxk k hk
    refine hold_placed V hty (n := x.toNat) (hn ▸ x.isLt) (fun w' hw' => ?_)
      (.inr ⟨hn, fun k hk => by rw [hxk k hk, BitVec.testBit_toNat]⟩)
    rw [hw] at hw'
    cases hw'
    exact ⟨by rw [heq, hpk']; rfl, pw⟩
  unfold facesHold at hfh
  simp only at hfh
  obtain ⟨_, hloop, hzeros⟩ := bind_ok.mp hfh
  have hbody := forIn_each (by yields) hloop p hp
  simp only [bind, Except.bind, pure, Except.pure, require, throw, throwThe,
    MonadExceptOf.throw, Env.nodes_getElem?, hnode, sourceIn_expanded] at hbody
  split at hbody
  · cases hbody
  rename_i hcolumn
  clear hcolumn
  by_cases hc : (p.count == 0 || p.count == scalarBits node.ty) = true
  swap
  · simp [hc] at hbody
  simp only [hc, ↓reduceIte] at hbody
  have hcount : p.count = 0 ∨ p.count = scalarBits node.ty := by simpa using hc
  have zeroCell : ∀ z ∈ env.body.zeros, ∀ j, j < z.2 → VT (o.columns + z.1 + j) r = 0 := by
    intro z hzm j hj
    obtain ⟨_, hz0, -⟩ := bind_ok.mp hzeros
    have h1 := forIn_each (by yields) hz0 z hzm
    simp only [bind, Except.bind, pure, Except.pure] at h1
    split at h1
    · cases h1
    · rename_i u hin
      have h2 := forIn_each (by yields) hin j (List.mem_range.mpr hj)
      simp only [require, throw, throwThe, MonadExceptOf.throw, pure, Except.pure] at h2
      split at h2
      · rename_i shape hpin
        have hzs : zeroShape shape = true := by
          by_contra hne
          simp [hne] at h2
        exact zero_pinned hP.2.2.2 hshapes hpin hzs hr
      · cases h2
  have wide : ∀ w, p.word = some w → scalarBits node.ty ≤ 256 := by
    intro w hw
    obtain ⟨c0, -, ha0⟩ := hword w hw 0 (limbs_pos _)
    cases hn : node.ty with
    | word n =>
      rw [hn] at ha0
      simp only [wordFit, Fit.accepts, decide_eq_true_eq, scalarBits] at ha0
      have : c0.width ≤ 128 := by cases c0 <;> decide
      simp only [scalarBits]
      omega
    | field tw =>
      simp only [scalarBits]
      cases tw <;> decide
    | int i => exact absurd hn (hty i)
  cases hw : p.word with
  | none =>
    rcases hcount with h0 | hn
    · exact hold_placed V hty (n := 0) (Nat.two_pow_pos _)
        (fun w hw' => by rw [hw] at hw'; cases hw') (.inl h0)
    · obtain ⟨x, hxk⟩ := hbw
      exact hold_placed V hty (n := x.toNat) (hn ▸ x.isLt)
        (fun w hw' => by rw [hw] at hw'; cases hw')
        (.inr ⟨hn, fun k hk => by rw [hxk k hk, BitVec.testBit_toNat]⟩)
  | some w =>
    simp only [hw] at hbody
    by_cases hl2 : (limbs node.ty == 2) = true
    · simp only [hl2, ↓reduceIte] at hbody
      have hg := limbs_two hl2
      by_cases hz : p.count = 0
      · obtain ⟨c0, hc0, ha0⟩ := hword w hw 0 (by rw [hg]; decide)
        obtain ⟨c1, hc1, ha1⟩ := hword w hw 1 (by rw [hg]; decide)
        rw [hg] at ha0 ha1
        simp only [wordFit, level, Fit.accepts, beq_iff_eq] at ha0 ha1
        subst ha0
        subst ha1
        have hlo := cell_contains hP hx hl hc0 hr
        have hhi := cell_contains hP hx hl hc1 hr
        obtain ⟨ew, pw⟩ := whole_eval V o w node.ty VT (2 ^ nv) r hV
        simp only [hl2, ↓reduceIte] at ew
        rw [Nat.add_zero] at hlo
        refine hold_placed V hty (n := Coords.toNat (VT (o.columns + w) r) +
          2 ^ 128 * Coords.toNat (VT (o.columns + (w + 1)) r)) ?_ (fun w' hw' => ?_) (.inl hz)
        · have h1 : Coords.toNat (VT (o.columns + w) r) < 2 ^ 128 := hlo
          have h2 : Coords.toNat (VT (o.columns + (w + 1)) r) < 2 ^ 128 := hhi
          rw [hg]
          show _ < 2 ^ 256
          have : 2 ^ 128 * Coords.toNat (VT (o.columns + (w + 1)) r) < 2 ^ 128 * 2 ^ 128 :=
            Nat.mul_lt_mul_of_pos_left h2 (Nat.two_pow_pos 128)
          omega
        · rw [hw] at hw'
          cases hw'
          exact ⟨by rw [ew, whole_gf256 hlo hhi], pw⟩
      · have hpk : (env.body.roots.any fun r => r.kind == .packed && r.demand == .node p.index) =
            true := by
          by_contra hne
          simp [hz, hne] at hbody
        exact packedWord w hw hpk (hcount.resolve_left hz) (wide w hw)
    · simp only [hl2, Bool.false_eq_true, ↓reduceIte] at hbody
      obtain ⟨ew, pw⟩ := whole_eval V o w node.ty VT (2 ^ nv) r hV
      simp only [hl2, Bool.false_eq_true, ↓reduceIte] at ew
      have h256 := wide w hw
      cases hs : sourceOf t (o.columns + w) with
      | none => simp [hs] at hbody
      | some src =>
        rw [hs] at hbody
        have hvt := virtualTrace_source hs P r
        cases src with
        | bit c k =>
          simp only at hbody
          have hn1 : scalarBits node.ty = 1 := by
            by_contra hne
            simp [hne] at hbody
          by_cases hz : p.count = 0
          · rw [read_bit_face] at hvt
            refine hold_placed V hty (n := ((Coords.toNat (P c r)).testBit k).toNat)
              (by rw [hn1]; cases (Coords.toNat (P c r)).testBit k <;> decide)
              (fun w' hw' => ?_) (.inl hz)
            rw [hw] at hw'
            cases hw'
            exact ⟨by rw [ew, hVT, hvt, ofNat_bit], pw⟩
          · have hpk : (env.body.roots.any fun r => r.kind == .packed &&
                r.demand == .node p.index) = true := by
              by_contra hne
              simp [hn1, hz, hne] at hbody
            exact packedWord w hw hpk (hcount.resolve_left hz) h256
        | whole phys =>
          simp only at hbody
          have hphys : phys < t.layout.length := source_whole_lt hx hl hs (by
            obtain ⟨c0, hc0, -⟩ := hword w hw 0 (limbs_pos _)
            rw [Nat.add_zero] at hc0
            simp [hc0])
          have hlt := contains_lt hP hphys hr
          simp only [Source.read] at hvt
          by_cases hz : p.count = 0
          · have hst : (t.layout[phys]?.map ColumnType.width).getD 0 = scalarBits node.ty := by
              by_contra hne
              simp [hz, hne] at hbody
            rw [hst] at hlt
            refine hold_placed V hty (n := Coords.toNat (P phys r)) hlt (fun w' hw' => ?_)
              (.inl hz)
            rw [hw] at hw'
            cases hw'
            exact ⟨by rw [ew, hVT, hvt, Coords.ofNat_toNat], pw⟩
          · by_cases hpk : (env.body.roots.any fun r => r.kind == .packed &&
                r.demand == .node p.index) = true
            · exact packedWord w hw hpk (hcount.resolve_left hz) h256
            · simp only [beq_iff_eq, hz, ↓reduceIte, Bool.not_eq_eq_eq_not, Bool.not_true]
                at hbody
              simp only [Bool.not_eq_true] at hpk
              simp only [hpk, ↓reduceIte] at hbody
              by_cases hviews : ((List.range p.count).all fun k =>
                  sourceOf t (o.columns + p.first + k) == some (Source.bit phys k)) = true
              swap
              · simp [hviews] at hbody
              simp only [hviews, ↓reduceIte] at hbody
              split at hbody
              · cases hbody
              · rename_i u hinner
                have heach := forIn_each (by yields) hinner
                have hn : p.count = scalarBits node.ty := hcount.resolve_left hz
                have hhigh : ∀ k, p.count ≤ k → (Coords.toNat (P phys r)).testBit k = false := by
                  intro k hk
                  by_cases hks : k < (Option.map ColumnType.width t.layout[phys]?).getD 0
                  · have hmem : k ∈ List.range' p.count
                        ((Option.map ColumnType.width t.layout[phys]?).getD 0 - p.count) :=
                      List.mem_range'_1.mpr ⟨hk, by omega⟩
                    have hk' := heach k hmem
                    split at hk'
                    · rename_i v' hv'
                      have hcond : (decide (o.columns ≤ v') &&
                          (env.body.tails ++ env.body.zeros).any fun x =>
                            decide (x.1 ≤ v' - o.columns) &&
                              decide (v' - o.columns < x.1 + x.2)) = true := by
                        by_contra hne
                        rw [Bool.not_eq_true] at hne
                        rw [hne] at hk'
                        simp at hk'
                      simp only [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true] at hcond
                      obtain ⟨hle, z, hzm, hz1, hz2⟩ := hcond
                      have hvt' := virtualTrace_virtualOf hv' P r
                      rw [read_bit_face] at hvt'
                      have hzero : t.virtualTrace P v' r = 0 := by
                        have hv'eq : v' = o.columns + (z.1 + (v' - o.columns - z.1)) := by omega
                        rcases List.mem_append.mp hzm with ht | hzz
                        · rw [hv'eq]
                          exact htails z ht _ (by omega)
                        · have := zeroCell z hzz (v' - o.columns - z.1) (by omega)
                          rw [hVT, Nat.add_assoc, ← hv'eq] at this
                          exact this
                      rw [hzero] at hvt'
                      exact (Heka.bit_eq_zero _).mp hvt'.symm
                    · cases hk'
                  · exact Nat.testBit_lt_two_pow (lt_of_lt_of_le hlt
                      (Nat.pow_le_pow_right (by norm_num) (by omega)))
                have hnlt : Coords.toNat (P phys r) < 2 ^ scalarBits node.ty := by
                  rw [← hn]
                  exact Nat.lt_pow_two_of_testBit _ fun k hk => hhigh k hk
                refine hold_placed V hty (n := Coords.toNat (P phys r)) hnlt (fun w' hw' => ?_)
                  (.inr ⟨hn, fun k hk => ?_⟩)
                · rw [hw] at hw'
                  cases hw'
                  exact ⟨by rw [ew, hVT, hvt, Coords.ofNat_toNat], pw⟩
                · rw [colv, hVT]
                  have hsk : sourceOf t (o.columns + p.first + k) = some (.bit phys k) := by
                    have := List.all_eq_true.mp hviews k (List.mem_range.mpr hk)
                    simpa using this
                  rw [← Nat.add_assoc, virtualTrace_source hsk P r, read_bit_face]

end Committed

end Heka.Sound
