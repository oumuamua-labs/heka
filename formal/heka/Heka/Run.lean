-- SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
-- SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
-- SPDX-License-Identifier: MIT OR Apache-2.0

module

public import Hekate.Tower.Compute
public import Statement.Graph.Run

/-!
# The builtins of G's run

Two checks judge hkc against two descriptions of its operations, and together they are worth
something only if the descriptions agree. The theorems of `Heka.Prim` prove that each lowering's
constraints enforce an operation's meaning as `Statement` defines it. `hkc test --stage-run` checks
that hkc's evaluator agrees with G's run on every vector it tests, and G's run computes each
builtin with `Statement.Graph.prim`. Were `prim` to compute anything other than `Statement`'s
definitions, the tests would hold the evaluator to one meaning while the proofs establish another,
and neither check would notice. The theorems here prove that `prim` computes, for every builtin,
the meaning the lowering theorems use.

On words, `prim` calls those definitions itself, and what needs proof is the dispatch: which
definition each builtin's name reaches. Each theorem states the meaning as the documentation
gives it. A comparison is stated on the unsigned numbers `toNat`, where the run calls
`BitVec.ult`, a bit is `getLsbD`, and widening is `setWidth`. A name dispatched to the wrong
operation, such as a `>` that does not swap its operands, then fails a proof.

On tower elements the two descriptions differ in kind. G's run has to execute, and it works on
tower coordinates: it adds by their exclusive or, and it multiplies and inverts with hekate's
tables `mul8` to `mul256` and `inv8` to `inv256`. The lowering theorems use each level's field
arithmetic. hekate proves that the exclusive or of coordinates is the sum (`Coords.toNat_add`) and
that the tables compute the field's product and inverse (`toNat_mul8` to `toNat_inv256`, in
`Hekate.Tower.Compute`). `Level` collects the three facts about one level that the theorems on
elements use, and `level_gf8` to `level_gf256` supply them from hekate's results.

The operands are values, as G's constants are. A static integer enters a builtin as the value
`Operand.word` or `Operand.element` gives it, which is the language's typing rule for a static
integer and not a builtin. `slice` calls `Statement.slice` itself and needs no theorem. With these
results, a builtin's lowering enforces the value G's run computes, and `hkc test --stage-run`
holds the evaluator to that value on every vector. What stays a test is the evaluator: no theorem
here says that the evaluator computes the meaning, or that a whole run is the circuit hkc emits.
-/

@[expose] public section

namespace Heka

open Hekate Statement Statement.Graph Coords

theorem toNat_eq_zero {K : Type*} [AddZeroClass K] [Coords K] {x : K} :
    toNat x = 0 ↔ x = 0 :=
  ⟨fun h => toNat_injective (h.trans toNat_zero.symm), fun h => h ▸ toNat_zero⟩

/-- The three facts about tower level `t` and its
field `K` that the theorems on elements use: `K`'s
coordinates are `t`'s width, and the run's product
and inverse on coordinates are `K`'s. -/
structure Level (t : Tower) (K : Type*) [Field K] [Coords K] : Prop where
  width : Coords.width K = t.bits
  mul : ∀ x y : K, toNat (x * y) = t.mul (toNat x) (toNat y)
  inv : ∀ x : K, toNat x⁻¹ = t.inv (toNat x)

theorem level_gf8 : Level .gf8 GF8 := ⟨rfl, toNat_mul8, toNat_inv8⟩

theorem level_gf16 : Level .gf16 GF16 := ⟨rfl, toNat_mul16, toNat_inv16⟩

theorem level_gf32 : Level .gf32 GF32 := ⟨rfl, toNat_mul32, toNat_inv32⟩

theorem level_gf64 : Level .gf64 GF64 := ⟨rfl, toNat_mul64, toNat_inv64⟩

theorem level_gf128 : Level .gf128 GF128 := ⟨rfl, toNat_mul128, toNat_inv128⟩

theorem level_gf256 : Level .gf256 GF256 := ⟨rfl, toNat_mul256, toNat_inv256⟩

section Word

variable {n : ℕ} (ty : Scalar) (x y : BitVec n)

/-- `+`, and `inc`, whose second operand G carries as
the constant 1. -/
theorem prim_add {name : String} (h : name ∈ ["+", "inc"]) :
    prim name.toList ty [.value (.word n x), .value (.word n y)] =
      (addChecked x y).map (.word n) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl <;> simp [prim, wordPrim, named, words2, wordWidth, Operand.word, level]

/-- `-`, and `dec`, whose second operand G carries as
the constant 1. -/
theorem prim_sub {name : String} (h : name ∈ ["-", "dec"]) :
    prim name.toList ty [.value (.word n x), .value (.word n y)] =
      (subChecked x y).map (.word n) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl <;> simp [prim, wordPrim, named, words2, wordWidth, Operand.word, level]

theorem prim_mul :
    prim "*".toList ty [.value (.word n x), .value (.word n y)] =
      (mulChecked x y).map (.word n) := by
  simp [prim, wordPrim, named, words2, wordWidth, Operand.word, level]

theorem prim_neg :
    prim "-".toList ty [.value (.word n x)] = (negChecked x).map (.word n) := by
  simp [prim, wordPrim, named, words1, wordWidth, Operand.word, level]

theorem prim_wrapping_add :
    prim "+%".toList ty [.value (.word n x), .value (.word n y)] = some (.word n (x + y)) := by
  simp [prim, wordPrim, named, words2, wordWidth, Operand.word, level]

theorem prim_wrapping_sub :
    prim "-%".toList ty [.value (.word n x), .value (.word n y)] = some (.word n (x - y)) := by
  simp [prim, wordPrim, named, words2, wordWidth, Operand.word, level]

theorem prim_wrapping_mul :
    prim "*%".toList ty [.value (.word n x), .value (.word n y)] = some (.word n (x * y)) := by
  simp [prim, wordPrim, named, words2, wordWidth, Operand.word, level]

theorem prim_wrapping_neg :
    prim "-%".toList ty [.value (.word n x)] = some (.word n (0 - x)) := by
  simp [prim, wordPrim, named, words1, wordWidth, Operand.word, level]

theorem prim_quot :
    prim "quot".toList ty [.value (.word n x), .value (.word n y)] =
      some (.word n (quot x y)) := by
  simp [prim, wordPrim, named, words2, wordWidth, Operand.word, level]

/-- `rem`, and `mod`, the same remainder on unsigned
words. -/
theorem prim_rem {name : String} (h : name ∈ ["rem", "mod"]) :
    prim name.toList ty [.value (.word n x), .value (.word n y)] = some (.word n (rem x y)) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl <;> simp [prim, wordPrim, named, words2, wordWidth, Operand.word, level]

theorem prim_max :
    prim "max".toList ty [.value (.word n x), .value (.word n y)] =
      some (.word n (wordMax x y)) := by
  simp [prim, wordPrim, named, words2, wordWidth, Operand.word, level]

theorem prim_min :
    prim "min".toList ty [.value (.word n x), .value (.word n y)] =
      some (.word n (wordMin x y)) := by
  simp [prim, wordPrim, named, words2, wordWidth, Operand.word, level]

theorem prim_lt :
    prim "<".toList ty [.value (.word n x), .value (.word n y)] =
      some (.ofBool (decide (x.toNat < y.toNat))) := by
  simp [prim, wordPrim, named, words2, wordWidth, Operand.word, level, BitVec.ult]

theorem prim_gt :
    prim ">".toList ty [.value (.word n x), .value (.word n y)] =
      some (.ofBool (decide (y.toNat < x.toNat))) := by
  simp [prim, wordPrim, named, words2, wordWidth, Operand.word, level, BitVec.ult]

theorem prim_le :
    prim "<=".toList ty [.value (.word n x), .value (.word n y)] =
      some (.ofBool (decide (x.toNat ≤ y.toNat))) := by
  simp [prim, wordPrim, named, words2, wordWidth, Operand.word, level, BitVec.ule]

theorem prim_ge :
    prim ">=".toList ty [.value (.word n x), .value (.word n y)] =
      some (.ofBool (decide (y.toNat ≤ x.toNat))) := by
  simp [prim, wordPrim, named, words2, wordWidth, Operand.word, level, BitVec.ule]

theorem prim_eq :
    prim "=".toList ty [.value (.word n x), .value (.word n y)] =
      some (.ofBool (decide (x = y))) := by
  simp [prim, wordPrim, named, words2, wordWidth, Operand.word, level]

theorem prim_and {name : String} (h : name ∈ ["and", "bit-and"]) :
    prim name.toList ty [.value (.word n x), .value (.word n y)] = some (.word n (x &&& y)) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl <;> simp [prim, wordPrim, named, words2, wordWidth, Operand.word, level]

theorem prim_or {name : String} (h : name ∈ ["or", "bit-or"]) :
    prim name.toList ty [.value (.word n x), .value (.word n y)] = some (.word n (x ||| y)) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl <;> simp [prim, wordPrim, named, words2, wordWidth, Operand.word, level]

theorem prim_xor {name : String} (h : name ∈ ["xor", "bit-xor"]) :
    prim name.toList ty [.value (.word n x), .value (.word n y)] = some (.word n (x ^^^ y)) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl <;> simp [prim, wordPrim, named, words2, wordWidth, Operand.word, level]

theorem prim_not :
    prim "not".toList ty [.value (.word n x)] = some (.word n (~~~x)) := by
  simp [prim, wordPrim, named, words1, wordWidth, Operand.word, level]

theorem prim_shl {name : String} (h : name ∈ ["shl", "bit-shift-left"]) (k : ℕ) :
    prim name.toList ty [.value (.word n x), .int k] = some (.word n (x <<< k)) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl <;>
    simp [prim, wordPrim, named, wordAmount, wordWidth, Operand.word, level]

theorem prim_shr {name : String} (h : name ∈ ["shr", "bit-shift-right"]) (k : ℕ) :
    prim name.toList ty [.value (.word n x), .int k] = some (.word n (x >>> k)) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl <;>
    simp [prim, wordPrim, named, wordAmount, wordWidth, Operand.word, level]

theorem prim_rotl (k : ℕ) :
    prim "rotl".toList ty [.value (.word n x), .int k] = some (.word n (x.rotateLeft k)) := by
  simp [prim, wordPrim, named, wordAmount, wordWidth, Operand.word, level]

theorem prim_rotr (k : ℕ) :
    prim "rotr".toList ty [.value (.word n x), .int k] = some (.word n (x.rotateRight k)) := by
  simp [prim, wordPrim, named, wordAmount, wordWidth, Operand.word, level]

theorem prim_bit (i : ℕ) :
    prim "bit".toList ty [.value (.word n x), .int i] =
      if i < n then some (.ofBool (x.getLsbD i)) else none := by
  by_cases hi : i < n <;> simp [prim, bitPrim, Value.width, Value.number, BitVec.testBit_toNat, hi]

theorem prim_widen {m : ℕ} (hnm : n ≤ m) :
    prim "as".toList (.word m) [.value (.word n x)] = some (.word m (x.setWidth m)) := by
  have hx : x.toNat < 2 ^ m := lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (by norm_num) hnm)
  simp [prim, asPrim, Value.ofNumber, Value.number, Value.width, sameKind, hx, hnm,
    BitVec.ofNat_toNat]

end Word

section Field

variable {t : Tower} {K : Type*} [Field K] [Coords K] (ty : Scalar)

/-- A sum, and `inc`, whose second operand G carries as
the constant 1. -/
theorem prim_field_add (x y : K) {name : String}
    (h : name ∈ ["+", "+%", "inc", "xor", "bit-xor"]) :
    prim name.toList ty [.value (.field t (toNat x)), .value (.field t (toNat y))] =
      some (.field t (toNat (x + y))) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;>
    simp [prim, fieldPrim, named, elements2, level, Operand.element, toNat_add]

/-- A difference, and `dec`, whose second operand G
carries as the constant 1. -/
theorem prim_field_sub [CharP K 2] (x y : K) {name : String} (h : name ∈ ["-", "-%", "dec"]) :
    prim name.toList ty [.value (.field t (toNat x)), .value (.field t (toNat y))] =
      some (.field t (toNat (x - y))) := by
  rw [CharTwo.sub_eq_add]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;>
    simp [prim, fieldPrim, named, elements2, level, Operand.element, toNat_add]

theorem prim_field_mul (L : Level t K) (x y : K) {name : String} (h : name ∈ ["*", "*%"]) :
    prim name.toList ty [.value (.field t (toNat x)), .value (.field t (toNat y))] =
      some (.field t (toNat (x * y))) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl <;>
    simp [prim, fieldPrim, named, elements2, level, Operand.element, L.mul]

theorem prim_field_div [DecidableEq K] (L : Level t K) (x y : K) :
    prim "/".toList ty [.value (.field t (toNat x)), .value (.field t (toNat y))] =
      (Statement.div x y).map fun z => .field t (toNat z) := by
  by_cases hy : y = 0 <;>
    simp [prim, fieldPrim, named, elements2, level, Operand.element, Statement.div, hy,
      toNat_eq_zero, L.mul, L.inv]

theorem prim_field_inv [DecidableEq K] (L : Level t K) (x : K) :
    prim "inv".toList ty [.value (.field t (toNat x))] =
      (Statement.inv x).map fun z => .field t (toNat z) := by
  by_cases hx : x = 0 <;>
    simp [prim, fieldPrim, named, elements1, level, Operand.element, Statement.inv, hx,
      toNat_eq_zero, L.inv]

theorem iterate_square (L : Level t K) (x : K) (k : ℕ) :
    (fun c => t.mul c c)^[k] (toNat x) = toNat (x ^ 2 ^ k) := by
  induction k with
  | zero => simp
  | succ k ih => rw [Function.iterate_succ_apply', ih, ← L.mul, pow_succ 2 k, pow_mul, sq]

theorem prim_field_sqrt (L : Level t K) (x : K) :
    prim "sqrt".toList ty [.value (.field t (toNat x))] =
      some (.field t (toNat (Statement.sqrt x))) := by
  simp [prim, fieldPrim, named, elements1, level, Operand.element, Statement.sqrt,
    iterate_square L, L.width]

theorem prim_field_eq [DecidableEq K] (x y : K) :
    prim "=".toList ty [.value (.field t (toNat x)), .value (.field t (toNat y))] =
      some (.ofBool (decide (x = y))) := by
  simp [prim, fieldPrim, named, elements2, level, Operand.element, toNat_injective.eq_iff]

theorem prim_field_bit (x : K) (i : ℕ) :
    prim "bit".toList ty [.value (.field t (toNat x)), .int i] =
      if i < t.bits then some (.ofBool ((toNat x).testBit i)) else none := by
  by_cases hi : i < t.bits <;> simp [prim, bitPrim, Value.width, Value.number, hi]

/-- A word refaced as the element of `K` whose tower
coordinates are its bits. -/
theorem prim_reface_field (L : Level t K) {n : ℕ} (hn : n = t.bits) (x : BitVec n) :
    prim "as".toList (.field t) [.value (.word n x)] =
      some (.field t (toNat (ofNat x.toNat : K))) := by
  have hx : x.toNat < 2 ^ t.bits := hn ▸ x.isLt
  rw [toNat_ofNat _ (L.width ▸ hx)]
  simp [prim, asPrim, Value.ofNumber, Value.number, Value.width, sameKind, hx, hn]

/-- An element refaced as the word whose bits are its
tower coordinates. -/
theorem prim_reface_word (L : Level t K) (x : K) :
    prim "as".toList (.word t.bits) [.value (.field t (toNat x))] =
      some (.word t.bits (BitVec.ofNat t.bits (toNat x))) := by
  have hx : toNat x < 2 ^ t.bits := L.width ▸ toNat_lt x
  simp [prim, asPrim, Value.ofNumber, Value.number, Value.width, sameKind, hx]

end Field

end Heka
