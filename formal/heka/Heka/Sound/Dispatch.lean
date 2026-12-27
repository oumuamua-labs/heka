-- SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
-- SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
-- SPDX-License-Identifier: MIT OR Apache-2.0

module

public import Heka.Run
public import Heka.Sound.Lower.Field
public import Heka.Sound.Lower.Quotient

/-!
# Dispatch: a builtin's entry and its value in G's run

A node step needs the value G's run gives a builtin to be the value the checker's lowering holds on
the trace. The checker lowers a builtin by the entry `loweringOf` gives its name on its inputs'
types. G's run gives it the value `Statement.Graph.prim` computes from its name on its operands.
The two meet through the lowering. `loweringOf_cases` lists the ways an entry is reached, a special
form or the name's lowering in its operand kind's table. In each case the run's value is the
operation's that `Heka.Run` names, and the lowering's bridge holds it on the result's faces.
-/

@[expose] public section

namespace Heka.Sound

open Statement Hekate Heka.Check

variable (v : ℕ → GF256)

theorem lookup_mem {α β : Type} [BEq α] [LawfulBEq α] {l : List (α × β)} {a : α} {b : β}
    (h : l.lookup a = some b) : (a, b) ∈ l := by
  induction l with
  | nil => simp [List.lookup] at h
  | cons x xs ih =>
    obtain ⟨k, v⟩ := x
    simp only [List.lookup] at h
    split at h
    · rename_i hk
      cases h
      rw [beq_iff_eq.mp hk]
      exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (ih h)

/-- How `loweringOf` reaches an entry: a slice by its pieces; any other builtin with every typed
input of the operand's type, by the operand's kind and count, a special form or the name's
lowering in that kind's table. -/
theorem loweringOf_cases {name : String} {ty operand : Graph.Scalar} {inputs : List Input}
    {lw : Lowering} {k : ℕ} (h : loweringOf name ty operand inputs = some (lw, k)) :
    (name = "slice" ∧ sliceOf ty inputs = some (lw, k)) ∨
    (name ≠ "slice" ∧ (inputs.all fun i => (i.scalar.map (· == operand)).getD true) = true ∧
      ((∃ w, operand = .word w ∧ inputs.length = 2 ∧
          (((name = "quot" ∨ name = "rem" ∨ name = "mod") ∧
              quotientOf (name != "quot") w inputs = some (lw, k)) ∨
            (name = "bit" ∧ bitOf w inputs = some (lw, k)) ∨
            (∃ move a, (name, move) ∈ wordMoves ∧ intAt inputs 1 = some a ∧
              lw = .index (move w a) ∧ k = 1) ∨
            ((name, lw) ∈ wordPairs ∧ k = 2))) ∨
        (∃ w, operand = .word w ∧ inputs.length = 1 ∧
          ((name = "as" ∧ asOf ty operand = some (lw, k)) ∨
            ((name, lw) ∈ wordSingles ∧ k = 1))) ∨
        (∃ t, operand = .field t ∧ inputs.length = 2 ∧
          ((name = "bit" ∧ bitOf (towerBits t) inputs = some (lw, k)) ∨
            ((name, lw) ∈ fieldPairs ∧ k = 2))) ∨
        (∃ t, operand = .field t ∧ inputs.length = 1 ∧
          ((name = "as" ∧ asOf ty operand = some (lw, k)) ∨
            ((name, lw) ∈ fieldSingles ∧ k = 1))))) := by
  unfold loweringOf at h
  by_cases hs : name = "slice"
  · exact .inl ⟨hs, by simpa [hs] using h⟩
  · have hs' : (name == "slice") = false := by simpa using hs
    simp only [hs', Bool.false_eq_true, ↓reduceIte] at h
    by_cases hsame : (inputs.all fun i => (i.scalar.map (· == operand)).getD true) = true
    · simp only [hsame, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
      refine .inr ⟨hs, hsame, ?_⟩
      split at h
      · rename_i w hlen
        refine .inl ⟨w, rfl, hlen, ?_⟩
        split at h
        · rename_i hq
          exact .inl ⟨by simpa [or_assoc] using hq, h⟩
        · split at h
          · rename_i hb
            exact .inr (.inl ⟨by simpa using hb, h⟩)
          · split at h
            · rename_i move hmove
              obtain ⟨a, ha, he⟩ := Option.map_eq_some_iff.mp h
              cases he
              exact .inr (.inr (.inl ⟨move, a, lookup_mem hmove, ha, rfl, rfl⟩))
            · obtain ⟨l, hl, he⟩ := Option.map_eq_some_iff.mp h
              cases he
              exact .inr (.inr (.inr ⟨lookup_mem hl, rfl⟩))
      · rename_i w hlen
        refine .inr (.inl ⟨w, rfl, hlen, ?_⟩)
        split at h
        · rename_i ha
          exact .inl ⟨by simpa using ha, h⟩
        · obtain ⟨l, hl, he⟩ := Option.map_eq_some_iff.mp h
          cases he
          exact .inr ⟨lookup_mem hl, rfl⟩
      · rename_i t hlen
        refine .inr (.inr (.inl ⟨t, rfl, hlen, ?_⟩))
        split at h
        · rename_i hb
          exact .inl ⟨by simpa using hb, h⟩
        · obtain ⟨l, hl, he⟩ := Option.map_eq_some_iff.mp h
          cases he
          exact .inr ⟨lookup_mem hl, rfl⟩
      · rename_i t hlen
        refine .inr (.inr (.inr ⟨t, rfl, hlen, ?_⟩))
        split at h
        · rename_i ha
          exact .inl ⟨by simpa using ha, h⟩
        · obtain ⟨l, hl, he⟩ := Option.map_eq_some_iff.mp h
          cases he
          exact .inr ⟨lookup_mem hl, rfl⟩
      · cases h
    · simp [hsame] at h

theorem sliceOf_lowering {ty : Graph.Scalar} {inputs : List Input} {lw : Lowering} {k : ℕ}
    (h : sliceOf ty inputs = some (lw, k)) : ∃ a b t, lw = .index (.slice a b t) := by
  unfold sliceOf at h
  dsimp only at h
  split at h
  · split at h
    · cases h
      exact ⟨_, _, _, rfl⟩
    · cases h
  · cases h

theorem quotientOf_lowering {r : Bool} {w : ℕ} {inputs : List Input} {lw : Lowering} {k : ℕ}
    (h : quotientOf r w inputs = some (lw, k)) :
    (lw = .quotient r ∧ k = 2) ∨ (∃ d, lw = .quotientBy r d ∧ k = 1) ∨
      ∃ j, lw = .index (if r then .low j else .shr j) ∧ k = 1 := by
  unfold quotientOf at h
  split at h
  · split at h
    · cases h
    · split at h
      · cases h
        exact .inr (.inr ⟨_, rfl, rfl⟩)
      · cases h
        exact .inr (.inl ⟨_, rfl, rfl⟩)
  · cases h
    exact .inl ⟨rfl, rfl⟩

theorem bitOf_lowering {n : ℕ} {inputs : List Input} {lw : Lowering} {k : ℕ}
    (h : bitOf n inputs = some (lw, k)) :
    ∃ place, intAt inputs 1 = some place ∧ place < n ∧ lw = .index (.bit place) ∧ k = 1 := by
  unfold bitOf at h
  split at h
  · rename_i place hplace
    split at h
    · rename_i hlt
      cases h
      exact ⟨place, hplace, hlt, rfl, rfl⟩
    · cases h
  · cases h

theorem asOf_lowering {ty operand : Graph.Scalar} {lw : Lowering} {k : ℕ}
    (h : asOf ty operand = some (lw, k)) :
    lw = .widen (scalarBits ty) ∧ k = 1 ∧
      ((∃ a b, operand = .word a ∧ ty = .word b ∧ a ≤ b) ∨
        ∃ a b, operand = .field a ∧ ty = .field b ∧ towerBits a ≤ towerBits b) := by
  unfold asOf at h
  dsimp only at h
  split at h
  · rename_i a b
    split at h
    · rename_i hab
      cases h
      exact ⟨rfl, rfl, .inl ⟨a, b, rfl, rfl, by simpa using hab⟩⟩
    · cases h
  · rename_i a b
    split at h
    · rename_i hab
      cases h
      exact ⟨rfl, rfl, .inr ⟨a, b, rfl, rfl, by simpa using hab⟩⟩
    · cases h
  · simp at h

/-- No builtin lowers as a select, which `select` alone does. -/
theorem loweringOf_ne_select {name : String} {ty operand : Graph.Scalar} {inputs : List Input}
    {lw : Lowering} {k : ℕ} (h : loweringOf name ty operand inputs = some (lw, k)) :
    lw ≠ .select := by
  rintro rfl
  rcases loweringOf_cases h with ⟨-, hs⟩ | ⟨-, -, hc⟩
  · obtain ⟨_, _, _, he⟩ := sliceOf_lowering hs
    cases he
  · rcases hc with ⟨w, -, -, ⟨-, hq⟩ | ⟨-, hb⟩ | ⟨_, _, -, -, he, -⟩ | ⟨hp, -⟩⟩ |
        ⟨w, -, -, ⟨-, ha⟩ | ⟨hp, -⟩⟩ | ⟨t, -, -, ⟨-, hb⟩ | ⟨hp, -⟩⟩ |
        ⟨t, -, -, ⟨-, ha⟩ | ⟨hp, -⟩⟩
    · rcases quotientOf_lowering hq with ⟨he, -⟩ | ⟨_, he, -⟩ | ⟨_, he, -⟩ <;> cases he
    · obtain ⟨_, -, -, he, -⟩ := bitOf_lowering hb
      cases he
    · cases he
    · simp [wordPairs] at hp
    · obtain ⟨he, -⟩ := asOf_lowering ha
      cases he
    · simp [wordSingles] at hp
    · obtain ⟨_, -, -, he, -⟩ := bitOf_lowering hb
      cases he
    · simp [fieldPairs] at hp
    · obtain ⟨he, -⟩ := asOf_lowering ha
      cases he
    · simp [fieldSingles] at hp

theorem mapM_isSome {α β : Type} {f : α → Option β} {l : List α} {r : List β}
    (h : l.mapM f = some r) : ∀ x ∈ l, (f x).isSome := by
  induction l generalizing r with
  | nil => simp
  | cons a l ih =>
    simp only [List.mapM_cons, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
    obtain ⟨b, hb, rest, hrest, -⟩ := h
    intro x hx
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hx
    · simp [hb]
    · exact ih hrest x hx

theorem mapM_getElem? {α β : Type} {f : α → Option β} :
    ∀ {l : List α} {ys : List β}, l.mapM f = some ys →
      ∀ (j : ℕ) a, l[j]? = some a → ∃ b, ys[j]? = some b ∧ f a = some b
  | [], ys, h, j, a, ha => by simp at ha
  | x :: l, ys, h, j, a, ha => by
    simp only [List.mapM_cons, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
    obtain ⟨b, hb, bs, hbs, rfl⟩ := h
    cases j with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at ha
      subst ha
      exact ⟨b, rfl, hb⟩
    | succ j =>
      simp only [List.getElem?_cons_succ] at ha ⊢
      exact mapM_getElem? hbs j a ha

theorem sliceOf_spec {ty : Graph.Scalar} {inputs : List Input} {lw : Lowering} {k : ℕ}
    (h : sliceOf ty inputs = some (lw, k)) :
    ∃ start stop total, lw = .index (.slice start stop total) ∧ k = inputs.length - 2 ∧
      3 ≤ inputs.length ∧ start < stop ∧ stop ≤ total ∧ stop - start = scalarBits ty ∧
      intAt inputs k = some start ∧ intAt inputs (k + 1) = some stop ∧
      ∀ i ∈ inputs.take k, i.scalar.isSome := by
  unfold sliceOf at h
  dsimp only at h
  split at h
  · rename_i start stop scalars hstart hstop hscalars
    split at h
    · rename_i hc
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
      obtain ⟨⟨⟨h3, hlt⟩, hle⟩, hty⟩ := hc
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨start, stop, _, rfl, rfl, h3, hlt, hle, hty, hstart, hstop, mapM_isSome hscalars⟩
    · cases h
  · cases h

/-- Only `slice` lowers as a slice. -/
theorem loweringOf_ne_slice {name : String} {ty operand : Graph.Scalar} {inputs : List Input}
    {lw : Lowering} {k : ℕ} (h : loweringOf name ty operand inputs = some (lw, k))
    (hn : name ≠ "slice") : ∀ a b t, lw ≠ .index (.slice a b t) := by
  rintro a b t rfl
  rcases loweringOf_cases h with ⟨hs, -⟩ | ⟨-, -, hc⟩
  · exact hn hs
  · rcases hc with ⟨w, -, -, ⟨-, hq⟩ | ⟨-, hb⟩ | ⟨move, _, hmove, -, he, -⟩ | ⟨hp, -⟩⟩ |
        ⟨w, -, -, ⟨-, ha⟩ | ⟨hp, -⟩⟩ | ⟨t, -, -, ⟨-, hb⟩ | ⟨hp, -⟩⟩ |
        ⟨t, -, -, ⟨-, ha⟩ | ⟨hp, -⟩⟩
    · rcases quotientOf_lowering hq with ⟨he, -⟩ | ⟨_, he, -⟩ | ⟨_, he, -⟩
      · cases he
      · cases he
      · split at he <;> cases he
    · obtain ⟨_, -, -, he, -⟩ := bitOf_lowering hb
      cases he
    · simp only [wordMoves, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hmove
      rcases hmove with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ <;>
        cases he
    · simp [wordPairs] at hp
    · obtain ⟨he, -⟩ := asOf_lowering ha
      cases he
    · simp [wordSingles] at hp
    · obtain ⟨_, -, -, he, -⟩ := bitOf_lowering hb
      cases he
    · simp [fieldPairs] at hp
    · obtain ⟨he, -⟩ := asOf_lowering ha
      cases he
    · simp [fieldSingles] at hp

/-- A builtin's operands lead its inputs. -/
theorem loweringOf_operands {name : String} {ty operand : Graph.Scalar} {inputs : List Input}
    {lw : Lowering} {k : ℕ} (h : loweringOf name ty operand inputs = some (lw, k)) :
    k ≤ inputs.length := by
  rcases loweringOf_cases h with ⟨-, hs⟩ | ⟨-, -, hc⟩
  · obtain ⟨_, _, _, -, hk, -⟩ := sliceOf_spec hs
    omega
  · rcases hc with ⟨w, -, hl, ⟨-, hq⟩ | ⟨-, hb⟩ | ⟨_, _, -, -, -, hk⟩ | ⟨-, hk⟩⟩ |
        ⟨w, -, hl, ⟨-, ha⟩ | ⟨-, hk⟩⟩ | ⟨t, -, hl, ⟨-, hb⟩ | ⟨-, hk⟩⟩ |
        ⟨t, -, hl, ⟨-, ha⟩ | ⟨-, hk⟩⟩
    · rcases quotientOf_lowering hq with ⟨-, hk⟩ | ⟨_, -, hk⟩ | ⟨_, -, hk⟩ <;> omega
    · obtain ⟨_, -, -, -, hk⟩ := bitOf_lowering hb
      omega
    · omega
    · omega
    · obtain ⟨-, hk, -⟩ := asOf_lowering ha
      omega
    · omega
    · obtain ⟨_, -, -, -, hk⟩ := bitOf_lowering hb
      omega
    · omega
    · obtain ⟨-, hk, -⟩ := asOf_lowering ha
      omega
    · omega

/-- The type rule `entryOf` holds a builtin's result to: a bit for a comparison, an equality and a
bit, any type for a slice and a widening, and the operand's type otherwise. -/
def ResultRule (ty operand : Graph.Scalar) : Lowering → Prop
  | .below .. | .equal | .index (.bit _) => ty = .word 1
  | .index (.slice ..) | .widen _ | .select => True
  | _ => ty = operand

theorem guard_some {c : Bool} {a : Unit} (h : (if c = true then pure () else failure :
    Option Unit) = some a) : c = true := by
  by_contra hc
  simp [hc] at h

/-- What `entryOf` gives a builtin: the operand's type `operandOf` reads, the lowering and operand
count `loweringOf` names, every type arithmetic, the result held to its rule, a static integer
among the operands fitting the operand's width and no slice's piece, and the entry's width and
result. -/
theorem entryOf_prim {name : List Char} {ty : Graph.Scalar} {inputs : List Input} {e : Entry}
    (h : entryOf (.prim name) ty inputs = some e) :
    ∃ operand, operandOf inputs = some operand ∧
      loweringOf (String.ofList name) ty operand inputs = some (e.lowering, e.operands) ∧
      arithmetic ty = true ∧ (inputs.all fun i => (i.scalar.map arithmetic).getD true) = true ∧
      ResultRule ty operand e.lowering ∧ e.width = scalarBits operand ∧ e.result = ty ∧
      e.widths = (inputs.take 3).map (fun i => (i.scalar.map scalarBits).getD
        (scalarBits operand)) ∧
      ∀ k n, k < e.operands → inputs[k]? = some (.int n) →
        (∀ a b t, e.lowering ≠ .index (.slice a b t)) ∧ n < 2 ^ e.widths.getD k 0 := by
  unfold entryOf at h
  simp only [bind, Option.bind_eq_some_iff, guard] at h
  obtain ⟨_, h1, operand, hop, ⟨lw, k⟩, hlow, _, h2, _, h3, he⟩ := h
  have g1 := guard_some h1
  have g2 := guard_some h2
  have g3 := guard_some h3
  have he' := Option.some.inj he
  subst he'
  simp only [Bool.and_eq_true] at g1
  have hnsel := loweringOf_ne_select hlow
  refine ⟨operand, hop, hlow, g1.2, g1.1, ?_, rfl, rfl, ?_, fun j n hj hn => ?_⟩
  · clear hlow hop g3 g1
    revert g2
    cases lw <;> (rename_i i; cases i)
    all_goals simp [ResultRule]
  · simp only []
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
      exact ⟨fun a b t hs => hns a b t hs, by simpa using hall⟩
    · rename_i hno _
      exact (hno n rfl).elim

section Words

/-- G's run reads `o` as the word `x` of `w` bits: that word, or a static integer of its
number. -/
def ReadsWord (w : ℕ) (x : BitVec w) : Graph.Operand → Prop
  | .value v => v = .word w x
  | .int n => n = x.toNat

/-- An operand that is a value, not a static integer. -/
def IsValue : Graph.Operand → Prop
  | .value _ => True
  | .int _ => False

theorem word_of_reads {w : ℕ} {x : BitVec w} {o : Graph.Operand} (h : ReadsWord w x o) :
    o.word w = some x := by
  cases o with
  | value v =>
    simp only [ReadsWord] at h
    subst h
    simp [Graph.Operand.word]
  | int n =>
    simp only [ReadsWord] at h
    subst h
    simp [Graph.Operand.word, x.isLt]

theorem words2_reads {w : ℕ} {x y : BitVec w} {a b : Graph.Operand} (ha : ReadsWord w x a)
    (hb : ReadsWord w y b) (hv : IsValue a ∨ IsValue b)
    (f : (w : ℕ) → BitVec w → BitVec w → Option Graph.Value) :
    Graph.words2 [a, b] f = f w x y := by
  have hwidth : Graph.wordWidth [a, b] = some w := by
    cases a with
    | value v =>
      simp only [ReadsWord] at ha
      subst ha
      rfl
    | int n =>
      cases b with
      | value v =>
        simp only [ReadsWord] at hb
        subst hb
        rfl
      | int m => simp [IsValue] at hv
  simp [Graph.words2, hwidth, word_of_reads ha, word_of_reads hb]

theorem level_words {w : ℕ} {x y : BitVec w} {a b : Graph.Operand} (ha : ReadsWord w x a)
    (hb : ReadsWord w y b) : Graph.level [a, b] = none := by
  cases a <;> cases b <;> simp_all [ReadsWord, Graph.level]

/-- The value a builtin of two words in `wordPairs` gives, by its lowering: `none` where it
refuses. -/
def pairValue {w : ℕ} (x y : BitVec w) : Lowering → Option Graph.Value
  | .add false => some (.word w (x + y))
  | .add true => (addChecked x y).map (.word w)
  | .sub false => some (.word w (x - y))
  | .sub true => (subChecked x y).map (.word w)
  | .mul false => some (.word w (x * y))
  | .mul true => (mulChecked x y).map (.word w)
  | .below swap flip => some (.ofBool (if flip then
      (if swap then x else y).ule (if swap then y else x)
      else (if swap then y else x).ult (if swap then x else y)))
  | .extreme true => some (.word w (wordMax x y))
  | .extreme false => some (.word w (wordMin x y))
  | .equal => some (.ofBool (decide (x = y)))
  | .gate .and => some (.word w (x &&& y))
  | .gate .or => some (.word w (x ||| y))
  | .gate .xor => some (.word w (x ^^^ y))
  | _ => none

/-- G's run on a builtin of two words in `wordPairs`, each operand read as its word: the value
its lowering names. -/
theorem prim_wordPair {name : String} {lw : Lowering} (hmem : (name, lw) ∈ wordPairs)
    (ty : Graph.Scalar) {w : ℕ} {x y : BitVec w} {a b : Graph.Operand} (ha : ReadsWord w x a)
    (hb : ReadsWord w y b) (hv : IsValue a ∨ IsValue b) :
    Graph.prim name.toList ty [a, b] = pairValue x y lw := by
  have hw := words2_reads ha hb hv
  have hl := level_words ha hb
  simp only [wordPairs, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hmem
  rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ <;>
    simp [Graph.prim, Graph.wordPrim, Graph.named, hw, hl, pairValue, BitVec.ult, BitVec.ule]

theorem chain_cells {n : ℕ} (hn0 : 0 < n) :
    ((if 1 < n then [Cell.bits (n - 1)] else []).map Cell.size).sum = n - 1 := by
  split
  · simp [Cell.size]
  · simp only [List.map_nil, List.sum_nil]
    omega

theorem sum_flatMap_pair (l : List ℕ) (f g : ℕ → ℕ) :
    (l.flatMap fun a => [f a, g a]).sum = (l.map fun a => f a + g a).sum := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.flatMap_cons, List.sum_append, List.map_cons, List.sum_cons, ih,
      List.sum_nil]
    omega

theorem product_cells (n : ℕ) :
    ((productCells n).map Cell.size).sum = n + ((List.range (n - 2)).map (n + · + 2)).sum +
      ((List.range (n - 1)).map (n + · + 2)).sum + 2 * n := by
  simp [productCells, Cell.size, List.map_append, List.sum_append, Function.comp_def]
  omega

theorem wrapping_cells (n : ℕ) :
    ((cellsOf (.mul false) n).map Cell.size).sum =
      n + ((List.range (n - 2)).map (stageCells n)).sum := by
  simp only [cellsOf, List.map_cons, List.sum_cons, List.map_flatMap, List.map_nil,
    Cell.size]
  rw [sum_flatMap_pair]
  congr 2

/-- A builtin of two words in `wordPairs`, on a row where its holds vanish, its checks vanish
where it writes any and its gate is on, and its operands' faces hold `x` and `y` as `validates`
passes them: the value `pairValue` names, which its result's faces hold. -/
theorem lower_wordPair {name : String} {lw : Lowering} (hmem : (name, lw) ∈ wordPairs)
    {e : Entry} {s : Site} (he : e.lowering = lw) {n : ℕ} (hn : n ≤ 64) (hn0 : 0 < n)
    (hw : e.width = n) {x y : BitVec n}
    (hx : Hold v (s.op 0) (.word n x)) (hy : Hold v (s.op 1) (.word n y))
    (rx : Ready (readsOf lw 0 s.needWord s.needBits) n (s.op 0))
    (ry : Ready (readsOf lw 1 s.needWord s.needBits) n (s.op 1))
    (lc : s.cells.length = ((cellsOf lw n).map Cell.size).sum)
    (pcs : ∀ p ∈ s.cells, Proper p.terms)
    (holds : ∀ p ∈ (lower e s).holds, eval v p = 0)
    (checks : writesChecks lw = true → GateOn v s ∧ ∀ p ∈ (lower e s).checks, eval v p = 0) :
    ∃ val, pairValue x y lw = some val ∧ Hold v (lower e s).out val := by
  have h256 : n ≤ 256 := by omega
  have word : ∀ (f : Faces) (r : Bool × Bool), r.1 = true → Ready r n f →
      f.word.isSome ∨ f.bits ≠ [] := fun f r h hr => by
    rcases hr.2 h with h' | h'
    · exact .inl h'
    · exact .inr fun hnil => by
        rw [hnil] at h'
        simp at h'
        omega
  simp only [wordPairs, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hmem
  rcases hmem with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ |
      ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ |
      ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ |
      ⟨-, rfl⟩
  · obtain ⟨hh, -⟩ := lower_add v he h256 hn0 hx hy (rx.1 rfl) (ry.1 rfl)
      (by rw [lc]; exact chain_cells hn0) pcs holds
    exact ⟨_, rfl, hh⟩
  iterate 2
    · obtain ⟨hh, hc⟩ := lower_add v he h256 hn0 hx hy (rx.1 rfl) (ry.1 rfl)
        (by rw [lc]; exact chain_cells hn0) pcs holds
      obtain ⟨hg, hch⟩ := checks rfl
      exact ⟨_, by simp [pairValue, hc rfl hg hch], hh⟩
  · obtain ⟨hh, -⟩ := lower_sub v he h256 hn0 hx hy (rx.1 rfl) (ry.1 rfl)
      (by rw [lc]; exact chain_cells hn0) pcs holds
    exact ⟨_, rfl, hh⟩
  iterate 2
    · obtain ⟨hh, hc⟩ := lower_sub v he h256 hn0 hx hy (rx.1 rfl) (ry.1 rfl)
        (by rw [lc]; exact chain_cells hn0) pcs holds
      obtain ⟨hg, hch⟩ := checks rfl
      exact ⟨_, by simp [pairValue, hc rfl hg hch], hh⟩
  · obtain ⟨hh, hc⟩ := lower_mul_checked v he h256 hn0 hx hy (rx.1 rfl) (ry.1 rfl)
      (le_of_eq (by rw [lc]; exact (product_cells n).symm)) pcs holds
    obtain ⟨hg, hch⟩ := checks rfl
    exact ⟨_, by simp [pairValue, hc hg hch], hh⟩
  · have hcount := wrapping_cells n
    rw [← lc] at hcount
    exact ⟨_, rfl, lower_mul_wrapping v he h256 hn0 hx hy (rx.1 rfl) (ry.1 rfl) (by omega)
      (by rw [List.length_drop]; omega) pcs holds⟩
  iterate 4
    · exact ⟨_, rfl, lower_below v he hn0 hx hy (rx.1 rfl) (ry.1 rfl)
        (by rw [lc]; exact chain_cells hn0) pcs holds⟩
  iterate 2
    · have hh := lower_extreme v he h256 hn0 hx hy (rx.1 rfl) (ry.1 rfl)
        (by rw [lc]; exact chain_cells hn0) pcs holds
      exact ⟨_, rfl, by simpa using hh⟩
  · have hh := lower_equal v he (fits_word h256 x) (fits_word h256 y) (by rw [hw]; rfl)
      (by rw [hw]; rfl) hx hy (word _ _ rfl rx) (word _ _ rfl ry) pcs holds
    have heq : decide ((Graph.Value.word n x).number = (Graph.Value.word n y).number) =
        decide (x = y) := by
      simp [Graph.Value.number, BitVec.toNat_inj]
    rw [heq] at hh
    exact ⟨_, rfl, hh⟩
  iterate 2
    · exact ⟨_, rfl, lower_and v he h256 hx hy (rx.1 rfl) (ry.1 rfl)⟩
  iterate 2
    · exact ⟨_, rfl, lower_or v he h256 hx hy (rx.1 rfl) (ry.1 rfl)⟩
  iterate 2
    · exact ⟨_, rfl, lower_xor v he h256 hn0 hx hy rx ry⟩

theorem pairValue_scalar {name : String} {lw : Lowering} (hmem : (name, lw) ∈ wordPairs)
    {ty : Graph.Scalar} {n : ℕ} (hrule : ResultRule ty (.word n) lw) {x y : BitVec n}
    {out : Graph.Value} (h : pairValue x y lw = some out) : out.scalar = ty := by
  simp only [wordPairs, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hmem
  rcases hmem with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ |
      ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ |
      ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ |
      ⟨-, rfl⟩ <;>
    simp only [ResultRule] at hrule <;> subst hrule <;>
    simp only [pairValue, Option.map_eq_some_iff, Option.some.injEq] at h <;>
    (obtain ⟨_, -, rfl⟩ := h; rfl)

/-- A builtin of two words in `wordPairs`: G's run gives a value of the node's type, and the
result's faces hold it. -/
theorem dispatch_wordPair {name : String} {lw : Lowering} (hmem : (name, lw) ∈ wordPairs)
    {e : Entry} {s : Site} (he : e.lowering = lw) {n : ℕ} (hn : n ≤ 64) (hn0 : 0 < n)
    (hw : e.width = n) {x y : BitVec n} {a b : Graph.Operand} (ha : ReadsWord n x a)
    (hb : ReadsWord n y b) (hv : IsValue a ∨ IsValue b) {ty : Graph.Scalar}
    (hrule : ResultRule ty (.word n) lw)
    (hx : Hold v (s.op 0) (.word n x)) (hy : Hold v (s.op 1) (.word n y))
    (rx : Ready (readsOf lw 0 s.needWord s.needBits) n (s.op 0))
    (ry : Ready (readsOf lw 1 s.needWord s.needBits) n (s.op 1))
    (lc : s.cells.length = ((cellsOf lw n).map Cell.size).sum)
    (pcs : ∀ p ∈ s.cells, Proper p.terms)
    (holds : ∀ p ∈ (lower e s).holds, eval v p = 0)
    (checks : writesChecks lw = true → GateOn v s ∧ ∀ p ∈ (lower e s).checks, eval v p = 0) :
    ∃ val, Graph.prim name.toList ty [a, b] = some val ∧ val.scalar = ty ∧
      Hold v (lower e s).out val :=
  let ⟨val, hval, hh⟩ := lower_wordPair v hmem he hn hn0 hw hx hy rx ry lc pcs holds checks
  ⟨val, (prim_wordPair hmem ty ha hb hv).trans hval, pairValue_scalar hmem hrule hval, hh⟩

/-- A builtin of one word in `wordSingles`: G's run gives a value, and the result's faces hold
it. -/
theorem dispatch_wordSingle {name : String} {lw : Lowering} (hmem : (name, lw) ∈ wordSingles)
    {e : Entry} {s : Site} (he : e.lowering = lw) {n : ℕ} (hn : n ≤ 64) (hn0 : 0 < n)
    (hw : e.width = n) {x : BitVec n} (ty : Graph.Scalar) (hx : Hold v (s.op 0) (.word n x))
    (rx : Ready (readsOf lw 0 s.needWord s.needBits) n (s.op 0))
    (lc : s.cells.length = ((cellsOf lw n).map Cell.size).sum)
    (pcs : ∀ p ∈ s.cells, Proper p.terms)
    (holds : ∀ p ∈ (lower e s).holds, eval v p = 0)
    (checks : writesChecks lw = true → GateOn v s ∧ ∀ p ∈ (lower e s).checks, eval v p = 0) :
    ∃ val, Graph.prim name.toList ty [.value (.word n x)] = some val ∧ val.scalar = .word n ∧
      Hold v (lower e s).out val := by
  have h256 : n ≤ 256 := by omega
  simp only [wordSingles, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hmem
  rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨_, prim_wrapping_neg ty x, rfl, lower_negate v he h256 hn0 hx (rx.1 rfl)
      (by rw [lc]; exact chain_cells hn0) pcs holds⟩
  · obtain ⟨hh, hc⟩ := lower_negate_checked v he h256 hn0 hw hx (rx.2 rfl)
    obtain ⟨hg, hch⟩ := checks rfl
    exact ⟨_, by rw [prim_neg ty x, hc hg hch]; rfl, rfl, hh⟩
  · exact ⟨_, prim_not ty x, rfl, lower_not v he hn hn0 hw hx rx⟩

theorem shiftLeft_min {n : ℕ} (x : BitVec n) (a : ℕ) : x <<< min a n = x <<< a := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_shiftLeft]
  by_cases ha : a ≤ n
  · rw [Nat.min_eq_left ha]
  · rw [Nat.min_eq_right (by omega)]
    simp [show i < n from hi, show i < a by omega]

theorem ushiftRight_min {n : ℕ} (x : BitVec n) (a : ℕ) : x >>> min a n = x >>> a := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_ushiftRight]
  by_cases ha : a ≤ n
  · rw [Nat.min_eq_left ha]
  · rw [Nat.min_eq_right (by omega), BitVec.getLsbD_of_ge x _ (by omega),
      BitVec.getLsbD_of_ge x _ (by omega)]

/-- A move of `wordMoves` by a static amount: G's run gives the moved word, and the result's faces
hold it. -/
theorem dispatch_wordMove {name : String} {move : ℕ → ℕ → Index}
    (hmem : (name, move) ∈ wordMoves) {e : Entry} {s : Site} {n a : ℕ}
    (he : e.lowering = .index (move n a)) (hn : n ≤ 64) (hn0 : 0 < n) {x : BitVec n}
    (ty : Graph.Scalar) (hx : Hold v (s.op 0) (.word n x)) (lx : (s.op 0).bits.length = n) :
    ∃ val, Graph.prim name.toList ty [.value (.word n x), .int a] = some val ∧
      val.scalar = .word n ∧ Hold v (lower e s).out val := by
  have h256 : n ≤ 256 := by omega
  simp only [wordMoves, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hmem
  rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  iterate 2
    · refine ⟨_, prim_shl ty x (by simp) a, rfl, ?_⟩
      rw [← shiftLeft_min]
      exact lower_shl v he h256 hx lx
  iterate 2
    · refine ⟨_, prim_shr ty x (by simp) a, rfl, ?_⟩
      rw [← ushiftRight_min]
      exact lower_shr v he h256 hx lx
  · refine ⟨_, prim_rotl ty x a, rfl, ?_⟩
    rw [← BitVec.rotateLeft_mod_eq_rotateLeft]
    exact lower_rotl v he h256 (Nat.mod_lt _ hn0) hx lx
  · refine ⟨_, prim_rotr ty x a, rfl, ?_⟩
    rw [← BitVec.rotateRight_mod_eq_rotateRight]
    exact lower_rotr v he h256 (Nat.mod_lt _ hn0) hx lx

end Words

section Elements

/-- G's run reads `o` as the element of level `t` of tower coordinates `c`: that element, or a
static integer of its coordinates. -/
def ReadsElement (t : Graph.Tower) (c : ℕ) : Graph.Operand → Prop
  | .value v => v = .field t c
  | .int n => n = c

theorem element_of_reads {t : Graph.Tower} {c : ℕ} {o : Graph.Operand} (h : ReadsElement t c o)
    (hc : c < 2 ^ t.bits) : o.element t = some c := by
  cases o with
  | value v =>
    simp only [ReadsElement] at h
    subst h
    simp [Graph.Operand.element]
  | int n =>
    simp only [ReadsElement] at h
    subst h
    simp [Graph.Operand.element, hc]

theorem level_elements {t : Graph.Tower} {c d : ℕ} {a b : Graph.Operand}
    (ha : ReadsElement t c a) (hb : ReadsElement t d b) (hv : IsValue a ∨ IsValue b) :
    Graph.level [a, b] = some t := by
  cases a with
  | value v =>
    simp only [ReadsElement] at ha
    subst ha
    rfl
  | int n =>
    cases b with
    | value v =>
      simp only [ReadsElement] at hb
      subst hb
      rfl
    | int m => simp [IsValue] at hv

theorem towerBits_eq (t : Graph.Tower) : towerBits t = t.bits := by
  cases t <;> rfl

/-- The value a builtin of two elements in `fieldPairs` gives, by its lowering: `none` where it
refuses. -/
def fieldPairValue (t : Graph.Tower) (c d : ℕ) : Lowering → Option Graph.Value
  | .fieldAdd => some (.field t (c ^^^ d))
  | .fieldMul => some (.field t (t.mul c d))
  | .divide => if d = 0 then none else some (.field t (t.mul c (t.inv d)))
  | .equal => some (.ofBool (decide (c = d)))
  | _ => none

/-- G's run on a builtin of two elements in `fieldPairs`, each operand read as its element: the
value its lowering names. -/
theorem prim_fieldPair {name : String} {lw : Lowering} (hmem : (name, lw) ∈ fieldPairs)
    (ty : Graph.Scalar) {t : Graph.Tower} {c d : ℕ} (hc : c < 2 ^ t.bits) (hd : d < 2 ^ t.bits)
    {a b : Graph.Operand} (ha : ReadsElement t c a) (hb : ReadsElement t d b)
    (hv : IsValue a ∨ IsValue b) :
    Graph.prim name.toList ty [a, b] = fieldPairValue t c d lw := by
  have hl := level_elements ha hb hv
  have hea := element_of_reads ha hc
  have heb := element_of_reads hb hd
  simp only [fieldPairs, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hmem
  rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    simp [Graph.prim, Graph.fieldPrim, Graph.named, Graph.elements2, hl, hea, heb,
      fieldPairValue]

/-- A builtin of two elements in `fieldPairs`: G's run gives a value, and the result's faces hold
it, where the checks of a division vanish on a row whose gate is on. -/
theorem dispatch_fieldPair {name : String} {lw : Lowering} (hmem : (name, lw) ∈ fieldPairs)
    {e : Entry} {s : Site} (he : e.lowering = lw) {t : Graph.Tower} (hw : e.width = t.bits)
    {c d : ℕ} (hc : c < 2 ^ t.bits) (hd : d < 2 ^ t.bits) {a b : Graph.Operand}
    (ha : ReadsElement t c a) (hb : ReadsElement t d b) (hv : IsValue a ∨ IsValue b)
    {ty : Graph.Scalar} (hrule : ResultRule ty (.field t) lw)
    (hx : Hold v (s.op 0) (.field t c)) (hy : Hold v (s.op 1) (.field t d))
    (rx : Ready (readsOf lw 0 s.needWord s.needBits) t.bits (s.op 0))
    (ry : Ready (readsOf lw 1 s.needWord s.needBits) t.bits (s.op 1))
    (pcs : ∀ p ∈ s.cells, Proper p.terms)
    (holds : ∀ p ∈ (lower e s).holds, eval v p = 0)
    (checks : writesChecks lw = true → GateOn v s ∧ ∀ p ∈ (lower e s).checks, eval v p = 0) :
    ∃ val, Graph.prim name.toList ty [a, b] = some val ∧ val.scalar = ty ∧
      Hold v (lower e s).out val := by
  have word : ∀ (f : Faces) (r : Bool × Bool), r.1 = true → Ready r t.bits f →
      f.word.isSome ∨ f.bits ≠ [] := fun f r h hr => by
    rcases hr.2 h with h' | h'
    · exact .inl h'
    · exact .inr fun hnil => by
        rw [hnil] at h'
        have := bits_pos t
        simp at h'
        omega
  rw [prim_fieldPair hmem ty hc hd ha hb hv]
  simp only [fieldPairs, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hmem
  rcases hmem with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ |
      ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ <;>
    simp only [ResultRule] at hrule <;> subst hrule
  iterate 8
    · exact ⟨_, rfl, rfl,
        lower_fieldAdd v he hc hd hx hy (word _ _ rfl rx) (word _ _ rfl ry)⟩
  iterate 2
    · exact ⟨_, rfl, rfl,
        lower_fieldMul v he hc hd hx hy (word _ _ rfl rx) (word _ _ rfl ry)⟩
  · obtain ⟨hg, hch⟩ := checks rfl
    obtain ⟨hd0, hh⟩ := lower_divide v he hc hd hx hy (word _ _ rfl rx) (word _ _ rfl ry) pcs
      hg hch
    exact ⟨_, by simp [fieldPairValue, hd0], rfl, hh⟩
  · have hh := lower_equal v he (fits_field hc) (fits_field hd) (by rw [hw]; rfl)
      (by rw [hw]; rfl) hx hy (word _ _ rfl rx) (word _ _ rfl ry) pcs holds
    exact ⟨_, rfl, rfl, hh⟩

/-- A builtin of one element in `fieldSingles`: G's run gives a value, and the result's faces
hold it, where the checks of an inverse vanish on a row whose gate is on. -/
theorem dispatch_fieldSingle {name : String} {lw : Lowering} (hmem : (name, lw) ∈ fieldSingles)
    {e : Entry} {s : Site} (he : e.lowering = lw) {t : Graph.Tower} {c : ℕ}
    (hc : c < 2 ^ t.bits) (ty : Graph.Scalar) (hx : Hold v (s.op 0) (.field t c))
    (rx : Ready (readsOf lw 0 s.needWord s.needBits) t.bits (s.op 0))
    (pcs : ∀ p ∈ s.cells, Proper p.terms)
    (holds : ∀ p ∈ (lower e s).holds, eval v p = 0)
    (checks : writesChecks lw = true → GateOn v s ∧ ∀ p ∈ (lower e s).checks, eval v p = 0) :
    ∃ val, Graph.prim name.toList ty [.value (.field t c)] = some val ∧
      val.scalar = .field t ∧ Hold v (lower e s).out val := by
  have hword : (s.op 0).word.isSome ∨ (s.op 0).bits ≠ [] := by
    rcases rx.2 (by simp only [fieldSingles, List.mem_cons, Prod.mk.injEq, List.not_mem_nil,
      or_false] at hmem; rcases hmem with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> rfl) with h' | h'
    · exact .inl h'
    · exact .inr fun hnil => by
        rw [hnil] at h'
        have := bits_pos t
        simp at h'
        omega
  have hl : Graph.level [Graph.Operand.value (.field t c)] = some t := rfl
  simp only [fieldSingles, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hmem
  rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · obtain ⟨hg, hch⟩ := checks rfl
    obtain ⟨hc0, hh⟩ := lower_inverse v he hc hx hword pcs hg hch
    exact ⟨_, by simp [Graph.prim, Graph.fieldPrim, Graph.named, Graph.elements1, hl,
      Graph.Operand.element, hc0], rfl, hh⟩
  · exact ⟨_, by simp [Graph.prim, Graph.fieldPrim, Graph.named, Graph.elements1, hl,
      Graph.Operand.element], rfl, lower_root v he hc hx hword pcs holds⟩

end Elements

section Forms

/-- `bit` at a static place inside a value: G's run gives the bit there, and the result's faces
hold it. -/
theorem dispatch_bit {e : Entry} {s : Site} {p : ℕ} (he : e.lowering = .index (.bit p))
    {val : Graph.Value} (hp : p < val.width) (ty : Graph.Scalar) (hx : Hold v (s.op 0) val)
    (lx : (s.op 0).bits.length = val.width) :
    ∃ out, Graph.prim "bit".toList ty [.value val, .int p] = some out ∧
      out.scalar = .word 1 ∧ Hold v (lower e s).out out :=
  ⟨_, by simp [Graph.prim, Graph.bitPrim, hp], rfl, lower_bit v he hx lx hp⟩

/-- `as` widening a word: G's run gives the word widened, and the result's faces hold it. -/
theorem dispatch_widenWord {e : Entry} {s : Site} {m : ℕ} (he : e.lowering = .widen m) {n : ℕ}
    (hnm : n ≤ m) (hm : m ≤ 64) (hn0 : 0 < n) {x : BitVec n} (hx : Hold v (s.op 0) (.word n x))
    (rx : Ready (s.needWord, s.needBits) n (s.op 0)) :
    ∃ out, Graph.prim "as".toList (.word m) [.value (.word n x)] = some out ∧
      out.scalar = .word m ∧ Hold v (lower e s).out out :=
  ⟨_, prim_widen (x := x) hnm, rfl, lower_widen v he hnm (by omega) hn0 hx rx⟩

/-- `as` widening a tower element to a wider level: G's run gives the element at the wider
level, and the result's faces hold it. -/
theorem dispatch_widenField {e : Entry} {s : Site} {m : ℕ} (he : e.lowering = .widen m)
    {t t' : Graph.Tower} (htt : t.bits ≤ t'.bits) (hm : m = t'.bits) {c : ℕ}
    (hc : c < 2 ^ t.bits) (hx : Hold v (s.op 0) (.field t c))
    (rx : Ready (s.needWord, s.needBits) t.bits (s.op 0)) :
    ∃ out, Graph.prim "as".toList (.field t') [.value (.field t c)] = some out ∧
      out.scalar = .field t' ∧ Hold v (lower e s).out out := by
  have hc' : c < 2 ^ t'.bits := lt_of_lt_of_le hc (Nat.pow_le_pow_right (by norm_num) htt)
  exact ⟨_, by simp [Graph.prim, Graph.asPrim, Graph.Value.ofNumber, Graph.Value.number,
    Graph.Value.width, Graph.sameKind, hc', htt], rfl, lower_widen_field v he htt hm hc hx rx⟩

/-- `slice` of values from a static start to a static stop `ty`'s width on: G's run gives the bits
there read as `ty`, and the result's faces hold them. -/
theorem dispatch_slice {e : Entry} {s : Site} {a b total : ℕ}
    (he : e.lowering = .index (.slice a b total)) {vals : List Graph.Value}
    (hops : List.Forall₂ (fun f val => Hold v f val ∧ f.bits.length = val.width) s.operands
      vals)
    (hab : a < b) (hb : b ≤ (vals.map Graph.Value.width).sum) {ty : Graph.Scalar}
    (hty : b - a = scalarBits ty) (harith : arithmetic ty = true) :
    ∃ out, Graph.prim "slice".toList ty (vals.map .value ++ [.int a, .int b]) = some out ∧
      out.scalar = ty ∧ Hold v (lower e s).out out := by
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
    simp only [arithmetic, Bool.and_eq_true, decide_eq_true_eq] at harith
    set bits := slice (vals.map fun u => ⟨u.width, BitVec.ofNat u.width u.number⟩) a (b - a)
    have hlt : bits.toNat < 2 ^ w := hty ▸ bits.isLt
    refine ⟨.word w (BitVec.ofNat w bits.toNat), run _ (by simp [Graph.Value.ofNumber, hlt])
      (by simp [Graph.Value.width, hty]), rfl, ?_⟩
    exact lower_slice v he hops hb ⟨(BitVec.ofNat w bits.toNat).isLt, by
      simp only [Graph.Value.width]; omega⟩ (by simp [Graph.Value.width, hty])
      (by
        change (BitVec.ofNat w bits.toNat).toNat = bits.toNat
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt])
  | field t =>
    simp only [scalarBits, towerBits_eq] at hty
    set bits := slice (vals.map fun u => ⟨u.width, BitVec.ofNat u.width u.number⟩) a (b - a)
    have hlt : bits.toNat < 2 ^ t.bits := hty ▸ bits.isLt
    refine ⟨.field t bits.toNat, run _ (by simp [Graph.Value.ofNumber, hlt])
      (by simp [Graph.Value.width, hty]), rfl, ?_⟩
    exact lower_slice v he hops hb (fits_field hlt) (by simp [Graph.Value.width, hty]) rfl
  | int _ => simp [arithmetic] at harith

/-- A nonzero number with no bit in common with its predecessor is a power of two:
`quotientOf`'s test for a divisor it lowers as a move of bits. -/
theorem eq_two_pow_log2 {d : ℕ} (hd0 : d ≠ 0) (h : d &&& (d - 1) = 0) :
    d = 2 ^ Nat.log2 d := by
  have hlo : 2 ^ Nat.log2 d ≤ d := Nat.log2_self_le hd0
  have hhi : d < 2 ^ (Nat.log2 d + 1) := Nat.lt_log2_self
  by_contra hne
  have hgt : 2 ^ Nat.log2 d < d := lt_of_le_of_ne hlo (Ne.symm hne)
  have hbit : (d - 1).testBit (Nat.log2 d) = true := by
    rw [Nat.testBit_eq_decide_div_mod_eq, Nat.div_eq_of_lt_le (by rw [one_mul]; omega)
      (by rw [Nat.pow_succ] at hhi; omega)]
    rfl
  have := congrArg (·.testBit (Nat.log2 d)) h
  simp [Nat.testBit_and, Nat.testBit_log2 hd0, hbit] at this

theorem quotient_cells_count (r : Bool) (n : ℕ) :
    ((cellsOf (.quotient r) n).map Cell.size).sum = 2 * n + (n +
      ((List.range (n - 2)).map (n + · + 2)).sum + ((List.range (n - 1)).map (n + · + 2)).sum +
        2 * n) + 2 * (n - 1) + (if 1 < n then 2 else 0) := by
  simp only [cellsOf, List.map_append, List.sum_append, product_cells]
  split
  · simp [Cell.size]
    omega
  · simp [Cell.size]
    omega

theorem quotientBy_cells_count (r : Bool) {d : ℕ} (hd0 : d ≠ 0) (n : ℕ) :
    ((cellsOf (.quotientBy r d) n).map Cell.size).sum = 2 * n + (popcount d + 1) * (n - 1) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd0
  simp only [cellsOf, List.map_append, List.sum_append]
  split
  · simp [Cell.size]
    omega
  · simp [Cell.size, show n - 1 = 0 by omega]
    omega

/-- G's run on `quot`, `rem` and `mod` of two words: the quotient for `quot`, the remainder for
the others. -/
theorem prim_quotient {name : String} (hname : name = "quot" ∨ name = "rem" ∨ name = "mod")
    (ty : Graph.Scalar) {w : ℕ} {x y : BitVec w} {a b : Graph.Operand} (ha : ReadsWord w x a)
    (hb : ReadsWord w y b) (hv : IsValue a ∨ IsValue b) :
    Graph.prim name.toList ty [a, b] =
      some (.word w (if (name != "quot") = true then rem x y else quot x y)) := by
  rcases hname with rfl | rfl | rfl <;>
    simp [Graph.prim, Graph.wordPrim, Graph.named, words2_reads ha hb hv, level_words ha hb]

/-- `quot`, `rem` and `mod` of two words by a divisor of the circuit (`quotient`): G's run gives
the quotient or the remainder, and the result's faces hold it. -/
theorem dispatch_quotient {name : String} (hname : name = "quot" ∨ name = "rem" ∨ name = "mod")
    {e : Entry} {s : Site} (he : e.lowering = .quotient (name != "quot")) {n : ℕ} (hn : n ≤ 64)
    (hn0 : 0 < n) (hw : e.width = n) {x y : BitVec n} {a b : Graph.Operand}
    (ha : ReadsWord n x a) (hb : ReadsWord n y b) (hv : IsValue a ∨ IsValue b)
    (ty : Graph.Scalar) (hx : Hold v (s.op 0) (.word n x))
    (rx : (s.op 0).word.isSome ∨ (s.op 0).bits.length = n) (hy : Hold v (s.op 1) (.word n y))
    (ly : (s.op 1).bits.length = n)
    (lc : s.cells.length = ((cellsOf (.quotient (name != "quot")) n).map Cell.size).sum)
    (pcs : ∀ p ∈ s.cells, Proper p.terms)
    (hbits : ∀ k, k < 2 * n → ∃ b, eval v (s.cells.getD k 0) = bit b)
    (holds : ∀ p ∈ (lower e s).holds, eval v p = 0) :
    ∃ out, Graph.prim name.toList ty [a, b] = some out ∧ out.scalar = .word n ∧
      Hold v (lower e s).out out :=
  ⟨_, prim_quotient hname ty ha hb hv, rfl, lower_quotient v he hn hn0 hw hx rx hy ly
    (le_of_eq (by rw [lc, quotient_cells_count])) pcs hbits holds⟩

/-- `quot`, `rem` and `mod` of a word by a nonzero constant that is no power of two
(`quotientBy`): G's run gives the quotient or the remainder, and the result's faces hold it. -/
theorem dispatch_quotientBy {name : String} (hname : name = "quot" ∨ name = "rem" ∨ name = "mod")
    {e : Entry} {s : Site} {d : ℕ} (he : e.lowering = .quotientBy (name != "quot") d)
    (hd0 : d ≠ 0) {n : ℕ} (hn : n ≤ 64) (hn0 : 0 < n) (hw : e.width = n) (hd : d < 2 ^ n)
    {x : BitVec n} {a b : Graph.Operand} (ha : ReadsWord n x a)
    (hb : ReadsWord n (BitVec.ofNat n d) b) (hv : IsValue a ∨ IsValue b) (ty : Graph.Scalar)
    (hx : Hold v (s.op 0) (.word n x)) (rx : (s.op 0).word.isSome ∨ (s.op 0).bits.length = n)
    (lc : s.cells.length = ((cellsOf (.quotientBy (name != "quot") d) n).map Cell.size).sum)
    (pcs : ∀ p ∈ s.cells, Proper p.terms)
    (hbits : ∀ k, k < 2 * n → ∃ b, eval v (s.cells.getD k 0) = bit b)
    (holds : ∀ p ∈ (lower e s).holds, eval v p = 0) :
    ∃ out, Graph.prim name.toList ty [a, b] = some out ∧ out.scalar = .word n ∧
      Hold v (lower e s).out out :=
  ⟨_, prim_quotient hname ty ha hb hv, rfl, lower_quotient_by v he hd0 hn hn0 hw hd hx rx
    (by rw [lc, quotientBy_cells_count _ hd0]) pcs hbits holds⟩

/-- `quot`, `rem` and `mod` of a word by the constant zero (`quotientBy`, no cell): G's run gives
every bit one for `quot` and the dividend for the others, and the result's faces hold it. -/
theorem dispatch_quotientByZero {name : String}
    (hname : name = "quot" ∨ name = "rem" ∨ name = "mod") {e : Entry} {s : Site}
    (he : e.lowering = .quotientBy (name != "quot") 0) {n : ℕ} (hn : n ≤ 64) (hn0 : 0 < n)
    (hw : e.width = n) {x : BitVec n} {a b : Graph.Operand} (ha : ReadsWord n x a)
    (hb : ReadsWord n 0 b) (hv : IsValue a ∨ IsValue b) (ty : Graph.Scalar)
    (hx : Hold v (s.op 0) (.word n x))
    (rx : (name != "quot") = true → Ready (s.needWord, s.needBits) n (s.op 0)) :
    ∃ out, Graph.prim name.toList ty [a, b] = some out ∧ out.scalar = .word n ∧
      Hold v (lower e s).out out :=
  ⟨_, prim_quotient hname ty ha hb hv, rfl,
    lower_quotient_by_zero v he (by omega) hn0 hw hx rx⟩

/-- `quot`, `rem` and `mod` of a word by a constant power of two inside the width, which the
checker lowers as a move of bits (`index`): G's run gives the quotient or the remainder, and the
result's faces hold it. -/
theorem dispatch_quotientPow {name : String} (hname : name = "quot" ∨ name = "rem" ∨ name = "mod")
    {e : Entry} {s : Site} {k : ℕ}
    (he : e.lowering = .index (if (name != "quot") = true then .low k else .shr k)) {n : ℕ}
    (hn : n ≤ 64) (hk : k < n) {x : BitVec n} {a b : Graph.Operand} (ha : ReadsWord n x a)
    (hb : ReadsWord n (BitVec.ofNat n (2 ^ k)) b) (hv : IsValue a ∨ IsValue b)
    (ty : Graph.Scalar) (hx : Hold v (s.op 0) (.word n x)) (lx : (s.op 0).bits.length = n) :
    ∃ out, Graph.prim name.toList ty [a, b] = some out ∧ out.scalar = .word n ∧
      Hold v (lower e s).out out := by
  refine ⟨_, prim_quotient hname ty ha hb hv, rfl, ?_⟩
  by_cases hr : (name != "quot") = true
  · rw [ite_eq_left hr] at he ⊢
    exact lower_low v he (by omega) hk hx lx
  · rw [ite_eq_right hr] at he ⊢
    rw [quot_two_pow hk]
    exact lower_shr v he (by omega) hx lx

end Forms

section Operands

/-- G's run's operand for an argument whose input is `i`: a value of `i`'s type for a node or a
typed constant, the integer itself for a static integer. -/
def Matches : Input → Graph.Operand → Prop
  | .term sc, o => ∃ val, o = .value val ∧ val.scalar = sc
  | .constant sc c, o => ∃ val, o = .value val ∧ val.scalar = sc ∧ val.number = c
  | .int n, o => o = .int n

/-- The value the site holds for G's run's operand `o` read as type `ty`: the value itself, or a
static integer's number as a value of `ty`. -/
def ValueOf (ty : Graph.Scalar) (o : Graph.Operand) (val : Graph.Value) : Prop :=
  o = .value val ∨ ∃ n, o = .int n ∧ Graph.Value.ofNumber ty n = some val

theorem scalar_word {val : Graph.Value} {w : ℕ} (h : val.scalar = .word w) :
    ∃ x, val = .word w x := by
  cases val with
  | word w' x =>
    simp only [Graph.Value.scalar, Graph.Scalar.word.injEq] at h
    subst h
    exact ⟨x, rfl⟩
  | field t c => simp [Graph.Value.scalar] at h

theorem scalar_field {val : Graph.Value} {t : Graph.Tower} (h : val.scalar = .field t) :
    ∃ c, val = .field t c := by
  cases val with
  | word w x => simp [Graph.Value.scalar] at h
  | field t' c =>
    simp only [Graph.Value.scalar, Graph.Scalar.field.injEq] at h
    subst h
    exact ⟨c, rfl⟩

/-- An operand of a builtin on words of `w` bits, as the site holds it: some word `x`, which G's
run reads the operand as and the faces hold. -/
theorem word_operand {w : ℕ} {i : Input} {o : Graph.Operand} {val : Graph.Value} {f : Faces}
    (hm : Matches i o) (hs : (i.scalar.map (· == Graph.Scalar.word w)).getD true = true)
    (hv : ValueOf (.word w) o val) (hh : Hold v f val) :
    ∃ x, ReadsWord w x o ∧ Hold v f (.word w x) := by
  cases i with
  | term sc =>
    obtain ⟨val', rfl, hsc⟩ := hm
    simp only [Input.scalar, Option.map_some, Option.getD_some, beq_iff_eq] at hs
    rcases hv with hv | ⟨n, hn, -⟩
    · cases hv
      obtain ⟨x, rfl⟩ := scalar_word (hsc.trans hs)
      exact ⟨x, rfl, hh⟩
    · cases hn
  | constant sc c =>
    obtain ⟨val', rfl, hsc, -⟩ := hm
    simp only [Input.scalar, Option.map_some, Option.getD_some, beq_iff_eq] at hs
    rcases hv with hv | ⟨n, hn, -⟩
    · cases hv
      obtain ⟨x, rfl⟩ := scalar_word (hsc.trans hs)
      exact ⟨x, rfl, hh⟩
    · cases hn
  | int n =>
    simp only [Matches] at hm
    subst hm
    rcases hv with hv | ⟨n', hn', hval⟩
    · cases hv
    · cases hn'
      simp only [Graph.Value.ofNumber] at hval
      split at hval
      · rename_i hlt
        cases hval
        exact ⟨BitVec.ofNat w n, by simp [ReadsWord, Nat.mod_eq_of_lt hlt], hh⟩
      · cases hval

/-- An operand of a builtin on elements of level `t`, as the site holds it: some coordinates `c`
inside the level, which G's run reads the operand as and the faces hold. -/
theorem field_operand {t : Graph.Tower} {i : Input} {o : Graph.Operand} {val : Graph.Value}
    {f : Faces} (hm : Matches i o)
    (hs : (i.scalar.map (· == Graph.Scalar.field t)).getD true = true)
    (hv : ValueOf (.field t) o val) (hfit : Fits val) (hh : Hold v f val) :
    ∃ c, c < 2 ^ t.bits ∧ ReadsElement t c o ∧ Hold v f (.field t c) := by
  cases i with
  | term sc =>
    obtain ⟨val', rfl, hsc⟩ := hm
    simp only [Input.scalar, Option.map_some, Option.getD_some, beq_iff_eq] at hs
    rcases hv with hv | ⟨n, hn, -⟩
    · cases hv
      obtain ⟨c, rfl⟩ := scalar_field (hsc.trans hs)
      exact ⟨c, hfit.1, rfl, hh⟩
    · cases hn
  | constant sc c =>
    obtain ⟨val', rfl, hsc, -⟩ := hm
    simp only [Input.scalar, Option.map_some, Option.getD_some, beq_iff_eq] at hs
    rcases hv with hv | ⟨n, hn, -⟩
    · cases hv
      obtain ⟨c, rfl⟩ := scalar_field (hsc.trans hs)
      exact ⟨c, hfit.1, rfl, hh⟩
    · cases hn
  | int n =>
    simp only [Matches] at hm
    subst hm
    rcases hv with hv | ⟨n', hn', hval⟩
    · cases hv
    · cases hn'
      simp only [Graph.Value.ofNumber] at hval
      split at hval
      · rename_i hlt
        cases hval
        exact ⟨n, hlt, rfl, hh⟩
      · cases hval

/-- `operandOf` reads its type off a node among the inputs. -/
theorem operandOf_term {inputs : List Input} {operand : Graph.Scalar}
    (h : operandOf inputs = some operand) : ∃ sc, Input.term sc ∈ inputs := by
  unfold operandOf at h
  simp only [bind, Option.bind_eq_some_iff] at h
  obtain ⟨first, hfirst, -⟩ := h
  obtain ⟨i, hi, hsome⟩ := List.exists_of_findSome?_eq_some hfirst
  cases i with
  | term sc => exact ⟨sc, hi⟩
  | constant _ _ => simp at hsome
  | int _ => simp at hsome

/-- The width `entryOf` gives an operand among its first three inputs whose type is the
operand's, or a static integer: the operand's width. -/
theorem widths_at {inputs : List Input} {operand : Graph.Scalar} {k : ℕ} (hk : k < inputs.length)
    (h3 : k < 3) (hs : (inputs[k].scalar.map (· == operand)).getD true = true) :
    ((inputs.take 3).map fun i => (i.scalar.map scalarBits).getD (scalarBits operand)).getD k 0 =
      scalarBits operand := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_take, h3,
    ↓reduceIte, List.getElem?_eq_getElem hk, Option.map_some, Option.getD_some]
  cases hsc : inputs[k].scalar with
  | none => rfl
  | some sc =>
    rw [hsc] at hs
    simp only [Option.map_some, Option.getD_some, beq_iff_eq] at hs
    simp [hs]

/-- The divisor a quotient reads, a static integer or a word constant that fits the width: the
word G's run reads the second operand as. -/
theorem divisor_reads {i0 i1 : Input} {o1 : Graph.Operand} {w d : ℕ}
    (hd : divisorOf [i0, i1] = some d) (hm1 : Matches i1 o1)
    (hs1 : (i1.scalar.map (· == Graph.Scalar.word w)).getD true = true) (hfit : d >>> w = 0)
    (hw : w ≤ 64) : d < 2 ^ w ∧ ReadsWord w (BitVec.ofNat w d) o1 := by
  have hlt : d < 2 ^ w := by
    rw [Nat.shiftRight_eq_div_pow, Nat.div_eq_zero_iff] at hfit
    rcases hfit with h | h
    · exact absurd h (Nat.two_pow_pos w).ne'
    · exact h
  refine ⟨hlt, ?_⟩
  simp only [divisorOf, List.getElem?_cons_succ, List.getElem?_cons_zero] at hd
  cases i1 with
  | int n =>
    simp only [Option.some.injEq] at hd
    subst hd
    simp only [Matches] at hm1
    subst hm1
    simp [ReadsWord, Nat.mod_eq_of_lt hlt]
  | constant sc c =>
    cases sc with
    | word w' =>
      simp only [Option.some.injEq] at hd
      obtain ⟨val, rfl, hsc, hnum⟩ := hm1
      simp only [Input.scalar, Option.map_some, Option.getD_some, beq_iff_eq,
        Graph.Scalar.word.injEq] at hs1
      subst hs1
      obtain ⟨x, rfl⟩ := scalar_word hsc
      simp only [Graph.Value.number] at hnum
      have hc : c % 2 ^ 128 = c := Nat.mod_eq_of_lt (by
        rw [← hnum]
        exact lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (by norm_num) (by omega)))
      rw [hc] at hd
      subst hd
      simp only [ReadsWord, ← hnum, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    | field _ => simp at hd
    | int _ => simp at hd
  | term _ => simp at hd

/-- The operand's type `operandOf` reads is one of the inputs' types. -/
theorem operandOf_arith {inputs : List Input} {operand : Graph.Scalar}
    (h : operandOf inputs = some operand)
    (hall : (inputs.all fun i => (i.scalar.map arithmetic).getD true) = true) :
    arithmetic operand = true := by
  unfold operandOf at h
  simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
  obtain ⟨first, hfirst, hpure⟩ := h
  have hscalar : ∀ i ∈ inputs, ∀ sc, i.scalar = some sc → arithmetic sc = true := by
    intro i hi sc hsc
    have := List.all_eq_true.mp hall i hi
    simpa [hsc] using this
  have hgetD : ∀ {β : Type} (f : Input → Option β) (d r : β),
      (inputs.findSome? f).getD d = r → r = d ∨ ∃ i ∈ inputs, f i = some r := by
    intro β f d r hr
    cases hf : inputs.findSome? f with
    | none =>
      rw [hf] at hr
      exact .inl hr.symm
    | some b =>
      rw [hf] at hr
      obtain ⟨i, hi, hsome⟩ := List.exists_of_findSome?_eq_some hf
      exact .inr ⟨i, hi, hr ▸ hsome⟩
  rcases hgetD _ _ _ hpure with rfl | ⟨i, hi, hsome⟩
  · obtain ⟨i, hi, hsome⟩ := List.exists_of_findSome?_eq_some hfirst
    cases i with
    | term sc =>
      simp only [Option.some.injEq] at hsome
      subst hsome
      exact hscalar _ hi _ rfl
    | constant _ _ => simp at hsome
    | int _ => simp at hsome
  · split at hsome
    · rename_i t ht
      cases hsome
      exact hscalar _ hi _ ht
    · cases hsome

theorem intAt_one {i0 i1 : Input} {a : ℕ} (h : intAt [i0, i1] 1 = some a) : i1 = .int a := by
  cases i1 <;> simp_all [intAt]

end Operands

section Entries

/-- A builtin of two inputs on words of `w` bits, by its entry: G's run gives a value of the
node's type, and the result's faces hold it. -/
theorem dispatch_word2 {nm : String} {ty : Graph.Scalar} {i0 i1 : Input} {e : Entry} {w : ℕ}
    (hw64 : 1 ≤ w ∧ w ≤ 64) (hw : e.width = w)
    (hc : ((nm = "quot" ∨ nm = "rem" ∨ nm = "mod") ∧
          quotientOf (nm != "quot") w [i0, i1] = some (e.lowering, e.operands)) ∨
        (nm = "bit" ∧ bitOf w [i0, i1] = some (e.lowering, e.operands)) ∨
        (∃ move a, (nm, move) ∈ wordMoves ∧ intAt [i0, i1] 1 = some a ∧
          e.lowering = .index (move w a) ∧ e.operands = 1) ∨
        ((nm, e.lowering) ∈ wordPairs ∧ e.operands = 2))
    (hrule : ResultRule ty (.word w) e.lowering)
    (hs0 : (i0.scalar.map (· == Graph.Scalar.word w)).getD true = true)
    (hs1 : (i1.scalar.map (· == Graph.Scalar.word w)).getD true = true)
    (hterm : ∃ sc, Input.term sc ∈ [i0, i1])
    {o0 o1 : Graph.Operand} (hm0 : Matches i0 o0) (hm1 : Matches i1 o1) {s : Site}
    (hval0 : 0 < e.operands → ∃ val, ValueOf (.word w) o0 val ∧ Hold v (s.op 0) val)
    (hval1 : 1 < e.operands → ∃ val, ValueOf (.word w) o1 val ∧ Hold v (s.op 1) val)
    (hready : ∀ k, k < e.operands →
      Ready (readsOf e.lowering k s.needWord s.needBits) w (s.op k))
    (lc : s.cells.length = ((cellsOf e.lowering w).map Cell.size).sum)
    (pcs : ∀ p ∈ s.cells, Proper p.terms)
    (hbits : ((∃ r, e.lowering = .quotient r) ∨ ∃ r d, e.lowering = .quotientBy r d) →
      ∀ k, k < 2 * w → ∃ b, eval v (s.cells.getD k 0) = bit b)
    (holds : ∀ p ∈ (lower e s).holds, eval v p = 0)
    (checks : writesChecks e.lowering = true →
      GateOn v s ∧ ∀ p ∈ (lower e s).checks, eval v p = 0) :
    ∃ out, Graph.prim nm.toList ty [o0, o1] = some out ∧ out.scalar = ty ∧
      Hold v (lower e s).out out := by
  obtain ⟨hw1, hw64⟩ := hw64
  have hn0 : 0 < w := by omega
  have hv : IsValue o0 ∨ IsValue o1 := by
    obtain ⟨sc, hsc⟩ := hterm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hsc
    rcases hsc with rfl | rfl
    · obtain ⟨_, rfl, -⟩ := hm0
      exact .inl trivial
    · obtain ⟨_, rfl, -⟩ := hm1
      exact .inr trivial
  have word0 : 0 < e.operands → ∃ x, ReadsWord w x o0 ∧ Hold v (s.op 0) (.word w x) :=
    fun h => let ⟨_, hvo, hh⟩ := hval0 h; word_operand v hm0 hs0 hvo hh
  have word1 : 1 < e.operands → ∃ y, ReadsWord w y o1 ∧ Hold v (s.op 1) (.word w y) :=
    fun h => let ⟨_, hvo, hh⟩ := hval1 h; word_operand v hm1 hs1 hvo hh
  have value0 : ∀ a, i1 = .int a → 0 < e.operands → ∃ x, o0 = .value (.word w x) ∧
      Hold v (s.op 0) (.word w x) := fun a hi1 h => by
    obtain ⟨x, hrx, hx⟩ := word0 h
    have hi0 : ∃ sc, i0 = .term sc := by
      obtain ⟨sc, hsc⟩ := hterm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hsc
      rcases hsc with h0 | h1
      · exact ⟨sc, h0.symm⟩
      · rw [hi1] at h1
        cases h1
    obtain ⟨sc, rfl⟩ := hi0
    obtain ⟨val, rfl, -⟩ := hm0
    exact ⟨x, by simp only [ReadsWord] at hrx; rw [hrx], hx⟩
  rcases hc with ⟨hq, hquot⟩ | ⟨hb, hbit⟩ | ⟨move, a, hmove, ha, hlw, hk⟩ | ⟨hpair, hk⟩
  · unfold quotientOf at hquot
    split at hquot
    · rename_i d hd
      split at hquot
      · cases hquot
      · rename_i hfit
        have hfit' : d >>> w = 0 := by simpa using hfit
        obtain ⟨hdlt, hread⟩ := divisor_reads hd hm1 hs1 hfit' hw64
        split at hquot
        · rename_i hpow
          simp only [Option.some.injEq, Prod.mk.injEq] at hquot
          obtain ⟨he, hk⟩ := hquot
          simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at hpow
          have hd2 := eq_two_pow_log2 hpow.1 hpow.2
          rw [hd2] at hread
          obtain ⟨x, hrx, hx⟩ := word0 (by omega)
          have hr0 := hready 0 (by omega)
          rw [← he] at hr0 hrule
          obtain ⟨out, hp, hsc, hh⟩ := dispatch_quotientPow v hq he.symm hw64
            ((Nat.log2_lt hpow.1).mpr hdlt) hrx hread hv ty hx (hr0.1 rfl)
          refine ⟨out, hp, ?_, hh⟩
          by_cases hr : (nm != "quot") = true
          · simp only [hr, ↓reduceIte, ResultRule] at hrule
            rw [hsc, hrule]
          · simp only [hr, Bool.false_eq_true, ↓reduceIte, ResultRule] at hrule
            rw [hsc, hrule]
        · simp only [Option.some.injEq, Prod.mk.injEq] at hquot
          obtain ⟨he, hk⟩ := hquot
          obtain ⟨x, hrx, hx⟩ := word0 (by omega)
          rw [← he] at hrule
          simp only [ResultRule] at hrule
          by_cases hd0 : d = 0
          · subst hd0
            obtain ⟨out, hp, hsc, hh⟩ := dispatch_quotientByZero v hq he.symm hw64 hn0 hw hrx
              (by simpa using hread) hv ty hx (fun hr => by
                have h := hready 0 (by omega)
                rw [← he, hr] at h
                exact h)
            exact ⟨out, hp, hsc.trans hrule.symm, hh⟩
          · have hr0 := hready 0 (by omega)
            rw [← he] at hr0 lc
            obtain ⟨d', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd0
            obtain ⟨out, hp, hsc, hh⟩ := dispatch_quotientBy v hq he.symm hd0 hw64 hn0 hw hdlt
              hrx hread hv ty hx (hr0.2 (by cases (nm != "quot") <;> rfl)) lc pcs
              (hbits (.inr ⟨_, _, he.symm⟩)) holds
            exact ⟨out, hp, hsc.trans hrule.symm, hh⟩
    · simp only [Option.some.injEq, Prod.mk.injEq] at hquot
      obtain ⟨he, hk⟩ := hquot
      obtain ⟨x, hrx, hx⟩ := word0 (by omega)
      obtain ⟨y, hry, hy⟩ := word1 (by omega)
      have hr0 := hready 0 (by omega)
      have hr1 := hready 1 (by omega)
      rw [← he] at hr0 hr1 lc hrule
      simp only [ResultRule] at hrule
      obtain ⟨out, hp, hsc, hh⟩ := dispatch_quotient v hq he.symm hw64 hn0 hw hrx hry hv ty hx
        (hr0.2 rfl) hy (hr1.1 rfl) lc pcs (hbits (.inl ⟨_, he.symm⟩)) holds
      exact ⟨out, hp, hsc.trans hrule.symm, hh⟩
  · obtain ⟨place, hplace, hlt, he, hk⟩ := bitOf_lowering hbit
    have hi1 := intAt_one hplace
    subst hi1
    simp only [Matches] at hm1
    subst hm1
    obtain ⟨x, rfl, hx⟩ := value0 place rfl (by omega)
    have hr0 := hready 0 (by omega)
    rw [he] at hr0 hrule
    simp only [ResultRule] at hrule
    subst hb
    obtain ⟨out, hp, hsc, hh⟩ := dispatch_bit v he (val := .word w x) hlt ty hx (hr0.1 rfl)
    exact ⟨out, hp, hsc.trans hrule.symm, hh⟩
  · have hi1 := intAt_one ha
    subst hi1
    simp only [Matches] at hm1
    subst hm1
    obtain ⟨x, rfl, hx⟩ := value0 a rfl (by omega)
    have hr0 := hready 0 (by omega)
    rw [hlw] at hr0 hrule
    obtain ⟨out, hp, hsc, hh⟩ := dispatch_wordMove v hmove hlw hw64 hn0 ty hx (hr0.1 rfl)
    refine ⟨out, hp, ?_, hh⟩
    simp only [wordMoves, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hmove
    rcases hmove with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ <;>
      simp only [ResultRule] at hrule <;> rw [hsc, hrule]
  · obtain ⟨x, hrx, hx⟩ := word0 (by omega)
    obtain ⟨y, hry, hy⟩ := word1 (by omega)
    exact dispatch_wordPair v hpair rfl hw64 hn0 hw hrx hry hv hrule hx hy
      (hready 0 (by omega)) (hready 1 (by omega)) lc pcs holds checks

/-- An operand that is a node: G's run gives it as its value. -/
theorem value_of_term {sc : Graph.Scalar} {o : Graph.Operand} {ty : Graph.Scalar}
    {val : Graph.Value} (hm : Matches (.term sc) o) (hv : ValueOf ty o val) : o = .value val := by
  obtain ⟨val', rfl, -⟩ := hm
  rcases hv with hv | ⟨n, hn, -⟩
  · exact hv
  · cases hn

/-- A builtin of one word of `w` bits, by its entry: G's run gives a value of the node's type, and
the result's faces hold it. -/
theorem dispatch_word1 {nm : String} {ty : Graph.Scalar} {sc : Graph.Scalar} {e : Entry} {w : ℕ}
    (hw64 : 1 ≤ w ∧ w ≤ 64) (harith : arithmetic ty = true) (hw : e.width = w)
    (hc : (nm = "as" ∧ asOf ty (.word w) = some (e.lowering, e.operands)) ∨
      ((nm, e.lowering) ∈ wordSingles ∧ e.operands = 1))
    (hrule : ResultRule ty (.word w) e.lowering)
    (hs0 : sc = .word w) {o0 : Graph.Operand} (hm0 : Matches (.term sc) o0) {s : Site}
    (hval0 : 0 < e.operands → ∃ val, ValueOf (.word w) o0 val ∧ Hold v (s.op 0) val)
    (hready : ∀ k, k < e.operands →
      Ready (readsOf e.lowering k s.needWord s.needBits) w (s.op k))
    (lc : s.cells.length = ((cellsOf e.lowering w).map Cell.size).sum)
    (pcs : ∀ p ∈ s.cells, Proper p.terms)
    (holds : ∀ p ∈ (lower e s).holds, eval v p = 0)
    (checks : writesChecks e.lowering = true →
      GateOn v s ∧ ∀ p ∈ (lower e s).checks, eval v p = 0) :
    ∃ out, Graph.prim nm.toList ty [o0] = some out ∧ out.scalar = ty ∧
      Hold v (lower e s).out out := by
  subst hs0
  have hop : 0 < e.operands := by
    rcases hc with ⟨-, ha⟩ | ⟨-, hk⟩
    · rw [(asOf_lowering ha).2.1]
      omega
    · omega
  obtain ⟨val, hvo, hh⟩ := hval0 hop
  have heq := value_of_term hm0 hvo
  subst heq
  obtain ⟨_, he, hsc⟩ := hm0
  cases he
  obtain ⟨x, rfl⟩ := scalar_word hsc
  rcases hc with ⟨rfl, ha⟩ | ⟨hmem, hk⟩
  · obtain ⟨he, -, hcase⟩ := asOf_lowering ha
    rcases hcase with ⟨a, b, ha', rfl, hab⟩ | ⟨a, b, ha', -, -⟩
    · cases ha'
      simp only [arithmetic, Bool.and_eq_true, decide_eq_true_eq] at harith
      have hr0 := hready 0 hop
      rw [he] at hr0
      obtain ⟨out, hp, hsc, hh⟩ := dispatch_widenWord v he hab harith.2 (by omega) hh hr0
      exact ⟨out, hp, hsc, hh⟩
    · cases ha'
  · obtain ⟨out, hp, hsc, hh⟩ := dispatch_wordSingle v hmem rfl hw64.2 (by omega) hw ty hh
      (hready 0 hop) lc pcs holds checks
    refine ⟨out, hp, ?_, hh⟩
    simp only [wordSingles, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hmem
    rcases hmem with ⟨-, he⟩ | ⟨-, he⟩ | ⟨-, he⟩ <;> rw [he] at hrule <;>
      simp only [ResultRule] at hrule <;> rw [hsc, hrule]

/-- A builtin of two inputs on elements of level `t`, by its entry: G's run gives a value of the
node's type, and the result's faces hold it. -/
theorem dispatch_field2 {nm : String} {ty : Graph.Scalar} {i0 i1 : Input} {e : Entry}
    {t : Graph.Tower} (hw : e.width = towerBits t)
    (hc : (nm = "bit" ∧ bitOf (towerBits t) [i0, i1] = some (e.lowering, e.operands)) ∨
      ((nm, e.lowering) ∈ fieldPairs ∧ e.operands = 2))
    (hrule : ResultRule ty (.field t) e.lowering)
    (hs0 : (i0.scalar.map (· == Graph.Scalar.field t)).getD true = true)
    (hs1 : (i1.scalar.map (· == Graph.Scalar.field t)).getD true = true)
    (hterm : ∃ sc, Input.term sc ∈ [i0, i1])
    {o0 o1 : Graph.Operand} (hm0 : Matches i0 o0) (hm1 : Matches i1 o1) {s : Site}
    (hval0 : 0 < e.operands → ∃ val, ValueOf (.field t) o0 val ∧ Fits val ∧ Hold v (s.op 0) val)
    (hval1 : 1 < e.operands → ∃ val, ValueOf (.field t) o1 val ∧ Fits val ∧ Hold v (s.op 1) val)
    (hready : ∀ k, k < e.operands →
      Ready (readsOf e.lowering k s.needWord s.needBits) (towerBits t) (s.op k))
    (pcs : ∀ p ∈ s.cells, Proper p.terms)
    (holds : ∀ p ∈ (lower e s).holds, eval v p = 0)
    (checks : writesChecks e.lowering = true →
      GateOn v s ∧ ∀ p ∈ (lower e s).checks, eval v p = 0) :
    ∃ out, Graph.prim nm.toList ty [o0, o1] = some out ∧ out.scalar = ty ∧
      Hold v (lower e s).out out := by
  rw [towerBits_eq] at hw hready
  have elem0 : 0 < e.operands → ∃ c, c < 2 ^ t.bits ∧ ReadsElement t c o0 ∧
      Hold v (s.op 0) (.field t c) := fun h => by
    obtain ⟨_, hvo, hfit, hh⟩ := hval0 h
    exact field_operand v hm0 hs0 hvo hfit hh
  have elem1 : 1 < e.operands → ∃ d, d < 2 ^ t.bits ∧ ReadsElement t d o1 ∧
      Hold v (s.op 1) (.field t d) := fun h => by
    obtain ⟨_, hvo, hfit, hh⟩ := hval1 h
    exact field_operand v hm1 hs1 hvo hfit hh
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
    obtain ⟨c, -, hrc, hx⟩ := elem0 (by omega)
    obtain ⟨val, rfl, -⟩ := hm0
    simp only [ReadsElement] at hrc
    subst hrc
    have hr0 := hready 0 (by omega)
    rw [he] at hr0 hrule
    simp only [ResultRule] at hrule
    subst hb
    rw [towerBits_eq] at hlt
    obtain ⟨out, hp, hsc, hh⟩ := dispatch_bit v he (val := .field t c) hlt ty hx (hr0.1 rfl)
    exact ⟨out, hp, hsc.trans hrule.symm, hh⟩
  · have hv : IsValue o0 ∨ IsValue o1 := by
      obtain ⟨sc, hsc⟩ := hterm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hsc
      rcases hsc with rfl | rfl
      · obtain ⟨_, rfl, -⟩ := hm0
        exact .inl trivial
      · obtain ⟨_, rfl, -⟩ := hm1
        exact .inr trivial
    obtain ⟨c, hc, hrc, hx⟩ := elem0 (by omega)
    obtain ⟨d, hd, hrd, hy⟩ := elem1 (by omega)
    exact dispatch_fieldPair v hpair rfl hw hc hd hrc hrd hv hrule hx hy
      (hready 0 (by omega)) (hready 1 (by omega)) pcs holds checks

/-- A builtin of one element of level `t`, by its entry: G's run gives a value of the node's
type, and the result's faces hold it. -/
theorem dispatch_field1 {nm : String} {ty : Graph.Scalar} {sc : Graph.Scalar} {e : Entry}
    {t : Graph.Tower}
    (hc : (nm = "as" ∧ asOf ty (.field t) = some (e.lowering, e.operands)) ∨
      ((nm, e.lowering) ∈ fieldSingles ∧ e.operands = 1))
    (hrule : ResultRule ty (.field t) e.lowering)
    (hs0 : sc = .field t) {o0 : Graph.Operand} (hm0 : Matches (.term sc) o0) {s : Site}
    (hval0 : 0 < e.operands → ∃ val, ValueOf (.field t) o0 val ∧ Fits val ∧ Hold v (s.op 0) val)
    (hready : ∀ k, k < e.operands →
      Ready (readsOf e.lowering k s.needWord s.needBits) (towerBits t) (s.op k))
    (pcs : ∀ p ∈ s.cells, Proper p.terms)
    (holds : ∀ p ∈ (lower e s).holds, eval v p = 0)
    (checks : writesChecks e.lowering = true →
      GateOn v s ∧ ∀ p ∈ (lower e s).checks, eval v p = 0) :
    ∃ out, Graph.prim nm.toList ty [o0] = some out ∧ out.scalar = ty ∧
      Hold v (lower e s).out out := by
  subst hs0
  rw [towerBits_eq] at hready
  have hop : 0 < e.operands := by
    rcases hc with ⟨-, ha⟩ | ⟨-, hk⟩
    · rw [(asOf_lowering ha).2.1]
      omega
    · omega
  obtain ⟨val, hvo, hfit, hh⟩ := hval0 hop
  have heq := value_of_term hm0 hvo
  subst heq
  obtain ⟨_, he, hsc⟩ := hm0
  cases he
  obtain ⟨c, rfl⟩ := scalar_field hsc
  have hc' : c < 2 ^ t.bits := hfit.1
  rcases hc with ⟨rfl, ha⟩ | ⟨hmem, hk⟩
  · obtain ⟨he, -, hcase⟩ := asOf_lowering ha
    rcases hcase with ⟨a, b, ha', -, -⟩ | ⟨a, b, ha', rfl, hab⟩
    · cases ha'
    · cases ha'
      have hr0 := hready 0 hop
      rw [he] at hr0
      rw [towerBits_eq, towerBits_eq] at hab
      obtain ⟨out, hp, hsc, hh⟩ := dispatch_widenField v he hab
        (by simp [scalarBits, towerBits_eq]) hc' hh hr0
      exact ⟨out, hp, hsc, hh⟩
  · obtain ⟨out, hp, hsc, hh⟩ := dispatch_fieldSingle v hmem rfl hc' ty hh (hready 0 hop) pcs
      holds checks
    refine ⟨out, hp, ?_, hh⟩
    simp only [fieldSingles, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hmem
    rcases hmem with ⟨-, he⟩ | ⟨-, he⟩ <;> rw [he] at hrule <;>
      simp only [ResultRule] at hrule <;> rw [hsc, hrule]

/-- Operand `k` of a lowering other than a slice, as `validates` passes it: its bits whole where
the lowering reads bits, and its word or its whole bits where it reads the word. -/
theorem ready_of_validates {e : Entry} {s : Site}
    (hvalid : validates e s.operands s.needWord s.needBits = true)
    (hns : ∀ a b t, e.lowering ≠ .index (.slice a b t)) {k : ℕ} (hk : k < s.operands.length) :
    Ready (readsOf e.lowering k s.needWord s.needBits) (e.widths.getD k 0) (s.op k) := by
  unfold validates at hvalid
  dsimp only at hvalid
  split at hvalid
  · rename_i a b t he
    exact absurd he (hns a b t)
  · simp only [Bool.and_eq_true, List.all_eq_true] at hvalid
    have hmem : (s.operands[k], k) ∈ s.operands.zipIdx := by
      rw [List.mem_iff_getElem]
      refine ⟨k, by rw [List.length_zipIdx]; exact hk, ?_⟩
      rw [List.getElem_zipIdx, zero_add]
    have h := hvalid.2 _ hmem
    clear hvalid hmem
    have hop : s.op k = s.operands[k] := by
      simp [Site.op, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]
    rw [hop]
    dsimp only at h
    generalize readsOf e.lowering k s.needWord s.needBits = r at h ⊢
    obtain ⟨word, bits⟩ := r
    simp only [Ready]
    cases word <;> cases bits <;> simp_all

/-- A slice's pieces, as `validates` passes them: each with bits, all of them `t` bits. -/
theorem slice_of_validates {e : Entry} {ops : List Faces} {nw nb : Bool} {a b t : ℕ}
    (he : e.lowering = .index (.slice a b t)) (hvalid : validates e ops nw nb = true) :
    (∀ f ∈ ops, f.bits ≠ []) ∧ (ops.map (·.bits.length)).sum = t := by
  unfold validates at hvalid
  rw [he] at hvalid
  simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at hvalid
  refine ⟨fun f hf => ?_, hvalid.2⟩
  simpa using hvalid.1.2 f hf

theorem forall₂_getElem? {α β : Type} {R : α → β → Prop} {l₁ : List α} {l₂ : List β}
    (h : List.Forall₂ R l₁ l₂) {k : ℕ} {a : α} (ha : l₁[k]? = some a) :
    ∃ b, l₂[k]? = some b ∧ R a b := by
  induction h generalizing k with
  | nil => simp at ha
  | cons hab _ ih =>
    cases k with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at ha ⊢
      subst ha
      exact ⟨_, rfl, hab⟩
    | succ k =>
      simp only [List.getElem?_cons_succ] at ha ⊢
      exact ih ha

theorem map_eq_of_forall₂ {α β γ : Type} {R : α → β → Prop} {f : α → γ} {g : β → γ}
    {l₁ : List α} {l₂ : List β} (h : List.Forall₂ R l₁ l₂) (hfg : ∀ a b, R a b → f a = g b) :
    l₁.map f = l₂.map g := by
  induction h with
  | nil => rfl
  | cons hab _ ih => simp [hfg _ _ hab, ih]

theorem values_of {os : List Graph.Operand} (h : ∀ o ∈ os, ∃ u, o = .value u) :
    ∃ vals : List Graph.Value, os = vals.map .value := by
  induction os with
  | nil => exact ⟨[], rfl⟩
  | cons o os ih =>
    obtain ⟨u, rfl⟩ := h o List.mem_cons_self
    obtain ⟨vals, rfl⟩ := ih fun o' ho' => h o' (List.mem_cons_of_mem _ ho')
    exact ⟨u :: vals, rfl⟩

theorem valueOf_value {sc : Graph.Scalar} {u val : Graph.Value} (h : ValueOf sc (.value u) val) :
    val = u := by
  rcases h with h | ⟨n, hn, -⟩
  · cases h
    rfl
  · cases hn

theorem intAt_some {inputs : List Input} {k n : ℕ} (h : intAt inputs k = some n) :
    inputs[k]? = some (.int n) := by
  unfold intAt at h
  split at h
  · rename_i v hv
    cases h
    exact hv
  · cases h

/-- `slice` by its entry: G's run gives a value of the node's type, and the result's faces hold
it. -/
theorem dispatch_slicePrim {ty sc : Graph.Scalar} {inputs : List Input} {e : Entry}
    (hslice : sliceOf ty inputs = some (e.lowering, e.operands)) (harith : arithmetic ty = true)
    {os : List Graph.Operand} (hmatch : List.Forall₂ Matches inputs os) {s : Site}
    (hvals : ∀ k o, k < e.operands → os[k]? = some o →
      ∃ val, ValueOf sc o val ∧ Hold v (s.op k) val)
    (hvalid : validates e s.operands s.needWord s.needBits = true)
    (hlen : s.operands.length = e.operands) :
    ∃ out, Graph.prim "slice".toList ty os = some out ∧ out.scalar = ty ∧
      Hold v (lower e s).out out := by
  obtain ⟨start, stop, total, he, hk, h3, hlt, hle, hty, hstart, hstop, hscalar⟩ :=
    sliceOf_spec hslice
  obtain ⟨hpieces, hsum⟩ := slice_of_validates he hvalid
  have hlos : os.length = inputs.length := hmatch.length_eq.symm
  have hpiece : ∀ j, j < e.operands → ∃ u, os[j]? = some (.value u) ∧ Hold v (s.op j) u := by
    intro j hj
    have hji : j < inputs.length := by omega
    have hin : inputs[j] ∈ inputs.take e.operands := by
      have := List.getElem_mem (show j < (inputs.take e.operands).length by
        rw [List.length_take]
        omega)
      rwa [List.getElem_take] at this
    have hs := hscalar _ hin
    obtain ⟨o, ho, hm⟩ := forall₂_getElem? hmatch (List.getElem?_eq_getElem hji)
    obtain ⟨val, hvo, hh⟩ := hvals j o hj ho
    have hval : ∃ u, o = .value u := by
      cases hi : inputs[j] with
      | term _ =>
        rw [hi] at hm
        obtain ⟨u, rfl, -⟩ := hm
        exact ⟨u, rfl⟩
      | constant _ _ =>
        rw [hi] at hm
        obtain ⟨u, rfl, -⟩ := hm
        exact ⟨u, rfl⟩
      | int _ =>
        rw [hi] at hs
        simp [Input.scalar] at hs
    obtain ⟨u, rfl⟩ := hval
    rw [valueOf_value hvo] at hh
    exact ⟨u, ho, hh⟩
  have hall : ∀ o ∈ os.take e.operands, ∃ u, o = .value u := by
    intro o ho
    rw [List.mem_iff_getElem] at ho
    obtain ⟨j, hj, rfl⟩ := ho
    rw [List.length_take] at hj
    obtain ⟨u, hu, -⟩ := hpiece j (by omega)
    rw [List.getElem?_eq_some_iff] at hu
    obtain ⟨_, hu⟩ := hu
    exact ⟨u, by rw [List.getElem_take]; exact hu⟩
  obtain ⟨vals, hvals'⟩ := values_of hall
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
    | 0 => simpa using hint _ _ hstart
    | 1 => simpa using hint _ _ hstop
    | i + 2 =>
      simp only [List.getElem?_cons_succ, List.getElem?_nil]
      exact List.getElem?_eq_none (by omega)
  have hos : os = vals.map .value ++ [.int start, .int stop] := by
    rw [← List.take_append_drop e.operands os, hvals', hdrop]
  have hvlen : vals.length = e.operands := by
    have := congrArg List.length hvals'
    rw [List.length_take, List.length_map] at this
    omega
  have hops : List.Forall₂ (fun f val => Hold v f val ∧ f.bits.length = val.width) s.operands
      vals := by
    rw [List.forall₂_iff_get]
    refine ⟨by omega, fun j h₁ h₂ => ?_⟩
    simp only [List.get_eq_getElem]
    obtain ⟨u, hu, hh⟩ := hpiece j (by omega)
    have hvu : vals[j] = u := by
      have h' : os[j]? = (vals.map Graph.Operand.value ++ [.int start, .int stop])[j]? := by
        rw [← hos]
      rw [hu, List.getElem?_append_left (by rw [List.length_map]; exact h₂), List.getElem?_map,
        List.getElem?_eq_getElem h₂, Option.map_some, Option.some.injEq,
        Graph.Operand.value.injEq] at h'
      exact h'.symm
    have hop : s.op j = s.operands[j] := by
      simp [Site.op, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h₁]
    rw [hvu, ← hop]
    refine ⟨hh, ?_⟩
    rcases hh.2.2 with hnil | ⟨hl, -⟩
    · exact absurd hnil (hpieces _ (by rw [hop]; exact List.getElem_mem h₁))
    · exact hl
  have hwidth : (vals.map Graph.Value.width).sum = total := by
    rw [← hsum, map_eq_of_forall₂ hops fun _ _ h => h.2]
  rw [hos]
  exact dispatch_slice v he hops hlt (hwidth ▸ hle) hty harith

theorem term_of_single {i0 : Input} (h : ∃ sc, Input.term sc ∈ [i0]) : ∃ sc, i0 = .term sc := by
  obtain ⟨sc, hsc⟩ := h
  exact ⟨sc, (List.mem_singleton.mp hsc).symm⟩

theorem same_term {sc operand : Graph.Scalar}
    (h : ((Input.term sc).scalar.map (· == operand)).getD true = true) : sc = operand := by
  simpa [Input.scalar] using h

/-- A builtin by its entry: where its operands' faces hold the values G's run reads, G's run gives
a value of the node's type, and the result's faces hold it. -/
theorem dispatch_prim {name : List Char} {ty : Graph.Scalar} {inputs : List Input} {e : Entry}
    (hentry : entryOf (.prim name) ty inputs = some e) {os : List Graph.Operand}
    (hmatch : List.Forall₂ Matches inputs os) {s : Site}
    (hvals : ∀ sc, operandOf inputs = some sc → ∀ k o, k < e.operands → os[k]? = some o →
      ∃ val, ValueOf sc o val ∧ Fits val ∧ Hold v (s.op k) val)
    (hvalid : validates e s.operands s.needWord s.needBits = true)
    (hlen : s.operands.length = e.operands)
    (lc : s.cells.length = ((cellsOf e.lowering e.width).map Cell.size).sum)
    (pcs : ∀ p ∈ s.cells, Proper p.terms)
    (hbits : ((∃ r, e.lowering = .quotient r) ∨ ∃ r d, e.lowering = .quotientBy r d) →
      ∀ k, k < 2 * e.width → ∃ b, eval v (s.cells.getD k 0) = bit b)
    (holds : ∀ p ∈ (lower e s).holds, eval v p = 0)
    (checks : writesChecks e.lowering = true →
      GateOn v s ∧ ∀ p ∈ (lower e s).checks, eval v p = 0) :
    ∃ out, Graph.prim name ty os = some out ∧ out.scalar = ty ∧ Hold v (lower e s).out out := by
  obtain ⟨operand, hop, hlow, harith, hall, hrule, hw, -, hwidths, -⟩ := entryOf_prim hentry
  have hval := hvals operand hop
  clear hvals
  have hterm := operandOf_term hop
  have hoparith := operandOf_arith hop hall
  have hle := loweringOf_operands hlow
  have hname : (String.ofList name).toList = name := String.toList_ofList
  rw [← hname]
  generalize String.ofList name = nm at hlow ⊢
  rcases loweringOf_cases hlow with ⟨rfl, hslice⟩ | ⟨hns, hsame, hc⟩
  · exact dispatch_slicePrim v hslice harith hmatch
      (fun k o hk ho => let ⟨val, hvo, _, hh⟩ := hval k o hk ho; ⟨val, hvo, hh⟩) hvalid hlen
  have hnslice := loweringOf_ne_slice hlow hns
  have hsame' := List.all_eq_true.mp hsame
  have hl2 : inputs.length ≤ 2 := by
    rcases hc with ⟨_, -, hl, -⟩ | ⟨_, -, hl, -⟩ | ⟨_, -, hl, -⟩ | ⟨_, -, hl, -⟩ <;> omega
  have hready : ∀ k, k < e.operands →
      Ready (readsOf e.lowering k s.needWord s.needBits) (scalarBits operand) (s.op k) := by
    intro k hk
    have hr := ready_of_validates hvalid hnslice (by omega : k < s.operands.length)
    have hki : k < inputs.length := by omega
    rwa [hwidths, widths_at hki (by omega) (hsame' _ (List.getElem_mem hki))] at hr
  rw [hw] at lc hbits
  rcases hc with ⟨w, rfl, hl, hc⟩ | ⟨w, rfl, hl, hc⟩ | ⟨t, rfl, hl, hc⟩ | ⟨t, rfl, hl, hc⟩
  · obtain ⟨i0, i1, rfl⟩ := List.length_eq_two.mp hl
    obtain _ | ⟨hm0, _ | ⟨hm1, _ | _⟩⟩ := hmatch
    simp only [arithmetic, Bool.and_eq_true, decide_eq_true_eq] at hoparith
    exact dispatch_word2 v hoparith hw hc hrule (hsame' _ (by simp)) (hsame' _ (by simp)) hterm
      hm0 hm1 (fun h => let ⟨val, hvo, _, hh⟩ := hval 0 _ h rfl; ⟨val, hvo, hh⟩)
      (fun h => let ⟨val, hvo, _, hh⟩ := hval 1 _ h rfl; ⟨val, hvo, hh⟩) hready lc pcs hbits
      holds checks
  · obtain ⟨i0, rfl⟩ := List.length_eq_one_iff.mp hl
    obtain ⟨sc, rfl⟩ := term_of_single hterm
    obtain _ | ⟨hm0, _ | _⟩ := hmatch
    simp only [arithmetic, Bool.and_eq_true, decide_eq_true_eq] at hoparith
    exact dispatch_word1 v hoparith harith hw hc hrule (same_term (hsame' _ (by simp))) hm0
      (fun h => let ⟨val, hvo, _, hh⟩ := hval 0 _ h rfl; ⟨val, hvo, hh⟩) hready lc pcs holds
      checks
  · obtain ⟨i0, i1, rfl⟩ := List.length_eq_two.mp hl
    obtain _ | ⟨hm0, _ | ⟨hm1, _ | _⟩⟩ := hmatch
    exact dispatch_field2 v hw hc hrule (hsame' _ (by simp)) (hsame' _ (by simp)) hterm hm0 hm1
      (fun h => hval 0 _ h rfl) (fun h => hval 1 _ h rfl) hready pcs holds checks
  · obtain ⟨i0, rfl⟩ := List.length_eq_one_iff.mp hl
    obtain ⟨sc, rfl⟩ := term_of_single hterm
    obtain _ | ⟨hm0, _ | _⟩ := hmatch
    exact dispatch_field1 v hc hrule (same_term (hsame' _ (by simp))) hm0
      (fun h => hval 0 _ h rfl) hready pcs holds checks

end Entries

end Heka.Sound
