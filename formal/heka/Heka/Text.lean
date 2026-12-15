-- SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
-- SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
-- SPDX-License-Identifier: MIT OR Apache-2.0

module

public import Mathlib.Data.Nat.Digits.Lemmas
public import Mathlib.Tactic.IntervalCases
public import Statement.Graph.Text

/-!
# The canonical text of G reads back

`Graph.decode` and `Graph.encode` are inverse on the graphs the text can spell. Every text
`decode` accepts is the encoding of what it decodes to (`encode_decode`), by the check `decode`
ends on. Every graph whose names and labels the text can spell (`Printable`) decodes from its
encoding (`decode_encode`): the reader reads back every record the encoder writes.

The argument runs bottom up: tokens and numerals (`token_append`, `ofDigits?_digitsText`), each
record's parser on its record's text, the line sections and the tables, then the whole text. A
token parser reads the longest run of token characters, which is why its lemmas ask that what
follows not continue the token (`Stop`): in every record a space, a bracket or a line end follows
a token. A line section ends where the next line opens with another tag, which is why its lemma
asks that the rest not open with the section's own (`Begins`).
-/

@[expose] public section

namespace Heka

open Statement Statement.Graph Statement.Graph.Text

/-- Nothing, or a character that cannot continue a token. -/
def Stop (s : List Char) : Prop := ∀ c ∈ s.head?, isTokenChar c = false

/-- A token: at least one character, each a token character. -/
def IsToken (t : List Char) : Prop := t ≠ [] ∧ t.all isTokenChar = true

instance : DecidablePred IsToken := fun t =>
  inferInstanceAs (Decidable (t ≠ [] ∧ t.all isTokenChar = true))

/-- `p` reads back what `print` writes of every value `ok` holds of, followed by anything that
does not continue a token. -/
def Reads {α : Type} (p : Parser α) (print : α → List Char) (ok : α → Prop) : Prop :=
  ∀ a rest, ok a → Stop rest → p (print a ++ rest) = some (a, rest)

theorem some_bind_eq {α β : Type} (a : α) (f : α → Option β) : (some a >>= f) = f a := rfl

/-- Rewrites the head step of a parse with `h` and runs the parse on into what follows. -/
local macro "step " h:term : tactic => `(tactic| (rw [$h:term]; simp only [some_bind_eq]))

section Tokens

theorem isToken_iff {t : List Char} : IsToken t ↔ t ≠ [] ∧ ∀ c ∈ t, isTokenChar c = true := by
  simp [IsToken, List.all_eq_true]

theorem stop_nil : Stop [] := by
  simp [Stop]

theorem stop_cons {c : Char} {s : List Char} (h : isTokenChar c = false) : Stop (c :: s) := by
  simp [Stop, h]

theorem stop_space {s : List Char} : Stop (' ' :: s) := stop_cons (by decide)

theorem stop_close {s : List Char} : Stop (']' :: s) := stop_cons (by decide)

theorem stop_paren {s : List Char} : Stop (')' :: s) := stop_cons (by decide)

theorem stop_line {s : List Char} : Stop ('\n' :: s) := stop_cons (by decide)

theorem takeWhile_stop {s : List Char} (h : Stop s) : s.takeWhile isTokenChar = [] := by
  cases s with
  | nil => rfl
  | cons c s => simp [h c (by simp)]

theorem dropWhile_stop {s : List Char} (h : Stop s) : s.dropWhile isTokenChar = s := by
  cases s with
  | nil => rfl
  | cons c s => simp [h c (by simp)]

theorem token_append {t rest : List Char} (ht : IsToken t) (hr : Stop rest) :
    token (t ++ rest) = some (t, rest) := by
  obtain ⟨hne, hall⟩ := isToken_iff.mp ht
  unfold token
  rw [List.takeWhile_append_of_pos hall, takeWhile_stop hr, List.append_nil,
    List.dropWhile_append_of_pos hall, dropWhile_stop hr]
  cases t with
  | nil => exact absurd rfl hne
  | cons c s => rfl

theorem char_cons (c : Char) (s : List Char) : char c (c :: s) = some ((), s) := by
  simp [char]

theorem lit_append (l s : List Char) : lit l (l ++ s) = some ((), s) := by
  simp [lit]

theorem head?_append_of_ne_nil {l : List Char} (h : l ≠ []) (s : List Char) :
    (l ++ s).head? = l.head? := by
  cases l with
  | nil => exact absurd rfl h
  | cons c l => rfl

end Tokens

section Numerals

theorem mapM_map {value : Char → Option ℕ} {digit : ℕ → Char} :
    ∀ (ds : List ℕ), (∀ d ∈ ds, value (digit d) = some d) → (ds.map digit).mapM value = some ds
  | [], _ => rfl
  | d :: ds, h => by
    simp [List.mapM_cons, h d (by simp), mapM_map ds fun e he => h e (by simp [he])]

theorem ofDigits?_digitsText {value : Char → Option ℕ} {digit : ℕ → Char} {base : ℕ}
    (hb : 1 < base) (hv : ∀ d < base, value (digit d) = some d)
    (hz : ∀ d < base, digit d = '0' → d = 0) (n : ℕ) :
    ofDigits? value base (digitsText digit base n) = some n := by
  unfold digitsText
  split
  · rename_i hn
    subst hn
    simp [ofDigits?]
  · rename_i hn
    have hne : Nat.digits base n ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr hn
    have hlt : ∀ d ∈ Nat.digits base n, d < base := fun d hd => Nat.digits_lt_base hb hd
    have hlast := Nat.getLast_digit_ne_zero base hn
    have hhead : ((Nat.digits base n).map digit).reverse.head? =
        some (digit ((Nat.digits base n).getLast hne)) := by
      rw [List.head?_reverse, List.getLast?_map, List.getLast?_eq_some_getLast hne]
      rfl
    have hfirst : digit ((Nat.digits base n).getLast hne) ≠ '0' := fun h =>
      hlast (hz _ (hlt _ (List.getLast_mem hne)) h)
    have hnil : ((Nat.digits base n).map digit).reverse ≠ [] := by
      simpa using hne
    have hzero : ((Nat.digits base n).map digit).reverse ≠ ['0'] := by
      intro h
      rw [h] at hhead
      exact hfirst (Option.some.inj hhead).symm
    have hmap : (((Nat.digits base n).map digit).reverse).mapM value =
        some (Nat.digits base n).reverse := by
      rw [← List.map_reverse]
      exact mapM_map _ fun d hd => hv d (hlt d (List.mem_reverse.mp hd))
    simp only [ofDigits?, hzero, hnil, hhead, hmap, ↓reduceIte, false_or, Option.some.injEq,
      Option.map_some, List.reverse_reverse, Nat.ofDigits_digits]
    simp [hfirst]

theorem mem_digitsText {digit : ℕ → Char} {base n : ℕ} {c : Char} (hb : 1 < base)
    (hc : c ∈ digitsText digit base n) : c = '0' ∨ ∃ d < base, c = digit d := by
  unfold digitsText at hc
  split at hc
  · exact Or.inl (List.mem_singleton.mp hc)
  · simp only [List.mem_reverse, List.mem_map] at hc
    obtain ⟨d, hd, rfl⟩ := hc
    exact Or.inr ⟨d, Nat.digits_lt_base hb hd, rfl⟩

theorem digitsText_ne_nil (digit : ℕ → Char) (base n : ℕ) : digitsText digit base n ≠ [] := by
  unfold digitsText
  split
  · simp
  · rename_i hn
    simpa using Nat.digits_ne_nil_iff_ne_zero.mpr hn

theorem decValue_decDigit {d : ℕ} (h : d < 10) : decValue (decDigit d) = some d := by
  interval_cases d <;> decide

theorem decDigit_zero {d : ℕ} (h : d < 10) : decDigit d = '0' → d = 0 := by
  interval_cases d <;> decide

theorem isDigit_decDigit {d : ℕ} (h : d < 10) : (decDigit d).isDigit = true := by
  interval_cases d <;> decide

theorem hexValue_hexDigit {d : ℕ} (h : d < 16) : hexValue (hexDigit d) = some d := by
  interval_cases d <;> decide

theorem hexDigit_zero {d : ℕ} (h : d < 16) : hexDigit d = '0' → d = 0 := by
  interval_cases d <;> decide

theorem isTokenChar_hexDigit {d : ℕ} (h : d < 16) : isTokenChar (hexDigit d) = true := by
  interval_cases d <;> decide

theorem isDigit_decText (n : ℕ) : ∀ c ∈ decText n, c.isDigit = true := by
  intro c hc
  rcases mem_digitsText (by norm_num) hc with rfl | ⟨d, hd, rfl⟩
  · decide
  · exact isDigit_decDigit hd

theorem isTokenChar_decDigit {d : ℕ} (h : d < 10) : isTokenChar (decDigit d) = true := by
  interval_cases d <;> decide

theorem ofDec?_decText (n : ℕ) : ofDec? (decText n) = some n :=
  ofDigits?_digitsText (by norm_num) (fun _ h => decValue_decDigit h) (fun _ h => decDigit_zero h) n

theorem isToken_decText (n : ℕ) : IsToken (decText n) := by
  refine isToken_iff.mpr ⟨digitsText_ne_nil _ _ _, fun c hc => ?_⟩
  rcases mem_digitsText (by norm_num) hc with rfl | ⟨d, hd, rfl⟩
  · decide
  · exact isTokenChar_decDigit hd

theorem head?_decText_ne {c : Char} (hc : c.isDigit = false) (n : ℕ) :
    (decText n).head? ≠ some c := by
  intro h
  have := isDigit_decText n c (List.mem_of_mem_head? h)
  rw [hc] at this
  exact absurd this (by decide)

theorem decText_ne_cons {c : Char} (hc : c.isDigit = false) (n : ℕ) (s : List Char) :
    decText n ≠ c :: s := fun h => head?_decText_ne hc n (by rw [h]; rfl)

theorem ofHex?_hexText (n : ℕ) : ofHex? (hexText n) = some n := by
  simp [ofHex?, hexText, ofDigits?_digitsText (by norm_num) (fun _ h => hexValue_hexDigit h)
    (fun _ h => hexDigit_zero h)]

theorem isToken_hexText (n : ℕ) : IsToken (hexText n) := by
  refine isToken_iff.mpr ⟨by simp [hexText], ?_⟩
  intro c hc
  simp only [hexText, List.mem_cons] at hc
  rcases hc with rfl | rfl | hc
  · decide
  · decide
  · rcases mem_digitsText (by norm_num) hc with rfl | ⟨d, hd, rfl⟩
    · decide
    · exact isTokenChar_hexDigit hd

theorem ofInt?_intText (z : ℤ) : ofInt? (intText z) = some z := by
  unfold intText ofInt?
  split
  · rename_i hz
    have hne : z.natAbs ≠ 0 := by omega
    simp only [List.head?_cons, ↓reduceIte, List.tail_cons, ofDec?_decText, Option.bind_some, hne]
    rw [Int.ofNat_natAbs_of_nonpos (by omega), neg_neg]
  · rename_i hz
    simp only [head?_decText_ne (c := '-') (by decide) z.natAbs, ↓reduceIte, ofDec?_decText,
      Option.map_some]
    rw [Int.ofNat_eq_natCast, Int.natAbs_of_nonneg (by omega)]

theorem isToken_intText (z : ℤ) : IsToken (intText z) := by
  obtain ⟨hne, hall⟩ := isToken_iff.mp (isToken_decText z.natAbs)
  unfold intText
  split
  · refine isToken_iff.mpr ⟨by simp, ?_⟩
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · decide
    · exact hall c hc
  · exact isToken_iff.mpr ⟨hne, hall⟩

theorem nat_append (n : ℕ) {rest : List Char} (hr : Stop rest) :
    nat (decText n ++ rest) = some (n, rest) := by
  simp [nat, token_append (isToken_decText n) hr, ofDec?_decText]

theorem hex_append (n : ℕ) {rest : List Char} (hr : Stop rest) :
    hex (hexText n ++ rest) = some (n, rest) := by
  simp [hex, token_append (isToken_hexText n) hr, ofHex?_hexText]

theorem int_append (z : ℤ) {rest : List Char} (hr : Stop rest) :
    int (intText z ++ rest) = some (z, rest) := by
  simp [int, token_append (isToken_intText z) hr, ofInt?_intText]

end Numerals

section Atoms

theorem optNat_append (o : Option ℕ) {rest : List Char} (hr : Stop rest) :
    optNat (optText o ++ rest) = some (o, rest) := by
  unfold optNat
  cases o with
  | none =>
    rw [token_append (t := optText none) (by decide) hr]
    simp [optText]
  | some n =>
    rw [token_append (t := optText (some n)) (isToken_decText n) hr]
    simp [optText, ofDec?_decText, decText_ne_cons (c := 'n') (by decide) n]

theorem optName_append (o : Option (List Char)) (ho : ∀ t ∈ o, IsToken t ∧ t ≠ "nil".toList)
    {rest : List Char} (hr : Stop rest) : optName (optNameText o ++ rest) = some (o, rest) := by
  unfold optName
  cases o with
  | none =>
    rw [token_append (t := optNameText none) (by decide) hr]
    simp [optNameText]
  | some t =>
    obtain ⟨htok, hnil⟩ := ho t rfl
    rw [token_append (t := optNameText (some t)) htok hr]
    simp only [optNameText, Option.bind_eq_bind, Option.bind_some, hnil, ↓reduceIte,
      Option.pure_def]

theorem label_append (t : List Char) (ht : ∀ c ∈ t, isLabelChar c = true) (rest : List Char) :
    label (labelText t ++ rest) = some (t, rest) := by
  have hq : isLabelChar '"' = false := by decide
  simp [label, labelText, List.dropWhile_append_of_pos ht, List.takeWhile_append_of_pos ht, hq]

theorem app_append (head : List Char) (hh : IsToken head) (n : ℕ) (rest : List Char) :
    app (appText head n ++ rest) = some ((head, n), rest) := by
  simp only [app, appText, List.cons_append, List.append_assoc, List.nil_append,
    char_cons, Option.bind_eq_bind, Option.bind_some, token_append hh stop_space,
    nat_append n stop_paren, Option.pure_def]

theorem pair_append (p : ℕ × ℕ) (rest : List Char) :
    pair (pairText p ++ rest) = some (p, rest) := by
  simp only [pair, pairText, List.cons_append, List.append_assoc, List.nil_append,
    char_cons, Option.bind_eq_bind, Option.bind_some, nat_append _ stop_space,
    nat_append _ stop_close, Option.pure_def, Prod.mk.eta]

theorem span_append (sp : Span) (rest : List Char) :
    span (spanText sp ++ rest) = some (sp, rest) := by
  simp only [span, spanText, List.cons_append, List.append_assoc, List.nil_append,
    char_cons, Option.bind_eq_bind, Option.bind_some, nat_append _ stop_space,
    nat_append _ stop_close, Option.pure_def]

theorem phase_append (p : Phase) {rest : List Char} (hr : Stop rest) :
    phase (phaseText p ++ rest) = some (p, rest) := by
  unfold phase
  rw [token_append (t := phaseText p) (by cases p <;> decide) hr]
  cases p <;> simp +decide [phaseText]

theorem seedKind_append (k : SeedKind) {rest : List Char} (hr : Stop rest) :
    seedKind (seedKindText k ++ rest) = some (k, rest) := by
  unfold seedKind
  rw [token_append (t := seedKindText k) (by cases k <;> decide) hr]
  cases k <;> simp +decide [seedKindText]

theorem effectKind_append (k : EffectKind) {rest : List Char} (hr : Stop rest) :
    effectKind (effectKindText k ++ rest) = some (k, rest) := by
  unfold effectKind
  rw [token_append (t := effectKindText k) (by cases k <;> decide) hr]
  cases k <;> simp +decide [effectKindText]

theorem protocol_append (p : Protocol) {rest : List Char} (hr : Stop rest) :
    protocol (protocolText p ++ rest) = some (p, rest) := by
  unfold protocol
  rw [token_append (t := protocolText p) (by cases p <;> decide) hr]
  cases p <;> simp +decide [protocolText]

theorem appText_ne_nil (head : List Char) (n : ℕ) : appText head n ≠ [] := by
  simp [appText]

theorem head?_appText (head : List Char) (n : ℕ) (rest : List Char) :
    (appText head n ++ rest).head? = some '(' := by
  simp [appText]

theorem rows_append (r : Rows) {rest : List Char} (hr : Stop rest) :
    rows (rowsText r ++ rest) = some (r, rest) := by
  unfold rows
  cases r with
  | marked c =>
    rw [show rowsText (.marked c) = appText "marked".toList c from rfl, head?_appText,
      ite_eq_left rfl, app_append _ (by decide) c rest]
    simp
  | every =>
    rw [head?_append_of_ne_nil (by decide) rest, ite_eq_right (by decide),
      token_append (t := rowsText .every) (by decide) hr]
    simp [rowsText]
  | never =>
    rw [head?_append_of_ne_nil (by decide) rest, ite_eq_right (by decide),
      token_append (t := rowsText .never) (by decide) hr]
    simp +decide [rowsText]

theorem arg_append (a : Arg) {rest : List Char} (hr : Stop rest) :
    arg (argText a ++ rest) = some (a, rest) := by
  unfold arg
  cases a with
  | node n =>
    rw [show argText (.node n) = decText n from rfl,
      head?_append_of_ne_nil (isToken_decText n).1 rest,
      ite_eq_right (head?_decText_ne (c := '(') (by decide) n), nat_append n hr]
    rfl
  | const n =>
    rw [show argText (.const n) = appText ['c'] n from rfl, head?_appText, ite_eq_left rfl,
      app_append _ (by decide) n rest]
    simp

end Atoms

section Vectors

theorem sepText_cons_cons {α : Type} (print : α → List Char) (a b : α) (as : List α) :
    sepText print (a :: b :: as) = print a ++ ' ' :: sepText print (b :: as) := by
  simp [sepText]

theorem length_le_sepText {α : Type} {print : α → List Char} {ok : α → Prop}
    (hne : ∀ a, ok a → print a ≠ []) :
    ∀ (as : List α), (∀ a ∈ as, ok a) → as.length ≤ (sepText print as).length
  | [], _ => le_refl _
  | [a], hok => by
    have := List.length_pos_of_ne_nil (hne a (hok a (by simp)))
    simp only [sepText, List.flatMap_nil, List.append_nil, List.length_singleton]
    omega
  | a :: b :: as, hok => by
    have h1 := List.length_pos_of_ne_nil (hne a (hok a (by simp)))
    have h2 := length_le_sepText hne (b :: as) fun x hx => hok x (List.mem_cons_of_mem a hx)
    rw [sepText_cons_cons]
    simp only [List.length_append, List.length_cons] at h2 ⊢
    omega

theorem sepBy_append {α : Type} {p : Parser α} {print : α → List Char} {ok : α → Prop}
    (h : Reads p print ok) :
    ∀ (as : List α) (fuel rest : List Char), as ≠ [] → (∀ a ∈ as, ok a) →
      as.length ≤ fuel.length →
        sepBy p fuel (sepText print as ++ ']' :: rest) = some (as, ']' :: rest)
  | [], _, _, hne, _, _ => absurd rfl hne
  | _ :: _, [], _, _, _, hlen => by simp at hlen
  | [a], _ :: fuel, rest, _, hok, _ => by
    have ha := h a (']' :: rest) (hok a (by simp)) stop_close
    simp [sepBy, sepText, ha]
  | a :: b :: as, _ :: fuel, rest, _, hok, hlen => by
    have ha := h a (' ' :: (sepText print (b :: as) ++ ']' :: rest)) (hok a (by simp)) stop_space
    have ih := sepBy_append h (b :: as) fuel rest (by simp)
      (fun x hx => hok x (List.mem_cons_of_mem a hx)) (by simp at hlen ⊢; omega)
    rw [sepText_cons_cons, List.append_assoc, List.cons_append]
    simp [sepBy, ha, ih]

theorem vector_append {α : Type} {p : Parser α} {print : α → List Char} {ok : α → Prop}
    (h : Reads p print ok) (hfirst : ∀ a, ok a → ∃ c s, print a = c :: s ∧ c ≠ ']') :
    ∀ (as : List α), (∀ a ∈ as, ok a) → ∀ rest,
      vector p (vectorText print as ++ rest) = some (as, rest)
  | [], _, rest => by simp [vector, vectorText, sepText]
  | a :: as, hok, rest => by
    obtain ⟨c, s, hcs, hc⟩ := hfirst a (hok a (by simp))
    have hne : ∀ x, ok x → print x ≠ [] := fun x hx => by
      obtain ⟨c, s, hx, _⟩ := hfirst x hx
      simp [hx]
    have hlen : (a :: as).length ≤ (sepText print (a :: as) ++ ']' :: rest).length :=
      le_trans (length_le_sepText hne (a :: as) hok) (by simp)
    have hsep := sepBy_append h (a :: as) _ rest (by simp) hok hlen
    have htake : ('[' :: (sepText print (a :: as) ++ ']' :: rest)).take 2 ≠ ['[', ']'] := by
      simp [sepText, hcs, hc]
    rw [show vectorText print (a :: as) ++ rest = '[' :: (sepText print (a :: as) ++ ']' :: rest)
      by simp [vectorText]]
    unfold vector
    rw [ite_eq_right htake]
    simp only [List.head?_cons, ↓reduceIte, List.tail_cons, Option.bind_eq_bind, hsep,
      Option.bind_some, char_cons, Option.pure_def]

theorem decText_cons (n : ℕ) : ∃ c s, decText n = c :: s ∧ c.isDigit = true := by
  cases h : decText n with
  | nil => exact absurd h (isToken_decText n).1
  | cons c s => exact ⟨c, s, rfl, isDigit_decText n c (by simp [h])⟩

theorem argText_first (a : Arg) : ∃ c s, argText a = c :: s ∧ c ≠ ']' := by
  cases a with
  | node n =>
    obtain ⟨c, s, hcs, hc⟩ := decText_cons n
    refine ⟨c, s, hcs, fun h => ?_⟩
    rw [h] at hc
    exact absurd hc (by decide)
  | const n => exact ⟨'(', _, rfl, by decide⟩

theorem args_append (as : List Arg) (rest : List Char) :
    args (argsText as ++ rest) = some (as, rest) :=
  vector_append (ok := fun _ => True) (fun a _ _ hr => arg_append a hr)
    (fun a _ => argText_first a) as (fun _ _ => trivial) rest

end Vectors

section Values

theorem wordText_eq {w : ℕ} (h : ¬(w = 1 ∨ w = 8 ∨ w = 16 ∨ w = 32 ∨ w = 64)) :
    wordText w = appText ['u'] w := by
  unfold wordText
  split <;> simp_all

theorem scalar_append (ty : Scalar) {rest : List Char} (hr : Stop rest) :
    scalar (scalarText ty ++ rest) = some (ty, rest) := by
  cases ty with
  | word w =>
    by_cases hw : w = 1 ∨ w = 8 ∨ w = 16 ∨ w = 32 ∨ w = 64
    · rcases hw with rfl | rfl | rfl | rfl | rfl <;>
        simp +decide [scalar, scalarText, wordText, token, takeWhile_stop hr, dropWhile_stop hr,
          scalarOf?]
    · unfold scalar
      rw [show scalarText (.word w) = appText ['u'] w from wordText_eq hw, head?_appText,
        ite_eq_left rfl, app_append _ (by decide) w rest]
      simp [hw]
  | field t =>
    cases t <;>
      simp +decide [scalar, scalarText, towerText, token, takeWhile_stop hr, dropWhile_stop hr,
        scalarOf?]
  | int v =>
    unfold scalar
    rw [show scalarText (.int v) = appText "integer".toList v from rfl, head?_appText,
      ite_eq_left rfl, app_append _ (by decide) v rest]
    simp +decide

theorem op_append (o : Op) (ho : ∀ name, o = .prim name → IsToken name) {rest : List Char}
    (hr : Stop rest) : op (opText o ++ rest) = some (o, rest) := by
  cases o with
  | prim name =>
    have hname := ho name rfl
    unfold op
    rw [show opText (.prim name) ++ rest = "(prim ".toList ++ (name ++ ')' :: rest) by
      simp [opText], ite_eq_left (by simp)]
    rw [show ("(prim ".toList ++ (name ++ ')' :: rest)).drop 6 = name ++ ')' :: rest by
      simp, token_append hname stop_paren]
    simp [char_cons]
  | input n =>
    unfold op
    rw [show opText (.input n) = appText "input".toList n from rfl,
      ite_eq_right (by simp +decide [appText]), head?_appText, ite_eq_left rfl,
      app_append _ (by decide) n rest]
    simp
  | returned n =>
    unfold op
    rw [show opText (.returned n) = appText "returned".toList n from rfl,
      ite_eq_right (by simp +decide [appText]), head?_appText, ite_eq_left rfl,
      app_append _ (by decide) n rest]
    simp +decide
  | column n =>
    unfold op
    rw [show opText (.column n) = appText "column".toList n from rfl,
      ite_eq_right (by simp +decide [appText]), head?_appText, ite_eq_left rfl,
      app_append _ (by decide) n rest]
    simp +decide
  | placeholder | state | hint | select | stream | gather | commit | recurred =>
    simp +decide [op, opText, token, takeWhile_stop hr, dropWhile_stop hr, opOf?]

theorem half_append (n : ℕ) (rest : List Char) : half (halfText n ++ rest) = some (n, rest) := by
  simp only [half, halfText, List.append_assoc, List.cons_append, List.nil_append, lit_append,
    Option.bind_eq_bind, Option.bind_some, hex_append n stop_paren, char_cons, Option.pure_def]

theorem element_append (t : Tower) (v : ℕ) (rest : List Char) :
    element t (elementText t v ++ rest) = some (v, rest) := by
  unfold element elementText
  by_cases hw : t = .gf256 ∧ 2 ^ 128 ≤ v
  · have hlow : v % 2 ^ 128 < 2 ^ 128 := Nat.mod_lt _ (by positivity)
    have hhigh : v / 2 ^ 128 ≠ 0 := by
      have := Nat.div_pos hw.2 (by positivity : 0 < 2 ^ 128)
      omega
    rw [ite_eq_left hw]
    simp only [List.cons_append, List.append_assoc, List.head?_cons, hw.1, and_self, ↓reduceIte,
      List.tail_cons, Option.bind_eq_bind, half_append, Option.bind_some, char_cons, lit_append,
      hlow, hhigh, ne_eq, not_false_eq_true, Option.pure_def, Nat.div_add_mod']
  · rw [ite_eq_right hw]
    have hno : ¬(t = .gf256 ∧ (hexText v ++ [')'] ++ rest).head? = some '[') := by
      simp [hexText]
    rw [ite_eq_right hno, List.append_assoc, List.singleton_append, hex_append v stop_paren]
    simp only [Option.bind_eq_bind, Option.bind_some, char_cons, ite_eq_right hw,
      Option.pure_def]

theorem constant_append (k : Constant) {rest : List Char} (hr : Stop rest) :
    constant (constText k ++ rest) = some (k, rest) := by
  cases k with
  | int n =>
    obtain ⟨c, s, hcs, hc⟩ := decText_cons n
    unfold constant
    have hparen : ¬ some c = some '(' := fun h => by
      rw [Option.some.inj h] at hc
      exact absurd hc (by decide)
    rw [show constText (.int n) = decText n from rfl, head?_append_of_ne_nil (by simp [hcs]),
      hcs, List.head?_cons, ite_eq_right hparen, ← hcs, token_append (isToken_decText n) hr]
    have ht : decText n ≠ ['t', 'r', 'u', 'e'] := decText_ne_cons (c := 't') (by decide) n _
    have hf : decText n ≠ ['f', 'a', 'l', 's', 'e'] := decText_ne_cons (c := 'f') (by decide) n _
    simp [ht, hf, ofDec?_decText]
  | bool b =>
    cases b <;>
      simp +decide [constant, constText, token, takeWhile_stop hr, dropWhile_stop hr]
  | word w v =>
    unfold constant
    rw [show constText (.word w v) ++ rest =
        "(as ".toList ++ (scalarText (.word w) ++ ' ' :: (decText v ++ ')' :: rest)) by
      simp [constText, scalarText], ite_eq_left (by simp)]
    simp only [lit_append, Option.bind_eq_bind, Option.bind_some, scalar_append _ stop_space,
      char_cons, nat_append v stop_paren, Option.pure_def]
  | field t v =>
    unfold constant
    rw [show constText (.field t v) ++ rest =
        "(as ".toList ++ (scalarText (.field t) ++ ' ' :: (elementText t v ++ rest)) by
      simp [constText, scalarText], ite_eq_left (by simp)]
    simp only [lit_append, Option.bind_eq_bind, Option.bind_some, scalar_append _ stop_space,
      char_cons, element_append, Option.pure_def]

theorem value_append (wide : Bool) (v : ℕ) {rest : List Char} (hr : Stop rest) :
    value wide (valueText wide v ++ rest) = some (v, rest) := by
  cases wide with
  | true =>
    have hlow : v % 2 ^ 128 < 2 ^ 128 := Nat.mod_lt _ (by positivity)
    simpa [value, valueText, pair_append, Nat.div_add_mod'] using hlow
  | false => simp [value, valueText, nat_append v hr]

theorem valueText_first (wide : Bool) (v : ℕ) : ∃ c s, valueText wide v = c :: s ∧ c ≠ ']' := by
  cases wide with
  | true => exact ⟨'[', _, rfl, by decide⟩
  | false =>
    obtain ⟨c, s, hcs, hc⟩ := decText_cons v
    refine ⟨c, s, hcs, fun h => ?_⟩
    rw [h] at hc
    exact absurd hc (by decide)

theorem values_append (wide : Bool) (vs : List ℕ) (rest : List Char) :
    vector (value wide) (vectorText (valueText wide) vs ++ rest) = some (vs, rest) :=
  vector_append (ok := fun _ => True) (fun v _ _ hr => value_append wide v hr)
    (fun v _ => valueText_first wide v) vs (fun _ _ => trivial) rest

theorem shape_append (wide : Bool) (sh : Shape) (rest : List Char) :
    shape wide (shapeText wide sh ++ rest) = some (sh, rest) := by
  have hpairs : ∀ (runs : List (ℕ × ℕ)) (r : List Char),
      vector pair (vectorText pairText runs ++ r) = some (runs, r) :=
    fun runs r => vector_append (ok := fun _ => True) (fun p r _ _ => pair_append p r)
      (fun _ _ => ⟨'[', _, rfl, by decide⟩) runs (fun _ _ => trivial) r
  have hnats : ∀ (ns : List ℕ) (r : List Char),
      vector nat (vectorText decText ns ++ r) = some (ns, r) :=
    fun ns r => vector_append (ok := fun _ => True) (fun n _ _ hr => nat_append n hr)
      (fun n _ => by
        obtain ⟨c, s, hcs, hc⟩ := decText_cons n
        exact ⟨c, s, hcs, fun h => by rw [h] at hc; exact absurd hc (by decide)⟩)
      ns (fun _ _ => trivial) r
  cases sh <;>
    simp +decide [shape, shapeText, token, char_cons, nat_append _ stop_space, values_append,
      hpairs, hnats]

end Values

section Records

theorem lit_nil (s : List Char) : lit [] s = some ((), s) := by
  simp [lit]

theorem lit_cons (c : Char) (l s : List Char) : lit (c :: l) (c :: s) = lit l s := by
  simp [lit]

theorem column_append (c : Column) (rest : List Char) :
    column (columnText c ++ rest) = some (c, rest) := by
  simp [Text.column, columnText, lit_cons, lit_nil, scalar_append _ stop_space, char_cons,
    nat_append _ stop_space, shape_append]

theorem read_append (r : ℕ × Rows) (rest : List Char) :
    read (readText r ++ rest) = some (r, rest) := by
  simp [Text.read, readText, lit_cons, lit_nil, nat_append _ stop_space, char_cons,
    rows_append _ stop_close]

theorem seed_append (s : Seed) (hname : ∀ t ∈ s.name, IsToken t ∧ t ≠ "nil".toList)
    (rest : List Char) : seed (seedText s ++ rest) = some (s, rest) := by
  simp [Text.seed, seedText, char_cons, seedKind_append _ stop_space,
    optName_append _ hname stop_space, span_append]

/-- The names a node's line spells are tokens, and a seed's name is not `nil`. -/
def NodeOk (n : Node) : Prop :=
  (∀ name, n.op = .prim name → IsToken name) ∧ ∀ t ∈ n.seed.name, IsToken t ∧ t ≠ "nil".toList

theorem node_append (i : ℕ) (n : Node) (hn : NodeOk n) (rest : List Char) :
    node i (nodeText i n ++ rest) = some (n, rest) := by
  simp [Text.node, nodeText, char_cons, nat_append _ stop_space, op_append _ hn.1 stop_space,
    scalar_append _ stop_space, phase_append _ stop_space, args_append, span_append,
    seed_append _ hn.2, lit_cons, lit_nil]

theorem state_append (st : State) {rest : List Char} :
    state (stateText st ++ rest) = some (st, rest) := by
  simp [Text.state, stateText, char_cons, nat_append _ stop_space, arg_append _ stop_close]

theorem path_append (pa : Path) {rest : List Char} :
    path (pathText pa ++ rest) = some (pa, rest) := by
  simp [Text.path, pathText, char_cons, rows_append _ stop_space, args_append]

theorem states_append (sts : List State) (rest : List Char) :
    vector state (vectorText stateText sts ++ rest) = some (sts, rest) :=
  vector_append (ok := fun _ => True) (fun st _ _ _ => state_append st)
    (fun _ _ => ⟨'[', _, rfl, by decide⟩) sts (fun _ _ => trivial) rest

theorem paths_append (pas : List Path) (rest : List Char) :
    vector path (vectorText pathText pas ++ rest) = some (pas, rest) :=
  vector_append (ok := fun _ => True) (fun pa _ _ _ => path_append pa)
    (fun _ _ => ⟨'[', _, rfl, by decide⟩) pas (fun _ _ => trivial) rest

theorem stop_endline (s : List Char) : Stop ("]\n".toList ++ s) := by
  simp +decide [Stop]

theorem loop_append (l : Loop) (rest : List Char) : loop (loopText l ++ rest) = some (l, rest) := by
  unfold Text.loop loopText
  simp only [List.append_assoc, List.cons_append]
  step lit_append; step pair_append; step char_cons; step optNat_append _ stop_space
  step char_cons; step rows_append _ stop_space; step char_cons; step nat_append _ stop_space
  step char_cons; step nat_append _ stop_space; step char_cons; step span_append
  step char_cons; step states_append; step char_cons; step paths_append; step char_cons
  step args_append; step lit_append
  rfl

theorem call_append (c : Call) (rest : List Char) : call (callText c ++ rest) = some (c, rest) := by
  simp [Text.call, callText, lit_cons, lit_nil, nat_append _ stop_space, char_cons, args_append,
    pair_append, optNat_append _ stop_space, rows_append _ stop_space, span_append]

theorem effect_append (e : Effect) (rest : List Char) :
    effect (effectText e ++ rest) = some (e, rest) := by
  unfold Text.effect effectText
  simp only [List.append_assoc, List.cons_append]
  step lit_append; step effectKind_append _ stop_space; step char_cons; step args_append
  step char_cons; step optNat_append _ stop_space; step char_cons; step rows_append _ stop_space
  step char_cons; step nat_append _ stop_space; step char_cons; step span_append; step char_cons
  step optNat_append _ (stop_endline rest); step lit_append
  rfl

theorem guard_append (g : ℕ × Rows) (rest : List Char) :
    guard (guardText g ++ rest) = some (g, rest) := by
  simp [Text.guard, guardText, lit_cons, lit_nil, nat_append _ stop_space, char_cons,
    rows_append _ stop_close]

theorem tape_append (t : ℕ × Tape) (rest : List Char) :
    tape (tapeText t ++ rest) = some (t, rest) := by
  simp [Text.tape, tapeText, lit_cons, lit_nil, nat_append _ stop_space, char_cons,
    int_append _ stop_space, nat_append _ stop_close]

theorem results_append (as : List Arg) (h : as ≠ []) (rest : List Char) :
    results (resultsText as ++ rest) = some (as, rest) := by
  cases as with
  | nil => exact absurd rfl h
  | cons a as => simp [Text.results, resultsText, lit_cons, lit_nil, args_append]

theorem head_append (t : Table) (hname : IsToken t.name) (hnative : ∀ p ∈ t.native, IsToken p)
    (rest : List Char) :
    head (headText t ++ rest) = some ((t.name, t.protocol, t.mounted, t.native), rest) := by
  obtain ⟨name, protocol, mounted, native, _, _, _, _, _, _, _⟩ := t
  cases mounted <;> cases native with
  | none =>
    simp +decide [Text.head, headText, lit_cons, lit_nil, token_append hname stop_space,
      char_cons, protocol_append _ stop_space, protocol_append _ stop_close]
  | some p =>
    have hp := hnative p rfl
    simp +decide [Text.head, headText, lit_cons, lit_nil, token_append hname stop_space,
      char_cons, protocol_append _ stop_space, token_append hp stop_close]

theorem column_prefix (c : Column) : "[:column ".toList <+: columnText c := by
  unfold columnText
  exact List.prefix_append _ _

theorem read_prefix (r : ℕ × Rows) : "[:reads ".toList <+: readText r := by
  unfold readText
  exact List.prefix_append _ _

theorem loop_prefix (l : Loop) : "[:loop ".toList <+: loopText l := by
  unfold loopText
  exact List.prefix_append _ _

theorem call_prefix (c : Call) : "[:call ".toList <+: callText c := by
  unfold callText
  exact List.prefix_append _ _

theorem effect_prefix (e : Effect) : "[:effect ".toList <+: effectText e := by
  unfold effectText
  exact List.prefix_append _ _

theorem guard_prefix (g : ℕ × Rows) : "[:guard ".toList <+: guardText g := by
  unfold guardText
  exact List.prefix_append _ _

theorem tape_prefix (t : ℕ × Tape) : "[:tape ".toList <+: tapeText t := by
  unfold tapeText
  exact List.prefix_append _ _

theorem table_prefix (first : ℕ) (t : Table) : "[:table ".toList <+: tableText first t := by
  unfold tableText headText
  simp only [List.append_assoc]
  exact List.prefix_append _ _

end Records

section Sections

/-- `s` is empty or opens with one of `tags`. -/
def Begins (tags : List (List Char)) (s : List Char) : Prop := s = [] ∨ ∃ t ∈ tags, t <+: s

theorem Begins.mono {tags tags' : List (List Char)} {s : List Char} (h : ∀ t ∈ tags, t ∈ tags')
    (hb : Begins tags s) : Begins tags' s := by
  rcases hb with hs | ⟨t, ht, hp⟩
  · exact Or.inl hs
  · exact Or.inr ⟨t, h t ht, hp⟩

theorem begins_flatMap {α : Type} {tag : List Char} {tags : List (List Char)}
    {print : α → List Char} (htag : ∀ a, tag <+: print a) (as : List α) {s : List Char}
    (hs : Begins tags s) : Begins (tag :: tags) (as.flatMap print ++ s) := by
  cases as with
  | nil => simpa using hs.mono fun t ht => List.mem_cons_of_mem tag ht
  | cons a as =>
    refine Or.inr ⟨tag, List.mem_cons_self, ?_⟩
    rw [List.flatMap_cons, List.append_assoc]
    exact (htag a).trans (List.prefix_append _ _)

theorem not_prefix_of_begins {tag : List Char} {tags : List (List Char)} {s : List Char}
    (hb : Begins tags s) (hne : tag ≠ []) (hinc : ∀ t ∈ tags, ¬ tag <+: t ∧ ¬ t <+: tag) :
    ¬ tag <+: s := by
  intro hp
  rcases hb with rfl | ⟨t, ht, htp⟩
  · exact hne (List.prefix_nil.mp hp)
  · rcases le_total tag.length t.length with hl | hl
    · exact (hinc t ht).1 (List.prefix_of_prefix_length_le hp htp hl)
    · exact (hinc t ht).2 (List.prefix_of_prefix_length_le htp hp hl)

theorem isNodeLine_of_begins {tags : List (List Char)} {s : List Char} (hb : Begins tags s)
    (h : ∀ t ∈ tags, ['[', ':'] <+: t) : isNodeLine s = false := by
  rcases hb with rfl | ⟨t, ht, htp⟩
  · rfl
  · obtain ⟨u, rfl⟩ := (h t ht).trans htp
    rfl

theorem length_le_flatMap {α : Type} {print : α → List Char} (hne : ∀ a, print a ≠ []) :
    ∀ (as : List α) (rest : List Char), as.length ≤ (as.flatMap print ++ rest).length
  | [], _ => Nat.zero_le _
  | a :: as, rest => by
    have := List.length_pos_of_ne_nil (hne a)
    have ih := length_le_flatMap hne as rest
    simp only [List.flatMap_cons, List.append_assoc, List.length_append, List.length_cons] at ih ⊢
    omega

theorem lines_fuel {α : Type} {tag : List Char} {p : Parser α} {print : α → List Char}
    (h : ∀ a rest, p (print a ++ rest) = some (a, rest)) (htag : ∀ a, tag <+: print a) :
    ∀ (as : List α) (fuel : ℕ) (rest : List Char), as.length ≤ fuel → ¬ tag <+: rest →
      Text.lines tag p fuel (as.flatMap print ++ rest) = some (as, rest)
  | [], 0, _, _, _ => rfl
  | [], fuel + 1, rest, _, hr => by
    simp only [List.flatMap_nil, List.nil_append, Text.lines]
    rw [ite_eq_right fun h' => hr (List.isPrefixOf_iff_prefix.mp h')]
  | _ :: _, 0, _, hlen, _ => by simp at hlen
  | a :: as, fuel + 1, rest, hlen, hr => by
    have hpre : tag <+: print a ++ (as.flatMap print ++ rest) :=
      (htag a).trans (List.prefix_append _ _)
    simp only [List.flatMap_cons, List.append_assoc, Text.lines]
    rw [ite_eq_left (List.isPrefixOf_iff_prefix.mpr hpre)]
    step h a _
    step lines_fuel h htag as fuel rest (by simp at hlen; omega) hr
    rfl

theorem lines_full {α : Type} {tag : List Char} {p : Parser α} {print : α → List Char}
    (h : ∀ a rest, p (print a ++ rest) = some (a, rest)) (htag : ∀ a, tag <+: print a)
    (hne : tag ≠ []) (as : List α) {rest : List Char} (hr : ¬ tag <+: rest) :
    Text.lines tag p (as.flatMap print ++ rest).length (as.flatMap print ++ rest) =
      some (as, rest) := by
  have hprint : ∀ a, print a ≠ [] := fun a hnil => by
    have := htag a
    rw [hnil] at this
    exact hne (List.prefix_nil.mp this)
  exact lines_fuel h htag as _ rest (length_le_flatMap hprint as rest) hr

theorem isNodeLine_nodeText (first : ℕ) (n : Node) (rest : List Char) :
    isNodeLine (nodeText first n ++ rest) = true := by
  obtain ⟨c, s, hcs, hc⟩ := decText_cons first
  simp only [nodeText, hcs, List.cons_append, List.append_assoc]
  exact hc

theorem nodes_fuel : ∀ (ns : List Node) (fuel first : ℕ) (rest : List Char),
    (∀ n ∈ ns, NodeOk n) → ns.length ≤ fuel → isNodeLine rest = false →
      Text.nodes fuel first (nodesText first ns ++ rest) = some (ns, rest)
  | [], 0, _, _, _, _, _ => rfl
  | [], fuel + 1, first, rest, _, _, hr => by
    simp [Text.nodes, nodesText, hr]
  | _ :: _, 0, _, _, _, hlen, _ => by simp at hlen
  | n :: ns, fuel + 1, first, rest, hok, hlen, hr => by
    simp only [nodesText, List.append_assoc, Text.nodes]
    rw [ite_eq_left (isNodeLine_nodeText first n _)]
    step node_append first n (hok n (by simp)) _
    step nodes_fuel ns fuel (first + 1) rest (fun x hx => hok x (by simp [hx]))
      (by simp at hlen; omega) hr
    rfl

theorem length_le_nodesText : ∀ (first : ℕ) (ns : List Node) (rest : List Char),
    ns.length ≤ (nodesText first ns ++ rest).length
  | _, [], _ => Nat.zero_le _
  | first, n :: ns, rest => by
    have ih := length_le_nodesText (first + 1) ns rest
    simp only [nodesText, nodeText, List.append_assoc, List.length_append, List.length_cons]
      at ih ⊢
    omega

theorem nodes_full (ns : List Node) (first : ℕ) (hok : ∀ n ∈ ns, NodeOk n) {rest : List Char}
    (hr : isNodeLine rest = false) :
    Text.nodes (nodesText first ns ++ rest).length first (nodesText first ns ++ rest) =
      some (ns, rest) :=
  nodes_fuel ns _ first rest hok (length_le_nodesText first ns rest) hr

end Sections

section Graph

/-- The names a table's lines spell are tokens, and no seed is named `nil`. -/
def TableOk (t : Table) : Prop :=
  IsToken t.name ∧ (∀ p ∈ t.native, IsToken p) ∧ ∀ n ∈ t.nodes, NodeOk n

/-- The names and labels of G are ones its text can spell. -/
def Printable (g : Graph) : Prop :=
  (∀ f ∈ g.files, ∀ c ∈ f, isLabelChar c = true) ∧ ∀ t ∈ g.tables, TableOk t

theorem begins_results (as : List Arg) {rest : List Char}
    (hr : Begins ["[:table ".toList] rest) :
    Begins ["[:results ".toList, "[:table ".toList] (resultsText as ++ rest) := by
  cases as with
  | nil => exact hr.mono (by simp)
  | cons a as =>
    refine Or.inr ⟨"[:results ".toList, by simp, ?_⟩
    simp only [resultsText, List.append_assoc]
    exact List.prefix_append _ _

theorem table_append (first : ℕ) (t : Table) (ht : TableOk t) (rest : List Char)
    (hr : Begins ["[:table ".toList] rest) :
    Text.table first (tableText first t ++ rest) = some (t, rest) := by
  obtain ⟨name, protocol, mounted, native, nds, lps, cls, efs, gds, tps, res⟩ := t
  obtain ⟨hname, hnative, hnodes⟩ := ht
  have b6 := begins_results res hr
  have b5 := begins_flatMap tape_prefix tps b6
  have b4 := begins_flatMap guard_prefix gds b5
  have b3 := begins_flatMap effect_prefix efs b4
  have b2 := begins_flatMap call_prefix cls b3
  have b1 := begins_flatMap loop_prefix lps b2
  unfold Text.table tableText
  simp only [List.append_assoc]
  step head_append ⟨name, protocol, mounted, native, nds, lps, cls, efs, gds, tps, res⟩ hname
    hnative _
  step nodes_full nds first hnodes (isNodeLine_of_begins b1 (by decide))
  step lines_full loop_append loop_prefix (by decide) lps
    (not_prefix_of_begins b2 (by decide) (by decide))
  step lines_full call_append call_prefix (by decide) cls
    (not_prefix_of_begins b3 (by decide) (by decide))
  step lines_full effect_append effect_prefix (by decide) efs
    (not_prefix_of_begins b4 (by decide) (by decide))
  step lines_full guard_append guard_prefix (by decide) gds
    (not_prefix_of_begins b5 (by decide) (by decide))
  step lines_full tape_append tape_prefix (by decide) tps
    (not_prefix_of_begins b6 (by decide) (by decide))
  cases res with
  | nil =>
    have hno : "[:results ".toList.isPrefixOf rest = false := by
      rw [Bool.eq_false_iff]
      exact fun h =>
        not_prefix_of_begins hr (by decide) (by decide) (List.isPrefixOf_iff_prefix.mp h)
    simp only [resultsText, List.nil_append, hno, Bool.false_eq_true, ↓reduceIte,
      Option.pure_def, some_bind_eq]
  | cons a as =>
    have hyes : "[:results ".toList.isPrefixOf (resultsText (a :: as) ++ rest) = true := by
      refine List.isPrefixOf_iff_prefix.mpr ?_
      simp only [resultsText, List.append_assoc]
      exact List.prefix_append _ _
    simp only [hyes, ↓reduceIte]
    step results_append (a :: as) (by simp) rest
    rfl

theorem begins_tables : ∀ (first : ℕ) (ts : List Table),
    Begins ["[:table ".toList] (tablesText first ts)
  | _, [] => Or.inl rfl
  | first, t :: ts =>
    Or.inr ⟨_, List.mem_singleton_self _, by
      simp only [tablesText]
      exact (table_prefix first t).trans (List.prefix_append _ _)⟩

theorem length_le_tablesText : ∀ (first : ℕ) (ts : List Table),
    ts.length ≤ (tablesText first ts).length
  | _, [] => le_refl _
  | first, t :: ts => by
    have h1 : 0 < (tableText first t).length := by
      obtain ⟨u, hu⟩ := table_prefix first t
      rw [← hu]
      simp
    have ih := length_le_tablesText (first + t.nodes.length) ts
    simp only [tablesText, List.length_append, List.length_cons]
    omega

theorem tables_fuel : ∀ (ts : List Table) (fuel first : ℕ), (∀ t ∈ ts, TableOk t) →
    ts.length ≤ fuel → Text.tables fuel first (tablesText first ts) = some (ts, [])
  | [], 0, _, _, _ => rfl
  | [], fuel + 1, _, _, _ => by simp [Text.tables, tablesText]
  | _ :: _, 0, _, _, hlen => by simp at hlen
  | t :: ts, fuel + 1, first, hok, hlen => by
    have hyes : "[:table ".toList.isPrefixOf
        (tableText first t ++ tablesText (first + t.nodes.length) ts) = true :=
      List.isPrefixOf_iff_prefix.mpr ((table_prefix first t).trans (List.prefix_append _ _))
    simp only [tablesText, Text.tables, hyes, ↓reduceIte]
    step table_append first t (hok t (by simp)) _ (begins_tables _ ts)
    step tables_fuel ts fuel (first + t.nodes.length) (fun x hx => hok x (by simp [hx]))
      (by simp at hlen; omega)
    rfl

theorem constText_first (k : Constant) : ∃ c s, constText k = c :: s ∧ c ≠ ']' := by
  cases k with
  | int n =>
    obtain ⟨c, s, hcs, hc⟩ := decText_cons n
    exact ⟨c, s, hcs, fun h => by rw [h] at hc; exact absurd hc (by decide)⟩
  | bool b => cases b <;> exact ⟨_, _, rfl, by decide⟩
  | word w v => exact ⟨'(', _, rfl, by decide⟩
  | field t v => exact ⟨'(', _, rfl, by decide⟩

theorem graph_encode (g : Graph) (hg : Printable g) : Text.graph (encode g) = some g := by
  obtain ⟨files, consts, columns, reads, tables⟩ := g
  obtain ⟨hfiles, htables⟩ := hg
  have bt := begins_tables 0 tables
  have br := begins_flatMap read_prefix reads bt
  unfold Text.graph encode
  simp only [List.append_assoc]
  step lit_append
  step lit_append
  step vector_append (p := label) (print := labelText)
    (ok := fun t => ∀ c ∈ t, isLabelChar c = true) (fun t r ht _ => label_append t ht r)
    (fun _ _ => ⟨'"', _, rfl, by decide⟩) files hfiles _
  step lit_append
  step lit_append
  step vector_append (p := constant) (print := constText) (ok := fun _ => True)
    (fun k _ _ hr => constant_append k hr) (fun k _ => constText_first k) consts
    (fun _ _ => trivial) _
  step lit_append
  step lines_full column_append column_prefix (by decide) columns
    (not_prefix_of_begins br (by decide) (by decide))
  step lines_full read_append read_prefix (by decide) reads
    (not_prefix_of_begins bt (by decide) (by decide))
  step tables_fuel tables _ 0 htables (length_le_tablesText 0 tables)
  rfl

/-- Every text `decode` accepts is the encoding of the graph it decodes to. -/
theorem encode_decode {s : List Char} {g : Graph} (h : Graph.decode s = some g) :
    Graph.encode g = s := by
  unfold Graph.decode at h
  split at h
  · split at h
    · rename_i heq
      cases h
      exact heq
    · cases h
  · cases h

/-- A graph whose names and labels its text can spell decodes from its encoding. -/
theorem decode_encode (g : Graph) (hg : Printable g) : Graph.decode (Graph.encode g) = some g := by
  simp [Graph.decode, graph_encode g hg]

end Graph

end Heka
