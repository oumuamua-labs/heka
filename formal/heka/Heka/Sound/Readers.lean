-- SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
-- SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
-- SPDX-License-Identifier: MIT OR Apache-2.0

module

public import Heka.Sound.Demands
public import Heka.Sound.Tree

/-!
# Readers of the tape

`bindings` accepts C's lanes only where two readers of the circuit's body are bound
on every tape slot both read, and the proof that one value fills each slot for all its
readers needs that check slot by slot. An element takes one slot, and a `gf256` two, its
first half and its second. The checker compares readers as progressions of slots, and
this module turns each comparison into a statement about one slot. A slot lies on a tape's
progression where an element reads it (`mem_slotProgression`, `mem_emits`), and two readers
share the slots both read as the first slot of an element (`shared_mem`). Two readers
are apart (`Apart`) where they are bound on each slot they share (`BoundAt`, through
`unboundOn_none`) and neither reads as a second half a slot the other reads as a first
slot (`crosses_none`), which holds where `clash` finds no slot of theirs (`clash_none`).

`bindings_ok` gathers what the check holds of the body's readers (`Readers`). Streams are apart
from each other and from every input (`unbound_none`, `unmet_none`), and with inputs apart
every two readers are (`Readers.pairwise`), which leaves at most two readers on a slot, in
different roles (`bound_of_pairwise`, `bound_three`). A follower lane emits on as many slots as
it has emits, and on each of them a reader of another node is bound to its own (`loose_cover`,
by counting the pairs of readers that meet on each slot). The whole tape of a stream passed
by tape agrees in type with each reader that shares one of its slots (`mistyped_none`).

The checker's `tape` holds what `bindings` leaves to it, which is each reader against
itself and each input against the other inputs. No two inputs take one slot (`tape_inputs`,
`Readers.inputs_apart`), a stream reads another slot on each iteration (`tape_moves`) and reads
no slot as the two halves of two elements (`tape_uncrossed`, `stream_uncrossed`), and an input
C commits nowhere is an element of one stream row at most (`tape_once`). Over all the readers,
the whole tapes included, the readers that read a slot as the first slot of an element read
it as one type (`Readers.one_type`), and none reads it as a second half (`Readers.uncrossed`).
From these facts the proof of the tape gives every reader of a slot one value.
-/

@[expose] public section

namespace Heka.Sound

open Statement Hekate Heka.Check

/-- Slots of `slotProgression t` are the slots that the elements of tape `t` read on the tape. -/
theorem mem_slotProgression (t : Graph.Tape) (s : ℕ) :
    s ∈ List.range' (slotProgression t).first (slotProgression t).count (slotProgression t).step ↔
      ∃ j, j < t.count ∧ (s : ℤ) = (t.base : ℤ) + t.stride * j := by
  unfold slotProgression
  by_cases h0 : 0 ≤ t.stride
  · simp only [h0, ↓reduceIte, List.mem_range']
    constructor
    · rintro ⟨i, hi, rfl⟩
      refine ⟨i, hi, ?_⟩
      push_cast
      rw [Int.toNat_of_nonneg h0]
    · rintro ⟨j, hj, hs⟩
      refine ⟨j, hj, ?_⟩
      have : ((t.base + t.stride.toNat * j : ℕ) : ℤ) = s := by
        push_cast
        rw [Int.toNat_of_nonneg h0, hs]
      exact_mod_cast this.symm
  · have hneg : t.stride < 0 := by omega
    obtain ⟨a, ha⟩ : ∃ a : ℕ, t.stride = -(a : ℤ) :=
      ⟨t.stride.natAbs, by rw [Int.natCast_natAbs, abs_of_neg hneg, neg_neg]⟩
    have hapos : 0 < a := by omega
    have habs : t.stride.natAbs = a := by rw [ha, Int.natAbs_neg, Int.natAbs_natCast]
    simp only [h0, ↓reduceIte, habs, List.mem_range']
    have hmul : a * (t.base / a) ≤ t.base := Nat.mul_div_le t.base a
    have hdiv : ∀ j, a * j ≤ t.base → j ≤ t.base / a := fun j hj =>
      (Nat.le_div_iff_mul_le hapos).mpr (by rw [Nat.mul_comm]; exact hj)
    generalize t.base / a = q at hmul hdiv ⊢
    obtain ⟨n, hn⟩ : ∃ n, n = min t.count (q + 1) := ⟨_, rfl⟩
    rw [← hn]
    have hle : a * (n - 1) ≤ t.base :=
      le_trans (Nat.mul_le_mul_left a (by omega)) hmul
    constructor
    · rintro ⟨i, hi, rfl⟩
      refine ⟨n - 1 - i, by omega, ?_⟩
      have hsplit : a * (n - 1) = a * (n - 1 - i) + a * i := by
        rw [← Nat.mul_add]
        congr 1
        omega
      rw [ha]
      zify [hle] at hsplit ⊢
      linarith
    · rintro ⟨j, hj, hs⟩
      rw [ha] at hs
      have haj : a * j ≤ t.base := by
        zify
        linarith [Int.natCast_nonneg s]
      have hjn : j < n := by
        have := hdiv j haj
        omega
      refine ⟨n - 1 - j, by omega, ?_⟩
      have hsplit : a * (n - 1) = a * (n - 1 - j) + a * j := by
        rw [← Nat.mul_add]
        congr 1
        omega
      zify [hle] at hsplit ⊢
      linarith

/-- Slots that lane `L` emits on are the slots its emits read on the tape. -/
theorem mem_emits (L : Lane) (s : ℕ) :
    s ∈ List.range' L.emits.first L.emits.count L.emits.step ↔
      ∃ t, t < L.count ∧ (s : ℤ) = (L.slot : ℤ) + L.stride * t :=
  mem_slotProgression ⟨0, L.slot, L.stride, L.count⟩ s

/-- `emitOf` gives the emit a lane reads slot `s` on, where its emits read distinct slots. -/
theorem emitOf_eq {L : Lane} {s t : ℕ} (hs : (s : ℤ) = (L.slot : ℤ) + L.stride * t)
    (hst : L.stride ≠ 0 ∨ t = 0) : L.emitOf s = t := by
  unfold Lane.emitOf
  rw [hs, add_sub_cancel_left]
  rcases hst with hst | rfl
  · rw [Int.mul_ediv_cancel_left _ hst, Int.toNat_natCast]
  · simp

/-- Progression that two progressions share has a step above zero. -/
theorem inter_step_pos {Q R I : Progression} (h : Q.inter R = some I) : 0 < I.step := by
  unfold Progression.inter at h
  split_ifs at h with h1 h2 h3 h4 h5 h6
  · rw [Option.some.injEq] at h
    subst h
    exact Nat.one_pos
  · rw [Option.some.injEq] at h
    subst h
    exact Nat.one_pos
  · simp only at h
    split at h
    · rw [Option.some.injEq] at h
      subst h
      exact Nat.lcm_pos (by omega) (by omega)
    · cases h

/-- Count of the slots two progressions share, counted
over a list that holds each slot of the first once. -/
theorem inter_count {Q R : Progression} {D : List ℕ} (hnd : D.Nodup)
    (hD : ∀ s, s ∈ D ↔ s ∈ List.range' Q.first Q.count Q.step) :
    ((Q.inter R).map (·.count)).getD 0 =
      D.countP fun s => decide (s ∈ List.range' R.first R.count R.step) := by
  rw [List.countP_eq_length_filter]
  cases hI : Q.inter R with
  | none =>
    simp only [Option.map_none, Option.getD_none]
    symm
    rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
    intro s hs hR
    rw [decide_eq_true_eq] at hR
    obtain ⟨I, hI', -⟩ := mem_inter.mpr ⟨(hD s).mp hs, hR⟩
    rw [hI] at hI'
    cases hI'
  | some I =>
    simp only [Option.map_some, Option.getD_some]
    have hperm : (List.range' I.first I.count I.step).Perm
        (D.filter fun s => decide (s ∈ List.range' R.first R.count R.step)) := by
      rw [List.perm_ext_iff_of_nodup (List.nodup_range' (step := I.step) (inter_step_pos hI))
        (hnd.filter _)]
      intro s
      rw [List.mem_filter, decide_eq_true_eq, hD]
      constructor
      · intro hs
        exact mem_inter.mp ⟨I, hI, hs⟩
      · intro hs
        obtain ⟨I', hI', hs'⟩ := mem_inter.mpr hs
        rw [hI, Option.some.injEq] at hI'
        subst hI'
        exact hs'
    rw [← hperm.length_eq, List.length_range']

/-- Slot `s` is one reader `A` reads as the first slot of an element. -/
def _root_.Heka.Check.TapeReader.low (A : TapeReader) (s : ℕ) : Prop :=
  ∃ P, A.slots.head? = some P ∧ s ∈ List.range' P.first P.count P.step

/-- Slot `s` is one reader `A` reads as the second half of an element. -/
def _root_.Heka.Check.TapeReader.high (A : TapeReader) (s : ℕ) : Prop :=
  ∃ P ∈ A.slots.drop 1, s ∈ List.range' P.first P.count P.step

theorem mem_take_one {α : Type} {l : List α} {a : α} : a ∈ l.take 1 ↔ l.head? = some a := by
  cases l with
  | nil => simp
  | cons b t => simp [eq_comm]

/-- Slots that two readers share are the ones each reads as the first slot of an element. -/
theorem shared_mem {A B : TapeReader} {s : ℕ} :
    (∃ I, A.shared B = some I ∧ s ∈ List.range' I.first I.count I.step) ↔ A.low s ∧ B.low s := by
  unfold TapeReader.shared TapeReader.low
  cases hA : A.slots.head? with
  | none => simp
  | some P =>
    cases hB : B.slots.head? with
    | none => simp
    | some Q =>
      simp only [Option.bind_eq_bind, Option.bind_some, Option.some.injEq, exists_eq_left']
      split
      · rename_i hapart
        constructor
        · rintro ⟨I, hI, -⟩
          cases hI
        · rintro ⟨hP, hQ⟩
          have h1 := mem_range'_modEq hP
          have h2 := mem_range'_modEq hQ
          omega
      · exact mem_inter

/-- Where no half of one reader crosses the other's, no slot is the second
half of an element of one and the first slot of an element of the other. -/
theorem crosses_none {A B : TapeReader} (h : A.crosses B = none) (s : ℕ) :
    (A.high s → B.low s → False) ∧ (B.high s → A.low s → False) := by
  unfold TapeReader.crosses at h
  rw [Option.orElse_eq_none] at h
  obtain ⟨h1, h2⟩ := h
  rw [List.findSome?_eq_none_iff] at h1 h2
  have key : ∀ (X Y : TapeReader), (∀ P ∈ X.slots.drop 1,
      ((Y.slots.take 1).findSome? fun Q => (P.inter Q).map (·.first)) = none) →
      X.high s → Y.low s → False := by
    rintro X Y hXY ⟨P, hP, hs⟩ ⟨Q, hQ, hs'⟩
    have := List.findSome?_eq_none_iff.mp (hXY P hP) Q (mem_take_one.mpr hQ)
    obtain ⟨I, hI, -⟩ := mem_inter.mpr ⟨hs, hs'⟩
    rw [hI] at this
    cases this
  exact ⟨key A B h1, key B A h2⟩

/-- Readers `A` and `B` are bound on slot `s`. They read it as one type, one lane of
each emits on it, the two lanes take different roles, and their keys open alike there. -/
def BoundAt (s : ℕ) (A B : TapeReader) : Prop :=
  A.ty = B.ty ∧ ∃ a b, A.lanes.filter (·.emits.contains s) = [a] ∧
    B.lanes.filter (·.emits.contains s) = [b] ∧ a.role ≠ b.role ∧
    a.keyAt (a.emitOf s) = b.keyAt (b.emitOf s)

/-- Two readers bound on a slot are bound there in the other order too. -/
theorem BoundAt.symm {s : ℕ} {A B : TapeReader} (h : BoundAt s A B) : BoundAt s B A := by
  obtain ⟨hty, a, b, ha, hb, hr, hk⟩ := h
  exact ⟨hty.symm, b, a, hb, ha, fun h => hr h.symm, hk.symm⟩

/-- Progression that shares with another as many slots as the other holds, holds each of them. -/
theorem inter_cover {Q I J : Progression} (h : Q.inter I = some J) (hc : J.count = I.count)
    {s : ℕ} (hs : s ∈ List.range' I.first I.count I.step) :
    s ∈ List.range' Q.first Q.count Q.step := by
  have hsub : List.range' J.first J.count J.step ⊆ List.range' I.first I.count I.step :=
    fun v hv => (mem_inter.mp ⟨J, h, hv⟩).2
  have hperm := (List.subperm_of_subset (List.nodup_range' (step := J.step) (inter_step_pos h))
    hsub).perm_of_length_le (by rw [List.length_range', List.length_range', hc])
  exact (mem_inter.mp ⟨J, h, hperm.symm.subset hs⟩).1

/-- Lane that shares with a progression as many slots as the progression holds emits on each. -/
theorem shares_cover {L : Lane} {I : Progression} (h : L.shares I = I.count) (hI : 0 < I.count)
    {s : ℕ} (hs : s ∈ List.range' I.first I.count I.step) :
    s ∈ List.range' L.emits.first L.emits.count L.emits.step := by
  unfold Lane.shares at h
  cases hJ : L.emits.inter I with
  | none =>
    rw [hJ] at h
    simp only [Option.map_none, Option.getD_none] at h
    omega
  | some J =>
    rw [hJ] at h
    exact inter_cover hJ h hs

/-- Numbers of two lanes that agree on the first and the last slot
of a progression both lanes emit on agree on each slot of it. -/
theorem affine_between {σ τ δ m i t₀ t₁ t u₀ u₁ u f₀ f₁ g₀ g₁ : ℤ} (hσ : σ ≠ 0) (hτ : τ ≠ 0)
    (hm : m ≠ 0) (ht : σ * (t - t₀) = i * δ) (ht₁ : σ * (t₁ - t₀) = m * δ)
    (hu : τ * (u - u₀) = i * δ) (hu₁ : τ * (u₁ - u₀) = m * δ)
    (h₀ : f₀ + f₁ * t₀ = g₀ + g₁ * u₀) (h₁ : f₀ + f₁ * t₁ = g₀ + g₁ * u₁) :
    f₀ + f₁ * t = g₀ + g₁ * u := by
  have ha : m * (t - t₀) = i * (t₁ - t₀) :=
    mul_left_cancel₀ hσ (by linear_combination m * ht - i * ht₁)
  have hb : m * (u - u₀) = i * (u₁ - u₀) :=
    mul_left_cancel₀ hτ (by linear_combination m * hu - i * hu₁)
  exact mul_left_cancel₀ hm (by linear_combination f₁ * ha - g₁ * hb + (m - i) * h₀ + i * h₁)

/-- Lane that emits on a slot of a progression shares a slot with it. -/
theorem shares_pos {L : Lane} {I : Progression} {s : ℕ}
    (hL : s ∈ List.range' L.emits.first L.emits.count L.emits.step)
    (hI : s ∈ List.range' I.first I.count I.step) : 0 < L.shares I := by
  obtain ⟨J, hJ, -⟩ := mem_inter.mpr ⟨hL, hI⟩
  unfold Lane.shares
  rw [hJ]
  exact inter_count_pos hJ

/-- `boundOn` on the slots two readers share binds the two on each of those slots. -/
theorem boundOn_at {I : Progression} {A B : TapeReader} (h : boundOn I A B = true)
    (hstep : 0 < I.step) {s : ℕ} (hs : s ∈ List.range' I.first I.count I.step) :
    BoundAt s A B := by
  obtain ⟨i, hi, rfl⟩ := List.mem_range'.mp hs
  have hpos : 0 < I.count := by omega
  have hfirst : I.first ∈ List.range' I.first I.count I.step :=
    List.mem_range'.mpr ⟨0, hpos, by simp⟩
  have hlast : I.first + (I.count - 1) * I.step ∈ List.range' I.first I.count I.step :=
    List.mem_range'.mpr ⟨I.count - 1, by omega, by rw [Nat.mul_comm]⟩
  unfold boundOn at h
  split at h
  · rename_i a b ha hb
    simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq, List.all_cons, List.all_nil,
      Bool.and_true] at h
    obtain ⟨⟨⟨⟨hty, hrole⟩, hsa⟩, hsb⟩, hk0, hk1⟩ := h
    have hone : ∀ (X : TapeReader) (x : Lane),
        X.lanes.filter (fun L => decide (0 < L.shares I)) = [x] → x.shares I = I.count →
        X.lanes.filter (·.emits.contains (I.first + I.step * i)) = [x] := by
      intro X x hX hx
      have hcov := shares_cover hx hpos hs
      have : X.lanes.filter (·.emits.contains (I.first + I.step * i)) =
          (X.lanes.filter (fun L => decide (0 < L.shares I))).filter
            (·.emits.contains (I.first + I.step * i)) := by
        rw [List.filter_filter]
        refine List.filter_congr fun L _ => ?_
        cases hc : L.emits.contains (I.first + I.step * i) with
        | false => rfl
        | true => simp [shares_pos (contains_iff_mem.mp hc) hs]
      rw [this, hX, List.filter_cons, contains_iff_mem.mpr hcov]
      rfl
    refine ⟨hty, a, b, hone A a ha hsa, hone B b hb hsb, hrole, ?_⟩
    rcases Nat.lt_or_ge 1 I.count with hmany | hfew
    · obtain ⟨t₀, -, ht₀⟩ := (mem_emits a _).mp (shares_cover hsa hpos hfirst)
      obtain ⟨t₁, -, ht₁⟩ := (mem_emits a _).mp (shares_cover hsa hpos hlast)
      obtain ⟨t, -, ht⟩ := (mem_emits a _).mp (shares_cover hsa hpos hs)
      obtain ⟨u₀, -, hu₀⟩ := (mem_emits b _).mp (shares_cover hsb hpos hfirst)
      obtain ⟨u₁, -, hu₁⟩ := (mem_emits b _).mp (shares_cover hsb hpos hlast)
      obtain ⟨u, -, hu⟩ := (mem_emits b _).mp (shares_cover hsb hpos hs)
      have hspread : ((I.first + (I.count - 1) * I.step : ℕ) : ℤ) =
          (I.first : ℤ) + ((I.count : ℤ) - 1) * I.step := by
        push_cast [Nat.cast_sub (show 1 ≤ I.count by omega)]
        ring
      have hm : ((I.count : ℤ) - 1) ≠ 0 := by omega
      have hδ : ((I.count : ℤ) - 1) * (I.step : ℤ) ≠ 0 :=
        mul_ne_zero hm (by exact_mod_cast hstep.ne')
      have hσ : a.stride ≠ 0 := by
        rintro h0
        rw [h0] at ht₀ ht₁
        apply hδ
        linarith
      have hτ : b.stride ≠ 0 := by
        rintro h0
        rw [h0] at hu₀ hu₁
        apply hδ
        linarith
      rw [emitOf_eq ht₀ (.inl hσ), emitOf_eq hu₀ (.inl hτ)] at hk0
      rw [emitOf_eq ht₁ (.inl hσ), emitOf_eq hu₁ (.inl hτ)] at hk1
      rw [emitOf_eq ht (.inl hσ), emitOf_eq hu (.inl hτ)]
      simp only [Lane.keyAt, Affine.at, Prod.mk.injEq] at hk0 hk1 ⊢
      have hsi : ((I.first + I.step * i : ℕ) : ℤ) = (I.first : ℤ) + (i : ℤ) * I.step := by
        push_cast
        ring
      have e1 : a.stride * ((t : ℤ) - t₀) = (i : ℤ) * I.step := by linarith
      have e2 : a.stride * ((t₁ : ℤ) - t₀) = ((I.count : ℤ) - 1) * I.step := by linarith
      have e3 : b.stride * ((u : ℤ) - u₀) = (i : ℤ) * I.step := by linarith
      have e4 : b.stride * ((u₁ : ℤ) - u₀) = ((I.count : ℤ) - 1) * I.step := by linarith
      exact ⟨affine_between hσ hτ hm e1 e2 e3 e4 hk0.1 hk1.1,
        affine_between hσ hτ hm e1 e2 e3 e4 hk0.2.1 hk1.2.1,
        affine_between hσ hτ hm e1 e2 e3 e4 hk0.2.2 hk1.2.2⟩
    · obtain rfl : i = 0 := by omega
      simpa using hk0
  · cases h

/-- Place at or past `a` and below one of places `ends` lies at
or past one place of `a :: ends` and below the place after it. -/
theorem between_ends : ∀ (a : ℕ) (ends : List ℕ) {i : ℕ}, a ≤ i → (∃ x ∈ ends, i < x) →
    ∃ p ∈ (a :: ends).zip ends, p.1 ≤ i ∧ i < p.2
  | _, [], _, _, ⟨_, hx, _⟩ => nomatch hx
  | a, d :: ends, i, ha, ⟨x, hx, hix⟩ => by
    rcases Nat.lt_or_ge i d with hd | hd
    · exact ⟨(a, d), by simp, ha, hd⟩
    · have hx' : x ∈ ends := by
        rcases List.mem_cons.mp hx with rfl | hx
        · omega
        · exact hx
      obtain ⟨p, hp, hp1, hp2⟩ := between_ends d ends hd ⟨x, hx', hix⟩
      exact ⟨p, by rw [List.zip_cons_cons]; exact List.mem_cons_of_mem _ hp, hp1, hp2⟩

/-- Where `unboundOn` finds no stretch of the slots two
readers share, the two are bound on each of those slots. -/
theorem unboundOn_none {I : Progression} {A B : TapeReader} (h : unboundOn I A B = none)
    (hstep : 0 < I.step) {s : ℕ} (hs : s ∈ List.range' I.first I.count I.step) :
    BoundAt s A B := by
  obtain ⟨i, hi, rfl⟩ := List.mem_range'.mp hs
  obtain ⟨⟨a, b⟩, hp, ha, hb⟩ := between_ends 0
    ((laneStarts I A.lanes ++ laneStarts I B.lanes).mergeSort ++ [I.count]) (Nat.zero_le i)
    ⟨I.count, by simp, hi⟩
  have ha : a ≤ i := ha
  have hb : i < b := hb
  have hJ := List.findSome?_eq_none_iff.mp h (a, b) hp
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le ha
  have hbound : boundOn ⟨I.first + a * I.step, I.step, b - a⟩ A B = true := by
    cases hc : boundOn ⟨I.first + a * I.step, I.step, b - a⟩ A B with
    | true => rfl
    | false => simp [show a < b by omega, hc] at hJ
  have hj : j < b - a := by omega
  exact boundOn_at hbound hstep (List.mem_range'.mpr ⟨j, hj, by ring⟩)

/-- Progression of the slots two readers share has a step above zero. -/
theorem shared_step_pos {A B : TapeReader} {I : Progression} (h : A.shared B = some I) :
    0 < I.step := by
  unfold TapeReader.shared at h
  cases hA : A.slots.head? with
  | none => simp [hA] at h
  | some P =>
    cases hB : B.slots.head? with
    | none => simp [hA, hB] at h
    | some Q =>
      simp only [hA, hB, Option.bind_eq_bind, Option.bind_some] at h
      split at h
      · cases h
      · exact inter_step_pos h

/-- Readers `A` and `B` are apart. They are bound on each slot both
read as the first slot of an element, and no slot is the second half
of an element of one and the first slot of an element of the other. -/
def Apart (A B : TapeReader) : Prop :=
  ∀ s, (A.low s → B.low s → BoundAt s A B) ∧ (A.high s → B.low s → False) ∧
    (B.high s → A.low s → False)

/-- Where `clash` finds no slot of two readers, the two are apart. -/
theorem clash_none {A B : TapeReader} (h : clash A B = none) : Apart A B := by
  intro s
  unfold clash at h
  cases hc : A.crosses B with
  | some c => simp [hc] at h
  | none =>
    obtain ⟨h1, h2⟩ := crosses_none hc s
    refine ⟨fun ha hb => ?_, h1, h2⟩
    obtain ⟨I, hI, hs⟩ := shared_mem.mpr ⟨ha, hb⟩
    simp only [hc, hI] at h
    exact unboundOn_none h (shared_step_pos hI) hs

/-- Where `unbound` finds no slot of a list of readers, each is apart from the ones after it. -/
theorem unbound_none : ∀ {rs : List TapeReader}, unbound rs = none → rs.Pairwise Apart
  | [], _ => .nil
  | A :: rs, h => by
    simp only [unbound, Option.orElse_eq_none, List.findSome?_eq_none_iff,
      Option.map_eq_none_iff] at h
    exact List.pairwise_cons.mpr ⟨fun B hB => clash_none (h.1 B hB), unbound_none h.2⟩

/-- Where `unmet` finds no slot of inputs and streams, each input is apart from each stream. -/
theorem unmet_none {inputs streams : List TapeReader} (h : unmet inputs streams = none) :
    ∀ A ∈ inputs, ∀ B ∈ streams, Apart A B := by
  simp only [unmet, List.findSome?_eq_none_iff, Option.map_eq_none_iff] at h
  exact fun A hA B hB => clash_none (h A hA B hB)

/-- Where `mistyped` finds no slot of two readers, the two read as one type
each slot both read as the first slot of an element, and no slot is the second
half of an element of one and the first slot of an element of the other. -/
theorem mistyped_none {A B : TapeReader} (h : mistyped A B = none) (s : ℕ) :
    (A.low s → B.low s → A.ty = B.ty) ∧ (A.high s → B.low s → False) ∧
      (B.high s → A.low s → False) := by
  unfold mistyped at h
  rw [Option.orElse_eq_none] at h
  obtain ⟨hc, hty⟩ := h
  obtain ⟨h1, h2⟩ := crosses_none hc s
  refine ⟨fun ha hb => ?_, h1, h2⟩
  obtain ⟨I, hI, -⟩ := shared_mem.mpr ⟨ha, hb⟩
  split at hty
  · rename_i heq
    exact beq_iff_eq.mp heq
  · rw [hI] at hty
    cases hty

/-- Members of the readers a `filterMap` over a table's nodes keeps for its inputs. -/
theorem mem_inputReaders {nodes : List Graph.Node} {f : Graph.Node × ℕ → Option TapeReader}
    {g : Graph.Node → ℕ → ℕ → TapeReader}
    (hin : ∀ node k slot, node.op = .input slot → f (node, k) = some (g node k slot))
    (hout : ∀ node k, (∀ slot, node.op ≠ .input slot) → f (node, k) = none) (A : TapeReader) :
    A ∈ nodes.zipIdx.filterMap f ↔
      ∃ k node slot, nodes[k]? = some node ∧ node.op = .input slot ∧ A = g node k slot := by
  simp only [List.mem_filterMap, Prod.exists, List.mem_zipIdx_iff_getElem?]
  constructor
  · rintro ⟨node, k, hk, hA⟩
    by_cases hop : ∃ slot, node.op = .input slot
    · obtain ⟨slot, hop⟩ := hop
      rw [hin node k slot hop, Option.some.injEq] at hA
      exact ⟨k, node, slot, by simpa using hk, hop, hA.symm⟩
    · rw [hout node k fun slot hs => hop ⟨slot, hs⟩] at hA
      cases hA
  · rintro ⟨k, node, slot, hk, hop, rfl⟩
    exact ⟨node, k, by simpa using hk, hin node k slot hop⟩

/-- Readers that a `filterMap` over a table's nodes
keeps, each under its node, are of distinct nodes. -/
theorem pairwise_inputReaders {nodes : List Graph.Node}
    {f : Graph.Node × ℕ → Option TapeReader}
    (hnode : ∀ node k A, f (node, k) = some A → A.node = k) :
    (nodes.zipIdx.filterMap f).Pairwise fun A B => A.node ≠ B.node := by
  refine List.Pairwise.filterMap _ (fun a a' (hne : a.2 ≠ a'.2) b hb b' hb' => ?_)
    (List.Pairwise.of_map (·.2) (fun _ _ h => h) ?_)
  · rw [hnode a.1 a.2 b hb, hnode a'.1 a'.2 b' hb']
    exact hne
  · rw [List.zipIdx_map_snd]
    exact List.nodup_range'

/-- Members of the readers a `flatMap` over a table's tapes gives its streams,
one for a stream not passed by tape and one for each run of a stream that is. -/
theorem mem_streamReaders {tapes : List (ℕ × Graph.Tape)} {passing : ℕ → Option PassedStream}
    {F : ℕ × Graph.Tape → List TapeReader} {S : ℕ × Graph.Tape → TapeReader}
    {R : ℕ × Graph.Tape → Progression × ℕ × ℕ → TapeReader}
    (hnone : ∀ x, passing x.1 = none → F x = [S x])
    (hsome : ∀ x H, passing x.1 = some H → F x = H.runs.map (R x)) (A : TapeReader) :
    A ∈ tapes.flatMap F ↔ ∃ x ∈ tapes, (passing x.1 = none ∧ A = S x) ∨
      ∃ H, passing x.1 = some H ∧ ∃ r ∈ H.runs, A = R x r := by
  rw [List.mem_flatMap]
  refine exists_congr fun x => and_congr_right fun _ => ?_
  cases hp : passing x.1 with
  | none =>
    rw [hnone x hp]
    simp
  | some H =>
    rw [hsome x H hp]
    simp only [List.mem_map, reduceCtorEq, false_and, Option.some.injEq, exists_eq_left',
      false_or]
    exact exists_congr fun r => and_congr_right fun _ => eq_comm

/-- Type that `bindings` reads node `m` of G as. -/
def nodeType (cx : Context) (m : ℕ) : Graph.Scalar :=
  ((cx.nodes[m]?).map (·.ty)).getD (.int 0)

/-- Readers that `bindings` checks on table `t` of G, the circuit's body,
with what it holds of them. They are the body's inputs, its streams that read
the tape with a cell, and the whole tape of each stream passed by tape. -/
structure Readers (cx : Context) (passed : List PassedStream) (lanes : List Lane)
    (t : Graph.Table) where
  inputs : List TapeReader
  streams : List TapeReader
  tapes : List TapeReader
  mem_inputs : ∀ A, A ∈ inputs ↔ ∃ k node slot, t.nodes[k]? = some node ∧
    node.op = .input slot ∧ A = ⟨k, node.ty, (tapeSlots node.ty slot).map fun s => ⟨s, 1, 1⟩,
      lanes.filter (·.node == k)⟩
  apart : inputs.Pairwise fun A B => A.node ≠ B.node
  mem_streams : ∀ A, A ∈ streams ↔ ∃ x ∈ t.tapes,
    (passed.find? (·.stream == x.1) = none ∧ A = ⟨x.1, nodeType cx x.1,
      streamSlots (nodeType cx x.1) x, lanes.filter (·.node == x.1)⟩) ∨
    ∃ H, passed.find? (·.stream == x.1) = some H ∧ ∃ r ∈ H.runs,
      A = ⟨x.1, nodeType cx x.1, streamSlots (nodeType cx x.1)
        (x.1, ⟨0, (tapeSlot x.2 r.1.first).toNat, x.2.stride * r.1.step, r.1.count⟩),
        lanes.filter (·.node == x.1)⟩
  mem_tapes : ∀ A, A ∈ tapes ↔ ∃ x ∈ t.tapes, (passed.find? (·.stream == x.1)).isSome = true ∧
    A = ⟨x.1, nodeType cx x.1, streamSlots (nodeType cx x.1) x, []⟩
  unmet : unmet inputs streams = none
  unbound : unbound streams = none
  loose : loose (inputs ++ streams) = none
  typed : ∀ T ∈ tapes, ∀ R ∈ inputs ++ streams ++ tapes, mistyped T R = none

/-- Where `bindings` accepts, no two holders take one channel below `2 ^ 64` with
one row of their followers, and the readers of the circuit's body pass its checks. -/
theorem bindings_ok {cx : Context} {passed : List PassedStream} {lanes : List Lane}
    (h : bindings cx passed lanes = .ok ()) :
    (lanes.filterMap fun L =>
      if L.role == .holder && L.z.first < 2 ^ 64 then some (L.z.first * 2 ^ 64 + L.y.first)
      else none).Nodup ∧
    ∀ t, cx.graph.tables[0]? = some t → Nonempty (Readers cx passed lanes t) := by
  unfold bindings at h
  obtain ⟨⟨⟩, hmarks, h⟩ := bind_ok.mp h
  rw [require_ok, noRepeats_iff] at hmarks
  refine ⟨hmarks, fun t ht => ?_⟩
  clear hmarks
  simp -zeta only [List.head?_eq_getElem?, ht] at h
  extract_lets typeOf passing streams tapes inputs unfilled jp2 jp1 at h
  split at h
  · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
  · rename_i h1
    dsimp -zeta only [jp1] at h
    split at h
    · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
    · rename_i h2
      dsimp -zeta only [jp2] at h
      obtain ⟨u, h3⟩ : ∃ u, unfilled = u := ⟨_, rfl⟩
      rw [h3] at h
      cases u with
      | some w => simp [throw, throwThe, MonadExceptOf.throw] at h
      | none =>
        clear h jp1 jp2
        rw [Option.orElse_eq_none] at h1
        refine ⟨⟨inputs, streams, tapes, ?_, ?_, ?_, fun A => ?_, h1.1, h1.2, h2,
          fun T hT R hR => ?_⟩⟩
        · refine mem_inputReaders (g := fun node k slot => ⟨k, node.ty,
            (tapeSlots node.ty slot).map fun s => ⟨s, 1, 1⟩, lanes.filter (·.node == k)⟩)
            (fun node k slot hop => ?_) fun node k hop => ?_
          · simp only [hop]
          · split
            · rename_i slot hs
              exact absurd hs (hop slot)
            · rfl
        · refine pairwise_inputReaders fun node k A hA => ?_
          split at hA
          · rw [Option.some.injEq] at hA
            rw [← hA]
          · cases hA
        · refine mem_streamReaders (passing := passing)
            (S := fun x => ⟨x.1, nodeType cx x.1, streamSlots (nodeType cx x.1) x,
              lanes.filter (·.node == x.1)⟩)
            (R := fun x r => ⟨x.1, nodeType cx x.1, streamSlots (nodeType cx x.1)
              (x.1, ⟨0, (tapeSlot x.2 r.1.first).toNat, x.2.stride * r.1.step, r.1.count⟩),
              lanes.filter (·.node == x.1)⟩) (fun x hp => ?_) fun x H hp => ?_
          · simp only [hp]
            rfl
          · simp only [hp]
            exact List.map_congr_left fun r _ => by
              obtain ⟨P, a, b⟩ := r
              rfl
        · simp only [tapes, List.mem_filterMap, Option.map_eq_some_iff]
          refine exists_congr fun x => and_congr_right fun _ => ?_
          constructor
          · rintro ⟨H, hH, rfl⟩
            exact ⟨Option.isSome_iff_exists.mpr ⟨H, hH⟩, rfl⟩
          · rintro ⟨hH, rfl⟩
            obtain ⟨H, hH⟩ := Option.isSome_iff_exists.mp hH
            exact ⟨H, hH, rfl⟩
        · have h3' : unfilled = none := h3
          simp only [unfilled, List.findSome?_eq_none_iff, Option.map_eq_none_iff] at h3'
          exact h3' T hT R hR

/-- Two readers, among ones apart from each other, that both read a slot
as the first slot of an element are one reader or are bound there. -/
theorem bound_of_pairwise {rs : List TapeReader} (h : rs.Pairwise Apart) {A B : TapeReader}
    (hA : A ∈ rs) (hB : B ∈ rs) {s : ℕ} (ha : A.low s) (hb : B.low s) :
    A = B ∨ BoundAt s A B := by
  rcases pairwise_trichotomy h hA hB with rfl | hab | hba
  · exact .inl rfl
  · exact .inr ((hab s).1 ha hb)
  · exact .inr ((hba s).1 hb ha).symm

/-- No three readers are bound on one slot two by two, a lane taking one of two roles. -/
theorem bound_three {s : ℕ} {X Y Z : TapeReader} (hxy : BoundAt s X Y) (hxz : BoundAt s X Z)
    (hyz : BoundAt s Y Z) : False := by
  obtain ⟨-, a, b, ha, hb, hab, -⟩ := hxy
  obtain ⟨-, a', c, ha', hc, hac, -⟩ := hxz
  obtain ⟨-, b', c', hb', hc', hbc, -⟩ := hyz
  rw [ha, List.cons.injEq] at ha'
  rw [hb, List.cons.injEq] at hb'
  rw [hc, List.cons.injEq] at hc'
  obtain ⟨rfl, -⟩ := ha'
  obtain ⟨rfl, -⟩ := hb'
  obtain ⟨rfl, -⟩ := hc'
  cases hra : a.role <;> cases hrb : b.role <;> cases hrc : c.role <;> simp_all

/-- Counting the pairs a relation holds of, an element of one list with an element
of another, gives one sum whether taken over the first list or over the second. -/
theorem sum_countP_comm {α β : Type} (p : α → β → Bool) (m : List β) :
    ∀ l : List α, (l.map fun a => m.countP (p a)).sum =
      (m.map fun b => l.countP fun a => p a b).sum
  | [] => by simp
  | a :: l => by
    have hone : ∀ m : List β, m.countP (p a) = (m.map fun b => if p a b then 1 else 0).sum := by
      intro m
      induction m with
      | nil => rfl
      | cons b m ih =>
        rw [List.countP_cons, List.map_cons, List.sum_cons, ih]
        omega
    rw [List.map_cons, List.sum_cons, sum_countP_comm p m l, hone m, ← List.sum_map_add]
    congr 1
    apply List.map_congr_left
    intro b _
    rw [List.countP_cons]
    omega

/-- List no two of whose elements satisfy a predicate holds at most one that does. -/
theorem countP_le_one {α : Type} {p : α → Bool} : ∀ {l : List α},
    l.Pairwise (fun a b => ¬(p a = true ∧ p b = true)) → l.countP p ≤ 1
  | [], _ => by simp
  | a :: l, h => by
    obtain ⟨ha, hl⟩ := List.pairwise_cons.mp h
    rw [List.countP_cons]
    by_cases hp : p a = true
    · have : l.countP p = 0 := List.countP_eq_zero.mpr fun b hb hpb => ha b hb ⟨hp, hpb⟩
      simp [hp, this]
    · have := countP_le_one hl
      simpa [hp] using this

/-- Sum over a list of numbers at most one is at most the list's
length, and each number is one where it is the length. -/
theorem sum_le_one {α : Type} {c : α → ℕ} : ∀ {D : List α}, (∀ s ∈ D, c s ≤ 1) →
    (D.map c).sum ≤ D.length ∧ ((D.map c).sum = D.length → ∀ s ∈ D, c s = 1)
  | [], _ => ⟨by simp, fun _ s hs => by cases hs⟩
  | a :: D, h => by
    obtain ⟨h1, h2⟩ := sum_le_one (c := c) fun s hs => h s (List.mem_cons_of_mem _ hs)
    have ha := h a List.mem_cons_self
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    refine ⟨by omega, fun heq s hs => ?_⟩
    rcases List.mem_cons.mp hs with rfl | hs'
    · omega
    · exact h2 (by omega) s hs'

/-- Sum over one list of sums over a second is the sum over the pairs of the two. -/
theorem sum_map_sum_map {α β : Type} (g : α → β → ℕ) (m : List β) : ∀ l : List α,
    (l.map fun a => (m.map (g a)).sum).sum =
      ((l.flatMap fun a => m.map fun b => (a, b)).map fun x => g x.1 x.2).sum
  | [] => rfl
  | a :: l => by
    rw [List.map_cons, List.sum_cons, List.flatMap_cons, List.map_append, List.sum_append,
      List.map_map, sum_map_sum_map g m l]
    rfl

/-- Whether readers `P` and `A` of different nodes
both read slot `s` as the first slot of an element. -/
def meets (P A : TapeReader) (s : ℕ) : Bool :=
  !(A.node == P.node) &&
    (A.shared P).any fun I => decide (s ∈ List.range' I.first I.count I.step)

theorem meets_iff {P A : TapeReader} {s : ℕ} :
    meets P A s = true ↔ A.node ≠ P.node ∧ A.low s ∧ P.low s := by
  unfold meets
  rw [Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne, Option.any_eq_true]
  refine and_congr_right fun _ => ?_
  rw [← shared_mem]
  exact exists_congr fun I => and_congr_right fun _ => decide_eq_true_iff

/-- Where readers `rs` are apart from each other and `loose` finds none of their lanes,
follower lane `f` of reader `B` among them emits on as many slots as it has emits, on
each once. A reader of `B`'s node and a reader of another node both read each of those
slots as the first slot of an element, and the two readers are bound on that slot. -/
theorem loose_cover {rs : List TapeReader} (hap : rs.Pairwise Apart) (h : loose rs = none)
    {B : TapeReader} (hB : B ∈ rs) {f : Lane} (hf : f ∈ B.lanes) (hr : f.role = .follower) :
    (List.range' f.emits.first f.emits.count f.emits.step).Nodup ∧ f.emits.count = f.count ∧
    ∀ s ∈ List.range' f.emits.first f.emits.count f.emits.step,
      ∃ P ∈ rs, ∃ A ∈ rs, P.node = B.node ∧ A.node ≠ B.node ∧ P.low s ∧ A.low s ∧
        BoundAt s P A := by
  simp only [loose, List.findSome?_eq_none_iff] at h
  have hmet := h B hB f hf
  simp only [hr, beq_self_eq_true, Bool.true_and, ite_eq_right_iff, reduceCtorEq, imp_false,
    bne_iff_ne, ne_eq, not_not] at hmet
  obtain ⟨D, hDdef⟩ :
    ∃ D, D = (List.range' f.emits.first f.emits.count f.emits.step).dedup := ⟨_, rfl⟩
  have hnd : D.Nodup := hDdef ▸ List.nodup_dedup _
  have hD : ∀ s, s ∈ D ↔ s ∈ List.range' f.emits.first f.emits.count f.emits.step :=
    fun s => by rw [hDdef, List.mem_dedup]
  have hcred : ∀ P, credited rs P f = (rs.map fun A => D.countP (meets P A)).sum := by
    intro P
    unfold credited
    congr 1
    apply List.map_congr_left
    intro A _
    unfold meets
    by_cases hn : A.node == P.node
    · simp [hn]
    · cases hI : A.shared P with
      | none => simp [hn]
      | some I =>
        simp only [hn, Bool.false_eq_true, ↓reduceIte, Option.map_some, Option.getD_some,
          Bool.not_false, Option.any_some, Bool.true_and]
        exact inter_count hnd hD
  have hsum : ((rs.filter (·.node == B.node)).map fun P => credited rs P f).sum =
      (D.map fun s => ((rs.filter (·.node == B.node)).flatMap fun P =>
        rs.map fun A => (P, A)).countP fun x => meets x.1 x.2 s).sum := by
    rw [← sum_countP_comm (fun (x : TapeReader × TapeReader) s => meets x.1 x.2 s),
      ← sum_map_sum_map (fun P A => D.countP (meets P A))]
    congr 1
    exact List.map_congr_left fun P _ => hcred P
  have hone : ∀ s ∈ D, (((rs.filter (·.node == B.node)).flatMap fun P =>
      rs.map fun A => (P, A)).countP fun x => meets x.1 x.2 s) ≤ 1 := by
    intro s _
    apply countP_le_one
    rw [List.pairwise_flatMap]
    refine ⟨fun P hP => ?_, ?_⟩
    · rw [List.pairwise_map]
      refine hap.imp_of_mem fun {A A'} hA hA' hapart => ?_
      rintro ⟨h1, h2⟩
      obtain ⟨hn, ha, hp⟩ := meets_iff.mp h1
      obtain ⟨hn', ha', -⟩ := meets_iff.mp h2
      have hPr := (List.mem_filter.mp hP).1
      have b1 := (bound_of_pairwise hap hPr hA hp ha).resolve_left fun e => hn (e ▸ rfl)
      have b2 := (bound_of_pairwise hap hPr hA' hp ha').resolve_left fun e => hn' (e ▸ rfl)
      exact bound_three b1 b2 ((hapart s).1 ha ha')
    · refine (hap.sublist List.filter_sublist).imp_of_mem fun {P P'} hP hP' hapart => ?_
      intro x hx y hy
      obtain ⟨A, hA, rfl⟩ := List.mem_map.mp hx
      obtain ⟨A', hA', rfl⟩ := List.mem_map.mp hy
      rintro ⟨h1, h2⟩
      obtain ⟨hn, ha, hp⟩ := meets_iff.mp h1
      obtain ⟨-, -, hp'⟩ := meets_iff.mp h2
      obtain ⟨hPr, hPn⟩ := List.mem_filter.mp hP
      obtain ⟨hPr', hPn'⟩ := List.mem_filter.mp hP'
      rw [beq_iff_eq] at hPn hPn'
      have b1 := (bound_of_pairwise hap hPr hA hp ha).resolve_left fun e => hn (e ▸ rfl)
      have b2 := (bound_of_pairwise hap hPr' hA hp' ha).resolve_left
        fun e => hn (by rw [← e, hPn', hPn])
      exact bound_three ((hapart s).1 hp hp') b1 b2
  obtain ⟨hle, heq⟩ := sum_le_one hone
  have hsub : D.Sublist (List.range' f.emits.first f.emits.count f.emits.step) :=
    hDdef ▸ List.dedup_sublist _
  have hlen := hsub.length_le
  rw [List.length_range'] at hlen
  have hec : f.emits.count ≤ f.count := by
    unfold Lane.emits slotProgression
    split
    · exact Nat.le_refl _
    · exact Nat.min_le_left _ _
  rw [hsum] at hmet
  have hDlen : D.length = f.emits.count := by omega
  have hDeq : D = List.range' f.emits.first f.emits.count f.emits.step :=
    hsub.eq_of_length (by rw [hDlen, List.length_range'])
  refine ⟨hDeq ▸ hnd, by omega, fun s hs => ?_⟩
  have hs' : s ∈ D := (hD s).mpr hs
  have hc := heq (by omega) s hs'
  obtain ⟨x, hx, hm⟩ := List.countP_pos_iff.mp (by omega :
    0 < ((rs.filter (·.node == B.node)).flatMap fun P =>
      rs.map fun A => (P, A)).countP fun x => meets x.1 x.2 s)
  obtain ⟨P, hP, hx⟩ := List.mem_flatMap.mp hx
  obtain ⟨A, hA, rfl⟩ := List.mem_map.mp hx
  obtain ⟨hn, ha, hp⟩ := meets_iff.mp hm
  obtain ⟨hPr, hPn⟩ := List.mem_filter.mp hP
  rw [beq_iff_eq] at hPn
  exact ⟨P, hPr, A, hA, hPn, fun e => hn (e.trans hPn.symm), hp, ha,
    (bound_of_pairwise hap hPr hA hp ha).resolve_left fun e => hn (e ▸ rfl)⟩

/-- Readers of the circuit's body are apart from each other where its inputs are. -/
theorem Readers.pairwise {cx : Context} {passed : List PassedStream} {lanes : List Lane}
    {t : Graph.Table} (R : Readers cx passed lanes t) (hin : R.inputs.Pairwise Apart) :
    (R.inputs ++ R.streams).Pairwise Apart :=
  List.pairwise_append.mpr ⟨hin, unbound_none R.unbound, unmet_none R.unmet⟩

/-- Slot that an input's reader reads as the first slot of its element is the input's slot. -/
theorem low_input {n : ℕ} {ty : Graph.Scalar} {slot : ℕ} {L : List Lane} {s : ℕ} :
    (⟨n, ty, (tapeSlots ty slot).map fun s => ⟨s, 1, 1⟩, L⟩ : TapeReader).low s ↔ s = slot := by
  unfold TapeReader.low tapeSlots
  split <;> simp

/-- Slot that an input's reader reads as a second half is the one after a `gf256` input's slot. -/
theorem high_input {n : ℕ} {ty : Graph.Scalar} {slot : ℕ} {L : List Lane} {s : ℕ} :
    (⟨n, ty, (tapeSlots ty slot).map fun s => ⟨s, 1, 1⟩, L⟩ : TapeReader).high s ↔
      ty = .field .gf256 ∧ s = slot + 1 := by
  unfold TapeReader.high tapeSlots
  split <;> simp_all

/-- Slots that a stream's reader reads as the first slot
of an element are the slots of its tape's elements. -/
theorem low_stream {n : ℕ} {ty : Graph.Scalar} {x : ℕ × Graph.Tape} {L : List Lane} {s : ℕ} :
    (⟨n, ty, streamSlots ty x, L⟩ : TapeReader).low s ↔
      ∃ j, j < x.2.count ∧ (s : ℤ) = (x.2.base : ℤ) + x.2.stride * j := by
  rw [← mem_slotProgression]
  unfold TapeReader.low streamSlots
  split <;> simp

/-- Slots that a stream's reader reads as second halves are those
after the slots of its `gf256` elements that lie on the tape. -/
theorem high_stream {n : ℕ} {ty : Graph.Scalar} {x : ℕ × Graph.Tape} {L : List Lane} {s : ℕ} :
    (⟨n, ty, streamSlots ty x, L⟩ : TapeReader).high s ↔
      ty = .field .gf256 ∧ ∃ j, j < x.2.count ∧ 0 ≤ (x.2.base : ℤ) + x.2.stride * j ∧
        (s : ℤ) = (x.2.base : ℤ) + x.2.stride * j + 1 := by
  unfold TapeReader.high streamSlots
  split
  · simp only [List.drop_succ_cons, List.drop_zero, List.mem_singleton, exists_eq_left,
      true_and, List.mem_range']
    constructor
    · rintro ⟨i, hi, rfl⟩
      obtain ⟨j, hj, he⟩ := (mem_slotProgression x.2 _).mp
        (List.mem_range'.mpr ⟨i, hi, rfl⟩)
      refine ⟨j, hj, ?_, ?_⟩
      · rw [← he]
        exact Int.natCast_nonneg _
      · push_cast at he ⊢
        omega
    · rintro ⟨j, hj, h0, he⟩
      have hs : 0 < s := by omega
      obtain ⟨i, hi, hsi⟩ := List.mem_range'.mp ((mem_slotProgression x.2 (s - 1)).mpr
        ⟨j, hj, by omega⟩)
      exact ⟨i, hi, by omega⟩
  · rename_i hty
    simp only [List.drop_succ_cons, List.drop_nil, List.not_mem_nil, false_and, exists_false,
      false_iff, not_and]
    intro h
    exact absurd h (by simpa using hty)

theorem flatMap_nodup_index {α β : Type} {f : α → List β} {l : List α}
    (h : (l.flatMap f).Nodup) {i j : ℕ} (hi : i < l.length) (hj : j < l.length) {b : β}
    (hbi : b ∈ f l[i]) (hbj : b ∈ f l[j]) : i = j := by
  rw [List.nodup_flatMap] at h
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · exact List.pairwise_iff_getElem.mp h.2 i j hi hj hlt hbi hbj
  · exact List.pairwise_iff_getElem.mp h.2 j i hj hi hgt hbj hbi

/-- Where `tape` accepts, two inputs of the table that take one tape slot are one input. -/
theorem tape_inputs {env : Env} (h : tape env = .ok ()) {k k' : ℕ} {node node' : Graph.Node}
    {slot slot' v : ℕ} (hk : env.table.nodes[k]? = some node)
    (hk' : env.table.nodes[k']? = some node') (hop : node.op = .input slot)
    (hop' : node'.op = .input slot') (hv : v ∈ tapeSlots node.ty slot)
    (hv' : v ∈ tapeSlots node'.ty slot') : k = k' := by
  unfold tape at h
  simp only at h
  obtain ⟨⟨⟩, h, -⟩ := bind_ok.mp h
  rw [require_ok, Option.isNone_iff_eq_none, Option.map_eq_none_iff] at h
  have hnd := nodup_of_mergeSort h
  obtain ⟨hlt, rfl⟩ := List.getElem?_eq_some_iff.mp hk
  obtain ⟨hlt', rfl⟩ := List.getElem?_eq_some_iff.mp hk'
  refine flatMap_nodup_index hnd hlt hlt' (b := v) ?_ ?_
  · simp only [hop]
    exact hv
  · simp only [hop']
    exact hv'

/-- Where `tape` accepts, a stream that reads the tape on two iterations moves between them. -/
theorem tape_moves {env : Env} (h : tape env = .ok ()) {x : ℕ × Graph.Tape}
    (hx : x ∈ env.table.tapes) (hc : 1 < x.2.count) : x.2.stride ≠ 0 := by
  unfold tape at h
  simp only at h
  obtain ⟨⟨⟩, -, h⟩ := bind_ok.mp h
  obtain ⟨⟨⟩, h, -⟩ := bind_ok.mp h
  rw [require_ok, Option.isNone_iff_eq_none, List.find?_eq_none] at h
  intro h0
  have hmem : slotProgression x.2 ∈ (env.table.tapes.map fun x =>
      streamSlots (((env.nodes[x.1 - env.base.nodes]?).map (·.ty)).getD (.int 0)) x).flatten := by
    refine List.mem_flatten.mpr ⟨_, List.mem_map.mpr ⟨x, hx, rfl⟩, ?_⟩
    unfold streamSlots
    split <;> simp
  have := h _ hmem
  simp [slotProgression, h0, hc] at this

/-- Where `tape` accepts, no slot is the first half of one
`gf256` element of a stream and the second half of another. -/
theorem tape_uncrossed {env : Env} (h : tape env = .ok ()) {x : ℕ × Graph.Tape}
    (hx : x ∈ env.table.tapes)
    (hty : ((env.nodes[x.1 - env.base.nodes]?).map (·.ty)).getD (.int 0) = .field .gf256) :
    (slotProgression x.2).inter ⟨(slotProgression x.2).first + 1, (slotProgression x.2).step,
      (slotProgression x.2).count⟩ = none := by
  unfold tape at h
  simp only at h
  obtain ⟨⟨⟩, -, h⟩ := bind_ok.mp h
  obtain ⟨⟨⟩, -, h⟩ := bind_ok.mp h
  obtain ⟨⟨⟩, h, -⟩ := bind_ok.mp h
  rw [require_ok, Option.isNone_iff_eq_none, List.findSome?_eq_none_iff] at h
  have := h _ (List.mem_map.mpr ⟨x, hx, rfl⟩)
  rw [hty] at this
  simpa [streamSlots] using this

theorem eq_of_mem_le_one {α : Type} {l : List α} (h : l.length ≤ 1) {a b : α} (ha : a ∈ l)
    (hb : b ∈ l) : a = b := by
  match l, h with
  | [], _ => exact absurd ha List.not_mem_nil
  | [x], _ =>
    rw [List.mem_singleton] at ha hb
    rw [ha, hb]

/-- Where `tape` accepts, an input C commits nowhere is an element of one stream row at most. -/
theorem tape_once {env : Env} (h : tape env = .ok ()) {m : ℕ}
    (hm : m ∈ inputsBySlot env.table env.base.nodes)
    (hfree : faceOf env (m - env.base.nodes) = none) {s s' j j' : ℕ}
    (hs : (env.table.nodes[s]?).map (·.op) = some .stream)
    (ht : env.table.tapes.find? (·.1 == env.base.nodes + s) = none)
    (hj : (env.table.nodes[s]?).bind (·.args[j]?) = some (.node m))
    (hs' : (env.table.nodes[s']?).map (·.op) = some .stream)
    (ht' : env.table.tapes.find? (·.1 == env.base.nodes + s') = none)
    (hj' : (env.table.nodes[s']?).bind (·.args[j']?) = some (.node m)) :
    s = s' ∧ j = j' := by
  unfold tape at h
  simp only at h
  obtain ⟨⟨⟩, -, h⟩ := bind_ok.mp h
  obtain ⟨⟨⟩, -, h⟩ := bind_ok.mp h
  obtain ⟨⟨⟩, -, h⟩ := bind_ok.mp h
  obtain ⟨⟨⟩, -, h⟩ := bind_ok.mp h
  rw [require_ok, List.all_eq_true] at h
  have hlen := h m hm
  rw [hfree] at hlen
  simp only [Option.isSome_none, Bool.false_or, decide_eq_true_eq] at hlen
  have hmem : ∀ s j, (env.table.nodes[s]?).map (·.op) = some .stream →
      env.table.tapes.find? (·.1 == env.base.nodes + s) = none →
      (env.table.nodes[s]?).bind (·.args[j]?) = some (.node m) →
      (s, j) ∈ env.table.nodes.zipIdx.flatMap fun (node, s) =>
        if node.op matches .stream && !env.table.tapes.any (·.1 == env.base.nodes + s) then
          (node.args.zipIdx.filter (isNode m ·.1)).map fun (_, j) => (s, j)
        else [] := by
    intro s j hs ht hj
    have ht : env.table.tapes.any (·.1 == env.base.nodes + s) = false := by
      rw [List.any_eq_false]
      exact fun x hx hxe => List.find?_eq_none.mp ht x hx hxe
    cases hn : env.table.nodes[s]? with
    | none => rw [hn] at hs; cases hs
    | some node =>
      rw [hn, Option.map_some, Option.some.injEq] at hs
      rw [hn, Option.bind_some] at hj
      refine List.mem_flatMap.mpr ⟨(node, s), List.mem_zipIdx_iff_getElem?.mpr (by simpa using hn),
        ?_⟩
      simp only [hs, ht, Bool.not_false, Bool.and_true, ↓reduceIte, List.mem_map, List.mem_filter,
        Prod.mk.injEq]
      exact ⟨(.node m, j), ⟨List.mem_zipIdx_iff_getElem?.mpr (by simpa using hj),
        by simp [isNode]⟩, by simp⟩
  have heq := eq_of_mem_le_one hlen (hmem s j hs ht hj) (hmem s' j' hs' ht' hj')
  rw [Prod.mk.injEq] at heq
  exact heq

/-- Tape whose slot progression counts all its elements reads a slot of the tape on each. -/
theorem slotProgression_full {t : Graph.Tape} (h : (slotProgression t).count = t.count) {j : ℕ}
    (hj : j < t.count) : 0 ≤ (t.base : ℤ) + t.stride * j := by
  unfold slotProgression at h
  by_cases h0 : 0 ≤ t.stride
  · positivity
  · simp only [h0, ↓reduceIte] at h
    have hneg : t.stride < 0 := by omega
    obtain ⟨a, ha⟩ : ∃ a : ℕ, t.stride = -(a : ℤ) :=
      ⟨t.stride.natAbs, by rw [Int.natCast_natAbs, abs_of_neg hneg, neg_neg]⟩
    have hapos : 0 < a := by omega
    have habs : t.stride.natAbs = a := by rw [ha, Int.natAbs_neg, Int.natAbs_natCast]
    rw [habs] at h
    have hle : j ≤ t.base / a := by omega
    have : a * j ≤ t.base := (Nat.mul_le_mul_left a hle).trans (Nat.mul_div_le t.base a)
    rw [ha]
    have hc : ((a * j : ℕ) : ℤ) ≤ (t.base : ℤ) := by exact_mod_cast this
    push_cast at hc
    linarith

/-- Lane reads a slot it emits on in emit `emitOf`, one of its emits. -/
theorem emitOf_mem {L : Lane} {s : ℕ}
    (hs : s ∈ List.range' L.emits.first L.emits.count L.emits.step) :
    L.emitOf s < L.count ∧ (s : ℤ) = (L.slot : ℤ) + L.stride * (L.emitOf s : ℕ) := by
  obtain ⟨t, ht, he⟩ := (mem_emits L s).mp hs
  by_cases h0 : L.stride = 0
  · have hz : L.emitOf s = 0 := by simp [Lane.emitOf, h0]
    rw [hz, h0]
    rw [h0] at he
    exact ⟨by omega, by simpa using he⟩
  · rw [emitOf_eq he (.inl h0)]
    exact ⟨ht, he⟩

/-- Stream's reader whose `gf256` halves `tape` keeps apart reads no slot
as the first half of one element and the second half of another. -/
theorem stream_uncrossed {n : ℕ} {ty : Graph.Scalar} {x : ℕ × Graph.Tape} {L : List Lane}
    (h : ty = .field .gf256 → (slotProgression x.2).inter ⟨(slotProgression x.2).first + 1,
      (slotProgression x.2).step, (slotProgression x.2).count⟩ = none) {s : ℕ}
    (hh : (⟨n, ty, streamSlots ty x, L⟩ : TapeReader).high s)
    (hl : (⟨n, ty, streamSlots ty x, L⟩ : TapeReader).low s) : False := by
  unfold TapeReader.high TapeReader.low streamSlots at *
  split at hh
  · simp only [List.drop_succ_cons, List.drop_zero, List.mem_singleton, exists_eq_left] at hh
    simp only [List.head?_cons, Option.some.injEq, exists_eq_left'] at hl
    obtain ⟨I, hI, -⟩ := (mem_inter (Q := slotProgression x.2)
      (R := ⟨(slotProgression x.2).first + 1, (slotProgression x.2).step,
        (slotProgression x.2).count⟩)).mpr ⟨hl, hh⟩
    rw [h rfl] at hI
    cases hI
  · simp at hh

/-- Input's reader reads no slot as both halves of its element. -/
theorem input_uncrossed {n : ℕ} {ty : Graph.Scalar} {slot : ℕ} {L : List Lane} {s : ℕ}
    (hh : (⟨n, ty, (tapeSlots ty slot).map fun s => ⟨s, 1, 1⟩, L⟩ : TapeReader).high s)
    (hl : (⟨n, ty, (tapeSlots ty slot).map fun s => ⟨s, 1, 1⟩, L⟩ : TapeReader).low s) :
    False := by
  have h1 := (high_input.mp hh).2
  have h2 := low_input.mp hl
  omega

/-- Inputs of the circuit's body are apart from each other where no two take one tape slot. -/
theorem Readers.inputs_apart {cx : Context} {passed : List PassedStream} {lanes : List Lane}
    {t : Graph.Table} (R : Readers cx passed lanes t)
    (hin : ∀ (k k' : ℕ) (node node' : Graph.Node) (slot slot' v : ℕ),
      t.nodes[k]? = some node → t.nodes[k']? = some node' →
      node.op = .input slot → node'.op = .input slot' → v ∈ tapeSlots node.ty slot →
      v ∈ tapeSlots node'.ty slot' → k = k') : R.inputs.Pairwise Apart := by
  have hmem : ∀ A ∈ R.inputs, ∀ B ∈ R.inputs, A.node ≠ B.node → Apart A B := by
    intro A hA B hB hne s
    obtain ⟨k, node, slot, hk, hop, rfl⟩ := (R.mem_inputs A).mp hA
    obtain ⟨k', node', slot', hk', hop', rfl⟩ := (R.mem_inputs B).mp hB
    have hkk : k ≠ k' := fun e => hne (by rw [e])
    refine ⟨fun ha hb => ?_, fun ha hb => ?_, fun hb ha => ?_⟩
    · rw [low_input] at ha hb
      exact absurd (hin k k' node node' slot slot' s hk hk' hop hop'
        (by rw [ha]; unfold tapeSlots; split <;> simp)
        (by rw [hb]; unfold tapeSlots; split <;> simp)) hkk
    · rw [high_input] at ha
      rw [low_input] at hb
      exact absurd (hin k k' node node' slot slot' s hk hk' hop hop'
        (by rw [ha.2, ha.1]; simp [tapeSlots])
        (by rw [hb]; unfold tapeSlots; split <;> simp)) hkk
    · rw [high_input] at hb
      rw [low_input] at ha
      exact absurd (hin k k' node node' slot slot' s hk hk' hop hop'
        (by rw [ha]; unfold tapeSlots; split <;> simp)
        (by rw [hb.2, hb.1]; simp [tapeSlots])) hkk
  exact R.apart.imp_of_mem fun hA hB hne => hmem _ hA _ hB hne

/-- Lanes of a reader of the circuit's body are the lanes that name its node. -/
theorem Readers.lanes_eq {cx : Context} {passed : List PassedStream} {lanes : List Lane}
    {t : Graph.Table} (R : Readers cx passed lanes t) {A : TapeReader}
    (hA : A ∈ R.inputs ++ R.streams) : A.lanes = lanes.filter (·.node == A.node) := by
  rcases List.mem_append.mp hA with hA | hA
  · obtain ⟨k, node, slot, -, -, rfl⟩ := (R.mem_inputs A).mp hA
    rfl
  · obtain ⟨x, -, ⟨-, rfl⟩ | ⟨H, -, r, -, rfl⟩⟩ := (R.mem_streams A).mp hA <;> rfl

/-- No reader of the circuit's body reads as a second half a slot that a reader reads as the first
slot of an element, given that this holds of the reader itself where it is an input or a stream. -/
theorem Readers.uncrossed {cx : Context} {passed : List PassedStream} {lanes : List Lane}
    {t : Graph.Table} (R : Readers cx passed lanes t)
    (hap : (R.inputs ++ R.streams).Pairwise Apart) {A B : TapeReader}
    (hA : A ∈ R.inputs ++ R.streams ++ R.tapes) (hB : B ∈ R.inputs ++ R.streams ++ R.tapes)
    {s : ℕ} (hself : A ∈ R.inputs ++ R.streams → A.high s → A.low s → False) (ha : A.high s)
    (hb : B.low s) : False := by
  rcases List.mem_append.mp hA with hA' | hA'
  · rcases List.mem_append.mp hB with hB' | hB'
    · rcases pairwise_trichotomy hap hA' hB' with rfl | hab | hba
      · exact hself hA' ha hb
      · exact (hab s).2.1 ha hb
      · exact (hba s).2.2 ha hb
    · exact (mistyped_none (R.typed B hB' A hA) s).2.2 ha hb
  · exact (mistyped_none (R.typed A hA' B hB) s).2.1 ha hb

/-- Readers of the circuit's body that read one slot
as the first slot of an element read it as one type. -/
theorem Readers.one_type {cx : Context} {passed : List PassedStream} {lanes : List Lane}
    {t : Graph.Table} (R : Readers cx passed lanes t)
    (hap : (R.inputs ++ R.streams).Pairwise Apart) {A B : TapeReader}
    (hA : A ∈ R.inputs ++ R.streams ++ R.tapes) (hB : B ∈ R.inputs ++ R.streams ++ R.tapes)
    {s : ℕ} (ha : A.low s) (hb : B.low s) : A.ty = B.ty := by
  rcases List.mem_append.mp hA with hA' | hA'
  · rcases List.mem_append.mp hB with hB' | hB'
    · rcases bound_of_pairwise hap hA' hB' ha hb with rfl | hbound
      · rfl
      · exact hbound.1
    · exact ((mistyped_none (R.typed B hB' A hA) s).1 hb ha).symm
  · exact (mistyped_none (R.typed A hA' B hB) s).1 ha hb

/-- Reader of a `gf256` that reads a slot as the first slot
of an element reads the next slot as its second half. -/
theorem Readers.high_next {cx : Context} {passed : List PassedStream} {lanes : List Lane}
    {t : Graph.Table} (R : Readers cx passed lanes t) {A : TapeReader}
    (hA : A ∈ R.inputs ++ R.streams ++ R.tapes) {s : ℕ} (hl : A.low s)
    (hty : A.ty = .field .gf256) : A.high (s + 1) := by
  have key : ∀ (n : ℕ) (ty : Graph.Scalar) (x : ℕ × Graph.Tape) (L : List Lane),
      (⟨n, ty, streamSlots ty x, L⟩ : TapeReader).low s → ty = .field .gf256 →
      (⟨n, ty, streamSlots ty x, L⟩ : TapeReader).high (s + 1) := by
    intro n ty x L hl hty
    obtain ⟨j, hj, hpj⟩ := low_stream.mp hl
    exact high_stream.mpr ⟨hty, j, hj, by omega, by omega⟩
  rcases List.mem_append.mp hA with hA' | hA'
  · rcases List.mem_append.mp hA' with hi | hs
    · obtain ⟨k, node, slot, -, -, rfl⟩ := (R.mem_inputs A).mp hi
      obtain rfl := low_input.mp hl
      exact high_input.mpr ⟨hty, rfl⟩
    · obtain ⟨x, -, ⟨-, rfl⟩ | ⟨_, -, _, -, rfl⟩⟩ := (R.mem_streams A).mp hs
      · exact key _ _ _ _ hl hty
      · exact key _ _ _ _ hl hty
  · obtain ⟨x, -, -, rfl⟩ := (R.mem_tapes A).mp hA'
    exact key _ _ _ _ hl hty

/-- Slots that the readers of the circuit's body read
as the first slot of an element lie below one bound. -/
theorem Readers.low_bound {cx : Context} {passed : List PassedStream} {lanes : List Lane}
    {t : Graph.Table} (R : Readers cx passed lanes t) :
    ∃ N, ∀ A ∈ R.inputs ++ R.streams ++ R.tapes, ∀ s, A.low s → s < N := by
  refine ⟨((R.inputs ++ R.streams ++ R.tapes).flatMap fun A =>
    A.slots.flatMap fun P => List.range' P.first P.count P.step).sum + 1, fun A hA s hl => ?_⟩
  obtain ⟨P, hP, hs⟩ := hl
  have hmem : s ∈ (R.inputs ++ R.streams ++ R.tapes).flatMap fun A =>
      A.slots.flatMap fun P => List.range' P.first P.count P.step :=
    List.mem_flatMap.mpr ⟨A, hA, List.mem_flatMap.mpr ⟨P, List.mem_of_mem_head? hP, hs⟩⟩
  have := List.le_sum_of_mem hmem
  omega

end Heka.Sound
