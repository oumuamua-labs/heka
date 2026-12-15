-- SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
-- SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
-- SPDX-License-Identifier: MIT OR Apache-2.0

module

public import Heka.Sound.Accept

/-!
# Ordered buses

A call reaches its callee only through Π's buses, and the proof must know which emit meets which.
On a trace `Sat` holds, an emit of an endpoint on a bus whose endpoints carry ranks meets an emit
of the other side at the same rank, with the same key (`ordered_match`). The bus's balance gives
this. In characteristic two the balance cancels each key, and the rank clock keeps the emits of one
side apart. An emit counts its own key once, every other endpoint of its side never counts it, and
only an emit of the other side at its rank can count it again, which the cancellation demands.

The proof reads each count off the endpoint's selector, which marks its emit rows with one and
every other row with zero (`Marks`, `endpoint_marks`). The shapes an ordered selector is pinned to,
a cadence, segments, a periodic pattern or sparse rows, mark exactly the rows `emitRows` lists,
each once and inside the table (`pinned_marks`). An endpoint therefore counts a key once per emit
row carrying it (`count_marks`). Its key's rank slot reads its clock, ω to its base plus the emit's
place (`rankSlots_slot`, `key_rank`, `rankClock_at`). Below `OMEGA_ORDER` the clock tells ranks
apart (`rank_injective`), and each endpoint's base counts the emits before it on its side
(`ranks_apart`). `Link.lean` turns this match into a call meeting a block of its callee.
-/

@[expose] public section

namespace Heka.Sound

open Statement Hekate Heka.Check

theorem indicatorOffsets_mem {values : List GF256} {j : ℕ} :
    j ∈ indicatorOffsets values ↔ j < values.length ∧ values.getD j 0 = 1 := by
  simp [indicatorOffsets, List.mem_filter, List.mem_range]

theorem indicatorOffsets_nodup (values : List GF256) : (indicatorOffsets values).Nodup :=
  (List.nodup_range).filter _

theorem indicator_getD {values : List GF256} (h : List.Forall Indicator values) (j : ℕ) :
    values.getD j 0 = 0 ∨ values.getD j 0 = 1 := by
  rw [List.forall_iff_forall_mem] at h
  cases hj : values[j]? with
  | none => simp [List.getD_eq_getElem?_getD, hj]
  | some v =>
    simp only [List.getD_eq_getElem?_getD, hj, Option.getD_some]
    exact h v (List.mem_of_getElem? hj)

/-- The rows a cadence marks, block by block of `stride` rows from `origin`. -/
theorem cadence_mem {stride count origin : ℕ} {values : List GF256} (hs : 0 < stride)
    (hl : values.length = stride) {x : ℕ} :
    x ∈ (List.range count).flatMap (fun k =>
        (indicatorOffsets values).map fun j => origin + k * stride + j) ↔
      origin ≤ x ∧ x < origin + stride * count ∧ values.getD ((x - origin) % stride) 0 = 1 := by
  simp only [List.mem_flatMap, List.mem_range, List.mem_map, indicatorOffsets_mem, hl]
  constructor
  · rintro ⟨k, hk, j, ⟨hj, hv⟩, rfl⟩
    have hmod : (origin + k * stride + j - origin) % stride = j := by
      rw [show origin + k * stride + j - origin = j + stride * k by ring_nf; omega,
        Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hj]
    refine ⟨by omega, ?_, by rw [hmod]; exact hv⟩
    have : k * stride + j < stride * count := by
      calc k * stride + j < k * stride + stride := by omega
        _ = (k + 1) * stride := by ring
        _ ≤ count * stride := Nat.mul_le_mul_right _ hk
        _ = stride * count := by ring
    omega
  · rintro ⟨h1, h2, hv⟩
    refine ⟨(x - origin) / stride, ?_, (x - origin) % stride, ⟨Nat.mod_lt _ hs, hv⟩, ?_⟩
    · rw [Nat.div_lt_iff_lt_mul hs]
      calc x - origin < stride * count := by omega
        _ = count * stride := by ring
    · have := Nat.div_add_mod (x - origin) stride
      rw [Nat.mul_comm] at this
      omega

theorem cadence_nodup {stride count origin : ℕ} {values : List GF256} (hs : 0 < stride)
    (hl : values.length = stride) :
    ((List.range count).flatMap (fun k =>
        (indicatorOffsets values).map fun j => origin + k * stride + j)).Nodup := by
  rw [List.nodup_flatMap]
  refine ⟨fun k _ => (indicatorOffsets_nodup values).map (fun a b h => by omega), ?_⟩
  refine List.Pairwise.imp_of_mem (R := fun a b => a ≠ b) (fun {a b} ha hb hab => ?_)
    (List.nodup_range)
  intro x hxa hxb
  simp only [List.mem_map, indicatorOffsets_mem, hl] at hxa hxb
  obtain ⟨j, ⟨hj, -⟩, rfl⟩ := hxa
  obtain ⟨j', ⟨hj', -⟩, he⟩ := hxb
  apply hab
  have h1 : (a * stride + j) / stride = a := by
    rw [Nat.mul_comm, Nat.mul_add_div hs, Nat.div_eq_of_lt hj, Nat.add_zero]
  have h2 : (b * stride + j') / stride = b := by
    rw [Nat.mul_comm, Nat.mul_add_div hs, Nat.div_eq_of_lt hj', Nat.add_zero]
  have : b * stride + j' = a * stride + j := by omega
  rw [← h1, ← h2, this]

/-- A selector marks the rows of `rows` with one and every other row of a table of `2 ^ n` rows
with zero, each row once and inside the table. -/
def Marks (sel : ℕ → GF256) (rows : List ℕ) (n : ℕ) : Prop :=
  (∀ x, x < 2 ^ n → sel x = if x ∈ rows then 1 else 0) ∧ rows.Nodup ∧ ∀ x ∈ rows, x < 2 ^ n

theorem cadence_value {stride count origin : ℕ} {values : List GF256} (hs : 0 < stride)
    (hl : values.length = stride) (hind : List.Forall Indicator values) (x : ℕ) :
    cadenceValueAt x stride count origin values =
      if x ∈ (List.range count).flatMap (fun k =>
          (indicatorOffsets values).map fun j => origin + k * stride + j) then 1 else 0 := by
  unfold cadenceValueAt
  have hs' : ¬ (stride = 0 ∨ values.length ≠ stride) := by omega
  simp only [hs', ↓reduceIte]
  by_cases hmem : x ∈ (List.range count).flatMap (fun k =>
      (indicatorOffsets values).map fun j => origin + k * stride + j)
  · obtain ⟨h1, h2, hv⟩ := (cadence_mem hs hl).mp hmem
    have hout : ¬ (x < origin ∨ origin + stride * count ≤ x) := by omega
    simp only [hmem, hout, ↓reduceIte, hv]
  · simp only [hmem, ↓reduceIte]
    by_cases hin : origin ≤ x ∧ x < origin + stride * count
    · have hout : ¬ (x < origin ∨ origin + stride * count ≤ x) := by omega
      simp only [hout, ↓reduceIte]
      rcases indicator_getD hind ((x - origin) % stride) with h0 | h1
      · exact h0
      · exact absurd ((cadence_mem hs hl).mpr ⟨hin.1, hin.2, h1⟩) hmem
    · have hout : x < origin ∨ origin + stride * count ≤ x := by omega
      simp only [hout, ↓reduceIte]

/-- A cadence of indicator values that fits the table marks the rows its values set in each of
its blocks. -/
theorem cadence_marks {stride count origin n : ℕ} {values : List GF256} (hs : 0 < stride)
    (hl : values.length = stride) (hind : List.Forall Indicator values)
    (hfit : origin + stride * count ≤ 2 ^ n) :
    Marks (fun x => cadenceValueAt x stride count origin values)
      ((List.range count).flatMap fun k =>
        (indicatorOffsets values).map fun j => origin + k * stride + j) n :=
  ⟨fun x _ => cadence_value hs hl hind x, cadence_nodup hs hl, fun x hx => by
    have := (cadence_mem hs hl).mp hx
    omega⟩

/-- `validate_shape`'s power of two, `p &&& (p - 1) = 0`, is two to the log of `p`. -/
theorem two_pow_of_and_pred {p : ℕ} (h0 : p ≠ 0) (h : p &&& (p - 1) = 0) :
    p = 2 ^ p.log2 := by
  have h1 : 2 ^ p.log2 ≤ p := Nat.log2_self_le h0
  have h2 : p < 2 ^ (p.log2 + 1) := Nat.lt_log2_self
  by_contra hne
  have hbit : ∀ x, 2 ^ p.log2 ≤ x → x < 2 ^ (p.log2 + 1) → x.testBit p.log2 = true := by
    intro x hlo hhi
    rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq]
    have : x / 2 ^ p.log2 = 1 := by
      apply Nat.div_eq_of_lt_le
      · omega
      · rw [Nat.pow_succ] at hhi
        omega
    rw [this]
  have hand := Nat.testBit_and p (p - 1) p.log2
  rw [h, hbit p h1 h2, hbit (p - 1) (by omega) (by omega)] at hand
  simp at hand

/-- A periodic pattern of indicator values, its period a power of two the table holds, marks the
rows its values set in each period. -/
theorem periodic_marks {period n : ℕ} {values : List GF256} (h0 : period ≠ 0)
    (hpow : period &&& (period - 1) = 0) (hl : values.length = period) (hle : period ≤ 2 ^ n)
    (hind : List.Forall Indicator values) :
    Marks (fun x => values.getD (x % period) 0)
      ((List.range (2 ^ n / period)).flatMap fun k =>
        (indicatorOffsets values).map fun j => k * period + j) n := by
  obtain ⟨m, rfl⟩ : ∃ m, period = 2 ^ m := ⟨_, two_pow_of_and_pred h0 hpow⟩
  have hmn : m ≤ n := (Nat.pow_le_pow_iff_right (by norm_num)).mp hle
  have hdiv : 2 ^ m * (2 ^ n / 2 ^ m) = 2 ^ n :=
    Nat.mul_div_cancel' (Nat.pow_dvd_pow 2 hmn)
  have hs : 0 < 2 ^ m := Nat.two_pow_pos m
  have hrows : ((List.range (2 ^ n / 2 ^ m)).flatMap fun k =>
      (indicatorOffsets values).map fun j => k * 2 ^ m + j) =
      ((List.range (2 ^ n / 2 ^ m)).flatMap fun k =>
        (indicatorOffsets values).map fun j => 0 + k * 2 ^ m + j) := by
    simp only [Nat.zero_add]
  rw [hrows]
  obtain ⟨-, hnd, hlt⟩ := cadence_marks (origin := 0) (count := 2 ^ n / 2 ^ m) (n := n) hs hl hind
    (by rw [Nat.zero_add, hdiv])
  refine ⟨fun x hx => ?_, hnd, hlt⟩
  rw [← cadence_value hs hl hind x]
  unfold cadenceValueAt
  have hs' : ¬ (2 ^ m = 0 ∨ values.length ≠ 2 ^ m) := by omega
  have hout : ¬ (x < 0 ∨ 0 + 2 ^ m * (2 ^ n / 2 ^ m) ≤ x) := by omega
  simp only [hs', hout, ↓reduceIte, Nat.sub_zero]

theorem insertRow_perm (r : ℕ) : ∀ (l : List ℕ), (insertRow r l).Perm (r :: l)
  | [] => List.Perm.refl _
  | s :: rest => by
    unfold insertRow
    split
    · exact List.Perm.refl _
    · exact ((insertRow_perm r rest).cons s).trans (List.Perm.swap r s rest)

/-- `sortRows` reorders its rows. -/
theorem sortRows_perm : ∀ (l : List ℕ), (sortRows l).Perm l
  | [] => List.Perm.refl _
  | r :: rest => (insertRow_perm r (sortRows rest)).trans ((sortRows_perm rest).cons r)

theorem sum_filter_row {entries : List (ℕ × GF256)} (hnd : (entries.map Prod.fst).Nodup)
    (x : ℕ) :
    ((entries.filter fun e => e.1 = x).map Prod.snd).sum =
      ((entries.find? fun e => e.1 = x).map Prod.snd).getD 0 := by
  induction entries with
  | nil => simp
  | cons e rest ih =>
    rw [List.map_cons, List.nodup_cons] at hnd
    by_cases hex : e.1 = x
    · have hrest : (rest.filter fun e => e.1 = x) = [] := by
        rw [List.filter_eq_nil_iff]
        intro e' he' hx'
        exact hnd.1 (List.mem_map.mpr ⟨e', he', by simpa [hex] using hx'⟩)
      simp [hex, hrest]
    · simp only [List.filter_cons, hex, decide_false, Bool.false_eq_true, ↓reduceIte,
        List.find?_cons]
      exact ih hnd.2

/-- Sparse entries of indicator values on distinct rows inside the table mark the rows whose value
is one. -/
theorem sparse_marks {n : ℕ} {entries : List (ℕ × GF256)} (hnd : (entries.map Prod.fst).Nodup)
    (hord : List.Forall (fun e => Indicator e.2 ∧ (e.2 = 1 → e.1 < 2 ^ n)) entries) :
    Marks (fun x => ((entries.filter fun e => e.1 = x).map Prod.snd).sum)
      (sortRows ((entries.filter fun e => e.2 = 1).map Prod.fst)) n := by
  rw [List.forall_iff_forall_mem] at hord
  have hmem : ∀ x, x ∈ sortRows ((entries.filter fun e => e.2 = 1).map Prod.fst) ↔
      ∃ e ∈ entries, e.2 = 1 ∧ e.1 = x := by
    intro x
    rw [(sortRows_perm _).mem_iff]
    simp [List.mem_map, List.mem_filter]
  have hone : ∀ e ∈ entries, ∀ e' ∈ entries, e.1 = e'.1 → e = e' :=
    fun e he e' he' h => List.inj_on_of_nodup_map hnd he he' h
  refine ⟨fun x _ => ?_, ?_, fun x hx => ?_⟩
  · show ((entries.filter fun e => e.1 = x).map Prod.snd).sum = _
    rw [sum_filter_row hnd x]
    cases hf : entries.find? (fun e => e.1 = x) with
    | none =>
      have : x ∉ sortRows ((entries.filter fun e => e.2 = 1).map Prod.fst) := by
        rw [hmem]
        rintro ⟨e, he, -, hex⟩
        exact absurd (by simpa using hex) (List.find?_eq_none.mp hf e he)
      simp only [this, ↓reduceIte, Option.map_none, Option.getD_none]
    | some e =>
      have he := List.mem_of_find?_eq_some hf
      have hex : e.1 = x := by simpa using List.find?_some hf
      simp only [Option.map_some, Option.getD_some]
      rcases (hord e he).1 with h0 | h1
      · have : x ∉ sortRows ((entries.filter fun e => e.2 = 1).map Prod.fst) := by
          rw [hmem]
          rintro ⟨e', he', h1', hx'⟩
          rw [hone e' he' e he (hx'.trans hex.symm), h0] at h1'
          exact zero_ne_one h1'
        simp only [this, ↓reduceIte, h0]
      · have : x ∈ sortRows ((entries.filter fun e => e.2 = 1).map Prod.fst) :=
          (hmem x).mpr ⟨e, he, h1, hex⟩
        simp only [this, ↓reduceIte, h1]
  · refine (sortRows_perm _).nodup_iff.mpr ?_
    exact hnd.sublist (List.Sublist.map _ List.filter_sublist)
  · obtain ⟨e, he, h1, rfl⟩ := (hmem x).mp hx
    exact (hord e he).2 h1

theorem segments_origins : ∀ {segs : List CadenceSegment} {prev limit : ℕ},
    FixedShape.SegmentsFit segs prev limit → ∀ s ∈ segs, prev ≤ s.origin
  | [], _, _, _, s, hs => absurd hs List.not_mem_nil
  | t :: rest, prev, limit, h, s, hs => by
    obtain ⟨h1, h2⟩ := h
    rcases List.mem_cons.mp hs with rfl | hs
    · exact h1
    · have := segments_origins h2 s hs
      omega

theorem segments_rows_ge {n : ℕ} {segs : List CadenceSegment} {prev limit : ℕ}
    (h : FixedShape.SegmentsFit segs prev limit)
    (hv : ∀ s ∈ segs, 0 < s.stride ∧ s.values.length = s.stride) {x : ℕ}
    (hx : x ∈ emitRows n (some (.segments segs))) : prev ≤ x := by
  simp only [emitRows, List.mem_flatMap] at hx
  obtain ⟨s, hs, hxs⟩ := hx
  have := segments_origins h s hs
  have := ((cadence_mem (hv s hs).1 (hv s hs).2).mp (List.mem_flatMap.mpr hxs)).1
  omega

/-- Segments ordered and apart read a row past `prev` off the last one starting at or before it:
one exactly on the rows their cadences mark. -/
theorem segments_value : ∀ {segs : List CadenceSegment} {prev limit : ℕ},
    FixedShape.SegmentsFit segs prev limit →
    (∀ s ∈ segs, 0 < s.stride ∧ s.values.length = s.stride ∧ List.Forall Indicator s.values) →
    ∀ {x n : ℕ}, prev ≤ x →
      FixedShape.valueAtRow x n (.segments segs) =
        if x ∈ emitRows n (some (.segments segs)) then 1 else 0
  | [], _, _, _, _, x, n, _ => by simp [FixedShape.valueAtRow, emitRows]
  | s :: rest, prev, limit, h, hv, x, n, hpx => by
    obtain ⟨h1, h2⟩ := h
    obtain ⟨hs, hl, hind⟩ := hv s List.mem_cons_self
    have hv' : ∀ s' ∈ rest, 0 < s'.stride ∧ s'.values.length = s'.stride ∧
        List.Forall Indicator s'.values := fun s' hs' => hv s' (List.mem_cons_of_mem _ hs')
    have hmem : x ∈ emitRows n (some (.segments (s :: rest))) ↔
        x ∈ (List.range s.count).flatMap (fun k =>
          (indicatorOffsets s.values).map fun j => s.origin + k * s.stride + j) ∨
        x ∈ emitRows n (some (.segments rest)) := by
      simp only [emitRows, List.flatMap_cons, List.mem_append]
    have hrest : ∀ y ∈ emitRows n (some (.segments rest)), s.origin + s.stride * s.count ≤ y :=
      fun y hy => segments_rows_ge h2 (fun s' hs' => ⟨(hv' s' hs').1, (hv' s' hs').2.1⟩) hy
    by_cases hx : s.origin ≤ x
    · by_cases hL : (rest.takeWhile fun s => s.origin ≤ x) = []
      · have hval : FixedShape.valueAtRow x n (.segments (s :: rest)) =
            cadenceValueAt x s.stride s.count s.origin s.values := by
          simp [FixedShape.valueAtRow, hx, hL]
        have hnot : x ∉ emitRows n (some (.segments rest)) := by
          intro hy
          have h3 := hrest x hy
          cases rest with
          | nil => simp [emitRows] at hy
          | cons s1 rest' =>
            have hx1 : ¬ s1.origin ≤ x := by
              intro hx1
              simp [hx1] at hL
            have := segments_rows_ge (segs := s1 :: rest') (prev := s1.origin) (limit := limit)
              (by exact ⟨le_rfl, h2.2⟩) (fun s' hs' => ⟨(hv' s' hs').1, (hv' s' hs').2.1⟩) hy
            omega
        rw [hval, cadence_value hs hl hind x]
        by_cases hc : x ∈ (List.range s.count).flatMap (fun k =>
            (indicatorOffsets s.values).map fun j => s.origin + k * s.stride + j)
        · simp [hc, hmem]
        · simp [hc, hmem, hnot]
      · obtain ⟨s1, rest', rfl⟩ : ∃ s1 rest', rest = s1 :: rest' := by
          cases rest with
          | nil => simp at hL
          | cons s1 rest' => exact ⟨s1, rest', rfl⟩
        have hx1 : s1.origin ≤ x := by
          by_contra hx1
          simp [hx1] at hL
        have hend : s.origin + s.stride * s.count ≤ x := by
          have := h2.1
          omega
        have hval : FixedShape.valueAtRow x n (.segments (s :: s1 :: rest')) =
            FixedShape.valueAtRow x n (.segments (s1 :: rest')) := by
          simp only [FixedShape.valueAtRow, List.takeWhile_cons, hx, hx1, decide_true,
            ↓reduceIte, List.getLast?_cons_cons]
        have hnot : x ∉ (List.range s.count).flatMap (fun k =>
            (indicatorOffsets s.values).map fun j => s.origin + k * s.stride + j) := by
          intro hc
          have := ((cadence_mem hs hl).mp hc).2.1
          omega
        rw [hval, segments_value h2 hv' hend]
        by_cases hr : x ∈ emitRows n (some (.segments (s1 :: rest')))
        · simp [hr, hmem]
        · simp [hr, hmem, hnot]
    · have hval : FixedShape.valueAtRow x n (.segments (s :: rest)) = 0 := by
        simp [FixedShape.valueAtRow, hx]
      have hnot : x ∉ emitRows n (some (.segments (s :: rest))) := by
        rw [hmem]
        rintro (hc | hy)
        · exact hx ((cadence_mem hs hl).mp hc).1
        · have := hrest x hy
          omega
      rw [hval]
      simp [hnot]

theorem segments_nodup {n : ℕ} : ∀ {segs : List CadenceSegment} {prev limit : ℕ},
    FixedShape.SegmentsFit segs prev limit →
    (∀ s ∈ segs, 0 < s.stride ∧ s.values.length = s.stride) →
    (emitRows n (some (.segments segs))).Nodup
  | [], _, _, _, _ => by simp [emitRows]
  | s :: rest, prev, limit, h, hv => by
    obtain ⟨-, h2⟩ := h
    obtain ⟨hs, hl⟩ := hv s List.mem_cons_self
    have hv' : ∀ s' ∈ rest, 0 < s'.stride ∧ s'.values.length = s'.stride :=
      fun s' hs' => hv s' (List.mem_cons_of_mem _ hs')
    have hrest := segments_nodup (n := n) h2 hv'
    simp only [emitRows, List.flatMap_cons] at hrest ⊢
    refine List.nodup_append.mpr ⟨cadence_nodup hs hl, hrest, fun x hx y hy hxy => ?_⟩
    have h1 := ((cadence_mem hs hl).mp hx).2.1
    have h2' := segments_rows_ge (n := n) h2 hv' (by simpa [emitRows] using hy)
    omega

/-- Segments ordered and apart inside the table mark the rows their cadences mark. -/
theorem segments_marks {n : ℕ} {segs : List CadenceSegment}
    (hfit : FixedShape.SegmentsFit segs 0 (2 ^ n))
    (hv : ∀ s ∈ segs, 0 < s.stride ∧ s.values.length = s.stride)
    (hord : List.Forall (fun s => List.Forall Indicator s.values ∧
      s.origin + s.stride * s.count ≤ 2 ^ n) segs) :
    Marks (fun x => FixedShape.valueAtRow x n (.segments segs))
      (emitRows n (some (.segments segs))) n := by
  rw [List.forall_iff_forall_mem] at hord
  refine ⟨fun x _ => segments_value hfit (fun s hs => ⟨(hv s hs).1, (hv s hs).2, (hord s hs).1⟩)
    (Nat.zero_le x), segments_nodup hfit hv, fun x hx => ?_⟩
  simp only [emitRows, List.mem_flatMap] at hx
  obtain ⟨s, hs, hxs⟩ := hx
  have := ((cadence_mem (hv s hs).1 (hv s hs).2).mp (List.mem_flatMap.mpr hxs)).2.1
  have := (hord s hs).2
  omega

/-- A selector pinned to an ordered shape, on a trace its table holds at an admitted height,
marks the rows `emitRows` gives the shape. -/
theorem pinned_marks {t : Table} {P : ℕ → ℕ → GF256} {n : ℕ} {pub : List GF256}
    (ht : t.Holds P n pub) (hv : FixedColumn.ValidAll t.fixed t.virtualLayout n)
    {c : ℕ} {shape : FixedShape} (hpin : t.pin c = some shape) (hord : OrderedShape n shape) :
    Marks (t.virtualTrace P c) (emitRows n (some shape)) n := by
  simp only [Table.pin, Option.map_eq_some_iff] at hpin
  obtain ⟨f, hf, rfl⟩ := hpin
  have hfm := List.mem_of_find?_eq_some hf
  have hfc : f.col = c := by simpa using List.find?_some hf
  have hfits := List.forall_iff_forall_mem.mp hv.1 f hfm
  have hhold := List.forall_iff_forall_mem.mp ht.2.2.2 f hfm
  unfold FixedColumn.Fits at hfits
  rw [hfc] at hfits
  have hval : ∀ x, x < 2 ^ n → t.virtualTrace P c x = f.shape.valueAtRow x n := by
    rw [← hfc]
    exact hhold
  cases hty : t.virtualLayout[c]? with
  | none => rw [hty] at hfits; exact absurd hfits id
  | some ty =>
    rw [hty] at hfits
    suffices hm : Marks (fun x => f.shape.valueAtRow x n) (emitRows n (some f.shape)) n by
      exact ⟨fun x hx => (hval x hx).trans (hm.1 x hx), hm.2⟩
    cases hsh : f.shape with
    | cadence stride count origin values =>
      rw [hsh] at hfits hord
      obtain ⟨hs, hl, hfit, -⟩ := hfits
      exact cadence_marks (Nat.pos_of_ne_zero hs) hl hord.1 hfit
    | segments segs =>
      rw [hsh] at hfits hord
      obtain ⟨-, hseg, hsf⟩ := hfits
      rw [List.forall_iff_forall_mem] at hseg
      exact segments_marks hsf (fun s hs => ⟨Nat.pos_of_ne_zero (hseg s hs).1, (hseg s hs).2.2.1⟩)
        hord
    | periodic period values =>
      rw [hsh] at hfits hord
      obtain ⟨h0, hpow, hl, hle, -⟩ := hfits
      exact periodic_marks h0 hpow hl hle hord.1
    | sparse entries =>
      rw [hsh] at hfits hord
      obtain ⟨-, hnd, -⟩ := hfits
      exact sparse_marks hnd hord
    | lastRow => rw [hsh] at hord; exact absurd hord id
    | firstRow => rw [hsh] at hord; exact absurd hord id
    | custom bits => rw [hsh] at hord; exact absurd hord id
    | dense values => rw [hsh] at hord; exact absurd hord id

theorem sum_indicator {α : Type} (l : List α) (P : α → Prop) [DecidablePred P] :
    (l.map fun x => if P x then (1 : GF256) else 0).sum =
      ((l.filter fun x => P x).length : GF256) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    by_cases hp : P a
    · simp [hp, ih, add_comm]
    · simp [hp, ih]

/-- An endpoint whose multiplicity marks its emit rows counts a key once per emit row that
carries it, in characteristic two. -/
theorem count_marks {e : Endpoint} {E : List ℕ} (hm : Marks e.mult E e.numVars)
    (K : List GF256) : e.count K = ((E.filter fun x => e.key x = K).length : GF256) := by
  unfold Endpoint.count
  have hc : ∀ x ∈ List.range (2 ^ e.numVars), (if e.key x = K then e.mult x else 0) =
      if (x ∈ E ∧ e.key x = K) then 1 else 0 := by
    intro x hx
    rw [hm.1 x (List.mem_range.mp hx)]
    by_cases hk : e.key x = K <;> by_cases hE : x ∈ E <;> simp [hk, hE]
  rw [List.map_congr_left hc, sum_indicator]
  congr 1
  apply List.Perm.length_eq
  rw [List.perm_ext_iff_of_nodup (List.nodup_range.filter _) (hm.2.1.filter _)]
  intro x
  simp only [List.mem_filter, List.mem_range, decide_eq_true_eq]
  constructor
  · rintro ⟨-, hE, hk⟩
    exact ⟨hE, hk⟩
  · rintro ⟨hE, hk⟩
    exact ⟨hm.2.2 x hE, hE, hk⟩

theorem rankSlots_fold {f : List (Side × ℕ) × ℕ → BusSource × ℕ → List (Side × ℕ) × ℕ}
    (hf : ∀ acc off src w, f (acc, off) (src, w) =
      ((match src with
        | .emitRank side => acc ++ [(side, off)]
        | _ => acc), off + w)) :
    ∀ (srcs : List BusSource) (acc : List (Side × ℕ)) (off : ℕ) {side : Side} {pos : ℕ},
      (side, pos) ∈ ((srcs.map fun src => (src, src.slots.length)).foldl f (acc, off)).1 →
      (side, pos) ∈ acc ∨
        (off ≤ pos ∧ (srcs.flatMap BusSource.slots)[pos - off]? = some .emitRank)
  | [], acc, off, side, pos, h => .inl (by simpa using h)
  | src :: rest, acc, off, side, pos, h => by
    rw [List.map_cons, List.foldl_cons, hf] at h
    rcases rankSlots_fold hf rest _ (off + src.slots.length) h with hin | ⟨hle, hs⟩
    · cases src with
      | emitRank side' =>
        simp only [List.mem_append, List.mem_singleton, Prod.mk.injEq] at hin
        rcases hin with hin | ⟨rfl, rfl⟩
        · exact .inl hin
        · exact .inr ⟨le_rfl, by simp [BusSource.slots]⟩
      | _ => exact .inl hin
    · refine .inr ⟨by omega, ?_⟩
      rw [List.flatMap_cons, List.getElem?_append_right (by omega),
        show pos - off - src.slots.length = pos - (off + src.slots.length) by omega]
      exact hs

/-- The position `rankSlots` gives a rank source holds the key's `EmitRank` slot. -/
theorem rankSlots_slot {s : BusSpec} {side : Side} {pos : ℕ} (h : (side, pos) ∈ s.rankSlots) :
    s.slots[pos]? = some .emitRank := by
  unfold BusSpec.rankSlots at h
  rcases rankSlots_fold (fun acc off src w => by cases src <;> rfl) s.sources [] 0 h with h | ⟨-, h⟩
  · simp at h
  · simpa [BusSpec.slots] using h

theorem idxOf_nodup {l : List ℕ} (hnd : l.Nodup) {t : ℕ} (ht : t < l.length) :
    l.idxOf? l[t] = some t := by
  rw [List.idxOf?_eq_some_iff]
  refine ⟨ht, rfl, fun j hj hjt => ?_⟩
  have := (List.Nodup.getElem_inj_iff hnd).mp hjt
  omega

/-- The rank clock on an endpoint's `t`-th emit row: ω to the base plus `t`. -/
theorem rankClock_at {base n : ℕ} {sel : Option FixedShape} (hnd : (emitRows n sel).Nodup)
    {t : ℕ} (ht : t < (emitRows n sel).length) :
    rankClock base n sel (emitRows n sel)[t] = (omega ^ (base + t)).toGF256 := by
  unfold rankClock
  rw [idxOf_nodup hnd ht]

/-- Two ranks below `OMEGA_ORDER` that the clock gives one label are one rank. -/
theorem rank_injective {a b : ℕ} (ha : a < omegaOrder) (hb : b < omegaOrder)
    (h : (omega ^ a).toGF256 = (omega ^ b).toGF256) : a = b :=
  omega_pow_injective ha hb (GF128.toGF256_injective h)

/-- The base of an endpoint's rank clock past it: its own emits added where it is on the bus and
side counted. -/
theorem rankBase_succ {ps : List Placed} {j : ℕ} (hj : j < ps.length) (b : String) (s : Side) :
    rankBase ps (j + 1) b s = rankBase ps j b s +
      if ps[j].busId = b ∧ ps[j].spec.rankSide = some s then ps[j].emits else 0 := by
  have htake : ps.take (j + 1) = ps.take j ++ [ps[j]] := by
    rw [List.take_add_one, List.getElem?_eq_getElem hj, Option.toList_some]
  unfold rankBase
  rw [htake, List.filter_append, List.map_append, List.sum_append]
  by_cases hp : ps[j].busId = b ∧ ps[j].spec.rankSide = some s
  · simp [hp]
  · have hf : (decide (ps[j].busId = b) && decide (ps[j].spec.rankSide = some s)) = false := by
      simpa using hp
    simp [hf, hp]

theorem rankBase_mono {ps : List Placed} (b : String) (s : Side) {j j' : ℕ} (h : j ≤ j') :
    rankBase ps j b s ≤ rankBase ps j' b s := by
  unfold rankBase
  exact (((List.take_sublist_take_left h).filter _).map _).sum_le_sum (fun _ _ => Nat.zero_le _)

/-- Two emits on one side of one bus never share a rank: an earlier endpoint's emits all come
before a later one's. -/
theorem ranks_apart {ps : List Placed} {b : String} {s : Side} {j j' t t' : ℕ}
    (hj : j < ps.length) (hj' : j' < ps.length)
    (hon : ps[j].busId = b ∧ ps[j].spec.rankSide = some s)
    (hon' : ps[j'].busId = b ∧ ps[j'].spec.rankSide = some s)
    (ht : t < ps[j].emits) (ht' : t' < ps[j'].emits)
    (h : rankBase ps j b s + t = rankBase ps j' b s + t') : j = j' ∧ t = t' := by
  rcases Nat.lt_trichotomy j j' with hlt | rfl | hgt
  · have h1 : rankBase ps (j + 1) b s = rankBase ps j b s + ps[j].emits := by
      rw [rankBase_succ hj]
      simp [hon]
    have := rankBase_mono (ps := ps) b s (show j + 1 ≤ j' by omega)
    omega
  · exact ⟨rfl, by omega⟩
  · have h1 : rankBase ps (j' + 1) b s = rankBase ps j' b s + ps[j'].emits := by
      rw [rankBase_succ hj']
      simp [hon']
    have := rankBase_mono (ps := ps) b s (show j' + 1 ≤ j by omega)
    omega

/-- A placed endpoint's table holds on its trace at its height and passes the verifier's
refusals there. -/
theorem placed_table {π : Program} {h : Heights} {pub : List GF256} {T : ℕ → ℕ → ℕ → GF256}
    (hs : Sat π h pub T) {p : Placed} (hp : p ∈ π.placed h) :
    (∃ pub', p.table.Holds (T p.index) p.numVars pub') ∧ p.table.Admits p.numVars := by
  unfold Program.placed at hp
  obtain ⟨⟨⟨t, n⟩, i⟩, hmem, hp⟩ := List.mem_flatMap.mp hp
  obtain ⟨⟨busId, spec⟩, -, rfl⟩ := List.mem_map.mp hp
  have hz := List.mem_zipIdx_iff_getElem?.mp hmem
  rw [List.getElem?_zip_eq_some] at hz
  obtain ⟨ht, hn⟩ := hz
  cases i with
  | zero =>
    simp only [List.getElem?_cons_zero, Option.some.injEq] at ht hn
    subst ht hn
    exact ⟨⟨pub, hs.2.1⟩, hs.1.2.2.1⟩
  | succ j =>
    simp only [List.getElem?_cons_succ] at ht hn
    have hj : j < π.chiplets.length := (List.getElem?_eq_some_iff.mp ht).1
    have htj : π.chiplets[j] = t := (List.getElem?_eq_some_iff.mp ht).2
    have hnj : h.chiplets.getD j 0 = n := by simp [List.getD_eq_getElem?_getD, hn]
    subst htj hnj
    exact ⟨⟨[], hs.2.2.1 j hj⟩, (hs.1.2.2.2.1 j hj).1⟩

theorem endpoints_length (π : Program) (h : Heights) (T : ℕ → ℕ → ℕ → GF256) :
    (π.endpoints h T).length = (π.placed h).length := by
  simp [Program.endpoints]

/-- The endpoint at a place of the program: its placed endpoint's bus, spec, trace and height,
and the rank clock of its side. -/
theorem endpoints_getElem (π : Program) (h : Heights) (T : ℕ → ℕ → ℕ → GF256) {k : ℕ}
    (hk : k < (π.placed h).length) :
    let e := (π.endpoints h T)[k]'(by rw [endpoints_length]; exact hk)
    let p := (π.placed h)[k]
    e.busId = p.busId ∧ e.spec = p.spec ∧ e.V = p.table.virtualTrace (T p.index) ∧
      e.numVars = p.numVars ∧
      ∀ side, p.spec.rankSide = some side →
        e.clock = rankClock (rankBase (π.placed h) k p.busId side) p.numVars p.selectorShape := by
  intro e p
  refine ⟨by simp [e, p, Program.endpoints], by simp [e, p, Program.endpoints],
    by simp [e, p, Program.endpoints], by simp [e, p, Program.endpoints], fun side hside => ?_⟩
  simp [e, p, Program.endpoints, hside]

/-- An endpoint of one selector and no receive selector, pinned where it has a selector, marks
its emit rows with its multiplicity. -/
theorem endpoint_marks {π : Program} {h : Heights} {pub : List GF256}
    {T : ℕ → ℕ → ℕ → GF256} (hs : Sat π h pub T) {k : ℕ} (hk : k < (π.placed h).length)
    (hrecv : (π.placed h)[k].spec.recvSelector = none)
    (hsel : (π.placed h)[k].OrderedSelector) :
    Marks ((π.endpoints h T)[k]'(by rw [endpoints_length]; exact hk)).mult
      (emitRows (π.placed h)[k].numVars (π.placed h)[k].selectorShape)
      (π.placed h)[k].numVars := by
  obtain ⟨hbus, hspec, hV, hn, -⟩ := endpoints_getElem π h T hk
  obtain ⟨⟨pub', hhold⟩, hadm⟩ := placed_table hs (List.getElem_mem hk)
  cases hc : (π.placed h)[k].spec.selector with
  | none =>
    have hmult : ∀ x, ((π.endpoints h T)[k]'(by rw [endpoints_length]; exact hk)).mult x = 1 := by
      intro x
      unfold Endpoint.mult
      rw [hspec, hrecv, hc, add_zero]
    have hE : emitRows (π.placed h)[k].numVars (π.placed h)[k].selectorShape =
        List.range (2 ^ (π.placed h)[k].numVars) := by
      simp [Placed.selectorShape, hc, emitRows]
    rw [hE]
    refine ⟨fun x hx => ?_, List.nodup_range, fun x hx => List.mem_range.mp hx⟩
    rw [hmult]
    simp [List.mem_range.mpr hx]
  | some c =>
    have hmult : ∀ x, ((π.endpoints h T)[k]'(by rw [endpoints_length]; exact hk)).mult x =
        (π.placed h)[k].table.virtualTrace (T (π.placed h)[k].index) c x := by
      intro x
      unfold Endpoint.mult
      rw [hspec, hrecv, hc, hV, add_zero]
    simp only [Placed.OrderedSelector, hc] at hsel
    cases hp : (π.placed h)[k].table.pin c with
    | none => simp [hp] at hsel
    | some shape =>
      simp only [hp] at hsel
      have hE : (π.placed h)[k].selectorShape = some shape := by
        simp [Placed.selectorShape, hc, hp]
      rw [hE]
      have hm := pinned_marks hhold hadm.2.2.2.1 hp hsel
      exact ⟨fun x hx => by rw [hmult]; exact hm.1 x hx, hm.2⟩

/-- The slot a key's rank position reads: the endpoint's clock. -/
theorem key_rank {e : Endpoint} {pos : ℕ} (hslot : e.spec.slots[pos]? = some .emitRank)
    (x : ℕ) : (e.key x)[pos]? = some (e.clock x) := by
  unfold Endpoint.key
  rw [List.getElem?_map, hslot]
  rfl

theorem sum_filter_zero {α : Type} {L : List α} (P : α → Prop) [DecidablePred P] (f : α → GF256)
    (h0 : ∀ j (hj : j < L.length), P L[j] → f L[j] = 0) : ((L.filter P).map f).sum = 0 := by
  induction L with
  | nil => simp
  | cons a L ih =>
    have ih' := ih fun j hj hp => h0 (j + 1) (by simpa using hj) (by simpa using hp)
    by_cases hp : P a
    · simp only [List.filter_cons, hp, decide_true, ↓reduceIte, List.map_cons, List.sum_cons, ih',
        add_zero]
      exact h0 0 (by simp) hp
    · simpa [List.filter_cons, hp] using ih'

/-- A sum over the elements a filter keeps, each zero but the one at `k`, which is one. -/
theorem sum_filter_one {α : Type} {L : List α} (P : α → Prop) [DecidablePred P] (f : α → GF256)
    {k : ℕ} (hk : k < L.length) (hPk : P L[k]) (h1 : f L[k] = 1)
    (h0 : ∀ j (hj : j < L.length), j ≠ k → P L[j] → f L[j] = 0) :
    ((L.filter P).map f).sum = 1 := by
  induction L generalizing k with
  | nil => simp at hk
  | cons a L ih =>
    cases k with
    | zero =>
      simp only [List.getElem_cons_zero] at hPk h1
      have hz := sum_filter_zero (L := L) P f fun j hj hp =>
        h0 (j + 1) (by simpa using hj) (by omega) (by simpa using hp)
      simp [hPk, h1, hz]
    | succ k =>
      have ih' := ih (k := k) (by simpa using hk) (by simpa using hPk) (by simpa using h1)
        fun j hj hjk hp => h0 (j + 1) (by simpa using hj) (by omega) (by simpa using hp)
      by_cases hp : P a
      · have ha := h0 0 (by simp) (by omega) (by simpa using hp)
        simp only [List.getElem_cons_zero] at ha
        simp [hp, ha, ih']
      · simpa [List.filter_cons, hp] using ih'

/-- What `OrderedBuses` gives every endpoint of a bus some endpoint of which carries a rank: one
rank slot at one position across the bus, a `Permutation` endpoint of one ordered selector, and
its side's ranks below `OMEGA_ORDER`. -/
theorem ordered_facts {ps : List Placed} (hob : OrderedBuses ps) {k : ℕ} (hk : k < ps.length)
    {side : Side} (hside : ps[k].spec.rankSide = some side) {j : ℕ} (hj : j < ps.length)
    (hbus : ps[j].busId = ps[k].busId) :
    ∃ sj pos, ps[j].spec.rankSlots = [(sj, pos)] ∧ ps[j].spec.rankSide = some sj ∧
      ps[j].spec.kind = .permutation ∧ ps[j].spec.recvSelector = none ∧ ps[j].OrderedSelector ∧
      rankBase ps (j + 1) ps[j].busId sj < omegaOrder ∧
      ∀ q ∈ ps, q.busId = ps[j].busId →
        q.spec.rankSlots.map Prod.snd = [pos] ∧ q.spec.slots.length = ps[j].spec.slots.length := by
  have hat := List.forall_iff_forall_mem.mp hob (ps[j], j)
    (List.mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem hj))
  have hk' : ps[k].spec.rankSlots ≠ [] := by
    intro h0
    simp [BusSpec.rankSide, h0] at hside
  have hor : OrderedAt ps ps[j] j := hat (by
    rw [List.any_eq_true]
    exact ⟨ps[k], List.getElem_mem hk, by simp [hbus, hk']⟩)
  unfold OrderedAt at hor
  split at hor
  · rename_i sj pos hsl
    obtain ⟨hall, hperm, hrecv, hsel, -, hlt⟩ := hor
    refine ⟨sj, pos, hsl, by simp [BusSpec.rankSide, hsl], hperm, hrecv, hsel, hlt,
      fun q hq hqb => ?_⟩
    exact List.forall_iff_forall_mem.mp hall q hq hqb
  · exact absurd hor id

theorem filter_eq_one {l : List ℕ} (hnd : l.Nodup) {x : ℕ} (hx : x ∈ l) :
    (l.filter fun y => decide (y = x)).length = 1 := by
  induction l with
  | nil => simp at hx
  | cons a l ih =>
    rw [List.nodup_cons] at hnd
    by_cases hax : a = x
    · subst hax
      have : (l.filter fun y => decide (y = a)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro y hy hya
        have hya' := of_decide_eq_true hya
        subst hya'
        exact hnd.1 hy
      simp [this]
    · have hxl : x ∈ l := (List.mem_cons.mp hx).resolve_left (Ne.symm hax)
      simp [hax, ih hnd.2 hxl]

/-- On a bus whose endpoints carry ranks, every emit is answered on the other side: on a trace
`Sat` holds, the key an endpoint emits on its `t`-th row is the key an endpoint of the other side
emits on a row of the same rank. -/
theorem ordered_match {π : Program} {h : Heights} {pub : List GF256} {T : ℕ → ℕ → ℕ → GF256}
    (hs : Sat π h pub T) {k : ℕ} (hk : k < (π.placed h).length) {side : Side}
    (hside : (π.placed h)[k].spec.rankSide = some side) {t : ℕ}
    (ht : t < (π.placed h)[k].emits) :
    ∃ j side' t', ∃ (hj : j < (π.placed h).length) (ht' : t' < (π.placed h)[j].emits),
      (π.placed h)[j].busId = (π.placed h)[k].busId ∧
      (π.placed h)[j].spec.rankSide = some side' ∧ side' ≠ side ∧
      rankBase (π.placed h) j (π.placed h)[k].busId side' + t' =
        rankBase (π.placed h) k (π.placed h)[k].busId side + t ∧
      ((π.endpoints h T)[j]'(by rw [endpoints_length]; exact hj)).key
          ((emitRows (π.placed h)[j].numVars (π.placed h)[j].selectorShape)[t']'ht') =
        ((π.endpoints h T)[k]'(by rw [endpoints_length]; exact hk)).key
          ((emitRows (π.placed h)[k].numVars (π.placed h)[k].selectorShape)[t]'ht) := by
  have hob : OrderedBuses (π.placed h) := hs.1.2.2.2.2
  obtain ⟨sk, pos, hslk, hsk, hpermk, hrecvk, hselk, hltk, hall⟩ :=
    ordered_facts hob hk hside hk rfl
  rw [hside, Option.some.injEq] at hsk
  subst hsk
  have hmk := endpoint_marks hs hk hrecvk hselk
  obtain ⟨hbusk, hspeck, -, hnk, hclk⟩ := endpoints_getElem π h T hk
  have hslotk : (π.placed h)[k].spec.slots[pos]? = some .emitRank :=
    rankSlots_slot (side := side) (by rw [hslk]; exact List.mem_singleton_self _)
  have hRk : rankBase (π.placed h) k (π.placed h)[k].busId side + t < omegaOrder := by
    have h1 : rankBase (π.placed h) (k + 1) (π.placed h)[k].busId side =
        rankBase (π.placed h) k (π.placed h)[k].busId side + (π.placed h)[k].emits := by
      rw [rankBase_succ hk]
      simp [hside]
    omega
  set K := ((π.endpoints h T)[k]'(by rw [endpoints_length]; exact hk)).key
    ((emitRows (π.placed h)[k].numVars (π.placed h)[k].selectorShape)[t]'ht) with hK
  have hKpos : K[pos]? =
      some ((omega ^ (rankBase (π.placed h) k (π.placed h)[k].busId side + t)).toGF256) := by
    rw [hK, key_rank (by rw [hspeck]; exact hslotk), hclk side hside, rankClock_at hmk.2.1 ht]
  have hmatch : ∀ j (hj : j < (π.placed h).length),
      (π.placed h)[j].busId = (π.placed h)[k].busId →
      ∀ x' ∈ emitRows (π.placed h)[j].numVars (π.placed h)[j].selectorShape,
      ((π.endpoints h T)[j]'(by rw [endpoints_length]; exact hj)).key x' = K →
      ∃ sj t', ∃ ht' : t' < (π.placed h)[j].emits, (π.placed h)[j].spec.rankSide = some sj ∧
        (emitRows (π.placed h)[j].numVars (π.placed h)[j].selectorShape)[t']'ht' = x' ∧
        rankBase (π.placed h) j (π.placed h)[k].busId sj + t' =
          rankBase (π.placed h) k (π.placed h)[k].busId side + t := by
    intro j hj hbj x' hx' hkey
    obtain ⟨sj, posj, hslj, hsj, -, hrecvj, hselj, hltj, -⟩ := ordered_facts hob hk hside hj hbj
    have hposj : posj = pos := by
      have := (hall _ (List.getElem_mem hj) (by rw [hbj])).1
      rw [hslj] at this
      simpa using this
    subst hposj
    have hmj := endpoint_marks hs hj hrecvj hselj
    obtain ⟨-, hspecj, -, -, hclj⟩ := endpoints_getElem π h T hj
    obtain ⟨t', ht', rfl⟩ := List.getElem_of_mem hx'
    have hslotj : (π.placed h)[j].spec.slots[posj]? = some .emitRank :=
      rankSlots_slot (side := sj) (by rw [hslj]; exact List.mem_singleton_self _)
    have hkj := key_rank (e := (π.endpoints h T)[j]'(by rw [endpoints_length]; exact hj))
      (by rw [hspecj]; exact hslotj)
      ((emitRows (π.placed h)[j].numVars (π.placed h)[j].selectorShape)[t'])
    rw [hclj sj hsj, rankClock_at hmj.2.1 ht', hkey, hKpos, Option.some.injEq, hbj] at hkj
    have hRj : rankBase (π.placed h) j (π.placed h)[k].busId sj + t' < omegaOrder := by
      have h1 : rankBase (π.placed h) (j + 1) (π.placed h)[j].busId sj =
          rankBase (π.placed h) j (π.placed h)[j].busId sj + (π.placed h)[j].emits := by
        rw [rankBase_succ hj]
        simp [hsj]
      rw [hbj] at h1 hltj
      have ht'' : t' < (π.placed h)[j].emits := ht'
      omega
    exact ⟨sj, t', ht', hsj, rfl, (rank_injective hRj hRk hkj.symm)⟩
  by_contra hno
  have hbal := List.forall_iff_forall_mem.mp hs.2.2.2.1
    ((π.endpoints h T)[k]'(by rw [endpoints_length]; exact hk)) (List.getElem_mem _)
    (by rw [hspeck]; exact hpermk)
    ((emitRows (π.placed h)[k].numVars (π.placed h)[k].selectorShape)[t]'ht)
    (by rw [hnk]; exact hmk.2.2 _ (List.getElem_mem _))
  rw [← hK] at hbal
  have h1 : ((π.endpoints h T)[k]'(by rw [endpoints_length]; exact hk)).count K = 1 := by
    rw [count_marks (by rw [hnk]; exact hmk) K]
    have hfil : ((emitRows (π.placed h)[k].numVars (π.placed h)[k].selectorShape).filter
        fun x' => ((π.endpoints h T)[k]'(by rw [endpoints_length]; exact hk)).key x' = K) =
        (emitRows (π.placed h)[k].numVars (π.placed h)[k].selectorShape).filter
          (fun y => decide (y = (emitRows (π.placed h)[k].numVars
            (π.placed h)[k].selectorShape)[t]'ht)) := by
      apply List.filter_congr
      intro x' hx'
      simp only [decide_eq_decide]
      constructor
      · intro hkey
        obtain ⟨sj, t', ht', hsj, hx'', hrank⟩ := hmatch k hk rfl x' hx' hkey
        rw [hside, Option.some.injEq] at hsj
        subst hsj
        have := (ranks_apart hk hk ⟨rfl, hside⟩ ⟨rfl, hside⟩ ht' ht hrank).2
        subst this
        exact hx''.symm
      · rintro rfl
        rfl
    rw [hfil, filter_eq_one hmk.2.1
      (List.getElem_mem (l := emitRows (π.placed h)[k].numVars (π.placed h)[k].selectorShape) ht),
      Nat.cast_one]
  have h0 : ∀ j (hj : j < (π.endpoints h T).length), j ≠ k →
      ((π.endpoints h T)[j].busId =
          ((π.endpoints h T)[k]'(by rw [endpoints_length]; exact hk)).busId ∧
        (π.endpoints h T)[j].spec.kind = .permutation) →
      (π.endpoints h T)[j].count K = 0 := by
    intro j hj hjk hP
    have hj' : j < (π.placed h).length := by rwa [endpoints_length] at hj
    obtain ⟨hbusj, -, -, hnj, -⟩ := endpoints_getElem π h T hj'
    have hbj : (π.placed h)[j].busId = (π.placed h)[k].busId := by
      rw [← hbusj, ← hbusk]
      exact hP.1
    obtain ⟨sj, posj, -, -, -, hrecvj, hselj, -, -⟩ := ordered_facts hob hk hside hj' hbj
    have hmj := endpoint_marks hs hj' hrecvj hselj
    rw [count_marks (by rw [hnj]; exact hmj) K]
    have hfil : ((emitRows (π.placed h)[j].numVars (π.placed h)[j].selectorShape).filter
        fun x' => ((π.endpoints h T)[j]'hj).key x' = K) = [] := by
      rw [List.filter_eq_nil_iff]
      intro x' hx' hkey
      obtain ⟨sj, t', ht', hsj, hx'', hrank⟩ :=
        hmatch j hj' hbj x' hx' (by simpa using hkey)
      by_cases hsame : sj = side
      · subst hsame
        exact hjk (ranks_apart hj' hk ⟨hbj, hsj⟩ ⟨rfl, hside⟩ ht' ht hrank).1
      · exact hno ⟨j, sj, t', hj', ht', hbj, hsj, hsame, hrank, by rw [hx'']; simpa using hkey⟩
    rw [hfil, List.length_nil, Nat.cast_zero]
  have hsum := sum_filter_one (L := π.endpoints h T)
    (fun e' => e'.busId = ((π.endpoints h T)[k]'(by rw [endpoints_length]; exact hk)).busId ∧
      e'.spec.kind = .permutation)
    (fun e' => e'.count K) (k := k) (by rw [endpoints_length]; exact hk)
    ⟨rfl, by rw [hspeck]; exact hpermk⟩ h1 h0
  rw [hsum] at hbal
  exact one_ne_zero hbal

end Heka.Sound
