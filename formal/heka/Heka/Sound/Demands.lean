-- SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
-- SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
-- SPDX-License-Identifier: MIT OR Apache-2.0

module

public import Heka.Sound.Bus
public import Heka.Sound.Index
public import Heka.Sound.Passes.Rows
public import Heka.Sound.Unrolled

/-!
# Endpoints read off the pass classes

Where the checks of `buses` accept, the specification the bus proofs read
frame by frame, `requests`, `answers` and `endpoint`, accepts with the same
demands (`requests_of_demands`, `answers_of_demands`, `endpoint_of_demand`).
`buses` holds Π's endpoints to demands that keep their rows in boxes,
affine maps from index tuples to an emit's index and row (`callDemands`,
`answerDemands`), and `endpointDemand` reads a selector's emits by their index.

A selector's emits are cadence segments (`emitRows_segments`), the row of emit `k` is `emitAt k`
(`emitAt_get`), and the emits rise where `emitsAbove` holds (`emitsAbove_spec`). Where `boxMiss`
finds no miss at the corners of the pieces of a box, the segments emit on every row of the box
(`boxMiss_spec`). A call's frames are the passes its selector marks on the boxes of its scope,
in G's order (`runsOn_marked`), and the count of passes before a pass and the pass's row are
affine on each box (`scope_affine`), which puts a call's demands in boxes (`covers_frames`).
-/

@[expose] public section

namespace Heka.Sound

open Statement Hekate Heka.Check

variable {fixed : List FixedRead}
variable {cutBound : ℕ}

theorem increasing_iff : ∀ l : List ℕ, increasing l = true ↔ l.Pairwise (· < ·)
  | [] => by simp [increasing]
  | [_] => by simp [increasing]
  | a :: b :: rest => by
    rw [increasing, Bool.and_eq_true, decide_eq_true_eq, increasing_iff (b :: rest)]
    constructor
    · rintro ⟨hab, hp⟩
      refine List.Pairwise.cons (fun x hx => ?_) hp
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hab
      · exact lt_trans hab (List.rel_of_pairwise_cons hp hx)
    · intro hp
      exact ⟨List.rel_of_pairwise_cons hp List.mem_cons_self, hp.of_cons⟩

theorem indicatorOffsets_sorted (values : List GF256) :
    (indicatorOffsets values).Pairwise (· < ·) :=
  List.pairwise_lt_range.filter _

theorem le_of_getLast? : ∀ {l : List ℕ}, l.Pairwise (· < ·) → ∀ {z : ℕ}, l.getLast? = some z →
    ∀ x ∈ l, x ≤ z
  | [], _, _, h, _, _ => by simp at h
  | [a], _, _, h, x, hx => by
    simp only [List.getLast?_singleton, Option.some.injEq] at h
    simp only [List.mem_singleton] at hx
    omega
  | a :: b :: rest, hp, z, h, x, hx => by
    rw [List.getLast?_cons_cons] at h
    have ih := le_of_getLast? hp.of_cons h
    rcases List.mem_cons.mp hx with rfl | hx
    · exact le_of_lt (lt_of_lt_of_le (List.rel_of_pairwise_cons hp List.mem_cons_self)
        (ih b List.mem_cons_self))
    · exact ih x hx

/-- Whether selector shape `shape` is bounded as `endpointShape` takes it, its
emits on rows it lists or on cadence segments, the same at every height. -/
abbrev BoundedShape (shape : FixedShape) : Bool :=
  shape matches .cadence .. | .segments .. | .sparse ..

/-- Bounded shape emits on the rows of its cadence segments, in their order. -/
theorem emitRows_segments {shape : FixedShape} (hb : BoundedShape shape = true) (n : ℕ) :
    emitRows n (some shape) = emitRows n (some (.segments (emitSegments shape))) := by
  cases shape with
  | cadence stride count origin values => simp [emitRows, emitSegments]
  | segments segs => rfl
  | sparse entries =>
    have h1 : indicatorOffsets [(1 : GF256)] = [0] := by simp [indicatorOffsets]
    simp only [emitRows, emitSegments, List.flatMap_map, h1, List.range_one, List.flatMap_cons,
      List.flatMap_nil, List.map_cons, List.map_nil, Nat.zero_mul, Nat.add_zero, List.append_nil,
      List.flatMap_singleton']
  | _ => simp at hb

theorem length_emitRows (n : ℕ) : ∀ segs : List CadenceSegment,
    (emitRows n (some (.segments segs))).length = emitCount segs
  | [] => rfl
  | s :: segs => by
    have ih := length_emitRows n segs
    simp only [emitRows, emitCount, List.flatMap_cons, List.length_append, List.length_flatMap,
      List.length_map, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih, sum_const, List.length_range]

/-- Row of emit `k` of segments `segs`, `none` past their last. -/
def emitAt : List CadenceSegment → ℕ → Option ℕ
  | [], _ => none
  | s :: segs, k =>
    let js := indicatorOffsets s.values
    if k < s.count * js.length then
      some (s.origin + k / js.length * s.stride + js.getD (k % js.length) 0)
    else emitAt segs (k - s.count * js.length)

/-- Row of emit `k` of cadence segments is `emitAt`'s, `none` past the last. -/
theorem emitAt_get (n : ℕ) : ∀ (segs : List CadenceSegment) (k : ℕ),
    emitAt segs k = (emitRows n (some (.segments segs)))[k]?
  | [], _ => rfl
  | s :: segs, k => by
    have hrows : emitRows n (some (.segments (s :: segs))) =
        ((List.range s.count).flatMap fun i =>
          (indicatorOffsets s.values).map fun j => s.origin + i * s.stride + j) ++
          emitRows n (some (.segments segs)) := by
      simp [emitRows]
    have hu := flatMap_uniform (fun i => (indicatorOffsets s.values).map
      fun j => s.origin + i * s.stride + j) (n := (indicatorOffsets s.values).length)
      (fun _ => List.length_map ..) (List.range s.count)
    rw [hrows, emitAt]
    split
    · rename_i hk
      have hm : 0 < (indicatorOffsets s.values).length := by
        rcases Nat.eq_zero_or_pos (indicatorOffsets s.values).length with h0 | h0
        · rw [h0, Nat.mul_zero] at hk
          omega
        · exact h0
      rw [List.getElem?_append_left (by rw [hu.1, List.length_range]; exact hk)]
      have hq : k / (indicatorOffsets s.values).length < s.count :=
        (Nat.div_lt_iff_lt_mul hm).mpr hk
      have hr := Nat.mod_lt k hm
      rw [← Nat.div_add_mod' k (indicatorOffsets s.values).length,
        hu.2 _ (by rw [List.length_range]; exact hq) _ hr,
        Nat.div_add_mod' k (indicatorOffsets s.values).length]
      simp only [List.getElem_range, List.getElem?_map, List.getElem?_eq_getElem hr,
        Option.map_some, List.getD_eq_getElem?_getD, Option.getD_some]
    · rename_i hk
      rw [List.getElem?_append_right (by rw [hu.1, List.length_range]; omega), hu.1,
        List.length_range]
      exact emitAt_get n segs _

/-- Whether segments `segs` emit on rising rows, the first above `floor`,
with each segment's offsets in order, one period's last emit below the next
one's first, and each segment's last emit below the next segment's first. -/
def emitsAbove (floor : Option ℕ) : List CadenceSegment → Bool
  | [] => true
  | s :: segs =>
    let js := indicatorOffsets s.values
    match js.head?, js.getLast? with
    | some a, some z =>
      if s.count = 0 then emitsAbove floor segs
      else floor.all (· < s.origin + a) && (s.count ≤ 1 || z < s.stride + a) &&
        emitsAbove (some (s.origin + (s.count - 1) * s.stride + z)) segs
    | _, _ => emitsAbove floor segs

/-- Cadence segments that pass `emitsAbove` from `floor` emit above it, on rising rows. -/
theorem emitsAbove_spec (n : ℕ) : ∀ (segs : List CadenceSegment) (floor : Option ℕ),
    emitsAbove floor segs = true →
      (∀ x ∈ emitRows n (some (.segments segs)), floor.all (· < x)) ∧
        (emitRows n (some (.segments segs))).Pairwise (· < ·)
  | [], _, _ => by simp [emitRows]
  | s :: segs, floor, h => by
    have hrows : emitRows n (some (.segments (s :: segs))) =
        ((List.range s.count).flatMap fun i =>
          (indicatorOffsets s.values).map fun j => s.origin + i * s.stride + j) ++
          emitRows n (some (.segments segs)) := by
      simp [emitRows]
    have hsort := indicatorOffsets_sorted s.values
    rw [hrows]
    unfold emitsAbove at h
    cases hjs : indicatorOffsets s.values with
    | nil =>
      simp only [hjs, List.head?_nil] at h
      have hnil : ((List.range s.count).flatMap fun i =>
          ([] : List ℕ).map fun j => s.origin + i * s.stride + j) = [] := by simp
      rw [hnil, List.nil_append]
      exact emitsAbove_spec n segs floor h
    | cons a tl =>
      rw [hjs] at hsort
      simp only [hjs, List.head?_cons, List.getLast?_cons] at h
      have hz : (a :: tl).getLast? = some (tl.getLast?.getD a) := List.getLast?_cons
      generalize tl.getLast?.getD a = z at h hz
      by_cases hc : s.count = 0
      · simp only [hc, ↓reduceIte] at h
        rw [hc, List.range_zero, List.flatMap_nil, List.nil_append]
        exact emitsAbove_spec n segs floor h
      · simp only [hc, ↓reduceIte, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
        obtain ⟨⟨hfl, hgap⟩, hrest⟩ := h
        obtain ⟨hab, hpw⟩ := emitsAbove_spec n segs _ hrest
        have hlo : ∀ j ∈ a :: tl, a ≤ j := by
          intro j hj
          rcases List.mem_cons.mp hj with rfl | hj
          · exact le_refl _
          · exact le_of_lt (List.rel_of_pairwise_cons hsort hj)
        have hhi := le_of_getLast? hsort hz
        have haz := hhi a List.mem_cons_self
        have hseg : ∀ x ∈ (List.range s.count).flatMap (fun i =>
            (a :: tl).map fun j => s.origin + i * s.stride + j),
            s.origin + a ≤ x ∧ x ≤ s.origin + (s.count - 1) * s.stride + z := by
          intro x hx
          obtain ⟨i, hi, hx⟩ := List.mem_flatMap.mp hx
          obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hx
          have hi' := List.mem_range.mp hi
          have := hlo j hj
          have := hhi j hj
          have : i * s.stride ≤ (s.count - 1) * s.stride := Nat.mul_le_mul_right _ (by omega)
          omega
        refine ⟨fun x hx => ?_, ?_⟩
        · cases floor with
          | none => rfl
          | some f =>
            simp only [Option.all_some, decide_eq_true_eq] at hfl ⊢
            rcases List.mem_append.mp hx with hx | hx
            · have := (hseg x hx).1
              omega
            · have hx' := hab x hx
              simp only [Option.all_some, decide_eq_true_eq] at hx'
              omega
        · refine List.pairwise_append.mpr ⟨?_, hpw, fun x hx y hy => ?_⟩
          · refine List.pairwise_flatMap.mpr ⟨fun i _ => ?_, ?_⟩
            · exact List.pairwise_map.mpr (hsort.imp fun h => by omega)
            · refine List.pairwise_lt_range.imp_of_mem fun {i i'} _ hi' hii => ?_
              intro x hx y hy
              obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hx
              obtain ⟨j', hj', rfl⟩ := List.mem_map.mp hy
              have hi'c := List.mem_range.mp hi'
              have hgap' : z < s.stride + a := by
                rcases hgap with h1 | h1
                · omega
                · exact h1
              have := hlo j' hj'
              have := hhi j hj
              have : (i + 1) * s.stride ≤ i' * s.stride := Nat.mul_le_mul_right _ hii
              rw [Nat.add_one_mul] at this
              omega
          · have := (hseg x hx).2
            have := hab y hy
            simp only [Option.all_some, decide_eq_true_eq] at this
            omega

/-- Segments of one period per stride, laid out in order from
`prevEnd`, pass `emitsAbove` from any floor below `prevEnd`. -/
theorem emitsAbove_fit (limit : ℕ) : ∀ (segs : List CadenceSegment) (floor : Option ℕ)
    (prevEnd : ℕ), (∀ s ∈ segs, s.values.length = s.stride) →
    FixedShape.SegmentsFit segs prevEnd limit → floor.all (· < prevEnd) = true →
    emitsAbove floor segs = true
  | [], _, _, _, _, _ => rfl
  | s :: segs, floor, prevEnd, hlen, hfit, hfl => by
    obtain ⟨hstart, hrest⟩ := hfit
    have hlen' : ∀ s' ∈ segs, s'.values.length = s'.stride :=
      fun s' hs' => hlen s' (List.mem_cons_of_mem _ hs')
    have hfl' : floor.all (· < s.origin + s.stride * s.count) = true := by
      cases floor with
      | none => rfl
      | some f =>
        simp only [Option.all_some, decide_eq_true_eq] at hfl ⊢
        omega
    unfold emitsAbove
    cases hjs : indicatorOffsets s.values with
    | nil =>
      simp only [List.head?_nil]
      exact emitsAbove_fit limit segs floor _ hlen' hrest hfl'
    | cons a tl =>
      simp only [List.head?_cons, List.getLast?_cons]
      have hz : (a :: tl).getLast? = some (tl.getLast?.getD a) := List.getLast?_cons
      generalize tl.getLast?.getD a = z at hz ⊢
      by_cases hc : s.count = 0
      · simp only [hc, ↓reduceIte]
        exact emitsAbove_fit limit segs floor _ hlen' hrest hfl'
      · have hzlt : z < s.stride := by
          have hzm : z ∈ indicatorOffsets s.values := hjs ▸ List.mem_of_getLast? hz
          rw [← hlen s List.mem_cons_self]
          exact (indicatorOffsets_mem.mp hzm).1
        have hend : (s.count - 1) * s.stride + s.stride = s.stride * s.count := by
          rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (Nat.pos_of_ne_zero hc),
            Nat.mul_comm]
        simp only [hc, ↓reduceIte, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
        refine ⟨⟨?_, .inr (by omega)⟩, emitsAbove_fit limit segs _ _ hlen' hrest ?_⟩
        · cases floor with
          | none => rfl
          | some f =>
            simp only [Option.all_some, decide_eq_true_eq] at hfl ⊢
            omega
        · simp only [Option.all_some, decide_eq_true_eq]
          omega

/-- Rows in rising order, each at or after `prevEnd` and
below `limit`, lie in order as segments of one emit each. -/
theorem rows_fit (limit : ℕ) : ∀ (rows : List ℕ) (prevEnd : ℕ), rows.Pairwise (· < ·) →
    (∀ r ∈ rows, prevEnd ≤ r ∧ r < limit) → prevEnd ≤ limit →
    FixedShape.SegmentsFit (rows.map fun r => (⟨1, 1, r, [1]⟩ : CadenceSegment)) prevEnd limit
  | [], _, _, _, h => by simpa [FixedShape.SegmentsFit] using h
  | r :: rest, prevEnd, hp, hr, _ => by
    have hr0 := hr r List.mem_cons_self
    simp only [List.map_cons, FixedShape.SegmentsFit, Nat.mul_one]
    exact ⟨hr0.1, rows_fit limit rest (r + 1) hp.of_cons
      (fun r' hr' => ⟨List.rel_of_pairwise_cons hp hr', (hr r' (List.mem_cons_of_mem _ hr')).2⟩)
      hr0.2⟩

/-- Bounded shape valid at `2 ^ n` rows for a column type emits on rising rows. -/
theorem valid_emitsAbove {shape : FixedShape} {ty : ColumnType} {n : ℕ}
    (hb : BoundedShape shape = true) (hv : shape.Valid ty n) :
    emitsAbove none (emitSegments shape) = true := by
  cases shape with
  | cadence stride count origin values =>
    obtain ⟨-, hlen, -, -⟩ := hv
    simp only [emitSegments]
    exact emitsAbove_fit (origin + stride * count) _ none 0
      (fun s hs => by rw [List.mem_singleton.mp hs]; exact hlen)
      (by simp [FixedShape.SegmentsFit]) rfl
  | segments segs =>
    obtain ⟨-, hall, hfit⟩ := hv
    exact emitsAbove_fit (2 ^ n) segs none 0
      (fun s hs => (List.forall_iff_forall_mem.mp hall s hs).2.2.1) hfit rfl
  | sparse entries =>
    obtain ⟨hlt, hnd, -⟩ := hv
    have hl : ((entries.filter fun e => e.2 = 1).map Prod.fst).Nodup :=
      hnd.sublist (List.filter_sublist.map Prod.fst)
    have hsorted := ((sortRows_sorted _).and ((sortRows_perm _).nodup_iff.mpr hl)).imp
      fun h => lt_of_le_of_ne h.1 h.2
    have hbelow : ∀ r ∈ sortRows ((entries.filter fun e => e.2 = 1).map Prod.fst),
        0 ≤ r ∧ r < 2 ^ n := by
      intro r hr
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp ((sortRows_perm _).mem_iff.mp hr)
      exact ⟨Nat.zero_le _,
        List.forall_iff_forall_mem.mp hlt e (List.mem_filter.mp he).1⟩
    simp only [emitSegments]
    exact emitsAbove_fit (2 ^ n) _ none 0
      (fun s hs => by obtain ⟨r, -, rfl⟩ := List.mem_map.mp hs; rfl)
      (rows_fit (2 ^ n) _ 0 hsorted hbelow (Nat.zero_le _)) rfl
  | _ => simp at hb

/-- Shape Π pins on column `c`, where the fixed columns of its table
are valid at `2 ^ n` rows, is valid there for a column type. -/
theorem pin_valid {t : Table} {n c : ℕ} {shape : FixedShape}
    (hv : FixedColumn.ValidAll t.fixed t.virtualLayout n) (hpin : t.pin c = some shape) :
    ∃ ty, shape.Valid ty n := by
  unfold Table.pin at hpin
  obtain ⟨f, hf, rfl⟩ := Option.map_eq_some_iff.mp hpin
  have hfit := List.forall_iff_forall_mem.mp hv.1 f (List.mem_of_find?_eq_some hf)
  unfold FixedColumn.Fits at hfit
  split at hfit
  · exact ⟨_, hfit⟩
  · exact hfit.elim

theorem zeros_cornerPoints : ∀ ns : List ℕ, (ns.map fun _ => 0) ∈ cornerPoints ns
  | [] => by simp [cornerPoints]
  | n :: ns => by
    simp only [cornerPoints, List.map_cons, List.mem_append, List.mem_map]
    exact .inl ⟨_, zeros_cornerPoints ns, rfl⟩

theorem cornerPoints_mem : ∀ {ns : List ℕ}, (ns.map fun _ => 0) ∈ ipoints ns →
    ∀ u ∈ cornerPoints ns, u ∈ ipoints ns
  | [], _, u, hu => by simpa [cornerPoints, ipoints] using hu
  | n :: ns, hz, u, hu => by
    rw [List.map_cons] at hz
    obtain ⟨s, hs, t', ht', heq⟩ := mem_ipoints_cons.mp hz
    simp only [List.cons.injEq] at heq
    obtain ⟨rfl, rfl⟩ := heq
    simp only [cornerPoints, List.mem_append, List.mem_map] at hu
    rcases hu with ⟨u', hu', rfl⟩ | hu
    · exact mem_ipoints_cons.mpr ⟨0, hs, u', cornerPoints_mem ht' u' hu', rfl⟩
    · split at hu
      · rename_i hn
        rw [List.mem_singleton] at hu
        exact mem_ipoints_cons.mpr ⟨1, hn, _, ht', hu⟩
      · cases hu

theorem corners_congr : ∀ (ns : List ℕ) {f g : List ℕ → ℕ},
    (∀ u ∈ cornerPoints ns, f u = g u) → corners ns f = corners ns g
  | [], _, _, _ => rfl
  | n :: ns, f, g, h => by
    have hz : f (0 :: ns.map fun _ => 0) = g (0 :: ns.map fun _ => 0) :=
      h _ (List.mem_append_left _ (List.mem_map.mpr ⟨_, zeros_cornerPoints ns, rfl⟩))
    simp only [corners]
    congr 1
    · split
      · rename_i hn
        rw [h (1 :: ns.map fun _ => 0) (List.mem_append_right _ (by simp [hn])), hz]
      · rfl
    · exact corners_congr ns fun u hu =>
        h (0 :: u) (List.mem_append_left _ (List.mem_map.mpr ⟨u, hu, rfl⟩))

/-- Two functions affine on a box of tuples agree on it where they agree at its corners. -/
theorem affine_eq_of_corners {ns : List ℕ} {f g : List ℕ → ℕ}
    (hf : ∃ a ms, ∀ t ∈ ipoints ns, f t = a + (List.zipWith (· * ·) ms t).sum)
    (hg : ∃ a ms, ∀ t ∈ ipoints ns, g t = a + (List.zipWith (· * ·) ms t).sum)
    (h : ∀ u ∈ cornerPoints ns, f u = g u) : ∀ t ∈ ipoints ns, f t = g t := by
  obtain ⟨a, ms, hf⟩ := hf
  obtain ⟨b, ms', hg⟩ := hg
  intro t ht
  rw [corners_eq ns f a ms hf t ht, corners_eq ns g b ms' hg t ht, corners_congr ns h,
    h _ (zeros_cornerPoints ns)]

theorem dvd_corners {m : ℕ} : ∀ (ns : List ℕ) (f : List ℕ → ℕ),
    (∀ u ∈ cornerPoints ns,
      f u % m = f (ns.map fun _ => 0) % m ∧ f (ns.map fun _ => 0) ≤ f u) →
    ∀ c ∈ corners ns f, m ∣ c
  | [], _, _, c, hc => by simp [corners] at hc
  | n :: ns, f, h, c, hc => by
    simp only [corners, List.mem_cons] at hc
    rcases hc with rfl | hc
    · split
      · rename_i hn
        obtain ⟨hmod, -⟩ := h (1 :: ns.map fun _ => 0) (List.mem_append_right _ (by simp [hn]))
        exact Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq hmod)
      · exact Nat.dvd_zero m
    · refine dvd_corners ns (fun t => f (0 :: t)) (fun u hu => ?_) c hc
      have := h (0 :: u) (List.mem_append_left _ (List.mem_map.mpr ⟨u, hu, rfl⟩))
      simpa only [List.map_cons] using this

theorem sum_zipWith_div {m : ℕ} : ∀ {cs : List ℕ} (t : List ℕ), (∀ c ∈ cs, m ∣ c) →
    (List.zipWith (· * ·) cs t).sum / m = (List.zipWith (· * ·) (cs.map (· / m)) t).sum
  | [], _, _ => by simp
  | _ :: _, [], _ => by simp
  | c :: cs, x :: t, h => by
    have hc := h c List.mem_cons_self
    have hrest := fun c' hc' => h c' (List.mem_cons_of_mem _ hc')
    simp only [List.zipWith_cons_cons, List.sum_cons, List.map_cons]
    rw [Nat.add_div_of_dvd_right (Dvd.dvd.mul_right hc x), sum_zipWith_div t hrest,
      Nat.mul_comm c x, Nat.mul_div_assoc x hc, Nat.mul_comm x]

/-- Function affine on a box of tuples whose values agree modulo `m` stays
affine divided by `m`, each step along a coordinate then a multiple of `m`. -/
theorem affine_div {ns : List ℕ} {f : List ℕ → ℕ} {m : ℕ}
    (hf : ∃ a ms, ∀ t ∈ ipoints ns, f t = a + (List.zipWith (· * ·) ms t).sum)
    (hz : (ns.map fun _ => 0) ∈ ipoints ns)
    (hmod : ∀ t ∈ ipoints ns, f t % m = f (ns.map fun _ => 0) % m) :
    ∃ a ms, ∀ t ∈ ipoints ns, f t / m = a + (List.zipWith (· * ·) ms t).sum := by
  obtain ⟨a, ms, hf⟩ := hf
  have hdvd := dvd_corners ns f fun u hu => by
    have hu' := cornerPoints_mem hz u hu
    refine ⟨hmod u hu', ?_⟩
    rw [hf u hu', hf _ hz, sum_zipWith_zeros]
    omega
  refine ⟨f (ns.map fun _ => 0) / m, (corners ns f).map (· / m), fun t ht => ?_⟩
  rw [corners_eq ns f a ms hf t ht, Nat.add_div_of_dvd_left (dvd_sum_zipWith t hdvd),
    sum_zipWith_div t hdvd]

theorem sum_pointAt : ∀ (ms : List ℕ) (B : List Progression) (u : List ℕ),
    u.length = B.length →
    (List.zipWith (· * ·) ms (pointAt B u)).sum =
      (List.zipWith (· * ·) ms (B.map (·.first))).sum +
        (List.zipWith (· * ·) (List.zipWith (fun m Q => m * Q.step) ms B) u).sum
  | [], _, _, _ => by simp
  | _ :: _, [], [], _ => by simp [pointAt]
  | _ :: _, [], _ :: _, h => by simp at h
  | _ :: _, _ :: _, [], h => by simp at h
  | m :: ms, Q :: B, i :: u, h => by
    rw [pointAt_cons]
    simp only [List.zipWith_cons_cons, List.sum_cons, List.map_cons]
    rw [sum_pointAt ms B u (by simpa using h)]
    ring

/-- Emits of no segments break once, at `k`. -/
theorem emitBreaks_nil (k : ℕ) : emitBreaks k [] = [k] := prefixSums_nil k

/-- Emits of segments `s :: segs` break at `k`, then where `segs` start past `s`'s emits. -/
theorem emitBreaks_cons (k : ℕ) (s : CadenceSegment) (segs : List CadenceSegment) :
    emitBreaks k (s :: segs) =
      k :: emitBreaks (k + s.count * (indicatorOffsets s.values).length) segs :=
  prefixSums_cons _ _ _

theorem head_emitBreaks (k : ℕ) : ∀ segs : List CadenceSegment, k ∈ emitBreaks k segs
  | [] => by rw [emitBreaks_nil]; exact List.mem_singleton_self k
  | _ :: _ => by rw [emitBreaks_cons]; exact List.mem_cons_self

theorem emitBreaks_add : ∀ (a b : ℕ) (segs : List CadenceSegment),
    emitBreaks (a + b) segs = (emitBreaks b segs).map (a + ·)
  | _, _, [] => by simp only [emitBreaks_nil, List.map_cons, List.map_nil]
  | a, b, s :: segs => by
    simp only [emitBreaks_cons, List.map_cons]
    rw [Nat.add_assoc, emitBreaks_add a _ segs]

theorem emitPeriod_pos (segs : List CadenceSegment) : 0 < emitPeriod segs :=
  foldl_lcm_pos _ (fun _ => by omega) segs 1 Nat.one_pos

theorem emitPeriod_cons (s : CadenceSegment) (segs : List CadenceSegment) :
    max (indicatorOffsets s.values).length 1 ∣ emitPeriod (s :: segs) ∧
      emitPeriod segs ∣ emitPeriod (s :: segs) := by
  obtain ⟨h1, h2⟩ := dvd_foldl_lcm
    (fun s : CadenceSegment => max (indicatorOffsets s.values).length 1)
    segs (Nat.lcm 1 (max (indicatorOffsets s.values).length 1))
  refine ⟨Nat.dvd_trans (Nat.dvd_lcm_right _ _) h1, ?_⟩
  exact foldl_lcm_dvd _ segs 1 (Nat.one_dvd _) h2

/-- Emits of cadence segments lie on rows affine in the tuple over a box whose emit
indices, affine in the tuple, keep the origin's side of each segment's first emit
and its residue modulo `emitPeriod`, where the origin's emit is one of theirs. -/
theorem emitAt_affine : ∀ (segs : List CadenceSegment) {ns : List ℕ} (c : ℕ) (cs : List ℕ),
    (ns.map fun _ => 0) ∈ ipoints ns →
    (∀ u ∈ ipoints ns,
      (∀ b ∈ emitBreaks 0 segs, b ≤ c + (List.zipWith (· * ·) cs u).sum ↔ b ≤ c) ∧
        (c + (List.zipWith (· * ·) cs u).sum) % emitPeriod segs = c % emitPeriod segs) →
    (emitAt segs c).isSome →
    ∃ a ms, ∀ u ∈ ipoints ns,
      emitAt segs (c + (List.zipWith (· * ·) cs u).sum) =
        some (a + (List.zipWith (· * ·) ms u).sum)
  | [], _, _, _, _, _, hs => by simp [emitAt] at hs
  | s :: segs, ns, c, cs, hz, hu, hs => by
    obtain ⟨hdm, hdp⟩ := emitPeriod_cons s segs
    have hC : s.count * (indicatorOffsets s.values).length ∈ emitBreaks 0 (s :: segs) := by
      simp only [emitBreaks_cons, Nat.zero_add]
      exact List.mem_cons_of_mem _ (head_emitBreaks _ segs)
    by_cases hcC : c < s.count * (indicatorOffsets s.values).length
    · have hlt : ∀ u ∈ ipoints ns,
          c + (List.zipWith (· * ·) cs u).sum < s.count * (indicatorOffsets s.values).length :=
        fun u hu' => Nat.lt_of_not_le fun hle =>
          absurd ((hu u hu').1 _ hC |>.mp hle) (by omega)
      have hm : 0 < (indicatorOffsets s.values).length := by
        rcases Nat.eq_zero_or_pos (indicatorOffsets s.values).length with h0 | h0
        · rw [h0, Nat.mul_zero] at hcC
          omega
        · exact h0
      have hmax : max (indicatorOffsets s.values).length 1 = (indicatorOffsets s.values).length :=
        by omega
      rw [hmax] at hdm
      have hmod : ∀ u ∈ ipoints ns, (c + (List.zipWith (· * ·) cs u).sum) %
          (indicatorOffsets s.values).length = c % (indicatorOffsets s.values).length :=
        fun u hu' => Nat.ModEq.of_dvd hdm (hu u hu').2
      obtain ⟨a, ms, hdiv⟩ := affine_div
        (f := fun u => c + (List.zipWith (· * ·) cs u).sum) ⟨c, cs, fun _ _ => rfl⟩ hz
        (fun u hu' => by simp only [sum_zipWith_zeros, Nat.add_zero]; exact hmod u hu')
      refine ⟨s.origin + (indicatorOffsets s.values).getD (c % (indicatorOffsets s.values).length) 0
        + a * s.stride, ms.map (· * s.stride), fun u hu' => ?_⟩
      have h1 := hdiv u hu'
      simp only at h1
      simp only [emitAt, hlt u hu', ↓reduceIte]
      rw [h1, hmod u hu']
      have hsm : ∀ (ms : List ℕ) (t : List ℕ),
          (List.zipWith (· * ·) (ms.map (· * s.stride)) t).sum =
            (List.zipWith (· * ·) ms t).sum * s.stride := by
        intro ms t
        induction ms generalizing t with
        | nil => simp
        | cons x ms ih =>
          cases t with
          | nil => simp
          | cons y t =>
            simp only [List.map_cons, List.zipWith_cons_cons, List.sum_cons, ih]
            ring
      rw [hsm]
      congr 1
      ring
    · have hge : ∀ u ∈ ipoints ns,
          s.count * (indicatorOffsets s.values).length ≤ c + (List.zipWith (· * ·) cs u).sum :=
        fun _ _ => by omega
      have hshift : ∀ u ∈ ipoints ns, c + (List.zipWith (· * ·) cs u).sum -
          s.count * (indicatorOffsets s.values).length =
          c - s.count * (indicatorOffsets s.values).length + (List.zipWith (· * ·) cs u).sum :=
        fun _ _ => by omega
      have hs' : (emitAt segs (c - s.count * (indicatorOffsets s.values).length)).isSome := by
        simpa only [emitAt, hcC, ↓reduceIte] using hs
      have hside : ∀ u ∈ ipoints ns,
          (∀ b ∈ emitBreaks 0 segs, b ≤ c - s.count * (indicatorOffsets s.values).length +
              (List.zipWith (· * ·) cs u).sum ↔
            b ≤ c - s.count * (indicatorOffsets s.values).length) ∧
          (c - s.count * (indicatorOffsets s.values).length + (List.zipWith (· * ·) cs u).sum) %
              emitPeriod segs =
            (c - s.count * (indicatorOffsets s.values).length) % emitPeriod segs := by
        intro u hu'
        refine ⟨fun b hb => ?_, ?_⟩
        · have hb' : s.count * (indicatorOffsets s.values).length + b ∈
              emitBreaks 0 (s :: segs) := by
            simp only [emitBreaks_cons, Nat.zero_add]
            refine List.mem_cons_of_mem _ ?_
            rw [← Nat.add_zero (s.count * _), emitBreaks_add]
            exact List.mem_map.mpr ⟨b, hb, rfl⟩
          have := (hu u hu').1 _ hb'
          omega
        · have hmod := Nat.ModEq.of_dvd hdp (hu u hu').2
          refine Nat.ModEq.add_right_cancel' (s.count * (indicatorOffsets s.values).length) ?_
          have e1 : c - s.count * (indicatorOffsets s.values).length +
              (List.zipWith (· * ·) cs u).sum + s.count * (indicatorOffsets s.values).length =
              c + (List.zipWith (· * ·) cs u).sum := by omega
          have e2 : c - s.count * (indicatorOffsets s.values).length +
              s.count * (indicatorOffsets s.values).length = c := by omega
          rw [e1, e2]
          exact hmod
      obtain ⟨a, ms, ih⟩ := emitAt_affine segs (c - s.count * (indicatorOffsets s.values).length)
        cs hz hside hs'
      refine ⟨a, ms, fun u hu' => ?_⟩
      have hn : ¬ c + (List.zipWith (· * ·) cs u).sum <
          s.count * (indicatorOffsets s.values).length := by
        have := hge u hu'
        omega
      simp only [emitAt, hn, ↓reduceIte]
      rw [hshift u hu']
      exact ih u hu'

/-- Segments that emit nothing leave `emitAt` as it is. -/
theorem emitAt_filter : ∀ (segs : List CadenceSegment) (k : ℕ),
    emitAt (segs.filter fun s => 0 < s.count * (indicatorOffsets s.values).length) k =
      emitAt segs k
  | [], _ => rfl
  | s :: segs, k => by
    by_cases hs : 0 < s.count * (indicatorOffsets s.values).length
    · rw [List.filter_cons_of_pos (by simpa using hs)]
      by_cases hk : k < s.count * (indicatorOffsets s.values).length
      · simp only [emitAt, hk, ↓reduceIte]
      · simp only [emitAt, hk, ↓reduceIte]
        exact emitAt_filter segs _
    · rw [List.filter_cons_of_neg (by simpa using hs), emitAt_filter segs k]
      have hc : s.count * (indicatorOffsets s.values).length = 0 := by omega
      simp only [emitAt, hc, Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero]

/-- `emitAt` is `none` from the segments' count of emits on. -/
theorem emitAt_none : ∀ (segs : List CadenceSegment) (k : ℕ), emitCount segs ≤ k →
    emitAt segs k = none
  | [], _, _ => rfl
  | s :: segs, k, h => by
    simp only [emitCount, List.map_cons, List.sum_cons] at h
    have hk : ¬ k < s.count * (indicatorOffsets s.values).length := by omega
    simp only [emitAt, hk, ↓reduceIte]
    exact emitAt_none segs _ (by unfold emitCount; omega)

/-- `emitBreaks` lists one index per segment and one past the last. -/
theorem length_emitBreaks (m : ℕ) (L : List CadenceSegment) :
    (emitBreaks m L).length = L.length + 1 := by
  rw [emitBreaks, prefixSums_length, List.length_map]

/-- Entry `i` of `emitBreaks m L` is `m` plus the emits of `L`'s first `i` segments. -/
theorem emitBreaks_get (m : ℕ) (L : List CadenceSegment) (i : ℕ)
    (hi : i < (emitBreaks m L).length) : (emitBreaks m L)[i] = m + emitCount (L.take i) := by
  have hle : i ≤ (L.map fun s => s.count * (indicatorOffsets s.values).length).length := by
    rw [length_emitBreaks] at hi
    rw [List.length_map]
    omega
  have h := prefixSums_getElem? m _ i hle
  rw [← emitBreaks, List.getElem?_eq_getElem hi, Option.some.injEq] at h
  rw [h, emitCount, List.map_take]

/-- Every entry of `emitBreaks m L` is at least `m`. -/
theorem le_emitBreaks : ∀ (m : ℕ) (L : List CadenceSegment), ∀ x ∈ emitBreaks m L, m ≤ x
  | m, [], x, hx => by
    simp only [emitBreaks_nil, List.mem_singleton] at hx
    omega
  | m, s :: L, x, hx => by
    simp only [emitBreaks_cons, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact le_rfl
    · have := le_emitBreaks _ L x hx
      omega

/-- Segments that each emit give `emitBreaks` rising entries. -/
theorem emitBreaks_rising : ∀ (m : ℕ) (L : List CadenceSegment),
    (∀ s ∈ L, 0 < s.count * (indicatorOffsets s.values).length) →
      (emitBreaks m L).Pairwise (· < ·)
  | _, [], _ => by simp [emitBreaks_nil]
  | m, s :: L, h => by
    simp only [emitBreaks_cons]
    refine List.Pairwise.cons (fun x hx => ?_)
      (emitBreaks_rising _ L fun s' hs' => h s' (List.mem_cons_of_mem _ hs'))
    have := le_emitBreaks _ L x hx
    have := h s List.mem_cons_self
    omega

/-- Emit `k` of segments `L` is segment `i`'s where the segments
before `i` emit at most `k` times and those through `i` more. -/
theorem emitAt_seg : ∀ (L : List CadenceSegment) (i k : ℕ) (hi : i < L.length),
    emitCount (L.take i) ≤ k → k < emitCount (L.take (i + 1)) →
      emitAt L k = some (L[i].origin +
        (k - emitCount (L.take i)) / (indicatorOffsets L[i].values).length * L[i].stride +
          (indicatorOffsets L[i].values).getD
            ((k - emitCount (L.take i)) % (indicatorOffsets L[i].values).length) 0)
  | s :: L, 0, k, _, _, h2 => by
    simp only [emitCount, List.take_zero, List.map_nil, List.sum_nil, Nat.sub_zero,
      List.take_succ_cons, List.map_cons, List.sum_cons, List.getElem_cons_zero,
      Nat.add_zero] at h2 ⊢
    simp only [emitAt, h2, ↓reduceIte]
  | s :: L, i + 1, k, hi, h1, h2 => by
    simp only [emitCount, List.take_succ_cons, List.map_cons, List.sum_cons] at h1 h2 ⊢
    have hk : ¬ k < s.count * (indicatorOffsets s.values).length := by omega
    simp only [emitAt, hk, ↓reduceIte, List.getElem_cons_succ]
    rw [emitAt_seg L i _ (by simpa using hi) (by unfold emitCount; omega)
      (by unfold emitCount; omega)]
    simp only [emitCount, Nat.sub_sub]

/-- `EmitTable.at` reads off the table of segments `segs` the row `emitAt` gives. -/
theorem EmitTable.at_eq (segs : List CadenceSegment) (k : ℕ) :
    (EmitTable.of segs).at k = emitAt segs k := by
  unfold EmitTable.at EmitTable.of
  simp only
  rw [← emitAt_filter segs k]
  generalize hL : segs.filter (fun s => 0 < s.count * (indicatorOffsets s.values).length) = L
  have hlive : ∀ s ∈ L, 0 < s.count * (indicatorOffsets s.values).length := by
    intro s hs
    rw [← hL] at hs
    simpa using (List.mem_filter.mp hs).2
  have hrise : (emitBreaks 0 L).toArray.toList.Pairwise (· < ·) := by
    simpa using emitBreaks_rising 0 L hlive
  have hsize : (emitBreaks 0 L).toArray.size = L.length + 1 := by
    simp [length_emitBreaks]
  have hget : ∀ i (h : i < (emitBreaks 0 L).toArray.size),
      (emitBreaks 0 L).toArray[i] = emitCount (L.take i) := by
    intro i h
    simp only [List.getElem_toArray]
    rw [emitBreaks_get 0 L i (by simpa using h), Nat.zero_add]
  obtain ⟨hsz, hbelow, habove⟩ := lowerBound_spec hrise (k + 1)
  generalize lowerBound (emitBreaks 0 L).toArray (k + 1) = p at hsz hbelow habove ⊢
  by_cases hk : k < emitCount L
  · have hp1 : 1 ≤ p := by
      by_contra h0
      have := habove 0 (by omega) (by omega)
      rw [hget] at this
      simp [emitCount] at this
    have hpL : p ≤ L.length := by
      by_contra hgt
      have := hbelow L.length (by omega) (by omega)
      rw [hget, List.take_length] at this
      omega
    have hi : p - 1 < L.length := by omega
    have hlo := hbelow (p - 1) (by omega) (by omega)
    have hhi := habove p (by omega) le_rfl
    rw [hget] at hlo hhi
    rw [emitAt_seg L (p - 1) k hi (by omega) (by rw [Nat.sub_add_cancel hp1]; omega)]
    have hg : (emitBreaks 0 L).toArray.getD (p - 1) 0 = emitCount (L.take (p - 1)) := by
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by omega), Option.getD_some,
        hget]
    simp only [hg, Array.getD_eq_getD_getElem?, List.getElem?_toArray, List.getElem?_map,
      List.getElem?_eq_getElem hi, Option.map_some, Option.getD_some, List.size_toArray,
      List.getD_eq_getElem?_getD]
  · rw [emitAt_none L k (by omega)]
    have hpL : p = L.length + 1 := by
      by_contra hne
      have := habove L.length (by omega) (by omega)
      rw [hget, List.take_length] at this
      omega
    simp [hpL]

/-- Where `boxMiss` finds no miss on the pieces `cutBoxWithin` cuts an emit
box into, every emit of the box is the segments' emit of its index on its
row. The identity checked at the corners of each piece holds on all of it. -/
theorem boxMiss_spec {segs : List CadenceSegment} {e : EmitBox} {bound : ℕ}
    {pieces : List (List Progression)}
    (hp : cutBoxWithin bound e.counts
      [⟨rising (emitBreaks 0 segs), rising_lt _, emitPeriod segs, e.rank, e.rankSteps, 1, []⟩] =
        some pieces)
    (hm : boxMiss (EmitTable.of segs) pieces e = none) :
    ∀ t ∈ ipoints e.counts, emitAt segs (e.rankAt t) = some (e.rowAt t) := by
  obtain ⟨rfl, -⟩ := cutBoxWithin_eq _ _ _ hp
  unfold boxMiss at hm
  simp only [EmitTable.at_eq] at hm
  intro t ht
  obtain ⟨B, hB, htB⟩ := exists_box
    [⟨rising (emitBreaks 0 segs), rising_lt _, emitPeriod segs, e.rank, e.rankSteps, 1, []⟩] ht
  obtain ⟨u, hu, rfl⟩ := points_pointAt htB
  have hcorner : ∀ u' ∈ cornerPoints (B.map (·.count)),
      emitAt segs (e.rankAt (pointAt B u')) = some (e.rowAt (pointAt B u')) := by
    have hB' := List.findSome?_eq_none_iff.mp hm B hB
    intro u' hu'
    have := List.findSome?_eq_none_iff.mp hB' u' hu'
    by_cases hb : (emitAt segs (e.rankAt (pointAt B u')) == some (e.rowAt (pointAt B u'))) = true
    · exact beq_iff_eq.mp hb
    · simp [hb] at this
  have hz := zeros_box (count_of_cutBox hB)
  have hzz : (B.map (·.count)).map (fun _ => 0) = B.map (fun _ => 0) := by
    rw [List.map_map]
    rfl
  have hz' : ((B.map (·.count)).map fun _ => 0) ∈ ipoints (B.map (·.count)) := by
    rw [hzz]
    exact hz
  have hlen : ∀ u' ∈ ipoints (B.map (·.count)), u'.length = B.length := fun u' hu' => by
    simpa using length_of_ipoints hu'
  have hK : ∀ u' ∈ ipoints (B.map (·.count)), e.rankAt (pointAt B u') =
      e.rankAt (pointAt B (B.map fun _ => 0)) +
        (List.zipWith (· * ·) (List.zipWith (fun m Q => m * Q.step) e.rankSteps B) u').sum := by
    intro u' hu'
    unfold EmitBox.rankAt
    rw [sum_pointAt _ _ _ (hlen u' hu'), sum_pointAt _ _ _ (hlen _ hz), sum_zipWith_zeros]
    ring
  have hF : ∀ u' ∈ ipoints (B.map (·.count)), e.rowAt (pointAt B u') =
      e.row + (List.zipWith (· * ·) e.rowSteps (B.map (·.first))).sum +
        (List.zipWith (· * ·) (List.zipWith (fun m Q => m * Q.step) e.rowSteps B) u').sum := by
    intro u' hu'
    unfold EmitBox.rowAt
    rw [sum_pointAt _ _ _ (hlen u' hu'), Nat.add_assoc]
  have hP := emitPeriod_pos segs
  obtain ⟨a, ms, hG⟩ := emitAt_affine segs (e.rankAt (pointAt B (B.map fun _ => 0)))
    (List.zipWith (fun m Q => m * Q.step) e.rankSteps B) hz' (fun u' hu' => by
      obtain ⟨hside, hmod⟩ := cutBox_value hB (pointAt_mem hu') (pointAt_mem hz)
        List.mem_cons_self Nat.one_pos
      replace hmod := hmod (by simp)
      rw [show max (emitPeriod segs) 1 = emitPeriod segs by omega] at hmod
      rw [← hK u' hu']
      exact ⟨fun b hb => hside b (mem_rising.mpr hb), hmod⟩)
    (by have := hcorner _ (zeros_cornerPoints _); rw [hzz] at this; rw [this]; rfl)
  have heq := affine_eq_of_corners (f := fun u' => e.rowAt (pointAt B u'))
    (g := fun u' => a + (List.zipWith (· * ·) ms u').sum)
    ⟨_, _, hF⟩ ⟨a, ms, fun _ _ => rfl⟩ (fun u' hu' => by
      have h1 := hcorner u' hu'
      have h2 := hG u' (cornerPoints_mem hz' u' hu')
      rw [← hK u' (cornerPoints_mem hz' u' hu'), h1] at h2
      exact Option.some.inj h2) u hu
  rw [hK u hu, hG u hu]
  exact congrArg some heq.symm

theorem find_zip_self (p : ℕ × ℕ → Bool) (hp : ∀ a, p (a, a) = false) :
    ∀ l : List ℕ, (l.zip l).find? p = none
  | [] => rfl
  | a :: l => by
    rw [List.zip_cons_cons, List.find?_cons, hp a]
    exact find_zip_self p hp l

/-- Where `selectorShape` accepts, the endpoint's selector is a column of the table
pinned to the shape given, a bounded indicator shape fitting the height. -/
theorem selectorShape_ok {index : ℕ} {t : Table} {o next : Certificate.Offsets} {n : ℕ}
    {what : String} {spec : BusSpec} {shape : FixedShape}
    (h : selectorShape index t o next n what spec = .ok shape) :
    ∃ c, spec.selector = some c ∧ o.columns ≤ c ∧ c < next.columns ∧ t.pin c = some shape ∧
      BoundedShape shape = true ∧ OrderedShape n shape := by
  unfold selectorShape at h
  simp only at h
  split at h
  · rename_i c hc
    obtain ⟨⟨⟩, h4, h⟩ := bind_ok.mp h
    rw [require_ok, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at h4
    split at h
    · rename_i shape' hp
      obtain ⟨⟨⟩, h5, h⟩ := bind_ok.mp h
      rw [require_ok, Bool.and_eq_true, decide_eq_true_eq] at h5
      simp only [pure, Except.pure, Except.ok.injEq] at h
      subst h
      exact ⟨c, hc, h4.1, h4.2, hp, h5.1, h5.2⟩
    · simp [throw, throwThe, MonadExceptOf.throw] at h
  · simp [throw, throwThe, MonadExceptOf.throw] at h

/-- Where `endpointShape` accepts, the endpoint is on bus `want`, a `Permutation`
endpoint of one selector keying `slots` then the rank of `side`, its selector
a column of the table pinned to a bounded indicator shape fitting the height. -/
theorem endpointShape_ok {index : ℕ} {t : Table} {o next : Certificate.Offsets} {n : ℕ}
    {want : String} {side : Side} {slots : List Slot} {left : ℕ} {bus : String} {spec : BusSpec}
    {shape : FixedShape}
    (h : endpointShape index t o next n want side slots left bus spec = .ok shape) :
    bus = want ∧ spec.kind = .permutation ∧ spec.recvSelector = none ∧
      spec.slots = slots ++ [.emitRank] ∧ spec.rankSide = some side ∧
      ∃ c, spec.selector = some c ∧ o.columns ≤ c ∧ c < next.columns ∧ t.pin c = some shape ∧
        BoundedShape shape = true ∧ OrderedShape n shape := by
  unfold endpointShape at h
  simp only at h
  obtain ⟨⟨⟩, h1, h⟩ := bind_ok.mp h
  obtain ⟨⟨⟩, h2, h⟩ := bind_ok.mp h
  obtain ⟨⟨⟩, h3, h⟩ := bind_ok.mp h
  rw [require_ok, beq_iff_eq] at h1
  rw [require_ok, Bool.and_eq_true, beq_iff_eq, Option.isNone_iff_eq_none] at h2
  rw [require_ok, Bool.and_eq_true, beq_iff_eq, beq_iff_eq] at h3
  exact ⟨h1, h2.1, h2.2, h3.1, h3.2, selectorShape_ok h⟩

/-- Where `shapeEmits` accepts, the shape emits `count` times, and at each index
tuple of each box its emit of the tuple's index is on the tuple's row. -/
theorem shapeEmits_ok {index : ℕ} {what : String} {shape : FixedShape} {count : ℕ}
    {boxes : List EmitBox} (h : shapeEmits index what shape count boxes cutBound = .ok ()) :
    emitCount (emitSegments shape) = count ∧ ∀ e ∈ boxes, ∀ u ∈ ipoints e.counts,
      emitAt (emitSegments shape) (e.rankAt u) = some (e.rowAt u) := by
  unfold shapeEmits at h
  simp only at h
  obtain ⟨⟨⟩, hcnt, h⟩ := bind_ok.mp h
  rw [require_ok, beq_iff_eq] at hcnt
  obtain ⟨⟨⟩, h, -⟩ := bind_ok.mp h
  refine ⟨hcnt, fun e he => ?_⟩
  have := forIn_each (by yields) h e he
  split at this
  · rename_i pieces hpieces
    split at this
    · simp [throw, throwThe, MonadExceptOf.throw] at this
    · exact boxMiss_spec hpieces (by assumption)
  · simp [throw, throwThe, MonadExceptOf.throw] at this

/-- Demand `d` holds the endpoint G demands as `w` with its rows in boxes,
on one bus, side and slots, its key leaving out as many arguments, with as
many emits, each of `w`'s rows the row of a box's emit of the same index. -/
def Covers (d : Demand) (w : Wanted) : Prop :=
  d.bus = w.bus ∧ d.side = w.side ∧ d.slots = w.slots ∧ d.left = w.left ∧
    d.count = w.rows.length ∧
    ∀ k (hk : k < w.rows.length), ∃ e ∈ d.boxes, ∃ t ∈ ipoints e.counts,
      e.rankAt t = k ∧ e.rowAt t = w.rows[k]

/-- Where `endpointDemand` accepts a demand covering `w` on a table Π admits at `2 ^ n`
rows, `endpoint` accepts `w`, the selector's emits and `w`'s rows agreeing index by index. -/
theorem endpoint_of_demand {index : ℕ} {t : Table} {o next : Certificate.Offsets} {n : ℕ}
    {d : Demand} {w : Wanted} {bus : String} {spec : BusSpec}
    (h : endpointDemand index t o next n d bus spec cutBound = .ok ())
    (hadm : admits t n = true) (hc : Covers d w) :
    endpoint index t o next n w bus spec = .ok () := by
  obtain ⟨hb, hs, hsl, hleft, hcount, hcov⟩ := hc
  unfold endpointDemand at h
  obtain ⟨shape, hshape, h⟩ := bind_ok.mp h
  obtain ⟨hcnt, hbox⟩ := shapeEmits_ok h
  obtain ⟨-, -, -, -, -, _, -, -, -, hpin, hbd, -⟩ := endpointShape_ok hshape
  obtain ⟨ty, hvalid⟩ := pin_valid (admits_iff.mp hadm).1 hpin
  have hrows : emitRows n (some shape) = w.rows := by
    rw [emitRows_segments hbd]
    apply List.ext_getElem
    · rw [length_emitRows, hcnt, hcount]
    · intro k h1 h2
      obtain ⟨e, he, u, hu, hk, hy⟩ := hcov k h2
      have := hbox e he u hu
      rw [hk, emitAt_get n, List.getElem?_eq_getElem h1, hy] at this
      exact Option.some.inj this
  have hinc : increasing w.rows = true := by
    rw [increasing_iff, ← hrows, emitRows_segments hbd]
    exact (emitsAbove_spec n _ none (valid_emitsAbove hbd hvalid)).2
  unfold endpoint
  rw [← hb, ← hs, ← hsl, ← hleft, hshape]
  simp only [bind, Except.bind, require, hinc, ↓reduceIte, pure, Except.pure, hrows]
  rw [find_zip_self _ (fun a => by simp) w.rows]
  simp

theorem map_range_getD {α : Type} (d : α) (l : List α) :
    (List.range l.length).map (l.getD · d) = l :=
  List.ext_getElem (by simp) fun i _ h2 => by
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]

theorem filterMap_range_getD {α : Type} (d : α) (p : α → Bool) (l : List α) :
    ((List.range l.length).filterMap fun q => if p (l.getD q d) then some q else none).map
      (l.getD · d) = l.filter p := by
  rw [List.map_filterMap]
  have hfun : (fun q => (if p (l.getD q d) then some q else none).map (l.getD · d)) =
      (fun x => if p x then some x else none) ∘ (l.getD · d) := by
    funext q
    simp only [Function.comp_apply]
    split <;> rfl
  rw [hfun, ← List.filterMap_map, map_range_getD]
  exact congrFun List.filterMap_eq_filter l

/-- Passes of scope `owner` in G's order are the points of its
frame boxes, each once, the boxes of one cut of the scope's loop. -/
theorem scope_boxes {env : Env}
    (h : passClasses env.cx env.index env.table env.base env.body fixed cutBound = .ok env.lcs)
    (hlen : env.body.loops.length = env.table.loops.length) (owner : Option ℕ) :
    (∀ x, x ∈ passList env.lcs env.table.loops.length owner ↔
      ∃ D ∈ frameBoxes env.lcs owner, x ∈ points D) ∧
    (passList env.lcs env.table.loops.length owner).Pairwise (fun a b => lexLt a b = true) ∧
    ((frameBoxes env.lcs owner).flatMap points).Nodup ∧
    ∃ ns reads, ∀ D ∈ frameBoxes env.lcs owner, D ∈ cutBox ns reads := by
  cases owner with
  | none =>
    refine ⟨fun x => by simp [passList, frameBoxes, points], by simp [passList],
      by simp [frameBoxes, points], [], [], fun D hD => ?_⟩
    simp only [frameBoxes, List.mem_singleton] at hD
    subst hD
    simp [cutBox]
  | some p =>
    have hsize := (passClasses_at h hlen).1
    by_cases hp : p < env.lcs.size
    · obtain ⟨hmem, hsort, -⟩ := passList_spec h hlen p hp
      obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hcls⟩ := loop_at h hlen (by omega) hp
      have hbox : env.lcs[p].classes.map PassClass.box =
          cutBox env.lcs[p].dims env.lcs[p].reads := by
        rw [hcls, List.map_map]
        exact List.map_id' _
      have hsub : (frameBoxes env.lcs (some p)).Sublist
          (cutBox env.lcs[p].dims env.lcs[p].reads) := by
        simp only [frameBoxes, Array.getElem?_eq_getElem hp, Option.map_some, Option.getD_some]
        rw [← hbox]
        exact List.filter_sublist.map _
      refine ⟨fun x => ?_, hsort, (hsub.flatMap points).nodup
        ((cutBox_perm _ _).nodup_iff.mpr (nodup_ipoints _)), _, _, fun D hD => hsub.subset hD⟩
      rw [hmem x]
      constructor
      · rintro ⟨C, hC, hm, hx⟩
        refine ⟨C.box, ?_, hx⟩
        simp only [frameBoxes, Array.getElem?_eq_getElem hp, Option.map_some, Option.getD_some,
          List.mem_map, List.mem_filter]
        exact ⟨C, ⟨hC, hm⟩, rfl⟩
      · rintro ⟨D, hD, hx⟩
        obtain ⟨C, hC, hm, rfl⟩ := frameBoxes_mem hp D hD
        exact ⟨C, hC, hm, hx⟩
    · have hfb : frameBoxes env.lcs (some p) = [] := by
        simp [frameBoxes, Array.getElem?_eq_none_iff.mpr (show env.lcs.size ≤ p by omega)]
      have hpl : passList env.lcs env.table.loops.length (some p) = [] := by
        cases hfuel : env.table.loops.length with
        | zero => rfl
        | succ f => simp [passList, Array.getElem?_eq_none_iff.mpr (show env.lcs.size ≤ p by omega)]
      rw [hfb, hpl]
      exact ⟨fun x => by simp, List.Pairwise.nil, List.nodup_nil, [], [], fun D hD => by cases hD⟩

/-- Selector or guard `rows` that the cut of scope `owner`'s loop reads takes one
value on the points of each of its frame boxes, the value on the box's first point. -/
theorem scope_marks {env : Env} (hcx : env.cx = Context.of env.cx.graph)
    (h : passClasses env.cx env.index env.table env.base env.body fixed cutBound = .ok env.lcs)
    (hlen : env.body.loops.length = env.table.loops.length) {owner : Option ℕ} {rows : Graph.Rows}
    (hsel : ∀ p, owner = some p → p < env.lcs.size →
      rows ∈ marksOn env.cx env.table env.base p) :
    ∀ D ∈ frameBoxes env.lcs owner, ∀ x ∈ points D,
      Graph.marks env.cx.graph (passInside env.lcs x env.table.loops.length owner) rows =
        Graph.marks env.cx.graph
          (passInside env.lcs (pointAt D (D.map fun _ => 0)) env.table.loops.length owner)
          rows := by
  intro D hD x hx
  cases owner with
  | none =>
    simp only [frameBoxes, List.mem_singleton] at hD
    subst hD
    simp only [points, List.mem_singleton] at hx
    subst hx
    rfl
  | some p =>
    by_cases hp : p < env.lcs.size
    · obtain ⟨C, hC, hm, rfl⟩ := frameBoxes_mem hp D hD
      exact marks_stable hcx h hlen hp (hsel p rfl hp) hC hm hx
        (first_mem (classes_cut h hlen hp C hC))
    · simp [frameBoxes, Array.getElem?_eq_none_iff.mpr (show env.lcs.size ≤ p by omega)] at hD

/-- Count of the passes of boxes `boxes` before a pass, and the row of the pass in its
block, are affine in its index tuple on each of the frame boxes of scope `owner`. -/
theorem scope_affine {env : Env}
    (h : passClasses env.cx env.index env.table env.base env.body fixed cutBound = .ok env.lcs)
    (hlen : env.body.loops.length = env.table.loops.length) {owner : Option ℕ}
    {boxes : List (List Progression)} (hsub : ∀ D ∈ boxes, D ∈ frameBoxes env.lcs owner) :
    ∀ D ∈ boxes,
      (∃ a ms, ∀ t ∈ ipoints (D.map (·.count)),
        (boxes.map fun D' => lexCount D' (pointAt D t)).sum =
          a + (List.zipWith (· * ·) ms t).sum) ∧
      ∃ a ms, ∀ t ∈ ipoints (D.map (·.count)),
        passRow env.lcs (pointAt D t) env.table.loops.length owner =
          a + (List.zipWith (· * ·) ms t).sum := by
  obtain ⟨-, -, -, ns, reads, hcut⟩ := scope_boxes h hlen owner
  intro D hD
  refine ⟨?_, ?_⟩
  · obtain ⟨a, ms, -, hsum⟩ := affine_sum 1 (D.map (·.count))
      (fun D' t => lexCount D' (pointAt D t)) boxes fun D' hD' => by
        obtain ⟨a, ms, hD'⟩ := lexCount_affine ns reads (hcut D (hsub D hD)) (hcut D' (hsub D' hD'))
        exact ⟨a, ms, fun x _ => Nat.one_dvd x, hD'⟩
    exact ⟨a, ms, hsum⟩
  · cases owner with
    | none => exact ⟨0, [], fun t _ => by simp [passRow]⟩
    | some p =>
      have hp : p < env.lcs.size := by
        by_contra hp
        have := hsub D hD
        simp [frameBoxes, Array.getElem?_eq_none_iff.mpr (show env.lcs.size ≤ p by omega)] at this
      obtain ⟨C, hC, hm, hCD⟩ := frameBoxes_mem hp D (hsub D hD)
      refine ⟨(rowForm env.lcs env.table.loops.length (some p)).1 +
          (List.zipWith (· * ·) (rowForm env.lcs env.table.loops.length (some p)).2
            (D.map (·.first))).sum,
        List.zipWith (fun m Q => m * Q.step) (rowForm env.lcs env.table.loops.length (some p)).2 D,
        fun t ht => ?_⟩
      have hpt : pointAt D t ∈ points C.box := by
        rw [hCD]
        exact pointAt_mem ht
      have hrow := passRow_form h hlen p hp (pointAt D t) ⟨C, hC, hm, hpt⟩
      rw [sum_pointAt _ _ _ (by simpa using length_of_ipoints ht), ← Nat.add_assoc] at hrow
      exact hrow.symm

/-- Passes of a sorted list `PL` whose points are the points of boxes `FB`,
each once, that predicate `P` marks are the points of the boxes `P` marks at
their first point, where `P` takes one value on each box. The `i`-th of them
is the point of one of those boxes before which they hold `i` points. -/
theorem marked_count {PL : List (List ℕ)} {FB boxes : List (List Progression)}
    {P : List ℕ → Bool} (hmem : ∀ x, x ∈ PL ↔ ∃ D ∈ FB, x ∈ points D)
    (hsort : PL.Pairwise (fun a b => lexLt a b = true)) (hnodup : (FB.flatMap points).Nodup)
    (hstep : ∀ D ∈ FB, ∀ Q ∈ D, 0 < Q.step) (hlenD : ∀ D ∈ FB, ∀ D' ∈ FB, D.length = D'.length)
    (hconst : ∀ D ∈ FB, ∀ x ∈ points D, P x = P (pointAt D (D.map fun _ => 0)))
    (hboxes : boxes = FB.filter fun D => P (pointAt D (D.map fun _ => 0))) :
    (PL.filter P).length = (boxes.map fun D => (D.map (·.count)).prod).sum ∧
      ∀ i (hi : i < (PL.filter P).length), ∃ D ∈ boxes, ∃ t ∈ ipoints (D.map (·.count)),
        (boxes.map fun D' => lexCount D' (pointAt D t)).sum = i ∧
          pointAt D t = (PL.filter P)[i] := by
  have hsub : ∀ D ∈ boxes, D ∈ FB := fun D hD => by
    rw [hboxes] at hD
    exact (List.mem_filter.mp hD).1
  have hT : (PL.filter P).Pairwise (fun a b => lexLt a b = true) := hsort.filter _
  have hDs : (boxes.flatMap points).Nodup := by
    rw [hboxes]
    exact (List.filter_sublist.flatMap points).nodup hnodup
  have hmemT : ∀ x, x ∈ PL.filter P ↔ ∃ D ∈ boxes, x ∈ points D := by
    intro x
    rw [List.mem_filter, hmem x, hboxes]
    constructor
    · rintro ⟨⟨D, hD, hx⟩, hPx⟩
      refine ⟨D, List.mem_filter.mpr ⟨hD, ?_⟩, hx⟩
      rw [← hconst D hD x hx]
      exact hPx
    · rintro ⟨D, hD, hx⟩
      obtain ⟨hD, hPD⟩ := List.mem_filter.mp hD
      exact ⟨⟨D, hD, hx⟩, by rw [hconst D hD x hx]; exact hPD⟩
  refine ⟨?_, fun i hi => ?_⟩
  · have := length_filter_boxes (nodup_of_sorted hT) hDs hmemT (fun _ => true)
    simp only [List.filter_true] at this
    rw [this]
    exact congrArg List.sum (List.map_congr_left fun D _ => length_points D)
  · obtain ⟨D, hD, hx⟩ := (hmemT _).mp (List.getElem_mem hi)
    obtain ⟨t, ht, hxt⟩ := points_pointAt hx
    refine ⟨D, hD, t, ht, ?_, hxt.symm⟩
    rw [← hxt]
    have hcount : (boxes.map fun D' => lexCount D' (PL.filter P)[i]).sum =
        ((PL.filter P).filter (lexLt · (PL.filter P)[i])).length := by
      rw [length_filter_boxes (nodup_of_sorted hT) hDs hmemT]
      refine congrArg List.sum (List.map_congr_left fun D' hD' => ?_)
      refine lexCount_count D' _ (hstep D' (hsub D' hD')) ?_
      rw [length_of_points hx]
      exact hlenD D (hsub D hD) D' (hsub D' hD')
    rw [hcount, filter_before hT i hi, List.length_take, Nat.min_eq_left (Nat.le_of_lt hi)]

/-- Where `Env.markedBoxes` accepts the frame boxes of scope `owner` a selector
marks, `Env.runsOn` accepts the frames of their passes in G's order, as many as
the boxes hold. The `i`-th is the frame of a pass of a box before which the boxes hold
`i` passes, on that pass's row, and the pass is the one the scope's list of passes
holds at that frame. Each pass of the boxes is the pass at one of those frames. -/
theorem runsOn_marked {env : Env} (hcx : env.cx = Context.of env.cx.graph)
    (h : passClasses env.cx env.index env.table env.base env.body fixed cutBound = .ok env.lcs)
    (hlen : env.body.loops.length = env.table.loops.length) {owner : Option ℕ}
    {rows : Graph.Rows} {what : String}
    (hsel : ∀ p, owner = some p → p < env.lcs.size →
      rows ∈ marksOn env.cx env.table env.base p)
    {boxes : List (List Progression)} (hb : env.markedBoxes owner rows what = .ok boxes) :
    boxes.Sublist (frameBoxes env.lcs owner) ∧
    ∃ frames, env.runsOn owner rows what = .ok frames ∧
      frames.length = (boxes.map fun D => (D.map (·.count)).prod).sum ∧
      (∀ i (hi : i < frames.length), ∃ D ∈ boxes, ∃ t ∈ ipoints (D.map (·.count)),
        (boxes.map fun D' => lexCount D' (pointAt D t)).sum = i ∧
          env.frameRow owner frames[i] =
            passRow env.lcs (pointAt D t) env.table.loops.length owner ∧
          (passList env.lcs env.table.loops.length owner)[frames[i]]? = some (pointAt D t)) ∧
      ∀ D ∈ boxes, ∀ x ∈ points D, ∃ (i : ℕ) (_ : i < frames.length),
        (passList env.lcs env.table.loops.length owner)[frames[i]]? = some x := by
  obtain ⟨hmemPL, hsort, hnodup, ns, reads, hcut⟩ := scope_boxes h hlen owner
  have hstab := scope_marks hcx h hlen hsel
  set P : List ℕ → Bool := fun x =>
    Graph.marks env.cx.graph (passInside env.lcs x env.table.loops.length owner) rows ==
      some true with hP
  unfold Env.markedBoxes at hb
  have hdec : ∀ D ∈ frameBoxes env.lcs owner, ∃ m, Graph.marks env.cx.graph
      (passInside env.lcs (pointAt D (D.map fun _ => 0)) env.table.loops.length owner) rows =
      some m := by
    intro D hD
    obtain ⟨o, ho, -⟩ := filterMapM_ok hb D hD
    revert ho
    cases Graph.marks env.cx.graph
      (passInside env.lcs (pointAt D (D.map fun _ => 0)) env.table.loops.length owner) rows with
    | none =>
      intro ho
      simp [throw, throwThe, MonadExceptOf.throw] at ho
    | some m => exact fun _ => ⟨m, rfl⟩
  have hboxes : boxes = (frameBoxes env.lcs owner).filter
      fun D => P (pointAt D (D.map fun _ => 0)) := by
    rw [filterMapM_eq (l := frameBoxes env.lcs owner)
      (g := fun D => if P (pointAt D (D.map fun _ => 0)) then some D else none) ?_] at hb
    · rw [← Except.ok.inj hb]
      exact congrFun List.filterMap_eq_filter _
    · intro D hD
      obtain ⟨m, hm⟩ := hdec D hD
      simp only [hP, hm]
      cases m <;> simp <;> rfl
  have hsubB : ∀ D ∈ boxes, D ∈ frameBoxes env.lcs owner := fun D hD => by
    rw [hboxes] at hD
    exact (List.mem_filter.mp hD).1
  obtain ⟨hcount, hrank⟩ := marked_count (P := P) hmemPL hsort hnodup
    (fun D hD => step_of_cutBox (hcut D hD))
    (fun D hD D' hD' => by rw [length_of_cutBox (hcut D hD), length_of_cutBox (hcut D' hD')])
    (fun D hD x hx => by simp only [hP]; rw [hstab D hD x hx]) hboxes
  have hPL : ∀ q (hq : q < (passList env.lcs env.table.loops.length owner).length),
      (env.frames.at owner q).map (·.row) =
        some (passRow env.lcs (passList env.lcs env.table.loops.length owner)[q]
          env.table.loops.length owner) := by
    intro q hq
    rw [at_eq owner q, List.getElem?_eq_getElem hq, Option.map_some,
      Option.map_some]
    rfl
  set frames := (List.range (passList env.lcs env.table.loops.length owner).length).filterMap
    fun q => if P ((passList env.lcs env.table.loops.length owner).getD q []) then some q
      else none with hframes
  have hmap := filterMap_range_getD [] P (passList env.lcs env.table.loops.length owner)
  rw [← hframes] at hmap
  have hlt : ∀ q ∈ frames, q < (passList env.lcs env.table.loops.length owner).length := by
    intro q hq
    rw [hframes] at hq
    obtain ⟨q', hq', hqq⟩ := List.mem_filterMap.mp hq
    split at hqq
    · cases hqq
      exact List.mem_range.mp hq'
    · cases hqq
  refine ⟨hboxes ▸ List.filter_sublist, frames, ?_, ?_, fun i hi => ?_, fun D hD x hx => ?_⟩
  · unfold Env.runsOn
    rw [size_eq owner]
    refine filterMapM_eq fun q hq => ?_
    have hq' := List.mem_range.mp hq
    rw [at_eq owner q, List.getElem?_eq_getElem hq', Option.map_some,
      Option.map_some]
    obtain ⟨D, hD, hx⟩ := (hmemPL _).mp (List.getElem_mem hq')
    obtain ⟨m, hm⟩ := hdec D hD
    have hmx := (hstab D hD _ hx).trans hm
    have hget : (passList env.lcs env.table.loops.length owner).getD q [] =
        (passList env.lcs env.table.loops.length owner)[q] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hq', Option.getD_some]
    simp only [passFrame, hget, hP, hmx]
    cases m <;> rfl
  · rw [← List.length_map (f := ((passList env.lcs env.table.loops.length owner).getD · [])),
      hmap, hcount]
  · have hi' : i < ((passList env.lcs env.table.loops.length owner).filter P).length := by
      rw [← hmap, List.length_map]
      exact hi
    obtain ⟨D, hD, t, ht, hr, hpt⟩ := hrank i hi'
    have hq := hlt _ (List.getElem_mem hi)
    have hx : (passList env.lcs env.table.loops.length owner)[frames[i]] =
        ((passList env.lcs env.table.loops.length owner).filter P)[i] := by
      have := congrArg (·[i]?) hmap
      simp only [List.getElem?_map, List.getElem?_eq_getElem hi, Option.map_some,
        List.getElem?_eq_getElem hi'] at this
      rw [← Option.some.inj this, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hq,
        Option.getD_some]
    refine ⟨D, hD, t, ht, hr, ?_, by rw [List.getElem?_eq_getElem hq, hx, hpt]⟩
    unfold Env.frameRow
    rw [hPL _ hq, Option.getD_some, hx, hpt]
  · have hDF := hsubB D hD
    have hPx : P x = true := by
      have hPD : P (pointAt D (D.map fun _ => 0)) = true := by
        rw [hboxes] at hD
        exact (List.mem_filter.mp hD).2
      rw [← hPD]
      simp only [hP]
      rw [hstab D hDF x hx]
    have hxm : x ∈ (passList env.lcs env.table.loops.length owner).filter P :=
      List.mem_filter.mpr ⟨(hmemPL x).mpr ⟨D, hDF, hx⟩, hPx⟩
    rw [← hmap] at hxm
    obtain ⟨q, hq, hqx⟩ := List.mem_map.mp hxm
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hq
    have hql := hlt _ (List.getElem_mem hi)
    refine ⟨i, hi, ?_⟩
    rw [List.getElem?_eq_getElem hql, ← hqx, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hql, Option.getD_some]

theorem everyBlock_length (h : Certificate.Height) (rows : List ℕ) :
    (everyBlock h rows).length = h.blocks * rows.length := by
  simp [everyBlock]

/-- Row `j` of block `blk` among the rows `everyBlock` repeats in every block. -/
theorem everyBlock_getElem? (h : Certificate.Height) (rows : List ℕ) {blk j : ℕ}
    (hb : blk < h.blocks) (hj : j < rows.length) :
    (everyBlock h rows)[blk * rows.length + j]? = some (blk * h.block + rows[j]) := by
  have := (flatMap_uniform (fun blk => rows.map (blk * h.block + ·)) (n := rows.length)
    (fun _ => List.length_map ..) (List.range h.blocks)).2 blk (by simpa using hb) j hj
  unfold everyBlock
  rw [this, List.getElem_range, List.getElem?_map, List.getElem?_eq_getElem hj, Option.map_some]

/-- Boxes `answerDemands` gives an answer, one per row of a block over
the table's blocks, cover the endpoint `answers` gives it in every block. -/
theorem covers_blocks (h : Certificate.Height) (e : RunEnd) :
    Covers ⟨e.bus, e.side, e.slots, e.left, h.blocks * e.rows.length,
        e.rows.zipIdx.map fun (r, j) => ⟨[h.blocks], r, [h.block], j, [e.rows.length]⟩⟩
      ⟨e.bus, e.side, e.slots, e.left, everyBlock h e.rows⟩ := by
  refine ⟨rfl, rfl, rfl, rfl, (everyBlock_length h e.rows).symm, fun k hk => ?_⟩
  have hk' : k < h.blocks * e.rows.length := by
    have := everyBlock_length h e.rows
    simp only at hk
    omega
  have hm : 0 < e.rows.length := Nat.pos_of_ne_zero fun h0 => by rw [h0] at hk'; omega
  have hblk : k / e.rows.length < h.blocks := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hk')
  have hj := Nat.mod_lt k hm
  refine ⟨⟨[h.blocks], e.rows[k % e.rows.length], [h.block], k % e.rows.length,
    [e.rows.length]⟩, List.mem_map.mpr ⟨(e.rows[k % e.rows.length], k % e.rows.length),
      List.mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem hj), rfl⟩,
    [k / e.rows.length], mem_ipoints_cons.mpr ⟨_, hblk, [], by simp [ipoints], rfl⟩, ?_, ?_⟩
  · simp only [EmitBox.rankAt, List.zipWith_cons_cons, List.zipWith_nil_right, List.sum_cons,
      List.sum_nil, Nat.add_zero]
    rw [Nat.add_comm, Nat.div_add_mod]
  · have := everyBlock_getElem? h e.rows hblk hj
    rw [Nat.div_add_mod'] at this
    simp only [EmitBox.rowAt, List.zipWith_cons_cons, List.zipWith_nil_right, List.sum_cons,
      List.sum_nil, Nat.add_zero]
    have hget := Option.some.inj ((List.getElem?_eq_getElem hk).symm.trans this)
    simp only at hget
    rw [hget]
    ring

/-- Where `answerDemands` accepts, `answers` accepts with an endpoint covered by each demand. -/
theorem answers_of_demands {env : Env} {b : Certificate.Body} {o : Certificate.Offsets}
    {h : Certificate.Height} {opens : List ℕ} {ds : List Demand}
    (hd : answerDemands env b o h opens = .ok ds) :
    ∃ ws, answers env b o h opens = .ok ws ∧ List.Forall₂ Covers ds ws := by
  unfold answerDemands at hd
  obtain ⟨ends, hends, hd⟩ := bind_ok.mp hd
  simp only [pure, Except.pure, Except.ok.injEq] at hd
  subst hd
  refine ⟨ends.map fun e => ⟨e.bus, e.side, e.slots, e.left, everyBlock h e.rows⟩, ?_, ?_⟩
  · unfold answers
    rw [hends]
    rfl
  · rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
    exact List.forall₂_same.mpr fun e _ => covers_blocks h e

/-- Boxes `demandOf` gives a demand of a call cover the endpoint `requests` gives it, where
the call's frames are the passes of the boxes it runs on in G's order (`runsOn_marked`). -/
theorem covers_frames {env : Env} {h : Certificate.Height} {owner : Option ℕ}
    {boxes : List (List Progression)} {frames : List ℕ} (e : RunEnd)
    (hcount : frames.length = (boxes.map fun D => (D.map (·.count)).prod).sum)
    (hrank : ∀ i (hi : i < frames.length), ∃ D ∈ boxes, ∃ t ∈ ipoints (D.map (·.count)),
      (boxes.map fun D' => lexCount D' (pointAt D t)).sum = i ∧
        env.frameRow owner frames[i] =
          passRow env.lcs (pointAt D t) env.table.loops.length owner)
    (haff : ∀ D ∈ boxes,
      (∃ a ms, ∀ t ∈ ipoints (D.map (·.count)),
        (boxes.map fun D' => lexCount D' (pointAt D t)).sum =
          a + (List.zipWith (· * ·) ms t).sum) ∧
      ∃ a ms, ∀ t ∈ ipoints (D.map (·.count)),
        passRow env.lcs (pointAt D t) env.table.loops.length owner =
          a + (List.zipWith (· * ·) ms t).sum) :
    Covers (demandOf env h owner boxes (boxes.map fun D => (D.map (·.count)).prod).sum
        (fun x => (boxes.map fun D' => lexCount D' x).sum) e)
      ⟨e.bus, e.side, e.slots, e.left, everyBlock h ((frames.map (env.frameRow owner ·)).flatMap
          fun r => e.rows.map (r + ·))⟩ := by
  have hR := flatMap_uniform (fun r => e.rows.map (r + ·)) (n := e.rows.length)
    (fun _ => List.length_map ..) (frames.map (env.frameRow owner ·))
  have hR1 : ((frames.map (env.frameRow owner ·)).flatMap fun r => e.rows.map (r + ·)).length =
      frames.length * e.rows.length := by
    rw [hR.1, List.length_map]
  refine ⟨rfl, rfl, rfl, rfl, ?_, fun k hk => ?_⟩
  · simp only [demandOf, everyBlock_length, hR1, hcount]
    ring
  · simp only at hk ⊢
    rw [everyBlock_length, hR1] at hk
    have hm : 0 < frames.length * e.rows.length := Nat.pos_of_ne_zero fun h0 => by
      rw [h0] at hk
      omega
    have hw : 0 < e.rows.length := Nat.pos_of_ne_zero fun h0 => by rw [h0] at hm; omega
    have hblk : k / (frames.length * e.rows.length) < h.blocks :=
      Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hk)
    have hi' := Nat.mod_lt k hm
    obtain ⟨q, hqdef⟩ : ∃ q, q = k % (frames.length * e.rows.length) / e.rows.length := ⟨_, rfl⟩
    obtain ⟨j, hjdef⟩ : ∃ j, j = k % (frames.length * e.rows.length) % e.rows.length := ⟨_, rfl⟩
    obtain ⟨blk, hblkdef⟩ : ∃ blk, blk = k / (frames.length * e.rows.length) := ⟨_, rfl⟩
    have hq : q < frames.length := by
      rw [hqdef]
      exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm e.rows.length]; exact hi')
    have hj : j < e.rows.length := by
      rw [hjdef]
      exact Nat.mod_lt _ hw
    rw [← hblkdef] at hblk
    have hqj : q * e.rows.length + j = k % (frames.length * e.rows.length) := by
      rw [hqdef, hjdef]
      exact Nat.div_add_mod' _ _
    have hkk : blk * (frames.length * e.rows.length) + k % (frames.length * e.rows.length) = k := by
      rw [hblkdef]
      exact Nat.div_add_mod' _ _
    obtain ⟨D, hD, t, ht, hr, hrow⟩ := hrank _ hq
    obtain ⟨⟨a, ms, hrk⟩, ⟨a', ms', hrw⟩⟩ := haff D hD
    have hrk' := corners_eq _ _ a ms hrk t ht
    have hrw' := corners_eq _ _ a' ms' hrw t ht
    refine ⟨⟨h.blocks :: D.map (·.count),
        passRow env.lcs (pointAt D ((D.map (·.count)).map fun _ => 0)) env.table.loops.length
          owner + e.rows[j],
        h.block :: corners (D.map (·.count))
          (fun t => passRow env.lcs (pointAt D t) env.table.loops.length owner),
        e.rows.length * (boxes.map fun D' =>
          lexCount D' (pointAt D ((D.map (·.count)).map fun _ => 0))).sum + j,
        e.rows.length * (boxes.map fun D => (D.map (·.count)).prod).sum ::
          (corners (D.map (·.count))
            (fun t => (boxes.map fun D' => lexCount D' (pointAt D t)).sum)).map
            (e.rows.length * ·)⟩,
      List.mem_flatMap.mpr ⟨D, hD, List.mem_map.mpr ⟨(e.rows[j], j),
        List.mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem hj), rfl⟩⟩,
      blk :: t, mem_ipoints_cons.mpr ⟨blk, hblk, t, ht, rfl⟩, ?_, ?_⟩
    · simp only [EmitBox.rankAt, List.zipWith_cons_cons, List.sum_cons, List.zipWith_map_left,
        mul_assoc, List.sum_zipWith_distrib_left]
      rw [← hkk, ← hqj, ← hcount, ← hr, hrk']
      ring
    · have hi'' : k % (frames.length * e.rows.length) <
          ((frames.map (env.frameRow owner ·)).flatMap fun r => e.rows.map (r + ·)).length := by
        rw [hR1]
        exact hi'
      have hidx : blk * ((frames.map (env.frameRow owner ·)).flatMap
          fun r => e.rows.map (r + ·)).length + k % (frames.length * e.rows.length) = k := by
        rw [hR1]
        exact hkk
      have hev := everyBlock_getElem? h _ hblk hi''
      rw [hidx] at hev
      have hRq := hR.2 q (by simpa using hq) j hj
      rw [hqj, List.getElem?_map, List.getElem?_eq_getElem hj, Option.map_some,
        List.getElem_map] at hRq
      rw [Option.some.inj ((List.getElem?_eq_getElem hi'').symm.trans hRq)] at hev
      have hk2 : k < (everyBlock h ((frames.map (env.frameRow owner ·)).flatMap
          fun r => e.rows.map (r + ·))).length := by
        rw [everyBlock_length, hR1]
        exact hk
      rw [List.getElem?_eq_getElem hk2] at hev
      rw [Option.some.inj hev, hrow]
      simp only [EmitBox.rowAt, List.zipWith_cons_cons, List.sum_cons]
      rw [hrw']
      ring

/-- Where `callDemands` accepts, `requests` accepts with the same times and an endpoint
covered by each demand, for a call of the table running in one of its loops or at its top. -/
theorem requests_of_demands {env : Env} (hcx : env.cx = Context.of env.cx.graph)
    (h : passClasses env.cx env.index env.table env.base env.body fixed cutBound = .ok env.lcs)
    (hlen : env.body.loops.length = env.table.loops.length)
    (hix : env.classIndex = env.lcs.map ClassIndex.of) {b : Certificate.Body}
    {o : Certificate.Offsets} {hh : Certificate.Height} {c : Graph.Call} {i : ℕ}
    (hc : c ∈ env.table.calls) (hown : ∀ l, c.owner = some l → env.base.loops ≤ l)
    {ds : List Demand} {times : ℕ} (hd : callDemands env b o hh c i = .ok (ds, times)) :
    ∃ ws, requests env b o hh c i = .ok (ws, times) ∧ List.Forall₂ Covers ds ws := by
  unfold callDemands at hd
  obtain ⟨boxes, hboxes, hd⟩ := bind_ok.mp hd
  obtain ⟨ends, hends, hd⟩ := bind_ok.mp hd
  simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hd
  obtain ⟨rfl, rfl⟩ := hd
  have hsel : ∀ p, c.owner.map (· - env.base.loops) = some p → p < env.lcs.size →
      c.selector ∈ marksOn env.cx env.table env.base p := by
    intro p hp _
    obtain ⟨p', hp', rfl⟩ := Option.map_eq_some_iff.mp hp
    refine call_marksOn env.cx hc ?_
    rw [hp']
    have := hown p' hp'
    congr 1
    omega
  obtain ⟨hsub, frames, hfr, hcount, hrank, -⟩ := runsOn_marked hcx h hlen hsel hboxes
  have haff := scope_affine h hlen fun D hD => hsub.subset hD
  have hranks : (env.ranksOf (c.owner.map (· - env.base.loops)) boxes).rank =
      fun x => (boxes.map fun D' => lexCount D' x).sum :=
    funext (ranksOf_rank hix h hlen hsub)
  refine ⟨(ends.map fun e => (⟨e.bus, e.side, e.slots, e.left, everyBlock hh
      ((frames.map (env.frameRow (c.owner.map (· - env.base.loops)) ·)).flatMap
        fun r => e.rows.map (r + ·))⟩ : Wanted)).filter (!·.rows.isEmpty), ?_, ?_⟩
  · unfold requests
    simp only [hfr, hends, bind, Except.bind, pure, Except.pure]
    rw [hcount]
  · refine List.rel_filter (fun d w hdw => ?_) ?_
    · obtain ⟨-, -, -, -, hcnt, -⟩ := hdw
      simp only [hcnt]
      cases w.rows <;> simp
    · rw [hranks, List.forall₂_map_left_iff, List.forall₂_map_right_iff]
      exact List.forall₂_same.mpr fun e _ => covers_frames e hcount
        (fun i hi => by
          obtain ⟨D, hD, t, ht, hr, hrow, -⟩ := hrank i hi
          exact ⟨D, hD, t, ht, hr, hrow⟩) haff

theorem mapM_requests {env : Env} (hcx : env.cx = Context.of env.cx.graph)
    (h : passClasses env.cx env.index env.table env.base env.body fixed cutBound = .ok env.lcs)
    (hlen : env.body.loops.length = env.table.loops.length)
    (hix : env.classIndex = env.lcs.map ClassIndex.of) {b : Certificate.Body}
    {o : Certificate.Offsets} {hh : Certificate.Height}
    (hown : ∀ c ∈ env.table.calls, ∀ l, c.owner = some l → env.base.loops ≤ l) :
    ∀ (xs : List (Graph.Call × ℕ)), (∀ x ∈ xs, x.1 ∈ env.table.calls) →
      ∀ {rs : List (List Demand × ℕ)},
        xs.mapM (fun x => callDemands env b o hh x.1 (env.base.calls + x.2)) = .ok rs →
        ∃ rs', xs.mapM (fun x => requests env b o hh x.1 (env.base.calls + x.2)) = .ok rs' ∧
          List.Forall₂ (fun r r' => List.Forall₂ Covers r.1 r'.1 ∧ r.2 = r'.2) rs rs'
  | [], _, rs, hrs => by
    simp only [List.mapM_nil, pure, Except.pure, Except.ok.injEq] at hrs
    subst hrs
    exact ⟨[], rfl, .nil⟩
  | x :: xs, hmem, rs, hrs => by
    rw [List.mapM_cons] at hrs
    obtain ⟨⟨ds, times⟩, hr, hrs⟩ := bind_ok.mp hrs
    obtain ⟨rs₁, hrs₁, hrs⟩ := bind_ok.mp hrs
    simp only [pure, Except.pure, Except.ok.injEq] at hrs
    subst hrs
    have hx := hmem x List.mem_cons_self
    obtain ⟨ws, hws, hcov⟩ := requests_of_demands hcx h hlen hix hx (hown _ hx) hr
    obtain ⟨rs', hrs', hrel⟩ := mapM_requests hcx h hlen hix hown xs
      (fun y hy => hmem y (List.mem_cons_of_mem _ hy)) hrs₁
    refine ⟨(ws, times) :: rs', ?_, .cons ⟨hcov, rfl⟩ hrel⟩
    rw [List.mapM_cons, hws, hrs']
    rfl

theorem map_zip_snd {α β γ δ : Type} (g : α → ℕ → δ) :
    ∀ (l : List α) {rs : List (β × ℕ)} {rs' : List (γ × ℕ)},
      List.Forall₂ (fun r r' => r.2 = r'.2) rs rs' →
      (l.zip rs).map (fun (x, r) => g x r.2) = (l.zip rs').map (fun (x, r) => g x r.2)
  | [], _, _, _ => rfl
  | _ :: _, [], [], .nil => rfl
  | x :: l, _ :: _, _ :: _, .cons hr h => by
    simp only [List.zip_cons_cons, List.map_cons, hr, map_zip_snd g l h]

end Heka.Sound
