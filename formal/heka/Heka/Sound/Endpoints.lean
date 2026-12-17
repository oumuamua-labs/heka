-- SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
-- SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
-- SPDX-License-Identifier: MIT OR Apache-2.0

module

public import Heka.Sound.Bus
public import Heka.Sound.Program

/-!
# Where Π's endpoints come from

The bus proofs must know whose endpoint each emit is, and `check` accepted accounts for every
endpoint of Π. An endpoint of the program stands at a place, a table and an index into its buses,
which determines it (`placed_index`, `placed_at`, through `blockStart`). A table `program` accepts
is tiled by its seats in column order, each from its offsets to where the next one starts
(`program_tiles`, `seat_cover`). A seat's endpoints are its calls' requests, then its answers, and
`endpoint` holds each of them to its bus, side, slots and emit rows (`buses_ok`, `endpoint_ok`).
Those rows are the same at every height (`emitRows_bounded`).

A call to a table function that answers by `args` demands an `args` request and a `ret` request
(`requests_args`), and the callee answers each on its own bus (`answers_args`). On two buses whose
requests come in pairs (`Paired`), a request and the one after it start at one rank
(`rankBase_paired`, through `rankBase_sum`). This puts both requests of such a call in one block of
its callee.
-/

@[expose] public section

namespace Heka.Sound

open Statement Hekate Heka.Check

theorem zip_find_none {l₁ l₂ : List ℕ} (hlen : l₁.length = l₂.length)
    (h : (l₁.zip l₂).find? (fun x => x.1 != x.2) = none) : l₁ = l₂ := by
  apply List.ext_getElem hlen
  intro i h1 h2
  have hmem : (l₁[i], l₂[i]) ∈ l₁.zip l₂ := by
    apply List.mem_of_getElem? (i := i)
    rw [List.getElem?_zip_eq_some]
    exact ⟨List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2⟩
  have := List.find?_eq_none.mp h _ hmem
  simpa using this

/-- `endpoint` accepted: the endpoint Π holds is on the bus `w` names, a `Permutation` endpoint of
one selector keying `w`'s slots then the rank of `w`'s side, its selector pinned to a bounded
shape whose emits are `w`'s rows. -/
theorem endpoint_ok {index : ℕ} {t : Table} {o next : Certificate.Offsets} {n : ℕ} {w : Wanted}
    {bus : String} {spec : BusSpec} (h : endpoint index t o next n w bus spec = .ok ()) :
    bus = w.bus ∧ spec.kind = .permutation ∧ spec.recvSelector = none ∧
      spec.slots = w.slots ++ [.emitRank] ∧ spec.rankSide = some w.side ∧
      ∃ c shape, spec.selector = some c ∧ o.columns ≤ c ∧ c < next.columns ∧
        t.pin c = some shape ∧
        (shape matches .cadence .. | .segments .. | .sparse ..) ∧ OrderedShape n shape ∧
        emitRows n (some shape) = w.rows := by
  unfold endpoint at h
  simp only at h
  obtain ⟨⟨⟩, h1, h⟩ := bind_ok.mp h
  obtain ⟨⟨⟩, h2, h⟩ := bind_ok.mp h
  obtain ⟨⟨⟩, h3, h⟩ := bind_ok.mp h
  rw [require_ok, beq_iff_eq] at h1
  rw [require_ok, Bool.and_eq_true, beq_iff_eq, Option.isNone_iff_eq_none] at h2
  rw [require_ok, Bool.and_eq_true, beq_iff_eq, beq_iff_eq] at h3
  split at h
  · rename_i c hc
    obtain ⟨⟨⟩, h4, h⟩ := bind_ok.mp h
    rw [require_ok, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at h4
    split at h
    · rename_i shape hp
      obtain ⟨⟨⟩, h5, h⟩ := bind_ok.mp h
      obtain ⟨⟨⟩, -, h⟩ := bind_ok.mp h
      rw [require_ok, Bool.and_eq_true, decide_eq_true_eq] at h5
      split at h
      · simp [throw, throwThe, MonadExceptOf.throw] at h
      · rename_i hfind
        rw [require_ok, beq_iff_eq] at h
        exact ⟨h1, h2.1, h2.2, h3.1, h3.2, c, shape, hc, h4.1, h4.2, hp, h5.1, h5.2,
          zip_find_none h hfind⟩
    · simp [throw, throwThe, MonadExceptOf.throw] at h
  · simp [throw, throwThe, MonadExceptOf.throw] at h

/-- A bounded shape emits on the same rows at every height. -/
theorem emitRows_bounded {shape : FixedShape}
    (hb : (shape matches .cadence .. | .segments .. | .sparse ..) = true) (n m : ℕ) :
    emitRows n (some shape) = emitRows m (some shape) := by
  cases shape <;> simp_all [emitRows]

/-- A loop whose body appends what a step gives to the first of its two lists and the step's
mark to the second, accepted: the step accepted on every element, the lists its results. -/
theorem forIn_collect {α β γ δ ε : Type} {f : α → Except ε (List β × γ)} {g : α → γ → δ}
    {F : α → List β × List δ → Except ε (ForInStep (List β × List δ))}
    (hF : ∀ x s, F x s = (f x >>= fun r => pure (.yield (s.1 ++ r.1, s.2 ++ [g x r.2])))) :
    ∀ (l : List α) (A : List β) (B : List δ) (res : List β × List δ),
      forIn l (A, B) F = .ok res →
      ∃ rs, l.mapM f = .ok rs ∧ res.1 = A ++ rs.flatMap (·.1) ∧
        res.2 = B ++ (l.zip rs).map fun (x, r) => g x r.2
  | [], A, B, res, h => by
    simp only [List.forIn_nil, pure, Except.pure, Except.ok.injEq] at h
    subst h
    exact ⟨[], rfl, by simp, by simp⟩
  | x :: l, A, B, res, h => by
    rw [List.forIn_cons, hF] at h
    obtain ⟨s', hs', h⟩ := bind_ok.mp h
    obtain ⟨r, hr, hs'⟩ := bind_ok.mp hs'
    simp only [pure, Except.pure, Except.ok.injEq] at hs'
    subst hs'
    simp only at h
    obtain ⟨rs, hrs, h1, h2⟩ := forIn_collect hF l _ _ res h
    refine ⟨r :: rs, ?_, by rw [h1]; simp, by rw [h2]; simp⟩
    simp [List.mapM_cons, hr, hrs, bind, Except.bind, pure, Except.pure]

/-- `buses` accepted: the endpoints Π holds from the seat's offsets are, in order, its calls'
requests and then its answers, each held by `endpoint`; the calls' times are their requests'. -/
theorem buses_ok {env : Env} {t : Table} {o next : Certificate.Offsets} {n : ℕ}
    {h : Certificate.Height} {b : Certificate.Body} {opens : List ℕ} {runs : List (ℕ × ℕ)}
    (hb : buses env t o next n h b opens = .ok runs) :
    ∃ reqs ans, env.table.calls.zipIdx.mapM (fun x =>
        requests env b o h x.1 (env.base.calls + x.2)) = .ok reqs ∧
      answers env b o h opens = .ok ans ∧
      runs = (env.table.calls.zipIdx.zip reqs).map (fun (x, r) => (env.base.calls + x.2, r.2)) ∧
      next.endpoints - o.endpoints = (reqs.flatMap (·.1) ++ ans).length ∧
      ((t.buses.drop o.endpoints).take (next.endpoints - o.endpoints)).length =
        (reqs.flatMap (·.1) ++ ans).length ∧
      ∀ i (hi : i < (reqs.flatMap (·.1) ++ ans).length)
        (hi' : i < ((t.buses.drop o.endpoints).take (next.endpoints - o.endpoints)).length),
        endpoint env.index t o next n (reqs.flatMap (·.1) ++ ans)[i]
          ((t.buses.drop o.endpoints).take (next.endpoints - o.endpoints))[i].1
          ((t.buses.drop o.endpoints).take (next.endpoints - o.endpoints))[i].2 = .ok () := by
  unfold buses at hb
  simp only at hb
  obtain ⟨s, hs, hb⟩ := bind_ok.mp hb
  obtain ⟨reqs, hreqs, h1, h2⟩ := forIn_collect
    (f := fun (x : Graph.Call × ℕ) => requests env b o h x.1 (env.base.calls + x.2))
    (g := fun (x : Graph.Call × ℕ) (times : ℕ) => (env.base.calls + x.2, times))
    (fun x s => rfl) _ [] [] s hs
  obtain ⟨ans, hans, hb⟩ := bind_ok.mp hb
  obtain ⟨⟨⟩, hreq, hb⟩ := bind_ok.mp hb
  obtain ⟨⟨⟩, hend, hb⟩ := bind_ok.mp hb
  simp only [pure, Except.pure, Except.ok.injEq] at hb
  rw [require_ok, Bool.and_eq_true, beq_iff_eq, beq_iff_eq] at hreq
  rw [h1, List.nil_append] at hreq hend
  refine ⟨reqs, ans, hreqs, hans, by rw [← hb, h2, List.nil_append], hreq.1, hreq.2,
    fun i hi hi' => ?_⟩
  have hmem : ((reqs.flatMap (·.1) ++ ans)[i],
      ((t.buses.drop o.endpoints).take (next.endpoints - o.endpoints))[i]) ∈
      (reqs.flatMap (·.1) ++ ans).zip ((t.buses.drop o.endpoints).take
        (next.endpoints - o.endpoints)) := by
    apply List.mem_of_getElem? (i := i)
    rw [List.getElem?_zip_eq_some]
    exact ⟨List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hi'⟩
  have := forIn_each (by yields) hend _ hmem
  obtain ⟨⟨⟩, hok, -⟩ := bind_ok.mp this
  exact hok

/-- Where block `q` of a list of blocks starts once they are concatenated. -/
def blockStart {α β : Type} (L : List α) (f : α → List β) (q : ℕ) : ℕ :=
  ((L.take q).map fun x => (f x).length).sum

theorem blockStart_succ {α β : Type} (L : List α) (f : α → List β) {q : ℕ} (hq : q < L.length) :
    blockStart L f (q + 1) = blockStart L f q + (f L[q]).length := by
  unfold blockStart
  rw [List.take_add_one, List.getElem?_eq_getElem hq, Option.toList_some, List.map_append,
    List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]

theorem blockStart_getElem? {α β : Type} (f : α → List β) :
    ∀ (L : List α) {q i : ℕ} (hq : q < L.length) (hi : i < (f L[q]).length),
      (L.flatMap f)[blockStart L f q + i]? = some ((f L[q])[i]'hi)
  | [], q, i, hq, _ => absurd hq (Nat.not_lt_zero _)
  | x :: L, q, i, hq, hi => by
    cases q with
    | zero =>
      simp only [blockStart, List.take_zero, List.map_nil, List.sum_nil, Nat.zero_add,
        List.flatMap_cons, List.getElem_cons_zero] at hi ⊢
      rw [List.getElem?_append_left hi, List.getElem?_eq_getElem hi]
    | succ q =>
      have hq' : q < L.length := by simpa using hq
      have := blockStart_getElem? f L hq' (by simpa using hi)
      simp only [blockStart, List.take_succ_cons, List.map_cons, List.sum_cons,
        List.flatMap_cons, List.getElem_cons_succ] at this ⊢
      rw [show (f x).length + ((L.take q).map fun x => (f x).length).sum + i =
        (f x).length + (((L.take q).map fun x => (f x).length).sum + i) by omega,
        List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]
      simpa using this

theorem flatMap_index {α β : Type} (f : α → List β) :
    ∀ (L : List α) {j : ℕ}, j < (L.flatMap f).length →
      ∃ q i, ∃ (hq : q < L.length), i < (f L[q]).length ∧ j = blockStart L f q + i
  | [], j, hj => by simp at hj
  | x :: L, j, hj => by
    by_cases hx : j < (f x).length
    · exact ⟨0, j, by simp, by simpa using hx, by simp [blockStart]⟩
    · rw [List.flatMap_cons, List.length_append] at hj
      obtain ⟨q, i, hq, hi, he⟩ := flatMap_index f L (j := j - (f x).length) (by omega)
      refine ⟨q + 1, i, by simpa using hq, by simpa using hi, ?_⟩
      simp only [blockStart, List.take_succ_cons, List.map_cons, List.sum_cons]
      unfold blockStart at he
      omega

theorem blockStart_inj {α β : Type} (L : List α) (f : α → List β) :
    ∀ {q q' i i' : ℕ} (hq : q < L.length) (hq' : q' < L.length), i < (f L[q]).length →
      i' < (f L[q']).length → blockStart L f q + i = blockStart L f q' + i' → q = q' ∧ i = i' := by
  intro q q' i i' hq hq' hi hi' h
  rcases Nat.lt_trichotomy q q' with hlt | rfl | hgt
  · exfalso
    have h1 := blockStart_succ L f hq
    have hmono : blockStart L f (q + 1) ≤ blockStart L f q' := by
      unfold blockStart
      exact (((List.take_sublist_take_left (show q + 1 ≤ q' by omega)).map _)).sum_le_sum
        (fun _ _ => Nat.zero_le _)
    omega
  · exact ⟨rfl, by omega⟩
  · exfalso
    have h1 := blockStart_succ L f hq'
    have hmono : blockStart L f (q' + 1) ≤ blockStart L f q := by
      unfold blockStart
      exact (((List.take_sublist_take_left (show q' + 1 ≤ q by omega)).map _)).sum_le_sum
        (fun _ _ => Nat.zero_le _)
    omega

/-- The tables of Π with their heights and places, as `Program.placed` walks them. -/
def tableList (π : Program) (h : Heights) : List ((Table × ℕ) × ℕ) :=
  ((π.main :: π.chiplets).zip (h.main :: h.chiplets)).zipIdx

/-- A table's endpoints as `Program.placed` places them. -/
def tableEndpoints (x : (Table × ℕ) × ℕ) : List Placed :=
  x.1.1.buses.map fun (busId, spec) => ⟨x.1.1, x.2, x.1.2, busId, spec⟩

theorem placed_eq (π : Program) (h : Heights) :
    π.placed h = (tableList π h).flatMap tableEndpoints := rfl

theorem tableList_getElem (π : Program) (h : Heights) {q : ℕ} (hq : q < (tableList π h).length) :
    ∃ (h1 : q < (π.main :: π.chiplets).length) (h2 : q < (h.main :: h.chiplets).length),
      (tableList π h)[q] = (((π.main :: π.chiplets)[q], (h.main :: h.chiplets)[q]), q) := by
  have hz : q < ((π.main :: π.chiplets).zip (h.main :: h.chiplets)).length := by
    simpa [tableList] using hq
  rw [List.length_zip] at hz
  refine ⟨(lt_min_iff.mp hz).1, (lt_min_iff.mp hz).2, ?_⟩
  simp only [tableList, List.getElem_zipIdx, List.getElem_zip, Nat.zero_add]

/-- Every endpoint of the program stands at its table's place: the `i`-th bus of table `q`. -/
theorem placed_index (π : Program) (h : Heights) {j : ℕ} (hj : j < (π.placed h).length) :
    ∃ q i, ∃ (hq : q < (tableList π h).length) (hi : i < (tableList π h)[q].1.1.buses.length),
      j = blockStart (tableList π h) tableEndpoints q + i ∧
      (π.placed h)[j] = ⟨(tableList π h)[q].1.1, q, (tableList π h)[q].1.2,
        ((tableList π h)[q].1.1.buses[i]).1, ((tableList π h)[q].1.1.buses[i]).2⟩ := by
  rw [placed_eq] at hj
  obtain ⟨q, i, hq, hi, rfl⟩ := flatMap_index tableEndpoints (tableList π h) hj
  have hi' : i < (tableList π h)[q].1.1.buses.length := by simpa [tableEndpoints] using hi
  refine ⟨q, i, hq, hi', rfl, ?_⟩
  have := blockStart_getElem? tableEndpoints (tableList π h) hq hi
  rw [← placed_eq] at this
  have hq2 : (tableList π h)[q].2 = q := by
    obtain ⟨_, _, he⟩ := tableList_getElem π h hq
    rw [he]
  rw [List.getElem?_eq_getElem (by rw [placed_eq]; exact hj), Option.some.injEq] at this
  rw [this]
  simp [tableEndpoints, hq2]

/-- An endpoint's place determines it: two places of one table and bus are one. -/
theorem placed_at (π : Program) (h : Heights) {q i : ℕ} (hq : q < (tableList π h).length)
    (hi : i < (tableList π h)[q].1.1.buses.length) :
    ∃ hj : blockStart (tableList π h) tableEndpoints q + i < (π.placed h).length,
      (π.placed h)[blockStart (tableList π h) tableEndpoints q + i] =
        ⟨(tableList π h)[q].1.1, q, (tableList π h)[q].1.2,
          ((tableList π h)[q].1.1.buses[i]).1, ((tableList π h)[q].1.1.buses[i]).2⟩ := by
  have hi' : i < (tableEndpoints (tableList π h)[q]).length := by simpa [tableEndpoints] using hi
  have := blockStart_getElem? tableEndpoints (tableList π h) hq hi'
  rw [← placed_eq] at this
  obtain ⟨hj, hv⟩ := List.getElem?_eq_some_iff.mp this
  refine ⟨hj, ?_⟩
  rw [hv]
  have hq2 : (tableList π h)[q].2 = q := by
    obtain ⟨_, _, he⟩ := tableList_getElem π h hq
    rw [he]
  simp [tableEndpoints, hq2]

/-- What the endpoint at a place adds to its bus's side's ranks: its emits where it is on them. -/
def emitsOn (ps : List Placed) (b : String) (s : Side) (j : ℕ) : ℕ :=
  match ps[j]? with
  | some p => if p.busId = b ∧ p.spec.rankSide = some s then p.emits else 0
  | none => 0

theorem rankBase_sum (ps : List Placed) (b : String) (s : Side) :
    ∀ k, rankBase ps k b s = ∑ j ∈ Finset.range k, emitsOn ps b s j
  | 0 => by simp [rankBase]
  | k + 1 => by
    rw [Finset.sum_range_succ, ← rankBase_sum ps b s k]
    by_cases hk : k < ps.length
    · rw [rankBase_succ hk]
      simp [emitsOn, List.getElem?_eq_getElem hk]
    · have hnone : ps[k]? = none := List.getElem?_eq_none (by omega)
      unfold rankBase
      rw [List.take_of_length_le (by omega), List.take_of_length_le (by omega)]
      simp [emitsOn, hnone]

/-- Two buses whose requests come in pairs, each request on the first followed at once by one on
the second with as many emits, and each on the second preceded at once by one on the first: the
second's ranks past a place are the first's before it. -/
theorem rankBase_paired {ps : List Placed} {a r : String} {s : Side}
    (hP1 : ∀ j (hj : j < ps.length), ps[j].busId = a → ps[j].spec.rankSide = some s →
      ∃ hj' : j + 1 < ps.length, ps[j + 1].busId = r ∧ ps[j + 1].spec.rankSide = some s ∧
        ps[j + 1].emits = ps[j].emits)
    (hP2 : ∀ j (hj : j < ps.length), ps[j].busId = r → ps[j].spec.rankSide = some s →
      ∃ j', j = j' + 1 ∧ ∃ hj' : j' < ps.length, ps[j'].busId = a ∧
        ps[j'].spec.rankSide = some s)
    (k : ℕ) : rankBase ps (k + 1) r s = rankBase ps k a s := by
  have h0 : emitsOn ps r s 0 = 0 := by
    unfold emitsOn
    cases h : ps[0]? with
    | none => rfl
    | some p =>
      obtain ⟨hl, rfl⟩ := List.getElem?_eq_some_iff.mp h
      by_cases hon : ps[0].busId = r ∧ ps[0].spec.rankSide = some s
      · obtain ⟨j', hj', -⟩ := hP2 0 hl hon.1 hon.2
        omega
      · simp [hon]
  have hshift : ∀ j, emitsOn ps r s (j + 1) = emitsOn ps a s j := by
    intro j
    unfold emitsOn
    by_cases hj : j < ps.length
    · rw [List.getElem?_eq_getElem hj]
      by_cases ha : ps[j].busId = a ∧ ps[j].spec.rankSide = some s
      · obtain ⟨hj', hr, hsr, he⟩ := hP1 j hj ha.1 ha.2
        rw [List.getElem?_eq_getElem hj']
        simp [ha, hr, hsr, he]
      · simp only [ha, ↓reduceIte]
        cases h : ps[j + 1]? with
        | none => rfl
        | some p =>
          obtain ⟨hl, rfl⟩ := List.getElem?_eq_some_iff.mp h
          by_cases hr : ps[j + 1].busId = r ∧ ps[j + 1].spec.rankSide = some s
          · obtain ⟨j', hjj, hj', hsa⟩ := hP2 (j + 1) hl hr.1 hr.2
            obtain rfl : j' = j := by omega
            exact absurd hsa ha
          · simp [hr]
    · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
  rw [rankBase_sum, rankBase_sum, Finset.sum_range_succ', h0, Nat.add_zero]
  exact Finset.sum_congr rfl fun j _ => hshift j

/-- Where seat `i` of table `p` of Π ends: where the next seat starts, the table's totals past the
last. -/
def seatEnd (cx : Context) (c : Certificate) (p : ℕ) (t : Table) (i : ℕ) : Certificate.Offsets :=
  (((seated cx.graph c p).drop 1).map (fun s : Seated => s.offsets) ++
    [(⟨t.virtualLayout.length, t.ast.roots.length, t.fixed.length, t.boundaries.length,
      t.buses.length⟩ : Certificate.Offsets)]).getD i ⟨0, 0, 0, 0, 0⟩

/-- `program` accepted: the seats of table `p` start at nothing and each is accepted up to its
end. -/
theorem program_tiles {cx : Context} {c : Certificate} {declared p : ℕ} {t : Table}
    {runs : List (ℕ × ℕ × ℕ)} (h : program cx c declared p t = .ok runs) :
    ∃ first, (seated cx.graph c p).head? = some first ∧ first.offsets = ⟨0, 0, 0, 0, 0⟩ ∧
      ∀ i (hi : i < (seated cx.graph c p).length), ∃ calls,
        checkSeat cx declared p t (Arena.of t.ast rootCap tableBudget symbolTerms)
          (seated cx.graph c p)[i] (seatEnd cx c p t i) = .ok calls := by
  unfold program at h
  simp only at h
  obtain ⟨⟨⟩, -, h⟩ := bind_ok.mp h
  obtain ⟨⟨⟩, -, h⟩ := bind_ok.mp h
  split at h
  · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
  · rename_i first hfirst
    obtain ⟨⟨⟩, h0, h⟩ := bind_ok.mp h
    obtain ⟨⟨⟩, -, h⟩ := bind_ok.mp h
    obtain ⟨st, hloop, -⟩ := bind_ok.mp h
    rw [require_ok, beq_iff_eq] at h0
    obtain ⟨ss, hlen, -, -, hstep⟩ := forIn_states (by yields) hloop
    refine ⟨first, hfirst, h0, fun i hi => ?_⟩
    have hz : i < ((seated cx.graph c p).zip
        ((List.drop 1 (seated cx.graph c p)).map (·.offsets) ++
          [⟨t.virtualLayout.length, t.ast.roots.length, t.fixed.length, t.boundaries.length,
            t.buses.length⟩])).length := by
      simp only [List.length_zip, List.length_append, List.length_map, List.length_drop,
        List.length_singleton]
      omega
    obtain ⟨s0, s1, -, -, hf⟩ := hstep i hz
    obtain ⟨calls, hc, -⟩ := bind_ok.mp hf
    simp only [List.getElem_zip] at hc
    refine ⟨calls, ?_⟩
    have he : seatEnd cx c p t i = ((List.drop 1 (seated cx.graph c p)).map (·.offsets) ++
        [⟨t.virtualLayout.length, t.ast.roots.length, t.fixed.length, t.boundaries.length,
          t.buses.length⟩])[i]'(by simp; omega) := by
      unfold seatEnd
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp; omega),
        Option.getD_some]
    rw [he]
    exact hc

theorem seatEnd_next {cx : Context} {c : Certificate} {p : ℕ} {t : Table} {i : ℕ}
    (hi : i + 1 < (seated cx.graph c p).length) :
    seatEnd cx c p t i = ((seated cx.graph c p)[i + 1]).offsets := by
  unfold seatEnd
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp; omega)]
  simp [List.getElem?_eq_getElem hi]

theorem seatEnd_last {cx : Context} {c : Certificate} {p : ℕ} {t : Table} {i : ℕ}
    (hi : i + 1 = (seated cx.graph c p).length) :
    (seatEnd cx c p t i).endpoints = t.buses.length := by
  unfold seatEnd
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp; omega)]
  simp only [List.length_map, List.length_drop]
  rw [show i - ((seated cx.graph c p).length - 1) = 0 by omega]
  rfl

/-- The seats of a table `program` accepts tile its endpoints: each lies in one seat's, from its
offsets to its end. -/
theorem seat_cover {cx : Context} {c : Certificate} {declared p : ℕ} {t : Table}
    {runs : List (ℕ × ℕ × ℕ)} (h : program cx c declared p t = .ok runs) {e : ℕ}
    (he : e < t.buses.length) :
    ∃ i, ∃ (hi : i < (seated cx.graph c p).length),
      ((seated cx.graph c p)[i]).offsets.endpoints ≤ e ∧ e < (seatEnd cx c p t i).endpoints := by
  obtain ⟨first, hfirst, h0, hseats⟩ := program_tiles h
  have hle : ∀ i (hi : i < (seated cx.graph c p).length),
      ((seated cx.graph c p)[i]).offsets.endpoints ≤ (seatEnd cx c p t i).endpoints := by
    intro i hi
    obtain ⟨calls, hc⟩ := hseats i hi
    exact (checkSeat_ok hc).2.2.1
  have hlen : 0 < (seated cx.graph c p).length := by
    cases hs : seated cx.graph c p with
    | nil => rw [hs] at hfirst; cases hfirst
    | cons _ _ => simp
  have h0' : ((seated cx.graph c p)[0]).offsets.endpoints = 0 := by
    have : (seated cx.graph c p)[0] = first := by
      rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hlen, Option.some.injEq] at hfirst
      exact hfirst
    rw [this, h0]
  have key : ∀ d i (hi : i < (seated cx.graph c p).length),
      (seated cx.graph c p).length - i = d →
      ((seated cx.graph c p)[i]).offsets.endpoints ≤ e →
      ∃ i', ∃ (hi' : i' < (seated cx.graph c p).length),
        ((seated cx.graph c p)[i']).offsets.endpoints ≤ e ∧
          e < (seatEnd cx c p t i').endpoints := by
    intro d
    induction d with
    | zero => intro i hi hd; omega
    | succ d ih =>
      intro i hi hd hie
      by_cases hlt : e < (seatEnd cx c p t i).endpoints
      · exact ⟨i, hi, hie, hlt⟩
      · by_cases hn : i + 1 < (seated cx.graph c p).length
        · rw [seatEnd_next hn] at hlt
          exact ih (i + 1) hn (by omega) (by omega)
        · rw [seatEnd_last (by omega)] at hlt
          omega
  exact key _ 0 hlen rfl (by rw [h0']; exact Nat.zero_le _)

/-- A list whose `A` elements are each followed at once by a `B` element of equal weight, and whose
`B` elements are each preceded at once by an `A` element. -/
def Paired {α : Type} (A B : α → Prop) (e : α → ℕ) (l : List α) : Prop :=
  (∀ j (hj : j < l.length), A l[j] →
    ∃ hj' : j + 1 < l.length, B l[j + 1] ∧ e l[j + 1] = e l[j]) ∧
  (∀ j (hj : j < l.length), B l[j] → ∃ j', j = j' + 1 ∧ ∃ hj' : j' < l.length, A l[j'])

theorem paired_none {α : Type} {A B : α → Prop} {e : α → ℕ} {l : List α}
    (hA : ∀ x ∈ l, ¬ A x) (hB : ∀ x ∈ l, ¬ B x) : Paired A B e l :=
  ⟨fun _ hj ha => absurd ha (hA _ (List.getElem_mem hj)),
    fun _ hj hb => absurd hb (hB _ (List.getElem_mem hj))⟩

theorem paired_append {α : Type} {A B : α → Prop} {e : α → ℕ} {l₁ l₂ : List α}
    (h₁ : Paired A B e l₁) (h₂ : Paired A B e l₂) : Paired A B e (l₁ ++ l₂) := by
  refine ⟨fun j hj ha => ?_, fun j hj hb => ?_⟩
  · by_cases hj₁ : j < l₁.length
    · rw [List.getElem_append_left hj₁] at ha
      obtain ⟨hj', hb, he⟩ := h₁.1 j hj₁ ha
      refine ⟨by simp; omega, ?_, ?_⟩
      · rw [List.getElem_append_left hj']
        exact hb
      · rw [List.getElem_append_left hj', List.getElem_append_left hj₁]
        exact he
    · rw [List.getElem_append_right (by omega)] at ha
      obtain ⟨hj', hb, he⟩ := h₂.1 (j - l₁.length) (by simp at hj; omega) ha
      refine ⟨by simp; omega, ?_, ?_⟩
      · rw [List.getElem_append_right (by omega)]
        simpa [show j + 1 - l₁.length = j - l₁.length + 1 by omega] using hb
      · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
        simpa [show j + 1 - l₁.length = j - l₁.length + 1 by omega] using he
  · by_cases hj₁ : j < l₁.length
    · rw [List.getElem_append_left hj₁] at hb
      obtain ⟨j', rfl, hj', ha⟩ := h₁.2 j hj₁ hb
      exact ⟨j', rfl, by simp; omega, by rw [List.getElem_append_left hj']; exact ha⟩
    · rw [List.getElem_append_right (by omega)] at hb
      obtain ⟨j', hjj, hj', ha⟩ := h₂.2 (j - l₁.length) (by simp at hj; omega) hb
      refine ⟨l₁.length + j', by omega, by simp; omega, ?_⟩
      rw [List.getElem_append_right (by omega)]
      simpa using ha

theorem paired_flatMap {α β : Type} {A B : β → Prop} {e : β → ℕ} (f : α → List β) :
    ∀ (xs : List α), (∀ x ∈ xs, Paired A B e (f x)) → Paired A B e (xs.flatMap f)
  | [], _ => paired_none (by simp) (by simp)
  | x :: xs, h => by
    rw [List.flatMap_cons]
    exact paired_append (h x List.mem_cons_self)
      (paired_flatMap f xs fun y hy => h y (List.mem_cons_of_mem _ hy))

theorem paired_map {α β : Type} {A B : β → Prop} {e : β → ℕ} (g : α → β) {l : List α}
    (h : Paired (fun x => A (g x)) (fun x => B (g x)) (fun x => e (g x)) l) :
    Paired A B e (l.map g) := by
  refine ⟨fun j hj ha => ?_, fun j hj hb => ?_⟩
  · simp only [List.getElem_map] at ha ⊢
    obtain ⟨hj', hb, he⟩ := h.1 j (by simpa using hj) ha
    exact ⟨by simpa using hj', hb, he⟩
  · simp only [List.getElem_map] at hb
    obtain ⟨j', rfl, hj', ha⟩ := h.2 j (by simpa using hj) hb
    exact ⟨j', rfl, by simpa using hj', by simpa using ha⟩

theorem paired_pair {α : Type} {A B : α → Prop} {e : α → ℕ} {a b : α} (ha : A a) (hb : B b)
    (he : e b = e a) (hab : ¬ B a) (hba : ¬ A b) : Paired A B e [a, b] := by
  constructor
  · intro j
    match j with
    | 0 => exact fun _ _ => ⟨by simp, hb, he⟩
    | 1 => exact fun _ h1 => absurd h1 hba
    | _ + 2 => exact fun hj => absurd hj (by simp)
  · intro j
    match j with
    | 0 => exact fun _ h0 => absurd h0 hab
    | 1 => exact fun _ _ => ⟨0, rfl, by simp, ha⟩
    | _ + 2 => exact fun hj => absurd hj (by simp)

/-- The types of a callee's inputs in slot order, as `requests` reads them. -/
def calleeInputs (g : Graph) (callee : Graph.Table) (u : ℕ) : List Graph.Scalar :=
  (inputsBySlot callee (base g u).nodes).filterMap fun m =>
    (callee.nodes[m - (base g u).nodes]?).map (·.ty)

/-- `requests` accepted on a call to a table function that answers by `args`: the call's record
and frames, its results its callee's returning into nodes of their types on one row, its
arguments of its callee's input types, and its requests an `args` one on the call's row and a
`ret` one on its results' row, each where it has keys. -/
theorem requests_args {env : Env} {b : Certificate.Body} {o : Certificate.Offsets}
    {h : Certificate.Height} {c : Graph.Call} {i : ℕ} {es : List Wanted} {times : ℕ}
    (hr : requests env b o h c i = .ok (es, times)) {callee : Graph.Table}
    (hc : env.cx.graph.tables[c.table]? = some callee) (hn : callee.native = none)
    (hp : callee.protocol = .args) :
    ∃ record frames resSl argSl,
      b.calls.find? (·.index == i) = some record ∧
      env.runsOn (c.owner.map (· - env.base.loops)) c.selector (toString "call " ++ toString i) =
        .ok frames ∧
      times = h.blocks * frames.length ∧
      callee.results.length = c.results.2 ∧
      (∀ x ∈ callee.results.zip (List.range' c.results.1 c.results.2), ∃ node,
        returnsInto env (c.owner.map (· - env.base.loops)) (toString "call " ++ toString i) i x.2 =
          .ok node ∧
        ∀ u, x.1 = .node u → (callee.nodes[u - (base env.cx.graph c.table).nodes]?).map (·.ty) =
          some node.ty) ∧
      (List.range' c.results.1 c.results.2).mapM (ownSlots env b o) = .ok resSl ∧
      (calleeInputs env.cx.graph callee c.table).length = c.args.length ∧
      (c.args.zip (calleeInputs env.cx.graph callee c.table)).mapM
        (fun x => argSlots env b o x.2 x.1) = .ok argSl ∧
      (∀ m ∈ List.range' c.results.1 c.results.2,
        env.row (m - env.base.nodes) = env.row (c.results.1 - env.base.nodes)) ∧
      es = (if (c.args.isEmpty || (everyBlock h ((frames.map fun q =>
            env.frameRow (c.owner.map (· - env.base.loops)) q).map
              (· + record.row))).isEmpty) = true
          then []
          else [⟨String.ofList callee.name ++ "::args", .request, argSl.flatten,
            everyBlock h ((frames.map fun q =>
              env.frameRow (c.owner.map (· - env.base.loops)) q).map (· + record.row))⟩]) ++
        (if (c.results.2 == 0 || (everyBlock h ((frames.map fun q =>
            env.frameRow (c.owner.map (· - env.base.loops)) q).map
              (· + env.row (c.results.1 - env.base.nodes)))).isEmpty) = true
          then []
          else [⟨String.ofList callee.name ++ "::ret", .request, resSl.flatten,
            everyBlock h ((frames.map fun q =>
              env.frameRow (c.owner.map (· - env.base.loops)) q).map
                (· + env.row (c.results.1 - env.base.nodes)))⟩]) := by
  unfold requests at hr
  simp only [hc, hn] at hr
  obtain ⟨native, hnat, hr⟩ := bind_ok.mp hr
  simp only [pure, Except.pure, Except.ok.injEq] at hnat
  subst hnat
  split at hr
  · rename_i record hrec
    obtain ⟨frames, hfr, hr⟩ := bind_ok.mp hr
    simp only at hr
    obtain ⟨⟨⟩, hlen, hr⟩ := bind_ok.mp hr
    obtain ⟨⟨⟩, hloop, hr⟩ := bind_ok.mp hr
    obtain ⟨resSl, hres, hr⟩ := bind_ok.mp hr
    simp only [hp] at hr
    obtain ⟨⟨⟩, -, hr⟩ := bind_ok.mp hr
    obtain ⟨⟨⟩, hargs, hr⟩ := bind_ok.mp hr
    obtain ⟨argSl, harg, hr⟩ := bind_ok.mp hr
    obtain ⟨⟨⟩, hrow, hr⟩ := bind_ok.mp hr
    simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hr
    obtain ⟨hes, htimes⟩ := hr
    rw [require_ok, beq_iff_eq] at hlen hargs
    rw [require_ok, List.all_eq_true] at hrow
    refine ⟨record, frames, resSl, argSl, hrec, hfr, htimes.symm, hlen, fun x hx => ?_, hres,
      hargs, harg, fun m hm => by simpa using hrow m hm, hes.symm⟩
    have hb := forIn_each (by yields) hloop x hx
    obtain ⟨node, hnode, hb⟩ := bind_ok.mp hb
    refine ⟨node, hnode, fun u hu => ?_⟩
    rw [hu] at hb
    obtain ⟨⟨⟩, hty, -⟩ := bind_ok.mp hb
    rw [require_ok, beq_iff_eq] at hty
    exact hty
  · simp [throw, throwThe, MonadExceptOf.throw] at hr

/-- `answers` accepted for a table function called by `args`: its
answers an `args` one on its inputs' columns on the last row any of them sits on and a `ret` one
on its results' cells on the row they are all ready on, each where it has keys; a constant result
keyed as the one type its callers take it as. -/
theorem answers_args {env : Env} {b : Certificate.Body} {o : Certificate.Offsets}
    {h : Certificate.Height} {opens : List ℕ} {ans : List Wanted}
    (hr : answers env b o h opens = .ok ans) (h0 : env.index ≠ 0)
    (hp : env.table.protocol = .args) :
    ∃ (takenSl : List (List Slot)) (givenSl : List (List Slot)),
      (inputsBySlot env.table env.base.nodes).mapM (ownSlots env b o) = .ok takenSl ∧
      givenSl.length = env.table.results.length ∧
      (∀ k (hk : k < env.table.results.length) (hg : k < givenSl.length),
        (∀ m, env.table.results[k] = .node m → ownSlots env b o m = .ok givenSl[k]) ∧
        (∀ cc, env.table.results[k] = .const cc → ∃ ty,
          argSlots env b o ty (.const cc) = .ok givenSl[k] ∧
          ∀ call ∈ env.cx.calls.toList, call.table = env.index → ∀ ty',
            (env.cx.nodes[call.results.1 + k]?).map (·.ty) = some ty' → ty' = ty)) ∧
      ans = (if (if (inputsBySlot env.table env.base.nodes).isEmpty = true then []
            else everyBlock h [((inputsBySlot env.table env.base.nodes).map fun m =>
              env.row (m - env.base.nodes)).foldl max 0]).isEmpty = true then []
          else [⟨String.ofList env.table.name ++ "::args", .response, takenSl.flatten,
            if (inputsBySlot env.table env.base.nodes).isEmpty = true then []
            else everyBlock h [((inputsBySlot env.table env.base.nodes).map fun m =>
              env.row (m - env.base.nodes)).foldl max 0]⟩]) ++
        (if (if env.table.results.isEmpty = true then []
            else everyBlock h [(env.table.results.map fun
              | .node m => (env.ready none (m - env.base.nodes)).getD 0
              | .const _ => 0).foldl max 0]).isEmpty = true then []
          else [⟨String.ofList env.table.name ++ "::ret", .response, givenSl.flatten,
            if env.table.results.isEmpty = true then []
            else everyBlock h [(env.table.results.map fun
              | .node m => (env.ready none (m - env.base.nodes)).getD 0
              | .const _ => 0).foldl max 0]⟩]) := by
  unfold answers at hr
  simp only [h0, hp, beq_iff_eq, ↓reduceIte] at hr
  obtain ⟨takenSl, htaken, hr⟩ := bind_ok.mp hr
  obtain ⟨givenSl, hgiven, hr⟩ := bind_ok.mp hr
  simp only [pure, Except.pure, Except.ok.injEq] at hr
  obtain ⟨hglen, hgall⟩ := mapM_ok_getElem hgiven
  rw [List.length_zipIdx] at hglen
  refine ⟨takenSl, givenSl, htaken, hglen, fun k hk hg => ?_, hr.symm⟩
  have hf := hgall k (by simpa using hk) hg
  simp only [List.getElem_zipIdx, Nat.zero_add] at hf
  refine ⟨fun m hm => by rw [hm] at hf; exact hf, fun cc hcc => ?_⟩
  rw [hcc] at hf
  simp only at hf
  split at hf
  · rename_i ty hty
    split at hf
    · rename_i hall
      refine ⟨ty, hf, fun call hcall htab ty' hty' => ?_⟩
      rw [List.all_eq_true] at hall
      have := hall ty' (List.mem_filterMap.mpr ⟨call, by simpa [htab] using hcall, hty'⟩)
      simpa using this
    · simp [throw, throwThe, MonadExceptOf.throw] at hf
  · simp [throw, throwThe, MonadExceptOf.throw] at hf

end Heka.Sound
