-- SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
-- SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
-- SPDX-License-Identifier: MIT OR Apache-2.0

module

public import Heka.Sound.Bus
public import Heka.Sound.Demands
public import Heka.Sound.Seat
public import Heka.Sound.Program

/-!
# Where Π's endpoints come from

The bus proofs must know whose endpoint each emit is, and `check` accepted accounts for every
endpoint of Π. An endpoint of the program stands at a place, a table and an index into its buses,
which determines it (`placed_index`, `placed_at`, through `blockStart`). A table `program` accepts
is tiled by its seats in column order, each from its offsets to where the next one starts
(`program_tiles`, `seat_cover`). A seat's endpoints are its calls' requests, then its answers, and
`endpoint` holds each of them to its bus, side, slots and emit rows (`buses_ok`, `endpoint_ok`).
Those rows are the same at every height (`emitRows_bounded`). The endpoints of the lanes C binds
on the seat come last, and `bindDemand` holds each of them to the tape bus (`buses_ok`).

A call to a table function that answers by `args` demands an `args` request and a `ret`
request (`requests_args`), and the callee answers each on its own bus (`answers_args`).
The `args` key holds the arguments that are not passed by tape (`keyedArgs`), and the key
of the answer holds the inputs that take them. On two buses whose requests come in pairs
(`Paired`), a request and the one after it start at one rank (`rankBase_paired`, through
`rankBase_sum`). This puts both requests of such a call in one block of its callee.
-/

@[expose] public section

namespace Heka.Sound

open Statement Hekate Heka.Check

variable {cutBound : ℕ}

theorem zip_find_none {l₁ l₂ : List ℕ} (hlen : l₁.length = l₂.length)
    (h : (l₁.zip l₂).find? (fun x => x.1 != x.2) = none) : l₁ = l₂ := by
  apply List.ext_getElem hlen
  intro i h1 h2
  have hmem := zip_mem (List.getElem?_eq_getElem h1) (List.getElem?_eq_getElem h2)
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
  obtain ⟨shape, hsh, h⟩ := bind_ok.mp h
  obtain ⟨h1, h2, h3, h4, h5, c, hc, h6, h7, hp, hbd, ho⟩ := endpointShape_ok hsh
  obtain ⟨⟨⟩, -, h⟩ := bind_ok.mp h
  split at h
  · simp [throw, throwThe, MonadExceptOf.throw] at h
  · rename_i hfind
    rw [require_ok, beq_iff_eq] at h
    exact ⟨h1, h2, h3, h4, h5, c, shape, hc, h6, h7, hp, hbd, ho, zip_find_none h hfind⟩

/-- Where `bindDemand` accepts, the endpoint Π holds is on the tape bus. It is a `Permutation`
endpoint of one selector whose key holds the slots of the lane's cell after its three opening
slots, its selector a column of the seat pinned to a bounded shape that emits on the lane's rows. -/
theorem bindDemand_ok {env : Env} {t : Table} {o next : Certificate.Offsets} {n : ℕ}
    {b : Certificate.Body} {L : Lane} {bus : String} {spec : BusSpec}
    (h : bindDemand env t o next n b L bus spec cutBound = .ok ()) :
    bus = tapeBus env.cx ∧ spec.kind = .permutation ∧ spec.recvSelector = none ∧
      ownSlots env b o L.cell = .ok (spec.slots.drop 3) ∧
      ∃ c shape, spec.selector = some c ∧ o.columns ≤ c ∧ c < next.columns ∧
        t.pin c = some shape ∧ BoundedShape shape = true ∧ OrderedShape n shape ∧
        emitRows n (some shape) = (List.range L.count).map fun j => L.row + L.rows * j := by
  unfold bindDemand at h
  simp only at h
  obtain ⟨⟨⟩, h1, h⟩ := bind_ok.mp h
  obtain ⟨⟨⟩, h2, h⟩ := bind_ok.mp h
  obtain ⟨values, hvals, h⟩ := bind_ok.mp h
  obtain ⟨⟨⟩, h3, h⟩ := bind_ok.mp h
  obtain ⟨shape, hshape, h⟩ := bind_ok.mp h
  rw [require_ok, beq_iff_eq] at h1
  rw [require_ok, Bool.and_eq_true, beq_iff_eq, Option.isNone_iff_eq_none] at h2
  rw [require_ok, beq_iff_eq] at h3
  obtain ⟨c, hc, h4, h5, hpin, hbd, hord⟩ := selectorShape_ok hshape
  obtain ⟨hcnt, hbox⟩ := shapeEmits_ok h
  refine ⟨h1, h2.1, h2.2, by rw [h3]; exact hvals, c, shape, hc, h4, h5, hpin, hbd, hord, ?_⟩
  rw [emitRows_segments hbd]
  apply List.ext_getElem
  · rw [length_emitRows, hcnt, List.length_map, List.length_range]
  · intro k hk1 hk2
    have hk : k < L.count := by simpa using hk2
    have hat := hbox _ (List.mem_singleton_self _) [k]
      (mem_ipoints_cons.mpr ⟨k, hk, [], by simp [ipoints], rfl⟩)
    simp only [EmitBox.rankAt, EmitBox.rowAt, List.zipWith_cons_cons, List.zipWith_nil_right,
      List.sum_cons, List.sum_nil, Nat.zero_add, Nat.add_zero, Nat.one_mul] at hat
    rw [emitAt_get n, List.getElem?_eq_getElem hk1, Option.some.injEq] at hat
    rw [hat, List.getElem_map, List.getElem_range]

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

/-- `buses` accepted on the pass classes: the endpoints Π holds from the seat's
offsets are, in order, its calls' requests, then its answers, each held by `endpoint`,
then one for each lane, held by `bindDemand`; the calls' times are their requests'. -/
theorem buses_ok {env : Env} {fixed : List FixedRead}
    {t : Table} {o next : Certificate.Offsets} {n : ℕ}
    {h : Certificate.Height} {b : Certificate.Body} {opens : List ℕ} {lanes : List Lane}
    {runs : List (ℕ × ℕ)}
    (hb : buses env t o next n h b opens lanes cutBound = .ok runs)
    (hcx : env.cx = Context.of env.cx.graph)
    (hcl : passClasses env.cx env.index env.table env.base env.body fixed cutBound = .ok env.lcs)
    (hlen : env.body.loops.length = env.table.loops.length)
    (hix : env.classIndex = env.lcs.map ClassIndex.of)
    (hord : ordered env.index env.table env.base = .ok ()) (hadm : admits t n = true) :
    ∃ reqs ans, env.table.calls.zipIdx.mapM (fun x =>
        requests env b o h x.1 (env.base.calls + x.2)) = .ok reqs ∧
      answers env b o h opens = .ok ans ∧
      runs = (env.table.calls.zipIdx.zip reqs).map (fun (x, r) => (env.base.calls + x.2, r.2)) ∧
      next.endpoints - o.endpoints = (reqs.flatMap (·.1) ++ ans).length + lanes.length ∧
      ((t.buses.drop o.endpoints).take (next.endpoints - o.endpoints)).length =
        (reqs.flatMap (·.1) ++ ans).length + lanes.length ∧
      (∀ i (hi : i < (reqs.flatMap (·.1) ++ ans).length)
        (hi' : i < ((t.buses.drop o.endpoints).take (next.endpoints - o.endpoints)).length),
        endpoint env.index t o next n (reqs.flatMap (·.1) ++ ans)[i]
          ((t.buses.drop o.endpoints).take (next.endpoints - o.endpoints))[i].1
          ((t.buses.drop o.endpoints).take (next.endpoints - o.endpoints))[i].2 = .ok ()) ∧
      ∀ j (hj : j < lanes.length)
        (hj' : (reqs.flatMap (·.1) ++ ans).length + j <
          ((t.buses.drop o.endpoints).take (next.endpoints - o.endpoints)).length),
        bindDemand env t o next n b lanes[j]
          ((t.buses.drop o.endpoints).take (next.endpoints - o.endpoints))[
            (reqs.flatMap (·.1) ++ ans).length + j].1
          ((t.buses.drop o.endpoints).take (next.endpoints - o.endpoints))[
            (reqs.flatMap (·.1) ++ ans).length + j].2 cutBound = .ok () := by
  have hown : ∀ c ∈ env.table.calls, ∀ l, c.owner = some l → env.base.loops ≤ l := by
    intro c hc l hl
    obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hc
    exact ((ordered_call hord hk).1 l hl).1
  unfold buses at hb
  simp only at hb
  obtain ⟨s, hs, hb⟩ := bind_ok.mp hb
  obtain ⟨dreqs, hdreqs, h1, h2⟩ := forIn_collect
    (f := fun (x : Graph.Call × ℕ) => callDemands env b o h x.1 (env.base.calls + x.2))
    (g := fun (x : Graph.Call × ℕ) (times : ℕ) => (env.base.calls + x.2, times))
    (fun x s => rfl) _ [] [] s hs
  obtain ⟨dans, hdans, hb⟩ := bind_ok.mp hb
  obtain ⟨⟨⟩, hreq, hb⟩ := bind_ok.mp hb
  obtain ⟨⟨⟩, hend, hb⟩ := bind_ok.mp hb
  obtain ⟨⟨⟩, hlane, hb⟩ := bind_ok.mp hb
  simp only [pure, Except.pure, Except.ok.injEq] at hb
  rw [require_ok, Bool.and_eq_true, beq_iff_eq, beq_iff_eq] at hreq
  rw [h1, List.nil_append] at hreq hend hlane
  obtain ⟨reqs, hreqs, hrel⟩ := mapM_requests hcx hcl hlen hix hown _
    (fun x hx => List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp hx)) hdreqs
  obtain ⟨ans, hans, hcov⟩ := answers_of_demands hdans
  have hall : List.Forall₂ Covers (dreqs.flatMap (·.1) ++ dans) (reqs.flatMap (·.1) ++ ans) :=
    List.rel_append (List.rel_flatMap hrel fun _ _ hr => hr.1) hcov
  have hl := hall.length_eq
  refine ⟨reqs, ans, hreqs, hans, ?_, by rw [← hl]; exact hreq.1, by rw [← hl]; exact hreq.2,
    fun i hi hi' => ?_, fun j hj hj' => ?_⟩
  · rw [← hb, h2, List.nil_append]
    exact map_zip_snd (fun (x : Graph.Call × ℕ) times => (env.base.calls + x.2, times)) _
      (hrel.imp fun _ _ hr => hr.2)
  · have hi0 : i < (dreqs.flatMap (·.1) ++ dans).length := by
      rw [hl]
      exact hi
    have hmem := zip_mem (List.getElem?_eq_getElem hi0) (List.getElem?_eq_getElem hi')
    have := forIn_each (by yields) hend _ hmem
    obtain ⟨⟨⟩, hok, -⟩ := bind_ok.mp this
    exact endpoint_of_demand hok hadm (hall.get hi0 hi)
  · have hmem := zip_mem (List.getElem?_eq_getElem hj)
      (show (((t.buses.drop o.endpoints).take (next.endpoints - o.endpoints)).drop
          (dreqs.flatMap (·.1) ++ dans).length)[j]? = some _ by
        rw [List.getElem?_drop, hl, List.getElem?_eq_getElem hj'])
    have := forIn_each (by yields) hlane _ hmem
    obtain ⟨⟨⟩, hok, -⟩ := bind_ok.mp this
    exact hok

/-- Where block `q` of a list of blocks starts once they are concatenated. -/
def blockStart {α β : Type} (L : List α) (f : α → List β) (q : ℕ) : ℕ :=
  ((L.take q).map fun x => (f x).length).sum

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
    {passed : List PassedStream} {out : List (ℕ × ℕ × ℕ) × List Lane × List PassedStream}
    (h : program cx c declared p t passed cutBound = .ok out) {e : ℕ}
    (he : e < t.buses.length) :
    ∃ i, ∃ (hi : i < (seated cx.graph c p).length),
      ((seated cx.graph c p)[i]).offsets.endpoints ≤ e ∧ e < (seatEnd cx c p t i).endpoints := by
  obtain ⟨first, hfirst, h0, -⟩ := program_tiles h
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

/-- Arguments of call `c` that its `args` key holds, those not passed by tape, each with
the type of the input of `callee` that takes it and with its place in slot order. -/
def keyedArgs (cx : Context) (c : Graph.Call) (callee : Graph.Table) :
    List ((Graph.Arg × Graph.Scalar) × ℕ) :=
  (c.args.zip (calleeInputs cx.graph callee c.table)).zipIdx.filter fun x =>
    !cx.passes c.table x.2

/-- Arguments of call `c` passed by tape, which no key holds, each with the type
of the input of `callee` that takes it and with its place in slot order. -/
def handedArgs (cx : Context) (c : Graph.Call) (callee : Graph.Table) :
    List ((Graph.Arg × Graph.Scalar) × ℕ) :=
  (c.args.zip (calleeInputs cx.graph callee c.table)).zipIdx.filter fun x =>
    cx.passes c.table x.2

/-- `requests` keeps end `e` where `cond` fails and some block holds a row of `R`,
its rows in the frames starting on rows `S`, and emits it on `R` in every block. -/
theorem expand_frames (h : Certificate.Height) (S : List ℕ) (e : RunEnd) {R : List ℕ}
    (hR : S.flatMap (fun x => e.rows.map (x + ·)) = R) (cond : Bool) :
    ((if cond = true then [] else [e]).map fun e =>
        (⟨e.bus, e.side, e.slots, e.left,
          everyBlock h (S.flatMap fun x => e.rows.map (x + ·))⟩ : Wanted)).filter
          (!·.rows.isEmpty) =
      if (cond || (everyBlock h R).isEmpty) = true then []
      else [⟨e.bus, e.side, e.slots, e.left, everyBlock h R⟩] := by
  cases cond with
  | true => simp
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, List.map_cons, List.map_nil, hR,
      Bool.false_or, List.filter_cons, List.filter_nil]
    split <;> simp_all

/-- Endpoint `answers` gives on row `x` of a block, kept where
`cond` fails and the table has blocks, in every block. -/
theorem expand_blocks (h : Certificate.Height) (e : RunEnd) (x : ℕ) (he : e.rows = [x])
    (cond : Bool) :
    (if (cond || h.blocks == 0) = true then [] else [e]).map
        (fun e => (⟨e.bus, e.side, e.slots, e.left, everyBlock h e.rows⟩ : Wanted)) =
      if (if cond = true then [] else everyBlock h [x]).isEmpty = true then []
      else [⟨e.bus, e.side, e.slots, e.left, if cond = true then [] else everyBlock h [x]⟩] := by
  have hl := everyBlock_length h [x]
  cases cond with
  | true => simp
  | false =>
    by_cases hb : h.blocks = 0
    · have : everyBlock h [x] = [] := List.eq_nil_of_length_eq_zero (by rw [hl, hb]; rfl)
      simp [hb, this]
    · have : (everyBlock h [x]).isEmpty = false := by
        cases hev : everyBlock h [x] with
        | nil => rw [hev] at hl; simp at hl; omega
        | cons a l => rfl
      simp [hb, this, he]

/-- `requests` accepted on a call to a table function that answers by `args`: the call's record
and frames, its results its callee's returning into nodes of their types on one row, its
arguments of its callee's input types, and its requests an `args` one on the call's row, keying
the arguments not passed by tape, and a `ret` one on its results' row, each where it has keys. -/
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
      (∀ x ∈ handedArgs env.cx c callee, typedAs env x.1.2 x.1.1 = true) ∧
      (keyedArgs env.cx c callee).mapM (fun x => argSlots env b o x.1.2 x.1.1) = .ok argSl ∧
      (∀ m ∈ List.range' c.results.1 c.results.2,
        env.row (m - env.base.nodes) = env.row (c.results.1 - env.base.nodes)) ∧
      es = (if ((keyedArgs env.cx c callee).isEmpty || (everyBlock h ((frames.map fun q =>
            env.frameRow (c.owner.map (· - env.base.loops)) q).map
              (· + record.row))).isEmpty) = true
          then []
          else [⟨String.ofList callee.name ++ "::args", .request, argSl.flatten,
            (handedArgs env.cx c callee).length,
            everyBlock h ((frames.map fun q =>
              env.frameRow (c.owner.map (· - env.base.loops)) q).map (· + record.row))⟩]) ++
        (if (c.results.2 == 0 || (everyBlock h ((frames.map fun q =>
            env.frameRow (c.owner.map (· - env.base.loops)) q).map
              (· + env.row (c.results.1 - env.base.nodes)))).isEmpty) = true
          then []
          else [⟨String.ofList callee.name ++ "::ret", .request, resSl.flatten, 0,
            everyBlock h ((frames.map fun q =>
              env.frameRow (c.owner.map (· - env.base.loops)) q).map
                (· + env.row (c.results.1 - env.base.nodes)))⟩]) := by
  unfold requests at hr
  simp only at hr
  obtain ⟨frames, hfr, hr⟩ := bind_ok.mp hr
  obtain ⟨ends, hends, hr⟩ := bind_ok.mp hr
  simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hr
  obtain ⟨hes, htimes⟩ := hr
  unfold callEnds at hends
  simp only [hc, hn] at hends
  obtain ⟨native, hnat, hends⟩ := bind_ok.mp hends
  simp only [pure, Except.pure, Except.ok.injEq] at hnat
  subst hnat
  split at hends
  · rename_i record hrec
    simp only at hends
    obtain ⟨⟨⟩, hlen, hends⟩ := bind_ok.mp hends
    obtain ⟨⟨⟩, hloop, hends⟩ := bind_ok.mp hends
    obtain ⟨resSl, hres, hends⟩ := bind_ok.mp hends
    simp only [hp, List.partition_eq_filter_filter, Function.comp_def] at hends
    obtain ⟨⟨⟩, -, hends⟩ := bind_ok.mp hends
    obtain ⟨⟨⟩, hargs, hends⟩ := bind_ok.mp hends
    obtain ⟨⟨⟩, hhand, hends⟩ := bind_ok.mp hends
    obtain ⟨argSl, harg, hends⟩ := bind_ok.mp hends
    obtain ⟨⟨⟩, hrow, hends⟩ := bind_ok.mp hends
    simp only [pure, Except.pure, Except.ok.injEq] at hends
    rw [require_ok, beq_iff_eq] at hlen hargs
    rw [require_ok, List.all_eq_true] at hrow hhand
    refine ⟨record, frames, resSl, argSl, hrec, hfr, htimes.symm, hlen, fun x hx => ?_, hres,
      hargs, fun x hx => hhand x hx, harg, fun m hm => by simpa using hrow m hm, ?_⟩
    · have hb := forIn_each (by yields) hloop x hx
      obtain ⟨node, hnode, hb⟩ := bind_ok.mp hb
      refine ⟨node, hnode, fun u hu => ?_⟩
      rw [hu] at hb
      obtain ⟨⟨⟩, hty, -⟩ := bind_ok.mp hb
      rw [require_ok, beq_iff_eq] at hty
      exact hty
    · unfold keyedArgs handedArgs calleeInputs
      rw [← hes, ← hends, List.map_append, List.filter_append,
        expand_frames _ _ _ (List.map_eq_flatMap (f := (· + _))).symm,
        expand_frames _ _ _ (List.map_eq_flatMap (f := (· + _))).symm]
  · simp [throw, throwThe, MonadExceptOf.throw] at hends

/-- `answers` accepted for a table function called by `args`: its answers an `args`
one on the columns of its inputs not passed by tape, on the last row any of them sits
on, and a `ret` one on its results' cells on the row they are all ready on, each where
it has keys; a constant result keyed as the one type its callers take it as. -/
theorem answers_args {env : Env} {b : Certificate.Body} {o : Certificate.Offsets}
    {h : Certificate.Height} {opens : List ℕ} {ans : List Wanted}
    (hr : answers env b o h opens = .ok ans) (h0 : env.index ≠ 0)
    (hp : env.table.protocol = .args) :
    ∃ (takenSl : List (List Slot)) (givenSl : List (List Slot)),
      env.keyed.mapM (ownSlots env b o) = .ok takenSl ∧
      givenSl.length = env.table.results.length ∧
      (∀ k (hk : k < env.table.results.length) (hg : k < givenSl.length),
        (∀ m, env.table.results[k] = .node m → ownSlots env b o m = .ok givenSl[k]) ∧
        (∀ cc, env.table.results[k] = .const cc → ∃ ty,
          argSlots env b o ty (.const cc) = .ok givenSl[k] ∧
          ∀ call ∈ env.cx.calls.toList, call.table = env.index → ∀ ty',
            (env.cx.nodes[call.results.1 + k]?).map (·.ty) = some ty' → ty' = ty)) ∧
      ans = (if (if env.keyed.isEmpty = true then []
            else everyBlock h [(env.keyed.map fun m =>
              env.row (m - env.base.nodes)).foldl max 0]).isEmpty = true then []
          else [⟨String.ofList env.table.name ++ "::args", .response, takenSl.flatten,
            (inputsBySlot env.table env.base.nodes).length - env.keyed.length,
            if env.keyed.isEmpty = true then []
            else everyBlock h [(env.keyed.map fun m =>
              env.row (m - env.base.nodes)).foldl max 0]⟩]) ++
        (if (if env.table.results.isEmpty = true then []
            else everyBlock h [(env.table.results.map fun
              | .node m => (env.ready none (m - env.base.nodes)).getD 0
              | .const _ => 0).foldl max 0]).isEmpty = true then []
          else [⟨String.ofList env.table.name ++ "::ret", .response, givenSl.flatten, 0,
            if env.table.results.isEmpty = true then []
            else everyBlock h [(env.table.results.map fun
              | .node m => (env.ready none (m - env.base.nodes)).getD 0
              | .const _ => 0).foldl max 0]⟩]) := by
  unfold answers at hr
  obtain ⟨ends, hends, hr⟩ := bind_ok.mp hr
  simp only [pure, Except.pure, Except.ok.injEq] at hr
  unfold answerEnds at hends
  simp only [h0, hp, beq_iff_eq, ↓reduceIte] at hends
  obtain ⟨takenSl, htaken, hends⟩ := bind_ok.mp hends
  obtain ⟨givenSl, hgiven, hends⟩ := bind_ok.mp hends
  simp only [pure, Except.pure, Except.ok.injEq] at hends
  subst hends
  rw [List.map_append, expand_blocks _ _ _ rfl, expand_blocks _ _ _ rfl] at hr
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
