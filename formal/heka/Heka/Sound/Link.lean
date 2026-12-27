-- SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
-- SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
-- SPDX-License-Identifier: MIT OR Apache-2.0

module

public import Heka.Sound.Calls
public import Heka.Sound.Held

/-!
# A call meets its callee

The step of a call needs the block of its callee that answers it. On a program `check` accepts and
traces Π satisfies, each request a seat's call makes meets an answer of its callee's seat. A seat
holds every endpoint it wants at its place in Π (`wanted_placed`). An ordered bus pairs a request's
emit with an emit of the one answer on its bus, as many emits past the answer's first as the
request's rank (`request_meets`, through `ordered_match` and `answer_unique`). That answer is its
callee's seat's (`request_answered`). Both requests of a call to a table function that answers by
`args` start at one rank, which puts both its answers in one block of the callee (`args_link`).

Meeting makes two keys equal, while the steps need equal values. A key holds its endpoint's slots,
columns and constants (`plainSlot`), then its rank. One key on two rows makes the slots' values
there one list (`slots_of_key`), group by group (`groups_of_flatten`). A value a placement holds
reads back whole off the columns a key takes it by (`hold_keyed`, `wholeOf`), just as a constant's
limbs read back as the constant (`limbs_whole`).
-/

@[expose] public section

namespace Heka.Sound

open Statement Hekate Heka.Check

variable {cutBound : ℕ}

variable {ast : ConstraintAst GF256}

/-- Slot values read as one value of type `ty`, as `whole` reads its columns: the first plus
`2¹²⁸` times the second for a two-limb type, the first alone otherwise. -/
noncomputable def wholeOf (ty : Graph.Scalar) (xs : List GF256) : GF256 :=
  if limbs ty == 2 then xs.getD 0 0 + coef (2 ^ 128) * xs.getD 1 0 else xs.getD 0 0

/-- A whole word face reads its columns as `wholeOf` reads them. -/
theorem whole_keyed (VT : ℕ → ℕ → GF256) (height R : ℕ) (o : Certificate.Offsets) (w : ℕ)
    (ty : Graph.Scalar) :
    eval (rowView ast VT height R) (whole o w ty false) =
      wholeOf ty (((List.range (limbs ty)).map (w + ·)).map fun c => VT (o.columns + c) R) := by
  rw [(whole_eval (rowView ast VT height R) o w ty VT height R rfl).1]
  unfold wholeOf
  split
  · rename_i h2
    have hl : limbs ty = 2 := by simpa using h2
    simp [hl, List.getD_eq_getElem?_getD]
  · simp [List.getD_eq_getElem?_getD, limbs_pos ty]

/-- A value's limbs read whole are its face. -/
theorem limbs_whole {ty : Graph.Scalar} {v : Graph.Value} (hs : v.scalar = ty)
    (hfit : v.number < 2 ^ v.width) :
    wholeOf ty ((List.range (limbs ty)).map fun k => Coords.ofNat (limbOf ty v.number k)) =
      face v := by
  let VT : ℕ → ℕ → GF256 := fun c _ => Coords.ofNat (limbOf ty v.number c)
  have h := (whole_face (ast := ⟨#[], []⟩) VT 1 0 ⟨0, 0, 0, 0, 0⟩ (w := 0) hs hfit
    (fun k _ => by simp [VT])).1
  rw [whole_keyed] at h
  rw [← h]
  simp [VT]

/-- A placement holding a value on a row reads it, through the columns a key takes it by, as
`wholeOf` reads them. -/
theorem hold_keyed {VT : ℕ → ℕ → GF256} {height R : ℕ} {o : Certificate.Offsets}
    {p : Certificate.Place} {ty : Graph.Scalar} {u : Graph.Value}
    (hh : Hold (rowView ast VT height R) (placed o p ty false) u) (hs : u.scalar = ty)
    (hfit : Fits u) {cs : List ℕ}
    (hcs : (∃ w, p.word = some w ∧ cs = (List.range (limbs ty)).map (w + ·)) ∨
      (p.word = none ∧ p.count = 1 ∧ cs = [p.first])) :
    wholeOf ty (cs.map fun c => VT (o.columns + c) R) = face u := by
  rcases hcs with ⟨w, hw, rfl⟩ | ⟨hw, hc, rfl⟩
  · have := (hh.1 (whole o w ty false) (by simp [placed, hw])).1
    rw [whole_keyed] at this
    exact this
  · have hbits : (placed o p ty false).bits = [column o p.first false] := by
      simp [placed, hc]
    rcases hh.2.2 with h0 | ⟨hlen, hval⟩
    · rw [hbits] at h0
      cases h0
    · rw [hbits] at hlen hval
      have hw1 : u.width = 1 := by simpa using hlen.symm
      have hb := hval 0 (by simp)
      simp only [List.getElem_cons_zero] at hb
      rw [(eval_column VT height R o p.first).1] at hb
      have hl : limbs ty ≠ 2 := by
        intro h2
        have hg := limbs_two (by simpa using h2)
        have := width_of_scalar hs
        rw [hg, hw1] at this
        cases this
      have hnum : u.number < 2 := by
        have := hfit.1
        rw [hw1] at this
        simpa using this
      unfold wholeOf
      simp only [hl, beq_iff_eq, ↓reduceIte, List.map_cons, List.map_nil,
        List.getD_cons_zero]
      rw [hb, face]
      rcases (by omega : u.number = 0 ∨ u.number = 1) with h | h
      · rw [h, show (0 : ℕ) = false.toNat from rfl, ofNat_bit]
        rfl
      · rw [h, show (1 : ℕ) = true.toNat from rfl, ofNat_bit]
        rfl

/-- On a program `check` accepts and traces Π satisfies, a request on a table's `args`, `ret` or
`pair` bus meets the table's answer: the emit of the answer as many emits past its first as the
request's rank, its key the request's. -/
theorem request_meets {g : Graph} {π : Program} {c : Certificate}
    (hcheck : check g π c cutBound = .ok ())
    {h : Heights} {pub : List GF256} {T : ℕ → ℕ → ℕ → GF256} (hsat : Sat π h pub T)
    {U : List Char} {sfx : String} (hsfx : sfx = "::args" ∨ sfx = "::ret" ∨ sfx = "::pair")
    {k : ℕ} (hk : k < (π.placed h).length)
    (hkb : (π.placed h)[k].busId = String.ofList U ++ sfx)
    (hks : (π.placed h)[k].spec.rankSide = some .request) {t : ℕ}
    (ht : t < (π.placed h)[k].emits) :
    ∃ j, ∃ (hj : j < (π.placed h).length)
      (ht' : rankBase (π.placed h) k (π.placed h)[k].busId .request + t <
        (π.placed h)[j].emits),
      (π.placed h)[j].busId = String.ofList U ++ sfx ∧
      (π.placed h)[j].spec.rankSide = some .response ∧
      ((π.endpoints h T)[j]'(by rw [endpoints_length]; exact hj)).key
          ((emitRows (π.placed h)[j].numVars (π.placed h)[j].selectorShape)[
            rankBase (π.placed h) k (π.placed h)[k].busId .request + t]'ht') =
        ((π.endpoints h T)[k]'(by rw [endpoints_length]; exact hk)).key
          ((emitRows (π.placed h)[k].numVars (π.placed h)[k].selectorShape)[t]'ht) := by
  obtain ⟨j, side', t', hj, ht', hbus, hside', hne, hrank, hkey⟩ := ordered_match hsat hk hks ht
  have hresp : side' = .response := by
    cases side' with
    | request => exact absurd rfl hne
    | response => rfl
  subst hresp
  rw [hkb] at hbus
  have hzero : rankBase (π.placed h) j (π.placed h)[k].busId .response = 0 := by
    rw [hkb]
    exact rank_zero_of_unique fun j' hj' hb' hs' =>
      answer_unique hcheck h hsfx hj' hj hb' hbus hs' hside'
  rw [hzero, Nat.zero_add] at hrank
  subst hrank
  exact ⟨j, hj, ht', hbus, hside', hkey⟩

/-- On a program `check` accepts, a table of Π some table of G sits in is no native's, and
`program` accepts it, on the streams passed by tape that the table before it gives. -/
theorem seated_program {g : Graph} {π : Program} {c : Certificate}
    (hcheck : check g π c cutBound = .ok ()) {q i : ℕ} (hi : i < (seated g c q).length) :
    ∃ (hq : q < (π.main :: π.chiplets).length) (before : List PassedStream)
      (out : List (ℕ × ℕ × ℕ) × List Lane × List PassedStream),
      program (Context.of g) c π.numPublicInputs q (π.main :: π.chiplets)[q] before cutBound =
        .ok out := by
  obtain ⟨-, -, -, -, taken, -, -, hplaced, rs, -, hw, -, -, -⟩ := check_ok hcheck
  obtain ⟨-, hseat⟩ := seated_spec (List.getElem_mem hi)
  obtain ⟨hnt, hlt⟩ := hplaced _ (List.mem_of_getElem? hseat) q _ _ _ rfl
  have hq : q < (π.main :: π.chiplets).length := by simpa using hlt
  obtain ⟨a, ha, before, -, -, hrun⟩ := hw.program hq hnt
  exact ⟨hq, before, _, hrun⟩

/-- On a program `check` accepts, at heights giving each chiplet one, a seat holds each endpoint
it wants at its place in Π: on the endpoint's bus and side, keying its slots then its rank,
emitting on its rows at every height. -/
theorem wanted_placed {g : Graph} {π : Program} {c : Certificate}
    (hcheck : check g π c cutBound = .ok ())
    {h : Heights} (hlen : h.chiplets.length = π.chiplets.length) {q i : ℕ}
    (hi : i < (seated g c q).length)
    {lcs : Array LoopClasses}
    (hlcs : SeatClasses (Context.of g) c π cutBound q i (seated g c q)[i] lcs) :
    ∃ (hq : q < (tableList π h).length) (n : ℕ) (opens : List ℕ)
      (reqs : List (List Wanted × ℕ)) (ans : List Wanted),
      numVars (seated g c q)[i].height.height = some n ∧
      pairOpened (seatEnv (Context.of g) (seated g c q)[i] lcs) = .ok opens ∧
      (seatEnv (Context.of g) (seated g c q)[i] lcs).table.calls.zipIdx.mapM (fun x =>
        requests (seatEnv (Context.of g) (seated g c q)[i] lcs) (seated g c q)[i].body
          (seated g c q)[i].offsets (seated g c q)[i].height x.1
          ((seatEnv (Context.of g) (seated g c q)[i] lcs).base.calls + x.2)) = .ok reqs ∧
      answers (seatEnv (Context.of g) (seated g c q)[i] lcs) (seated g c q)[i].body
        (seated g c q)[i].offsets (seated g c q)[i].height opens = .ok ans ∧
      ∀ k (hk : k < (reqs.flatMap (·.1) ++ ans).length),
        ∃ (j : ℕ) (hj : j < (π.placed h).length),
          j = blockStart (tableList π h) tableEndpoints q +
            ((seated g c q)[i].offsets.endpoints + k) ∧
          (π.placed h)[j].table = (tableList π h)[q].1.1 ∧ (π.placed h)[j].index = q ∧
          (π.placed h)[j].numVars = (tableList π h)[q].1.2 ∧
          (π.placed h)[j].busId = (reqs.flatMap (·.1) ++ ans)[k].bus ∧
          (π.placed h)[j].spec.rankSide = some (reqs.flatMap (·.1) ++ ans)[k].side ∧
          (π.placed h)[j].spec.slots = (reqs.flatMap (·.1) ++ ans)[k].slots ++ [.emitRank] ∧
          emitRows (π.placed h)[j].numVars (π.placed h)[j].selectorShape =
            (reqs.flatMap (·.1) ++ ans)[k].rows := by
  obtain ⟨hq, before, out, hrun⟩ := seated_program hcheck hi
  have hql : q < (tableList π h).length := by
    simp only [tableList, List.length_zipIdx, List.length_zip, List.length_cons, hlen]
    simpa using hq
  obtain ⟨h1, h2, htl⟩ := tableList_getElem π h hql
  have hrun' : program (Context.of g) c π.numPublicInputs q (tableList π h)[q].1.1 before
      cutBound = .ok out := by
    rw [htl]
    exact hrun
  obtain ⟨_, _, _, rsq, hrl, -, -, -, hseats⟩ := program_tiles hrun'
  obtain ⟨seen, -, hc⟩ := hseats i hi (by rw [hrl]; exact hi)
  obtain ⟨links, hlinks, -, -, -, hrec, -, -, -, -, n, lcs', cl, opens, hnv, -, hadm, hord, hlcs',
    -, -, -, -, -, -, hpo, -, hbus, -⟩ := checkSeat_ok hc
  have hcg : (Context.of g).graph = g := rfl
  simp only [hcg] at hrec hord hnv hpo hbus
  obtain rfl := hlcs.eq ⟨_, n, links, by rw [htl]; exact List.getElem?_eq_getElem h1, hnv,
    hlinks, hlcs', records_loops hrec⟩
  obtain ⟨reqs, ans, hreqs, hans, -, hall, -⟩ :=
    seat_endpoint hbus rfl hlcs' (records_loops hrec) rfl hord hadm
  refine ⟨hql, n, opens, reqs, ans, hnv, hpo, hreqs, hans, fun k hk => ?_⟩
  obtain ⟨he, hend⟩ := hall k hk
  obtain ⟨hj, hP⟩ := placed_at π h hql he
  obtain ⟨hb, -, -, hsl, hsd, col, shape, hsel, -, -, hpin, hbd, -, hrows⟩ := endpoint_ok hend
  refine ⟨_, hj, rfl, by rw [hP], by rw [hP], by rw [hP], by rw [hP]; exact hb,
    by rw [hP]; exact hsd, by rw [hP]; exact hsl, ?_⟩
  have hshape : (π.placed h)[blockStart (tableList π h) tableEndpoints q +
      ((seated g c q)[i].offsets.endpoints + k)].selectorShape = some shape := by
    unfold Placed.selectorShape
    rw [hP]
    simp only
    rw [hsel, Option.bind_some, hpin]
  rw [hshape, emitRows_bounded hbd _ n, hrows]

/-- An endpoint keying its slots then its rank keys, on a row, its slots' values then its rank. -/
theorem key_slots {e : Endpoint} {w : List Slot} (hs : e.spec.slots = w ++ [.emitRank])
    (x : ℕ) : e.key x = w.map (e.slotValue x) ++ [e.clock x] := by
  unfold Endpoint.key
  rw [hs, List.map_append]
  rfl

/-- Two endpoints keying their slots then their rank, one key on two rows: their slots' values
there are one list. -/
theorem slots_of_key {e₁ e₂ : Endpoint} {w₁ w₂ : List Slot}
    (hs₁ : e₁.spec.slots = w₁ ++ [.emitRank]) (hs₂ : e₂.spec.slots = w₂ ++ [.emitRank])
    {x₁ x₂ : ℕ} (h : e₁.key x₁ = e₂.key x₂) :
    w₁.map (e₁.slotValue x₁) = w₂.map (e₂.slotValue x₂) := by
  rw [key_slots hs₁, key_slots hs₂] at h
  exact (List.append_inj' h rfl).1

/-- Two lists of groups whose flattenings map to one list, group by group of one length: each
group maps to the other's. -/
theorem groups_of_flatten {α β : Type} {f g : α → β} :
    ∀ {A B : List (List α)}, A.flatten.map f = B.flatten.map g → A.length = B.length →
      (∀ k (hA : k < A.length) (hB : k < B.length), A[k].length = B[k].length) →
      ∀ k (hA : k < A.length) (hB : k < B.length), A[k].map f = B[k].map g
  | [], _, _, _, _, k, hA, _ => absurd hA (by simp)
  | _ :: _, [], _, hl, _, _, _, _ => by simp at hl
  | a :: A, b :: B, h, hl, hg, k, hA, hB => by
    rw [List.flatten_cons, List.flatten_cons, List.map_append, List.map_append] at h
    have hab : a.length = b.length := hg 0 (by simp) (by simp)
    obtain ⟨h1, h2⟩ := List.append_inj h (by simp [hab])
    cases k with
    | zero => exact h1
    | succ k =>
      exact groups_of_flatten h2 (by simpa using hl)
        (fun j hA' hB' => hg (j + 1) (by simpa using hA') (by simpa using hB')) k
        (by simpa using hA) (by simpa using hB)

/-- A key slot's value on row `x` of a table whose virtual trace is `VT`, for the column and
constant slots G's keys take. -/
def slotOn (VT : ℕ → ℕ → GF256) (x : ℕ) : Slot → GF256
  | .column c => VT c x
  | .const v => Coords.ofNat v
  | _ => 0

/-- A slot G's keys take: a column or a constant. -/
def plainSlot : Slot → Prop
  | .column _ | .const _ => True
  | _ => False

theorem slotValue_plain {e : Endpoint} {s : Slot} (hs : plainSlot s) (x : ℕ) :
    e.slotValue x s = slotOn e.V x s := by
  cases s <;> simp_all [plainSlot, Endpoint.slotValue, slotOn]

theorem argSlots_plain {env : Env} {b : Certificate.Body} {o : Certificate.Offsets}
    {ty : Graph.Scalar} {a : Graph.Arg} {sl : List Slot} (h : argSlots env b o ty a = .ok sl) :
    ∀ s ∈ sl, plainSlot s := by
  cases a with
  | node m =>
    simp only [argSlots] at h
    obtain ⟨⟨⟩, -, h⟩ := bind_ok.mp h
    split at h
    · simp only [pure, Except.pure, Except.ok.injEq] at h
      subst h
      intro s hs
      obtain ⟨c, -, rfl⟩ := List.mem_map.mp hs
      trivial
    · simp [throw, throwThe, MonadExceptOf.throw] at h
  | const c =>
    simp only [argSlots] at h
    split at h
    · simp only [pure, Except.pure, Except.ok.injEq] at h
      subst h
      intro s hs
      obtain ⟨k, -, rfl⟩ := List.mem_map.mp hs
      trivial
    · simp [throw, throwThe, MonadExceptOf.throw] at h

theorem ownSlots_plain {env : Env} {b : Certificate.Body} {o : Certificate.Offsets} {m : ℕ}
    {sl : List Slot} (h : ownSlots env b o m = .ok sl) : ∀ s ∈ sl, plainSlot s := by
  unfold ownSlots at h
  split at h
  · exact argSlots_plain h
  · simp [throw, throwThe, MonadExceptOf.throw] at h

theorem mapM_plain {α : Type} {f : α → Except Refusal (List Slot)} {l : List α}
    {sls : List (List Slot)} (hf : ∀ x sl, f x = .ok sl → ∀ s ∈ sl, plainSlot s)
    (h : l.mapM f = .ok sls) : ∀ s ∈ sls.flatten, plainSlot s := by
  intro s hs
  obtain ⟨sl, hsl, hs⟩ := List.mem_flatten.mp hs
  obtain ⟨x, -, hx⟩ := mapM_ok_mem h sl hsl
  exact hf x sl hx s hs

theorem mem_ite_single {α : Type} {p : Prop} [Decidable p] {x w : α}
    (h : w ∈ (if p then [] else [x])) : w = x := by
  split at h
  · cases h
  · exact List.mem_singleton.mp h

/-- Every slot a call's requests key is a column or a constant. -/
theorem requests_plain {env : Env} {b : Certificate.Body} {o : Certificate.Offsets}
    {h : Certificate.Height} {c : Graph.Call} {i : ℕ} {es : List Wanted} {times : ℕ}
    (hr : requests env b o h c i = .ok (es, times)) : ∀ w ∈ es, ∀ s ∈ w.slots, plainSlot s := by
  obtain ⟨callee, hc, -⟩ := requests_buses hr
  intro w hw
  cases hn : callee.native with
  | none =>
    cases hp : callee.protocol with
    | args =>
      obtain ⟨record, frames, resSl, argSl, -, -, -, -, -, hres, -, -, harg, -, hes⟩ :=
        requests_args hr hc hn hp
      subst hes
      simp only [List.mem_append] at hw
      rcases hw with hw | hw <;> split at hw
      · cases hw
      · rw [List.mem_singleton] at hw
        subst hw
        exact mapM_plain (fun _ _ hx => argSlots_plain hx) harg
      · cases hw
      · rw [List.mem_singleton] at hw
        subst hw
        exact mapM_plain (fun _ _ hx => ownSlots_plain hx) hres
    | pair =>
      obtain ⟨record, frames, resSl, -, -, -, -, -, hres, -, -, -, -, -, hes⟩ :=
        requests_pair hr hc hn hp
      subst hes
      split at hw
      · cases hw
      · rw [List.mem_singleton] at hw
        subst hw
        exact mapM_plain (fun _ _ hx => ownSlots_plain hx) hres
  | some name =>
    cases hm : nativeOf name with
    | none =>
      unfold requests at hr
      simp only at hr
      obtain ⟨frames, -, hr⟩ := bind_ok.mp hr
      obtain ⟨ends, hends, -⟩ := bind_ok.mp hr
      unfold callEnds at hends
      simp [hc, hn, hm, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hends
    | some n =>
      obtain ⟨-, record, frames, resSl, -, -, -, -, -, hres, -, -, -, -, hes⟩ :=
        requests_native hr hc hn hm
      subst hes
      split at hw
      · cases hw
      · rw [List.mem_singleton] at hw
        subst hw
        exact mapM_plain (fun _ _ hx => ownSlots_plain hx) hres

/-- Every slot a table's answers key is a column or a constant. -/
theorem answers_plain {env : Env} {b : Certificate.Body} {o : Certificate.Offsets}
    {h : Certificate.Height} {opens : List ℕ} {ans : List Wanted}
    (hr : answers env b o h opens = .ok ans) : ∀ w ∈ ans, ∀ s ∈ w.slots, plainSlot s := by
  intro w hw
  by_cases h0 : env.index = 0
  · unfold answers at hr
    obtain ⟨ends, hends, hr⟩ := bind_ok.mp hr
    unfold answerEnds at hends
    simp only [h0, beq_self_eq_true, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at hends hr
    subst hends hr
    cases hw
  · cases hp : env.table.protocol with
    | args =>
      obtain ⟨takenSl, givenSl, htaken, hglen, hgiven, hans⟩ := answers_args hr h0 hp
      subst hans
      simp only [List.mem_append] at hw
      rcases hw with hw | hw
      · rw [mem_ite_single hw]
        exact mapM_plain (fun _ _ hx => ownSlots_plain hx) htaken
      · rw [mem_ite_single hw]
        intro s hs
        obtain ⟨sl, hsl, hs⟩ := List.mem_flatten.mp hs
        obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hsl
        have hk' : k < env.table.results.length := by omega
        obtain ⟨hnode, hconst⟩ := hgiven k hk' hk
        cases hres : env.table.results[k] with
        | node m => exact ownSlots_plain (hnode m hres) s hs
        | const cc =>
          obtain ⟨ty, hty, -⟩ := hconst cc hres
          exact argSlots_plain hty s hs
    | pair =>
      rcases answers_pair hr h0 hp with ⟨-, rfl⟩ |
        ⟨m, rest, l, L, exit, fr, closing, slotsL, -, -, -, -, -, -, hsl, rfl⟩
      · cases hw
      · rw [List.mem_singleton] at hw
        subst hw
        exact mapM_plain (fun _ _ hx => ownSlots_plain hx) hsl

/-- On a program `check` accepts and traces Π satisfies, a seat's request on a table's `args`,
`ret` or `pair` bus, at any of its emits, meets an answer of that table's seat at the emit as
many past its first as the request's rank: the request's slots on its row read as the answer's
on its. -/
theorem request_answered {g : Graph} {π : Program} {c : Certificate}
    (hcheck : check g π c cutBound = .ok ()) {h : Heights} {pub : List GF256}
    {T : ℕ → ℕ → ℕ → GF256} (hsat : Sat π h pub T) {q i : ℕ} (hi : i < (seated g c q).length)
    {lcs : Array LoopClasses}
    (hlcs : SeatClasses (Context.of g) c π cutBound q i (seated g c q)[i] lcs)
    {reqs : List (List Wanted × ℕ)}
    (hreqs : (seatEnv (Context.of g) (seated g c q)[i] lcs).table.calls.zipIdx.mapM (fun x =>
      requests (seatEnv (Context.of g) (seated g c q)[i] lcs) (seated g c q)[i].body
        (seated g c q)[i].offsets (seated g c q)[i].height x.1
        ((seatEnv (Context.of g) (seated g c q)[i] lcs).base.calls + x.2)) = .ok reqs)
    {pos : ℕ} {w : Wanted} (hw : (reqs.flatMap (·.1))[pos]? = some w)
    {U : List Char} {sfx : String} (hsfx : sfx = "::args" ∨ sfx = "::ret" ∨ sfx = "::pair")
    (hbus : w.bus = String.ofList U ++ sfx) {t : ℕ} (ht : t < w.rows.length) :
    ∃ (hq : q < (tableList π h).length) (j : ℕ) (hj : j < (π.placed h).length),
      j = blockStart (tableList π h) tableEndpoints q +
        ((seated g c q)[i].offsets.endpoints + pos) ∧
      (π.placed h)[j].busId = String.ofList U ++ sfx ∧
      (π.placed h)[j].spec.rankSide = some .request ∧
      ∃ (qu iu : ℕ) (hiu : iu < (seated g c qu).length) (hqu : qu < (tableList π h).length)
        (lcsU : Array LoopClasses) (opensU : List ℕ)
        (reqsU : List (List Wanted × ℕ)) (ansU : List Wanted),
        (seated g c qu)[iu].table.name = U ∧
        SeatClasses (Context.of g) c π cutBound qu iu (seated g c qu)[iu] lcsU ∧
        pairOpened (seatEnv (Context.of g) (seated g c qu)[iu] lcsU) = .ok opensU ∧
        (seatEnv (Context.of g) (seated g c qu)[iu] lcsU).table.calls.zipIdx.mapM (fun x =>
          requests (seatEnv (Context.of g) (seated g c qu)[iu] lcsU)
            (seated g c qu)[iu].body (seated g c qu)[iu].offsets (seated g c qu)[iu].height x.1
            ((seatEnv (Context.of g) (seated g c qu)[iu] lcsU).base.calls + x.2)) =
          .ok reqsU ∧
        answers (seatEnv (Context.of g) (seated g c qu)[iu] lcsU) (seated g c qu)[iu].body
          (seated g c qu)[iu].offsets (seated g c qu)[iu].height opensU = .ok ansU ∧
        ∃ w' ∈ ansU, w'.bus = String.ofList U ++ sfx ∧
          ∃ hG : rankBase (π.placed h) j (String.ofList U ++ sfx) .request + t < w'.rows.length,
            w.slots.map (slotOn ((tableList π h)[q].1.1.virtualTrace (T q)) w.rows[t]) =
              w'.slots.map (slotOn ((tableList π h)[qu].1.1.virtualTrace (T qu))
                w'.rows[rankBase (π.placed h) j (String.ofList U ++ sfx) .request + t]) := by
  obtain ⟨hpos, hWpos⟩ := List.getElem?_eq_some_iff.mp hw
  subst hWpos
  have hlen : h.chiplets.length = π.chiplets.length := hsat.1.1.2.1
  obtain ⟨hq, n, opens, reqs', ans, hnv, hpo, hreqs', hans, hW⟩ :=
    wanted_placed hcheck hlen hi hlcs
  rw [hreqs, Except.ok.injEq] at hreqs'
  subst hreqs'
  have hposW : pos < (reqs.flatMap (·.1) ++ ans).length := by
    rw [List.length_append]
    omega
  have hWpos : (reqs.flatMap (·.1) ++ ans)[pos] = (reqs.flatMap (·.1) : List Wanted)[pos] :=
    List.getElem_append_left hpos
  obtain ⟨j, hj, rfl, htab, hidx, -, hb, hsd, hsl, hrows⟩ := hW pos hposW
  rw [hWpos] at hb hsd hsl hrows
  have hside : (reqs.flatMap (·.1) : List Wanted)[pos].side = .request := by
    obtain ⟨r, hr, hwr⟩ := List.mem_flatMap.mp (List.getElem_mem hpos)
    obtain ⟨x, -, hrq⟩ := mapM_ok_mem hreqs r hr
    obtain ⟨callee, -, hall⟩ := requests_buses hrq
    exact (hall _ hwr).1
  rw [hside] at hsd
  rw [hbus] at hb
  have ht' : t < (π.placed h)[blockStart (tableList π h) tableEndpoints q +
      ((seated g c q)[i].offsets.endpoints + pos)].emits := by
    unfold Placed.emits
    rw [hrows]
    exact ht
  obtain ⟨jA, hjA, htA, hbA, hsA, hkey⟩ := request_meets hcheck hsat hsfx hj hb hsd ht'
  generalize hGdef : rankBase (π.placed h) (blockStart (tableList π h) tableEndpoints q +
      ((seated g c q)[i].offsets.endpoints + pos)) (π.placed h)[blockStart (tableList π h)
      tableEndpoints q + ((seated g c q)[i].offsets.endpoints + pos)].busId .request + t = G
    at htA hkey
  have hGeq : rankBase (π.placed h) (blockStart (tableList π h) tableEndpoints q +
      ((seated g c q)[i].offsets.endpoints + pos)) (String.ofList U ++ sfx) .request + t = G := by
    rw [← hGdef, hb]
  subst hGeq
  obtain ⟨qu, eu, hqu, heu, rfl, hpjA, iu, hiu, ku, ncu, lcsU, opensU, reqsU, ansU, -,
    htn, -, hscu, hpou, hrequ, hansu, -, hka, hbka, hend⟩ :=
    answer_source hcheck h hsfx hjA hbA hsA
  obtain ⟨-, -, -, hslA, -, colA, shapeA, hselA, -, -, hpinA, hbdA, -, hrowsA⟩ := endpoint_ok hend
  have hshapeA : (π.placed h)[blockStart (tableList π h) tableEndpoints qu + eu].selectorShape =
      some shapeA := by
    unfold Placed.selectorShape
    rw [hpjA]
    simp only
    rw [hselA, Option.bind_some, hpinA]
  have hrowsA' : emitRows (π.placed h)[blockStart (tableList π h) tableEndpoints qu + eu].numVars
      (π.placed h)[blockStart (tableList π h) tableEndpoints qu + eu].selectorShape =
      ansU[ku - (reqsU.flatMap (·.1)).length].rows := by
    rw [hshapeA, emitRows_bounded hbdA _ ncu, hrowsA]
  have hG : rankBase (π.placed h) (blockStart (tableList π h) tableEndpoints q +
      ((seated g c q)[i].offsets.endpoints + pos)) (String.ofList U ++ sfx) .request + t <
      ansU[ku - (reqsU.flatMap (·.1)).length].rows.length := by
    unfold Placed.emits at htA
    rw [hrowsA'] at htA
    exact htA
  refine ⟨hq, _, hj, rfl, hb, hsd, qu, iu, hiu, hqu, lcsU, opensU, reqsU, ansU, htn,
    hscu, hpou, hrequ, hansu, _, List.getElem_mem hka, hbka, hG, ?_⟩
  obtain ⟨-, hspA, hVA, -, -⟩ := endpoints_getElem π h T hjA
  obtain ⟨-, hsp, hV, -, -⟩ := endpoints_getElem π h T hj
  rw [List.getElem_of_eq hrowsA' htA, List.getElem_of_eq hrows ht'] at hkey
  have hslots := slots_of_key (by rw [hspA, hpjA]; exact hslA) (by rw [hsp]; exact hsl) hkey
  have hplainA := answers_plain hansu _ (List.getElem_mem hka)
  have hplain : ∀ s ∈ (reqs.flatMap (·.1) : List Wanted)[pos].slots, plainSlot s := by
    obtain ⟨r, hr, hwr⟩ := List.mem_flatMap.mp (List.getElem_mem hpos)
    obtain ⟨x, -, hrq⟩ := mapM_ok_mem hreqs r hr
    exact requests_plain hrq _ hwr
  have htabA : (π.placed h)[blockStart (tableList π h) tableEndpoints qu + eu].table =
      (tableList π h)[qu].1.1 := by rw [hpjA]
  have hidxA : (π.placed h)[blockStart (tableList π h) tableEndpoints qu + eu].index = qu := by
    rw [hpjA]
  rw [List.map_congr_left (fun s hs => slotValue_plain (hplainA s hs) _),
    List.map_congr_left (fun s hs => slotValue_plain (hplain s hs) _), hVA, hV, htabA, hidxA,
    htab, hidx] at hslots
  exact hslots.symm

/-- The emit `G` of a list of rows equal to one row in every block: that row of block `G`. -/
theorem everyBlock_one {h : Certificate.Height} {row : ℕ} {l : List ℕ}
    (hl : l = everyBlock h [row]) {G : ℕ} (hG : G < l.length) :
    G < h.blocks ∧ l[G] = G * h.block + row := by
  subst hl
  have hlt : G < h.blocks := by
    rw [everyBlock_length] at hG
    simpa using hG
  have := everyBlock_getElem? h [row] hlt (j := 0) (by simp)
  simp only [List.length_singleton, Nat.mul_one, Nat.add_zero, List.getElem_cons_zero] at this
  exact ⟨hlt, (List.getElem?_eq_some_iff.mp this).2⟩

/-- The emit of a block's row among the rows `everyBlock` repeats: that row of that block. -/
theorem everyBlock_at (h : Certificate.Height) (rows : List ℕ) {blk j : ℕ}
    (hb : blk < h.blocks) (hj : j < rows.length)
    (ht : blk * rows.length + j < (everyBlock h rows).length) :
    (everyBlock h rows)[blk * rows.length + j] = blk * h.block + rows[j] :=
  (List.getElem?_eq_some_iff.mp (everyBlock_getElem? h rows hb hj)).2

/-- On a program `check` accepts, two seats whose tables have one name are one seat. -/
theorem seat_of_name {g : Graph} {π : Program} {c : Certificate}
    (hcheck : check g π c cutBound = .ok ())
    {q i q' i' : ℕ} (hi : i < (seated g c q).length) (hi' : i' < (seated g c q').length)
    (hn : (seated g c q)[i].table.name = (seated g c q')[i'].table.name) :
    q = q' ∧ i = i' := by
  obtain ⟨-, -, -, hnames, -⟩ := check_ok hcheck
  obtain ⟨htab, hseat⟩ := seated_spec (List.getElem_mem hi)
  obtain ⟨htab', hseat'⟩ := seated_spec (List.getElem_mem hi')
  have hidx : (seated g c q)[i].index = (seated g c q')[i'].index := by
    have h1 := List.getElem?_eq_some_iff.mp htab
    have h2 := List.getElem?_eq_some_iff.mp htab'
    exact hnames _ _ h1.1 h2.1 (by rw [h1.2, h2.2, hn])
  rw [hidx, hseat'] at hseat
  simp only [Option.some.injEq, Certificate.Seat.placed.injEq] at hseat
  obtain ⟨rfl, -⟩ := hseat
  exact ⟨rfl, seated_unique hi hi' hidx⟩

/-- On a program `check` accepts and traces Π satisfies, a call to a table function
that answers by `args`, with an input no call passes by tape and with results, meets one
block of its callee's seat on both its requests, the block as many past the rank base
of its `args` request as the emit. The keyed arguments' slots on the call's row there
read as the keyed inputs' slots on the row those inputs are keyed on, and the results'
slots on the results' row as the callee's results' on the row they are ready on. -/
theorem args_link {g : Graph} {π : Program} {c : Certificate}
    (hcheck : check g π c cutBound = .ok ())
    {h : Heights} {pub : List GF256} {T : ℕ → ℕ → ℕ → GF256} (hsat : Sat π h pub T)
    {q i : ℕ} (hi : i < (seated g c q).length)
    {lcs : Array LoopClasses}
    (hlcs : SeatClasses (Context.of g) c π cutBound q i (seated g c q)[i] lcs)
    {reqs : List (List Wanted × ℕ)}
    (hreqs : (seatEnv (Context.of g) (seated g c q)[i] lcs).table.calls.zipIdx.mapM (fun x =>
      requests (seatEnv (Context.of g) (seated g c q)[i] lcs) (seated g c q)[i].body
        (seated g c q)[i].offsets (seated g c q)[i].height x.1
        ((seatEnv (Context.of g) (seated g c q)[i] lcs).base.calls + x.2)) = .ok reqs)
    {ci : ℕ} (hci : ci < reqs.length) {U : List Char} {argSl resSl : List (List Slot)}
    {left : ℕ} {rowsA rowsR : List ℕ}
    (hes : reqs[ci].1 =
      [⟨String.ofList U ++ "::args", .request, argSl.flatten, left,
          everyBlock (seated g c q)[i].height rowsA⟩,
        ⟨String.ofList U ++ "::ret", .request, resSl.flatten, 0,
          everyBlock (seated g c q)[i].height rowsR⟩])
    (hu : ∀ idx T, g.tables[idx]? = some T → T.name = U →
      T.native = none ∧ T.protocol = .args ∧
        (∃ j < (calleeInputs g T idx).length, (Context.of g).passes idx j = false) ∧
        T.results ≠ [])
    (hAR : rowsA.length = rowsR.length) {blk jq : ℕ}
    (hblk : blk < (seated g c q)[i].height.blocks) (hjq : jq < rowsA.length) :
    ∃ (qu iu : ℕ) (hiu : iu < (seated g c qu).length) (hqu : qu < (tableList π h).length)
      (hq : q < (tableList π h).length) (lcsU : Array LoopClasses)
      (opensU : List ℕ) (takenSl givenSl : List (List Slot)) (G : ℕ),
      G = rankBase (π.placed h) (blockStart (tableList π h) tableEndpoints q +
          ((seated g c q)[i].offsets.endpoints +
            blockStart reqs (fun r : List Wanted × ℕ => r.1) ci))
        (String.ofList U ++ "::args") .request + (blk * rowsA.length + jq) ∧
      (seated g c qu)[iu].table.name = U ∧
      SeatClasses (Context.of g) c π cutBound qu iu (seated g c qu)[iu] lcsU ∧
      pairOpened (seatEnv (Context.of g) (seated g c qu)[iu] lcsU) = .ok opensU ∧
      (seatEnv (Context.of g) (seated g c qu)[iu] lcsU).keyed.mapM
        (ownSlots (seatEnv (Context.of g) (seated g c qu)[iu] lcsU) (seated g c qu)[iu].body
          (seated g c qu)[iu].offsets) = .ok takenSl ∧
      givenSl.length = (seated g c qu)[iu].table.results.length ∧
      (∀ k (hk : k < (seated g c qu)[iu].table.results.length) (hg : k < givenSl.length),
        (∀ m, (seated g c qu)[iu].table.results[k] = .node m →
          ownSlots (seatEnv (Context.of g) (seated g c qu)[iu] lcsU)
            (seated g c qu)[iu].body (seated g c qu)[iu].offsets m = .ok givenSl[k]) ∧
        (∀ cc, (seated g c qu)[iu].table.results[k] = .const cc → ∃ ty,
          argSlots (seatEnv (Context.of g) (seated g c qu)[iu] lcsU)
            (seated g c qu)[iu].body (seated g c qu)[iu].offsets ty (.const cc) = .ok givenSl[k] ∧
          ∀ call ∈ (Context.of g).calls.toList, call.table = (seated g c qu)[iu].index →
            ∀ ty', ((Context.of g).nodes[call.results.1 + k]?).map (·.ty) = some ty' →
              ty' = ty)) ∧
      G < (seated g c qu)[iu].height.blocks ∧
      takenSl.flatten.map (slotOn ((tableList π h)[qu].1.1.virtualTrace (T qu))
          (G * (seated g c qu)[iu].height.block +
            ((seatEnv (Context.of g) (seated g c qu)[iu] lcsU).keyed.map fun m =>
                (seatEnv (Context.of g) (seated g c qu)[iu] lcsU).row
                  (m - (seatEnv (Context.of g) (seated g c qu)[iu] lcsU).base.nodes)).foldl
              max 0)) =
        argSl.flatten.map (slotOn ((tableList π h)[q].1.1.virtualTrace (T q))
          (blk * (seated g c q)[i].height.block + rowsA[jq])) ∧
      givenSl.flatten.map (slotOn ((tableList π h)[qu].1.1.virtualTrace (T qu))
          (G * (seated g c qu)[iu].height.block +
            ((seatEnv (Context.of g) (seated g c qu)[iu] lcsU).table.results.map fun
              | .node m => ((seatEnv (Context.of g) (seated g c qu)[iu] lcsU).ready none
                  (m - (seatEnv (Context.of g) (seated g c qu)[iu] lcsU).base.nodes)).getD 0
              | .const _ => 0).foldl max 0)) =
        resSl.flatten.map (slotOn ((tableList π h)[q].1.1.virtualTrace (T q))
          (blk * (seated g c q)[i].height.block + rowsR[jq])) := by
  set s := (seated g c q)[i]
  have hf : (reqs[ci]).1.length = 2 := by rw [hes]; rfl
  have hA := blockStart_getElem? (fun r : List Wanted × ℕ => r.1) reqs hci (i := 0)
    (by simp [hf])
  have hR := blockStart_getElem? (fun r : List Wanted × ℕ => r.1) reqs hci (i := 1)
    (by simp [hf])
  simp only [hes, List.getElem_cons_zero, List.getElem_cons_succ, Nat.add_zero] at hA hR
  have htA : blk * rowsA.length + jq < (everyBlock s.height rowsA).length := by
    rw [everyBlock_length]
    nlinarith
  have htR : blk * rowsR.length + jq < (everyBlock s.height rowsR).length := by
    rw [everyBlock_length]
    nlinarith
  obtain ⟨hq, j, hj, hjdef, -, -, qu, iu, hiu, hqu, lcsU, opensU, reqsU, ansU, htn,
    hscu, hpou, hrequ, hansu, wA, hwA, hbA, hGA, heqA⟩ :=
    request_answered hcheck hsat hi hlcs hreqs hA (U := U) (sfx := "::args") (.inl rfl) rfl
      htA
  obtain ⟨hq', j', hj', hjdef', -, -, qu', iu', hiu', hqu', lcsU', opensU', reqsU', ansU',
    htn', hscu', hpou', hrequ', hansu', wR, hwR, hbR, hGR, heqR⟩ :=
    request_answered hcheck hsat hi hlcs hreqs hR (U := U) (sfx := "::ret")
      (.inr (.inl rfl)) rfl htR
  obtain ⟨rfl, rfl⟩ := seat_of_name hcheck hiu hiu' (htn.trans htn'.symm)
  obtain rfl := hscu.eq hscu'
  rw [hpou, Except.ok.injEq] at hpou'
  subst hpou'
  rw [hansu, Except.ok.injEq] at hansu'
  subst hansu'
  obtain ⟨htabu, -⟩ := seated_spec (List.getElem_mem hiu)
  obtain ⟨hnu, hpu, hinu, hresu⟩ := hu _ _ htabu htn
  have h0 : (seatEnv (Context.of g) (seated g c qu)[iu] lcsU).index ≠ 0 :=
    (answers_buses hansu wA hwA).1
  obtain ⟨takenSl, givenSl, htaken, hglen, hgiven, hans⟩ := answers_args hansu h0 hpu
  have hin : (seatEnv (Context.of g) (seated g c qu)[iu] lcsU).keyed.isEmpty = false := by
    obtain ⟨j, hj, hpass⟩ := hinu
    have hj' : j < (inputsBySlot (seated g c qu)[iu].table
        (base g (seated g c qu)[iu].index).nodes).length :=
      lt_of_lt_of_le hj (List.length_filterMap_le _ _)
    rw [List.isEmpty_eq_false_iff]
    refine List.ne_nil_of_mem (a := (inputsBySlot (seated g c qu)[iu].table
      (base g (seated g c qu)[iu].index).nodes)[j]) ?_
    unfold Env.keyed
    rw [List.mem_map]
    refine ⟨((inputsBySlot (seated g c qu)[iu].table
      (base g (seated g c qu)[iu].index).nodes)[j], j), ?_, rfl⟩
    rw [List.mem_filter]
    refine ⟨List.mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem hj'), ?_⟩
    show (!(Context.of g).passes (seated g c qu)[iu].index j) = true
    rw [hpass]
    rfl
  have hres : (seatEnv (Context.of g) (seated g c qu)[iu] lcsU).table.results.isEmpty =
      false := by
    rw [List.isEmpty_eq_false_iff]
    exact hresu
  simp only [hin, hres, Bool.false_eq_true, ↓reduceIte] at hans
  have hapart := (bus_apart (x := U) (y := U)).1
  have hwAe := hwA
  rw [hans, List.mem_append] at hwAe
  have hwReq := hwR
  rw [hans, List.mem_append] at hwReq
  have hname : (seatEnv (Context.of g) (seated g c qu)[iu] lcsU).table.name = U := htn
  rcases hwAe with hwAe | hwAe <;> have hwAe' := mem_ite_single hwAe <;> subst hwAe' <;>
    simp only [hname] at hbA
  · rcases hwReq with hwReq | hwReq <;> have hwReq' := mem_ite_single hwReq <;> subst hwReq' <;>
      simp only [hname] at hbR
    · exact absurd hbR hapart
    · have hpaired := placed_paired hcheck h hu
      have hrank : rankBase (π.placed h) (j + 1) (String.ofList U ++ "::ret") .request =
          rankBase (π.placed h) j (String.ofList U ++ "::args") .request :=
        rankBase_paired
          (fun k hk ha hs => by
            obtain ⟨hk', hb, he⟩ := hpaired.1 k hk ⟨ha, hs⟩
            exact ⟨hk', hb.1, hb.2, he⟩)
          (fun k hk hb hs => by
            obtain ⟨k', rfl, hk', ha⟩ := hpaired.2 k hk ⟨hb, hs⟩
            exact ⟨k', rfl, hk', ha.1, ha.2⟩) j
      have hjj : j' = j + 1 := by omega
      subst hjj
      obtain ⟨hGlt, hrowA⟩ := everyBlock_one rfl hGA
      obtain ⟨-, hrowR⟩ := everyBlock_one rfl hGR
      rw [hrowA, everyBlock_at s.height rowsA hblk hjq htA] at heqA
      have hGeq : rankBase (π.placed h) j (String.ofList U ++ "::args") .request +
          (blk * rowsR.length + jq) =
          rankBase (π.placed h) j (String.ofList U ++ "::args") .request +
            (blk * rowsA.length + jq) := by rw [hAR]
      rw [hrowR, everyBlock_at s.height rowsR hblk (hAR ▸ hjq) htR, hrank, hGeq] at heqR
      exact ⟨qu, iu, hiu, hqu, hq, lcsU, opensU, takenSl, givenSl, _, by rw [hjdef], htn, hscu,
        hpou, htaken, hglen, hgiven, hGlt, heqA.symm, heqR.symm⟩
  · exact absurd hbA.symm hapart

end Heka.Sound
