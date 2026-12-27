-- SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
-- SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
-- SPDX-License-Identifier: MIT OR Apache-2.0

module

public import Heka.Sound.Lanes
public import Heka.Sound.Ranks

/-!
# Lanes of an accepted program

`check` binds the lanes of the tape bus seat by seat and tests them together in `bindings`.
The proof of the tape bus needs both views at once, each lane with its seat and the endpoint
of Π that carries it, and the whole list with what `bindings` holds of it. This module gives
them as one record, `TapeWalk`, which `check_walk` builds for every program `check` accepts.

The walk threads the streams passed by tape through the seats. The circuit's body
finds them (`passedStreams`) and hands them on, and every other seat hands on what it
is given, which is those streams or none (`thread_states`). A seat of a table function
that is given none has no bind and binds no lane on any streams (`bindLanes_nil`). Each
seat's lanes are therefore what `bindLanes` gives on the streams of the circuit's body
(`TapeWalk.seat_lanes`), whichever of the two its `checkSeat` ran on (`checkSeat_passed`).

`TapeWalk.mem_all` and `TapeWalk.once` tie the list `bindings` tests to the seats, and a lane
`bindings` holds to be the only one of its kind is one lane of one seat. On the side of Π,
`TapeWalk.seat_demands` places the endpoints of a seat's lanes after the endpoints the seat wants,
each held by `bindDemand`, and `TapeWalk.tape_endpoint` shows every endpoint on the tape bus
to be one of them. The proof of the tape bus reads the balance of the bus over these endpoints.
-/

@[expose] public section

namespace Heka.Sound

open Statement Hekate Heka.Check

variable {cutBound : ℕ}

/-- States of a walk each step of which keeps its state or sets it to `v`. Each state is
the first one or `v`, and the last is `v` once the first is `v` or some step sets it. -/
theorem thread_states {σ : Type} (v : σ) : ∀ (outs : List σ) (init : σ),
    (∀ k (hk : k < outs.length),
      outs[k] = (init :: outs)[k]'(Nat.lt_succ_of_lt hk) ∨ outs[k] = v) →
    (∀ s ∈ outs, s = init ∨ s = v) ∧
      ((init = v ∨ ∃ s ∈ outs, s = v) → (init :: outs).getLast? = some v)
  | [], init, _ => by
    refine ⟨fun s hs => (by cases hs), fun h => ?_⟩
    rcases h with h | ⟨s, hs, -⟩
    · rw [h]
      rfl
    · cases hs
  | o :: outs, init, h => by
    have h0 : o = init ∨ o = v := h 0 (Nat.succ_pos _)
    obtain ⟨ih1, ih2⟩ := thread_states v outs o fun k hk => h (k + 1) (Nat.succ_lt_succ hk)
    refine ⟨fun s hs => ?_, fun hv => ?_⟩
    · rcases List.mem_cons.mp hs with hs | hs
      · rw [hs]
        exact h0
      · rcases ih1 s hs with hs' | hs'
        · rw [hs']
          exact h0
        · exact .inr hs'
    · rw [List.getLast?_cons_cons]
      apply ih2
      rcases hv with hv | ⟨s, hs, hsv⟩
      · rcases h0 with h0 | h0
        · exact .inl (h0.trans hv)
        · exact .inl h0
      · rcases List.mem_cons.mp hs with hs | hs
        · exact .inl (hs ▸ hsv)
        · exact .inr ⟨s, hs, hsv⟩

theorem flatMap_congr_getElem {α β γ : Type} {f : α → List γ} {g : β → List γ} :
    ∀ {l : List α} {l' : List β}, l.length = l'.length →
      (∀ a (ha : a < l.length) (ha' : a < l'.length), f l[a] = g l'[a]) →
      l.flatMap f = l'.flatMap g
  | [], [], _, _ => rfl
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h
  | x :: l, y :: l', hlen, h => by
    have h0 := h 0 (by simp) (by simp)
    simp only [List.getElem_cons_zero] at h0
    rw [List.flatMap_cons, List.flatMap_cons, h0,
      flatMap_congr_getElem (l := l) (l' := l') (by simpa using hlen) fun a ha ha' =>
        h (a + 1) (Nat.succ_lt_succ ha) (Nat.succ_lt_succ ha')]

/-- List with at most one element that satisfies a predicate holds such an element at one place. -/
theorem countP_once {β : Type} {P : β → Bool} : ∀ {l : List β}, l.countP P ≤ 1 →
    ∀ {m m' : ℕ} {x y : β}, l[m]? = some x → l[m']? = some y → P x = true → P y = true → m = m'
  | [], _, m, m', x, y, hx, _, _, _ => by simp at hx
  | z :: l, h, m, m', x, y, hx, hy, hpx, hpy => by
    rw [List.countP_cons] at h
    cases m with
    | zero =>
      cases m' with
      | zero => rfl
      | succ m' =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hx
        simp only [List.getElem?_cons_succ] at hy
        have : 0 < l.countP P := List.countP_pos_iff.mpr ⟨y, List.mem_of_getElem? hy, hpy⟩
        rw [hx, hpx] at h
        simp only [↓reduceIte] at h
        omega
    | succ m =>
      cases m' with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hy
        simp only [List.getElem?_cons_succ] at hx
        have : 0 < l.countP P := List.countP_pos_iff.mpr ⟨x, List.mem_of_getElem? hx, hpx⟩
        rw [hy, hpy] at h
        simp only [↓reduceIte] at h
        omega
      | succ m' =>
        simp only [List.getElem?_cons_succ] at hx hy
        rw [countP_once (l := l) (by omega) hx hy hpx hpy]

/-- Lists strung together with at most one element that satisfies a predicate
hold such an element in one list, which has at most one of them. -/
theorem countP_flatMap_once {α β : Type} {P : β → Bool} {f : α → List β} :
    ∀ {l : List α}, (l.flatMap f).countP P ≤ 1 → ∀ {a b : ℕ} {x y : α}, l[a]? = some x →
      l[b]? = some y → ∀ {u w : β}, u ∈ f x → w ∈ f y → P u = true → P w = true →
      a = b ∧ (f x).countP P ≤ 1
  | [], _, a, b, x, y, hx, _, _, _, _, _, _, _ => by simp at hx
  | z :: l, h, a, b, x, y, hx, hy, u, w, hu, hw, hpu, hpw => by
    rw [List.flatMap_cons, List.countP_append] at h
    have hin : ∀ {k : ℕ} {x' : α} {u' : β}, l[k]? = some x' → u' ∈ f x' → P u' = true →
        0 < (l.flatMap f).countP P := fun hk hm hp =>
      List.countP_pos_iff.mpr ⟨_, List.mem_flatMap.mpr ⟨_, List.mem_of_getElem? hk, hm⟩, hp⟩
    cases a with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hx
      subst hx
      have h1 : 0 < (f z).countP P := List.countP_pos_iff.mpr ⟨u, hu, hpu⟩
      cases b with
      | zero => exact ⟨rfl, by omega⟩
      | succ b =>
        simp only [List.getElem?_cons_succ] at hy
        have := hin hy hw hpw
        omega
    | succ a =>
      simp only [List.getElem?_cons_succ] at hx
      cases b with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hy
        subst hy
        have h1 : 0 < (f z).countP P := List.countP_pos_iff.mpr ⟨w, hw, hpw⟩
        have := hin hx hu hpu
        omega
      | succ b =>
        simp only [List.getElem?_cons_succ] at hy
        obtain ⟨hab, hc⟩ := countP_flatMap_once (l := l) (by omega) hx hy hu hw hpu hpw
        exact ⟨by rw [hab], hc⟩

/-- On a program `check` accepts, the circuit's body has a seat in the first table of Π. -/
theorem main_seat {g : Graph} {π : Program} {c : Certificate}
    (h : check g π c cutBound = .ok ()) :
    ∃ i, ∃ _ : i < (seated g c 0).length, (seated g c 0)[i].index = 0 := by
  obtain ⟨-, -, hseats, -, -, -, ⟨hgt, body, hhead, -⟩, -, -⟩ := check_ok h
  have h0lt : 0 < g.tables.length := by
    rw [← hseats]
    cases hcs : c.seats with
    | nil => rw [hcs] at hhead; cases hhead
    | cons => simp
  have hs0 : c.seats[0]? = some (.placed 0 ⟨0, 0, 0, 0, 0⟩ hgt body) := by
    rw [← List.head?_eq_getElem?]
    exact hhead
  obtain ⟨i0, hi0, he0⟩ := seated_of_seat hs0 (List.getElem?_eq_getElem h0lt)
  exact ⟨i0, hi0, by rw [he0]⟩

/-- Table of G has its seat in one table of Π, at one place among the seats of that table. -/
theorem seat_index_unique {g : Graph} {c : Certificate} {q q' i i' : ℕ}
    (hi : i < (seated g c q).length) (hi' : i' < (seated g c q').length)
    (h : (seated g c q)[i].index = (seated g c q')[i'].index) : q = q' ∧ i = i' := by
  obtain ⟨-, hs⟩ := seated_spec (List.getElem_mem hi)
  obtain ⟨-, hs'⟩ := seated_spec (List.getElem_mem hi')
  rw [h, hs', Option.some.injEq, Certificate.Seat.placed.injEq] at hs
  obtain rfl := hs.1
  exact ⟨rfl, seated_unique hi hi' h⟩

/-- What `checkSeat` accepting seat `i` of table `q` of Π gives of its lanes. They are
what `bindLanes` gives on the seat's pass classes and on the streams passed by tape that
`checkSeat` hands on, which the circuit's body finds and every other seat is given. -/
theorem checkSeat_passed {g : Graph} {π : Program} {c : Certificate} {declared q i : ℕ}
    {t : Table} {ar : Arena} (hi : i < (seated g c q).length)
    (ht : (π.main :: π.chiplets)[q]? = some t) {before found : List PassedStream}
    {calls : List (ℕ × ℕ)} {lanes : List Lane}
    (hc : checkSeat (Context.of g) declared q t ar (seated g c q)[i]
      (seatEnd (Context.of g) c q t i) before cutBound = .ok (calls, lanes, found)) :
    ∃ n lcs, numVars (seated g c q)[i].height.height = some n ∧
      SeatClasses (Context.of g) c π cutBound q i (seated g c q)[i] lcs ∧
      ((seated g c q)[i].index = 0 →
        passedStreams (seatEnv (Context.of g) (seated g c q)[i] lcs) (seated g c q)[i].body =
          .ok found) ∧
      ((seated g c q)[i].index ≠ 0 → found = before) ∧
      bindLanes (seatEnv (Context.of g) (seated g c q)[i] lcs) t (seated g c q)[i].offsets
        (seatEnd (Context.of g) c q t i) n (seated g c q)[i].height found cutBound =
          .ok lanes := by
  obtain ⟨links, hlinks, -, -, -, hrec, -, -, -, -, n, lcs, cl, opens, hnv, -, -, -, hlcs,
    -, -, -, -, -, -, -, -, -, -, -, hfound, hlanes, -⟩ := checkSeat_ok hc
  refine ⟨n, lcs, hnv, ⟨t, n, links, ht, hnv, hlinks, hlcs, records_loops hrec⟩,
    fun h0 => ?_, fun h0 => ?_, hlanes⟩
  · simpa [h0] using hfound
  · have : ((seated g c q)[i].index == 0) = false := by simpa using h0
    simp only [this, Bool.false_eq_true, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at hfound
    exact hfound.symm

/-- Lanes of a program `check` accepts, as its walk binds them. `taken` are the tables of
Π the natives take, `passed` the streams the circuit's body passes by tape, `lanes q i`
the lanes of the seat in place `i` of table `q` of Π, and `all` the lanes of every seat in
the order of the walk, which pass `bindings` on `passed`. Each seat passes `checkSeat` with
its lanes, given `passed` or no stream, and the seats of a table cover its endpoints. -/
structure TapeWalk (g : Graph) (π : Program) (c : Certificate) (cutBound : ℕ) where
  taken : List ℕ
  passed : List PassedStream
  lanes : ℕ → ℕ → List Lane
  all : List Lane
  bound : bindings (Context.of g) passed all = .ok ()
  all_eq : all = (ownTables π taken).flatMap fun x =>
    (List.range (seated g c x.2).length).flatMap (lanes x.2)
  natives : natives g π c = .ok taken
  main : ∃ i, ∃ _ : i < (seated g c 0).length, (seated g c 0)[i].index = 0
  own : ∀ q i, i < (seated g c q).length → q < (π.main :: π.chiplets).length ∧ q ∉ taken
  cover : ∀ q t, (π.main :: π.chiplets)[q]? = some t → q ∉ taken → ∀ e, e < t.buses.length →
    ∃ i, ∃ _ : i < (seated g c q).length, (seated g c q)[i].offsets.endpoints ≤ e ∧
      e < (seatEnd (Context.of g) c q t i).endpoints
  seat : ∀ q i (hi : i < (seated g c q).length), ∃ t before calls found,
    (π.main :: π.chiplets)[q]? = some t ∧
    checkSeat (Context.of g) π.numPublicInputs q t
      (Arena.of t.ast rootCap tableBudget symbolTerms) (seated g c q)[i]
      (seatEnd (Context.of g) c q t i) before cutBound = .ok (calls, lanes q i, found) ∧
    ((seated g c q)[i].index = 0 → found = passed) ∧ (found = passed ∨ found = [])

/-- `ownTables` lists each table of Π once. -/
theorem ownTables_nodup (π : Program) (taken : List ℕ) :
    ((ownTables π taken).map (·.2)).Nodup := by
  unfold ownTables
  have : ((π.main :: π.chiplets).zipIdx.map (·.2)).Nodup := by
    rw [List.zipIdx_map_snd]
    exact List.nodup_range'
  exact (List.Nodup.sublist (List.Sublist.map _ List.filter_sublist) this)

theorem mem_ownTables {π : Program} {taken : List ℕ} {t : Table} {q : ℕ} :
    (t, q) ∈ ownTables π taken ↔ (π.main :: π.chiplets)[q]? = some t ∧ q ∉ taken := by
  unfold ownTables
  rw [List.mem_filter, List.mem_zipIdx_iff_getElem?]
  simp

theorem ownTables_at {π : Program} {taken : List ℕ} {q : ℕ}
    (hq : q < (π.main :: π.chiplets).length) (hnt : q ∉ taken) :
    ∃ a : ℕ, (ownTables π taken)[a]? = some ((π.main :: π.chiplets)[q], q) :=
  List.getElem?_of_mem (mem_ownTables.mpr ⟨List.getElem?_eq_getElem hq, hnt⟩)

/-- `check` accepted gives the walk of the lanes of the program, each seat with the lanes
`checkSeat` binds for it and the streams of the circuit's body threaded through the seats. -/
theorem check_walk {g : Graph} {π : Program} {c : Certificate}
    (h : check g π c cutBound = .ok ()) : Nonempty (TapeWalk g π c cutBound) := by
  obtain ⟨-, -, -, -, taken, hnat, -, hplaced, rs, passed, hw, hlast, hbind, -⟩ := check_ok h
  obtain ⟨i0, hi0, hidx0⟩ := main_seat h
  have hown : ∀ q i, i < (seated g c q).length →
      q < (π.main :: π.chiplets).length ∧ q ∉ taken := by
    intro q i hi
    obtain ⟨-, hseat⟩ := seated_spec (List.getElem_mem hi)
    obtain ⟨hnt, hlt⟩ := hplaced _ (List.mem_of_getElem? hseat) q _ _ _ rfl
    exact ⟨by simpa using hlt, hnt⟩
  obtain ⟨hlen, hstep⟩ := hw
  have htile : ∀ a, ∃ (before : List PassedStream)
      (rsq : List (List (ℕ × ℕ) × List Lane × List PassedStream)),
      ∀ t q, (ownTables π taken)[a]? = some (t, q) → ∃ hr : a < rs.length,
        (([] : List PassedStream) :: rs.map (·.2.2))[a]? = some before ∧
        rsq.length = (seated g c q).length ∧ rs[a].2.1 = rsq.flatMap (·.2.1) ∧
        (before :: rsq.map (·.2.2)).getLast? = some rs[a].2.2 ∧
        (∀ i (hi : i < (seated g c q).length) (hri : i < rsq.length), ∃ bi,
          (before :: rsq.map (·.2.2))[i]? = some bi ∧
          checkSeat (Context.of g) π.numPublicInputs q t
            (Arena.of t.ast rootCap tableBudget symbolTerms) (seated g c q)[i]
            (seatEnd (Context.of g) c q t i) bi cutBound = .ok rsq[i]) ∧
        ∀ e, e < t.buses.length → ∃ i, ∃ _ : i < (seated g c q).length,
          (seated g c q)[i].offsets.endpoints ≤ e ∧
            e < (seatEnd (Context.of g) c q t i).endpoints := by
    intro a
    by_cases ha : a < (ownTables π taken).length
    · obtain ⟨before, hb, hrun⟩ := hstep a ha (by rw [hlen]; exact ha)
      obtain ⟨_, _, _, rsq, hrl, -, hl, hlastq, hseat⟩ := program_tiles hrun
      refine ⟨before, rsq, fun t q htq => ?_⟩
      obtain ⟨_, he⟩ := List.getElem?_eq_some_iff.mp htq
      have h1 : (ownTables π taken)[a].1 = t := by rw [he]
      have h2 : (ownTables π taken)[a].2 = q := by rw [he]
      subst h1 h2
      exact ⟨by rw [hlen]; exact ha, hb, hrl, hl, hlastq, hseat, fun e he => seat_cover hrun he⟩
    · exact ⟨[], [], fun t q htq => absurd (List.getElem?_eq_some_iff.mp htq).1 ha⟩
  choose before rsq hrsq using htile
  have hpos : ∀ q i, i < (seated g c q).length →
      ∃ (a : ℕ) (t : Table), (ownTables π taken)[a]? = some (t, q) := by
    intro q i hi
    obtain ⟨a, ha⟩ := ownTables_at (hown q i hi).1 (hown q i hi).2
    exact ⟨a, _, ha⟩
  obtain ⟨a0, t0, hown0⟩ := hpos 0 i0 hi0
  obtain ⟨hr0, hb0, hrl0, hl0, hlast0, hseat0, -⟩ := hrsq a0 t0 0 hown0
  have hri0 : i0 < (rsq a0).length := by rw [hrl0]; exact hi0
  obtain ⟨b0, hbi0, hc0⟩ := hseat0 i0 hi0 hri0
  have ht0 := (mem_ownTables.mp (List.mem_of_getElem? hown0)).1
  obtain ⟨n0, lcs0, hn0, hcls0, hps0, -, -⟩ := checkSeat_passed (π := π) hi0 ht0 hc0
  have hPS := hps0 hidx0
  have huniq : ∀ q i (hi : i < (seated g c q).length) (t : Table) (bi : List PassedStream)
      (res : List (ℕ × ℕ) × List Lane × List PassedStream),
      (π.main :: π.chiplets)[q]? = some t →
      checkSeat (Context.of g) π.numPublicInputs q t
        (Arena.of t.ast rootCap tableBudget symbolTerms) (seated g c q)[i]
        (seatEnd (Context.of g) c q t i) bi cutBound = .ok res →
      (seated g c q)[i].index = 0 → res.2.2 = ((rsq a0)[i0]).2.2 := by
    intro q i hi t bi res ht hc hidx
    obtain ⟨hq, hii⟩ := seat_index_unique hi hi0 (hidx.trans hidx0.symm)
    subst hq hii
    rw [ht0, Option.some.injEq] at ht
    subst ht
    obtain ⟨n, lcs, hn, hcls, hps, -, -⟩ := checkSeat_passed (π := π) hi ht0 hc
    have hps' := hps hidx
    rw [SeatClasses.eq hcls hcls0] at hps'
    exact Except.ok.inj (hps'.symm.trans hPS)
  have hseatT : ∀ a t q, (ownTables π taken)[a]? = some (t, q) →
      (∀ s ∈ (rsq a).map (·.2.2), s = before a ∨ s = ((rsq a0)[i0]).2.2) ∧
        ((before a = ((rsq a0)[i0]).2.2 ∨ ∃ s ∈ (rsq a).map (·.2.2), s = ((rsq a0)[i0]).2.2) →
          (before a :: (rsq a).map (·.2.2)).getLast? = some ((rsq a0)[i0]).2.2) := by
    intro a t q htq
    obtain ⟨hr, hb, hrl, hl, hlastq, hseat, -⟩ := hrsq a t q htq
    apply thread_states
    intro k hk
    have hk' : k < (rsq a).length := by simpa using hk
    have hkq : k < (seated g c q).length := by rw [← hrl]; exact hk'
    obtain ⟨bi, hbi, hc⟩ := hseat k hkq hk'
    have ht := (mem_ownTables.mp (List.mem_of_getElem? htq)).1
    obtain ⟨n, lcs, -, -, -, hne, -⟩ := checkSeat_passed (π := π) hkq ht hc
    rw [List.getElem_map]
    by_cases hidx : (seated g c q)[k].index = 0
    · exact .inr (huniq q k hkq t bi _ ht hc hidx)
    · exact .inl ((hne hidx).trans (List.getElem?_eq_some_iff.mp hbi).2.symm)
  have htab := thread_states ((rsq a0)[i0]).2.2 (rs.map (·.2.2)) [] (fun a ha => by
    have ha' : a < rs.length := by simpa using ha
    have hao : a < (ownTables π taken).length := by rw [← hlen]; exact ha'
    obtain ⟨⟨t, q⟩, htq⟩ : ∃ x, (ownTables π taken)[a]? = some x :=
      ⟨_, List.getElem?_eq_getElem hao⟩
    obtain ⟨hr, hb, hrl, hl, hlastq, hseat, -⟩ := hrsq a t q htq
    obtain ⟨hall, -⟩ := hseatT a t q htq
    rw [List.getElem_map]
    have hbe := (List.getElem?_eq_some_iff.mp hb).2
    rcases List.mem_cons.mp (List.mem_of_getLast? hlastq) with h1 | h1
    · exact .inl (h1.trans hbe.symm)
    · rcases hall _ h1 with h2 | h2
      · exact .inl (h2.trans hbe.symm)
      · exact .inr h2)
  have hout0 : rs[a0].2.2 = ((rsq a0)[i0]).2.2 := by
    have := (hseatT a0 t0 0 hown0).2 (.inr ⟨_, List.mem_map.mpr ⟨_, List.getElem_mem hri0, rfl⟩,
      rfl⟩)
    exact Option.some.inj (hlast0.symm.trans this)
  have hfin : passed = ((rsq a0)[i0]).2.2 := by
    have := htab.2 (.inr ⟨_, List.mem_map.mpr ⟨_, List.getElem_mem hr0, rfl⟩, hout0⟩)
    exact Option.some.inj (hlast.symm.trans this)
  have hbefore : ∀ a t q, (ownTables π taken)[a]? = some (t, q) →
      before a = [] ∨ before a = passed := by
    intro a t q htq
    obtain ⟨hr, hb, -⟩ := hrsq a t q htq
    rcases List.mem_cons.mp (List.mem_of_getElem? hb) with h1 | h1
    · exact .inl h1
    · rw [hfin]
      exact (htab.1 _ h1)
  have hseatF : ∀ a t q, (ownTables π taken)[a]? = some (t, q) →
      ∀ i (hi : i < (seated g c q).length), ∃ hri : i < (rsq a).length, ∃ bi,
        checkSeat (Context.of g) π.numPublicInputs q t
          (Arena.of t.ast rootCap tableBudget symbolTerms) (seated g c q)[i]
          (seatEnd (Context.of g) c q t i) bi cutBound = .ok (rsq a)[i] ∧
        ((seated g c q)[i].index = 0 → ((rsq a)[i]).2.2 = passed) ∧
        (((rsq a)[i]).2.2 = passed ∨ ((rsq a)[i]).2.2 = []) := by
    intro a t q htq i hi
    obtain ⟨hr, hb, hrl, hl, hlastq, hseat, -⟩ := hrsq a t q htq
    have hri : i < (rsq a).length := by rw [hrl]; exact hi
    obtain ⟨bi, hbi, hc⟩ := hseat i hi hri
    refine ⟨hri, bi, hc, fun hidx => ?_, ?_⟩
    · rw [hfin]
      exact huniq q i hi t bi _ (mem_ownTables.mp (List.mem_of_getElem? htq)).1 hc hidx
    · rcases (hseatT a t q htq).1 _ (List.mem_map.mpr ⟨_, List.getElem_mem hri, rfl⟩) with
        h1 | h1
      · rcases hbefore a t q htq with h2 | h2
        · exact .inr (h1.trans h2)
        · exact .inl (h1.trans h2)
      · exact .inl (h1.trans hfin.symm)
  have hidx : ∀ a t q, (ownTables π taken)[a]? = some (t, q) →
      ((ownTables π taken).map (·.2)).idxOf q = a := by
    intro a t q htq
    obtain ⟨ha, he⟩ := List.getElem?_eq_some_iff.mp htq
    have := (ownTables_nodup π taken).idxOf_getElem a (by simpa using ha)
    rw [List.getElem_map, he] at this
    exact this
  refine ⟨⟨taken, passed,
    fun q i => (((rsq (((ownTables π taken).map (·.2)).idxOf q))[i]?).map (·.2.1)).getD [],
    rs.flatMap (·.2.1), hbind, ?_, hnat, ⟨i0, hi0, hidx0⟩, hown, fun q t ht hnt e he => ?_,
    fun q i hi => ?_⟩⟩
  · refine flatMap_congr_getElem hlen fun a ha ha' => ?_
    obtain ⟨⟨t, q⟩, htq⟩ : ∃ x, (ownTables π taken)[a]? = some x :=
      ⟨_, List.getElem?_eq_getElem ha'⟩
    obtain ⟨hr, hb, hrl, hl, -⟩ := hrsq a t q htq
    have he := (List.getElem?_eq_some_iff.mp htq).2
    rw [hl, he]
    simp only
    rw [hidx a t q htq]
    refine flatMap_congr_getElem (by rw [List.length_range, hrl]) fun i hi hi' => ?_
    rw [List.getElem_range, List.getElem?_eq_getElem hi]
    rfl
  · obtain ⟨a, ha⟩ := List.getElem?_of_mem (mem_ownTables.mpr ⟨ht, hnt⟩)
    exact (hrsq a t q ha).2.2.2.2.2.2 e he
  · obtain ⟨a, t, htq⟩ := hpos q i hi
    obtain ⟨hri, bi, hc, h0, hor⟩ := hseatF a t q htq i hi
    refine ⟨t, bi, ((rsq a)[i]).1, ((rsq a)[i]).2.2,
      (mem_ownTables.mp (List.mem_of_getElem? htq)).1, ?_, h0, hor⟩
    rw [hidx a t q htq, List.getElem?_eq_getElem hri]
    exact hc

namespace TapeWalk

variable {g : Graph} {π : Program} {c : Certificate}

/-- Lanes of a seat are what `bindLanes` gives it
on the streams the circuit's body passes by tape. -/
theorem seat_lanes (W : TapeWalk g π c cutBound) {q i : ℕ} (hi : i < (seated g c q).length) :
    ∃ t n lcs, (π.main :: π.chiplets)[q]? = some t ∧
      numVars (seated g c q)[i].height.height = some n ∧
      SeatClasses (Context.of g) c π cutBound q i (seated g c q)[i] lcs ∧
      bindLanes (seatEnv (Context.of g) (seated g c q)[i] lcs) t (seated g c q)[i].offsets
        (seatEnd (Context.of g) c q t i) n (seated g c q)[i].height W.passed cutBound =
          .ok (W.lanes q i) := by
  obtain ⟨t, before, calls, found, ht, hc, h0, hor⟩ := W.seat q i hi
  obtain ⟨n, lcs, hn, hcls, -, -, hb⟩ := checkSeat_passed hi ht hc
  refine ⟨t, n, lcs, ht, hn, hcls, ?_⟩
  rcases hor with hf | hf
  · rw [← hf]
    exact hb
  · by_cases hidx : (seated g c q)[i].index = 0
    · rw [← h0 hidx]
      exact hb
    · rw [hf] at hb
      obtain ⟨hnil, hb'⟩ := bindLanes_nil (show (seatEnv (Context.of g) (seated g c q)[i]
        lcs).index ≠ 0 from hidx) hb W.passed
      rw [hnil]
      exact hb'

/-- Streams of the walk are those `passedStreams` finds in the circuit's body. -/
theorem main_passed (W : TapeWalk g π c cutBound) :
    ∃ i, ∃ hi : i < (seated g c 0).length, ∃ lcs, (seated g c 0)[i].index = 0 ∧
      SeatClasses (Context.of g) c π cutBound 0 i (seated g c 0)[i] lcs ∧
      passedStreams (seatEnv (Context.of g) (seated g c 0)[i] lcs) (seated g c 0)[i].body =
        .ok W.passed := by
  obtain ⟨i, hi, hidx⟩ := W.main
  obtain ⟨t, before, calls, found, ht, hc, h0, -⟩ := W.seat 0 i hi
  obtain ⟨n, lcs, -, hcls, hps, -, -⟩ := checkSeat_passed hi ht hc
  exact ⟨i, hi, lcs, hidx, hcls, by rw [← h0 hidx]; exact hps hidx⟩

/-- Lanes of the walk are the lanes of its seats. -/
theorem mem_all (W : TapeWalk g π c cutBound) {L : Lane} :
    L ∈ W.all ↔ ∃ q i, i < (seated g c q).length ∧ L ∈ W.lanes q i := by
  rw [W.all_eq]
  simp only [List.mem_flatMap, List.mem_range]
  constructor
  · rintro ⟨x, -, i, hi, hL⟩
    exact ⟨x.2, i, hi, hL⟩
  · rintro ⟨q, i, hi, hL⟩
    obtain ⟨hq, hnt⟩ := W.own q i hi
    exact ⟨((π.main :: π.chiplets)[q], q),
      mem_ownTables.mpr ⟨List.getElem?_eq_getElem hq, hnt⟩, i, hi, hL⟩

/-- Where at most one lane of the walk satisfies a predicate, two lanes of
seats that satisfy it are one lane of one seat, in one place among its lanes. -/
theorem once (W : TapeWalk g π c cutBound) {P : Lane → Bool} (h : W.all.countP P ≤ 1)
    {q i m q' i' m' : ℕ} {L L' : Lane} (hi : i < (seated g c q).length)
    (hi' : i' < (seated g c q').length) (hL : (W.lanes q i)[m]? = some L)
    (hL' : (W.lanes q' i')[m']? = some L') (hp : P L = true) (hp' : P L' = true) :
    q = q' ∧ i = i' ∧ m = m' := by
  rw [W.all_eq] at h
  obtain ⟨a, ha⟩ := ownTables_at (W.own q i hi).1 (W.own q i hi).2
  obtain ⟨a', ha'⟩ := ownTables_at (W.own q' i' hi').1 (W.own q' i' hi').2
  have hu : L ∈ (List.range (seated g c q).length).flatMap (W.lanes q) :=
    List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, List.mem_of_getElem? hL⟩
  have hu' : L' ∈ (List.range (seated g c q').length).flatMap (W.lanes q') :=
    List.mem_flatMap.mpr ⟨i', List.mem_range.mpr hi', List.mem_of_getElem? hL'⟩
  obtain ⟨haa, hc1⟩ := countP_flatMap_once
    (f := fun x : Table × ℕ => (List.range (seated g c x.2).length).flatMap (W.lanes x.2))
    h ha ha' hu hu' hp hp'
  subst haa
  rw [ha, Option.some.injEq, Prod.mk.injEq] at ha'
  obtain ⟨-, hqq⟩ := ha'
  subst hqq
  obtain ⟨hii, hc2⟩ := countP_flatMap_once (f := W.lanes q) hc1 (List.getElem?_range hi)
    (List.getElem?_range hi') (List.mem_of_getElem? hL) (List.mem_of_getElem? hL') hp hp'
  subst hii
  exact ⟨rfl, rfl, countP_once hc2 hL hL' hp hp'⟩

/-- Endpoints of a seat in the table of Π that holds it. The last of them are those
of its lanes, each held by `bindDemand`, and none before them is on the tape bus. -/
theorem seat_demands (W : TapeWalk g π c cutBound) {q i : ℕ} (hi : i < (seated g c q).length) :
    ∃ t n lcs, (π.main :: π.chiplets)[q]? = some t ∧
      numVars (seated g c q)[i].height.height = some n ∧
      SeatClasses (Context.of g) c π cutBound q i (seated g c q)[i] lcs ∧
      (seated g c q)[i].offsets.endpoints + (W.lanes q i).length ≤
        (seatEnd (Context.of g) c q t i).endpoints ∧
      (∀ e, (seated g c q)[i].offsets.endpoints ≤ e →
        e + (W.lanes q i).length < (seatEnd (Context.of g) c q t i).endpoints →
        ∃ he : e < t.buses.length, (t.buses[e]).1 ≠ tapeBus (Context.of g)) ∧
      ∀ m (hm : m < (W.lanes q i).length),
        ∃ he : (seatEnd (Context.of g) c q t i).endpoints - (W.lanes q i).length + m <
            t.buses.length,
          bindDemand (seatEnv (Context.of g) (seated g c q)[i] lcs) t (seated g c q)[i].offsets
            (seatEnd (Context.of g) c q t i) n (seated g c q)[i].body (W.lanes q i)[m]
            (t.buses[(seatEnd (Context.of g) c q t i).endpoints - (W.lanes q i).length + m]).1
            (t.buses[(seatEnd (Context.of g) c q t i).endpoints - (W.lanes q i).length + m]).2
            cutBound = .ok () := by
  obtain ⟨t, before, calls, found, ht, hc, -, -⟩ := W.seat q i hi
  obtain ⟨links, hlinks, -, -, hle, hrec, -, -, -, -, n, lcs, cl, opens, hnv, -, hadm, hord, hlcs,
    -, -, -, -, -, -, hpo, -, hbus, -⟩ := checkSeat_ok hc
  obtain ⟨reqs, ans, hreqs, hans, hlen, hall, hlane⟩ :=
    seat_endpoint hbus rfl hlcs (records_loops hrec) rfl hord hadm
  refine ⟨t, n, lcs, ht, hnv, ⟨t, n, links, ht, hnv, hlinks, hlcs, records_loops hrec⟩, by omega,
    fun e hlo hhi => ?_, fun m hm => ?_⟩
  · have hk : e - (seated g c q)[i].offsets.endpoints < (reqs.flatMap (·.1) ++ ans).length := by
      omega
    obtain ⟨he', hend⟩ := hall _ hk
    have hsum : (seated g c q)[i].offsets.endpoints +
        (e - (seated g c q)[i].offsets.endpoints) = e := by omega
    simp only [hsum] at hend he'
    refine ⟨he', fun htb => ?_⟩
    obtain ⟨hxb, -⟩ := endpoint_ok hend
    rw [hxb] at htb
    rcases List.mem_append.mp (List.getElem_mem hk) with hw | hw
    · obtain ⟨r, hr, hwr⟩ := List.mem_flatMap.mp hw
      obtain ⟨x, -, hrq⟩ := mapM_ok_mem hreqs r hr
      obtain ⟨callee, -, hall'⟩ := requests_buses hrq
      rcases (hall' _ hwr).2 with ⟨-, -, hb | hb⟩ | ⟨-, -, hb⟩ | ⟨name, nat, -, hnat, hb⟩
      · exact tape_apart.1 (htb.symm.trans hb)
      · exact tape_apart.2.1 (htb.symm.trans hb)
      · exact tape_apart.2.2.1 (htb.symm.trans hb)
      · have hk' : nat = keccak := by
          unfold nativeOf at hnat
          split at hnat
          · exact (Option.some.inj hnat).symm
          · cases hnat
        rw [hk'] at hb
        exact (tape_apart (y := [])).2.2.2 (htb.symm.trans hb)
    · rcases (answers_buses hans _ hw).2.2 with hb | hb | hb
      · exact tape_apart.1 (htb.symm.trans hb)
      · exact tape_apart.2.1 (htb.symm.trans hb)
      · exact tape_apart.2.2.1 (htb.symm.trans hb)
  · obtain ⟨he', hbd⟩ := hlane m hm
    have hsum : (seated g c q)[i].offsets.endpoints + ((reqs.flatMap (·.1) ++ ans).length + m) =
        (seatEnd (Context.of g) c q t i).endpoints - (W.lanes q i).length + m := by omega
    simp only [hsum] at hbd he'
    exact ⟨he', hbd⟩

/-- Endpoint of Π on the tape bus is that of one lane of one seat of its table. -/
theorem tape_endpoint (W : TapeWalk g π c cutBound) (h : Heights) {j : ℕ}
    (hj : j < (π.placed h).length) (hb : (π.placed h)[j].busId = tapeBus (Context.of g)) :
    ∃ q i m t, i < (seated g c q).length ∧ m < (W.lanes q i).length ∧
      (π.main :: π.chiplets)[q]? = some t ∧
      j = blockStart (tableList π h) tableEndpoints q +
        ((seatEnd (Context.of g) c q t i).endpoints - (W.lanes q i).length + m) := by
  obtain ⟨q, e, hq, he, rfl, hpj⟩ := placed_index π h hj
  obtain ⟨h1, h2, htl⟩ := tableList_getElem π h hq
  rw [hpj] at hb
  simp only at hb
  have htab : (tableList π h)[q].1.1 = (π.main :: π.chiplets)[q] := by rw [htl]
  have hnt : q ∉ W.taken := by
    intro ht
    obtain ⟨got, blocks, hgot, hsame⟩ := natives_taken W.natives q ht
    obtain ⟨-, -, -, -, -, hbuses, -⟩ := sameTable_ok hsame
    have hge : (tableList π h)[q].1.1 = got := by
      rw [htab]
      exact Option.some.inj ((List.getElem?_eq_getElem h1).symm.trans hgot)
    have hbe : ((tableList π h)[q].1.1.buses[e]) ∈ (HekateKeccak.table blocks).buses := by
      rw [← hbuses, ← hge]
      exact List.getElem_mem he
    simp only [HekateKeccak.table, List.mem_singleton] at hbe
    rw [hbe] at hb
    exact (tape_apart (cx := Context.of g) (y := [])).2.2.2 hb.symm
  have he' : e < ((π.main :: π.chiplets)[q]).buses.length := by rw [← htab]; exact he
  obtain ⟨i, hi, hlo, hhi⟩ := W.cover q _ (List.getElem?_eq_getElem h1) hnt e he'
  obtain ⟨t, n, lcs, ht, -, -, hle, hwant, -⟩ := W.seat_demands hi
  obtain rfl : (π.main :: π.chiplets)[q] = t :=
    Option.some.inj ((List.getElem?_eq_getElem h1).symm.trans ht)
  by_cases hlt : e + (W.lanes q i).length <
      (seatEnd (Context.of g) c q (π.main :: π.chiplets)[q] i).endpoints
  · obtain ⟨_, hne⟩ := hwant e hlo hlt
    exact absurd (by simp only [htab] at hb; exact hb) hne
  · exact ⟨q, i, e + (W.lanes q i).length -
      (seatEnd (Context.of g) c q (π.main :: π.chiplets)[q] i).endpoints, _, hi, by omega, ht,
      by omega⟩

end TapeWalk

end Heka.Sound
