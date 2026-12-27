-- SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
-- SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
-- SPDX-License-Identifier: MIT OR Apache-2.0

module

public import Heka.Sound.Endpoints
public import Heka.Sound.Native
public import Heka.Sound.Seat

/-!
# Calls on Π's buses

The step of a call needs its requests to reach its callee's answer and no other table's. A call
of G meets its callee on Π's buses, each bus named for one table, and it demands requests by its
callee's protocol. A callee that answers by `args` takes an `args` and a `ret` request
(`requests_args`), one that answers by `:pair` takes one `pair` request (`requests_pair`), and a
native takes one request on the native's bus (`requests_native`). A call demands no other
(`requests_buses`). A table answers on its own buses alone (`answers_buses`, `answers_pair`), each
at most once (`answers_nodup`). Tables of different names have differently named `args`, `ret` and
`pair` buses, and the native's bus is named apart from them all (`bus_apart`, `suffix_inj`,
`native_apart`). A request therefore reaches its callee's answer and no other table's.

The answer it reaches is its callee's own seat's. `check` accepted gives G's fuel and types, one
seat for each table of G, distinct table names, and `program` on every table of Π the natives
leave, in one walk whose lanes pass `bindings` and whose calls pass `ranks` (`check_ok`, `Walked`,
`natives_taken`). It places every endpoint of Π off the native's bus at a seat. Each table of G
sits once among its table's seats (`seated_unique`), and the endpoint is one its seat wants or
the endpoint of one of the seat's lanes (`seat_source`, `endpoint_source`). A lane's endpoint sits
on the tape bus, named apart from every table's buses (`tape_apart`). A response on a table's bus
is then an answer of the table's own seat (`answer_source`), at one place in Π (`answer_unique`),
with its emits starting at rank zero (`rank_zero_of_unique`). The `args` and `ret` requests on
the buses of a table that answers by `args`, with an input no call passes by tape and with results,
come in adjacent pairs with equal emits across Π (`placed_paired`). A call's two requests therefore
start at one rank, which puts both of its answers in one block of the callee (`args_link`).
-/

@[expose] public section

namespace Heka.Sound

open Statement Hekate Heka.Check

variable {cutBound : ℕ}

/-- `requests` accepted on a call to a table function that answers by `:pair`: the call's record
and frames, its results its callee's returning into nodes of their types on the row after the
call's, as many as its arguments and its callee's inputs, each argument of its input's type and
carried into its result by `port` roots, and its one `pair` request on its results on the call's
row and the row after, where it has keys. -/
theorem requests_pair {env : Env} {b : Certificate.Body} {o : Certificate.Offsets}
    {h : Certificate.Height} {c : Graph.Call} {i : ℕ} {es : List Wanted} {times : ℕ}
    (hr : requests env b o h c i = .ok (es, times)) {callee : Graph.Table}
    (hc : env.cx.graph.tables[c.table]? = some callee) (hn : callee.native = none)
    (hp : callee.protocol = .pair) :
    ∃ record frames resSl,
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
      c.results.2 = c.args.length ∧
      (∀ x ∈ c.args.zip (calleeInputs env.cx.graph callee c.table), typedAs env x.2 x.1 = true) ∧
      (∀ k < c.results.2, ∃ r ∈ b.roots, r.demand = .port i k) ∧
      (∀ m ∈ List.range' c.results.1 c.results.2, env.row (m - env.base.nodes) = record.row + 1) ∧
      es = (if (everyBlock h ((frames.map fun q =>
            env.frameRow (c.owner.map (· - env.base.loops)) q).flatMap
              fun r => [r + record.row, r + record.row + 1])).isEmpty = true
          then []
          else [⟨String.ofList callee.name ++ "::pair", .request, resSl.flatten, 0,
            everyBlock h ((frames.map fun q =>
              env.frameRow (c.owner.map (· - env.base.loops)) q).flatMap
                fun r => [r + record.row, r + record.row + 1])⟩]) := by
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
    simp only [hp] at hends
    obtain ⟨⟨⟩, hcount, hends⟩ := bind_ok.mp hends
    obtain ⟨⟨⟩, htyped, hends⟩ := bind_ok.mp hends
    obtain ⟨⟨⟩, hports, hends⟩ := bind_ok.mp hends
    obtain ⟨⟨⟩, hrow, hends⟩ := bind_ok.mp hends
    simp only [pure, Except.pure, Except.ok.injEq] at hends
    rw [require_ok, beq_iff_eq] at hlen
    rw [require_ok, Bool.and_eq_true, beq_iff_eq, beq_iff_eq] at hcount
    rw [require_ok, List.all_eq_true] at htyped hrow
    refine ⟨record, frames, resSl, hrec, hfr, htimes.symm, hlen, fun x hx => ?_, hres,
      hcount.1, hcount.2, htyped, fun k hk => ?_, fun m hm => by simpa using hrow m hm, ?_⟩
    · have hb := forIn_each (by yields) hloop x hx
      obtain ⟨node, hnode, hb⟩ := bind_ok.mp hb
      refine ⟨node, hnode, fun u hu => ?_⟩
      rw [hu] at hb
      obtain ⟨⟨⟩, hty, -⟩ := bind_ok.mp hb
      rw [require_ok, beq_iff_eq] at hty
      exact hty
    · have hb := forIn_each (by yields) hports k (List.mem_range.mpr hk)
      obtain ⟨⟨⟩, hany, -⟩ := bind_ok.mp hb
      rw [require_ok, List.any_eq_true] at hany
      obtain ⟨r, hr', hd⟩ := hany
      exact ⟨r, hr', by simpa using hd⟩
    · rw [← hes, ← hends]
      exact expand_frames h _ _ rfl false
  · simp [throw, throwThe, MonadExceptOf.throw] at hends

/-- `requests` accepted on a call to a native: its callee answers by `:pair`, the call's record and
frames, its results as many words of the native's type as the native returns, returned on the row
after the call's, its arguments as many words of that type carried into its results by `port`
roots, and its one request on the native's bus on the call's row and the row after, where it has
keys. -/
theorem requests_native {env : Env} {b : Certificate.Body} {o : Certificate.Offsets}
    {h : Certificate.Height} {c : Graph.Call} {i : ℕ} {es : List Wanted} {times : ℕ}
    (hr : requests env b o h c i = .ok (es, times)) {callee : Graph.Table}
    (hc : env.cx.graph.tables[c.table]? = some callee) {name : List Char}
    (hn : callee.native = some name) {n : Native} (hm : nativeOf name = some n) :
    callee.protocol = .pair ∧ ∃ record frames resSl,
      b.calls.find? (·.index == i) = some record ∧
      env.runsOn (c.owner.map (· - env.base.loops)) c.selector (toString "call " ++ toString i) =
        .ok frames ∧
      times = h.blocks * frames.length ∧
      c.results.2 = n.words ∧
      (∀ m ∈ List.range' c.results.1 c.results.2, ∃ node,
        returnsInto env (c.owner.map (· - env.base.loops)) (toString "call " ++ toString i) i m =
          .ok node ∧ node.ty = n.word) ∧
      (List.range' c.results.1 c.results.2).mapM (ownSlots env b o) = .ok resSl ∧
      n.words = c.args.length ∧
      (∀ a ∈ c.args, typedAs env n.word a = true) ∧
      (∀ k < c.results.2, ∃ r ∈ b.roots, r.demand = .port i k) ∧
      (∀ m ∈ List.range' c.results.1 c.results.2, env.row (m - env.base.nodes) = record.row + 1) ∧
      es = (if (everyBlock h ((frames.map fun q =>
            env.frameRow (c.owner.map (· - env.base.loops)) q).flatMap
              fun r => [r + record.row, r + record.row + 1])).isEmpty = true
          then []
          else [⟨n.bus, .request, resSl.flatten, 0,
            everyBlock h ((frames.map fun q =>
              env.frameRow (c.owner.map (· - env.base.loops)) q).flatMap
                fun r => [r + record.row, r + record.row + 1])⟩]) := by
  unfold requests at hr
  simp only at hr
  obtain ⟨frames, hfr, hr⟩ := bind_ok.mp hr
  obtain ⟨ends, hends, hr⟩ := bind_ok.mp hr
  simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hr
  obtain ⟨hes, htimes⟩ := hr
  unfold callEnds at hends
  simp only [hc, hn, hm] at hends
  obtain ⟨native, hnat, hends⟩ := bind_ok.mp hends
  simp only [pure, Except.pure, Except.ok.injEq] at hnat
  subst hnat
  split at hends
  · rename_i record hrec
    simp only at hends
    obtain ⟨⟨⟩, hlen, hends⟩ := bind_ok.mp hends
    obtain ⟨⟨⟩, hloop, hends⟩ := bind_ok.mp hends
    obtain ⟨resSl, hres, hends⟩ := bind_ok.mp hends
    split at hends
    · simp [require, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hends
    · rename_i hp
      obtain ⟨⟨⟩, hcount, hends⟩ := bind_ok.mp hends
      obtain ⟨⟨⟩, htyped, hends⟩ := bind_ok.mp hends
      obtain ⟨⟨⟩, hports, hends⟩ := bind_ok.mp hends
      obtain ⟨⟨⟩, hrow, hends⟩ := bind_ok.mp hends
      simp only [pure, Except.pure, Except.ok.injEq] at hends
      rw [require_ok, beq_iff_eq] at hlen
      rw [require_ok, Bool.and_eq_true, beq_iff_eq, beq_iff_eq, List.length_replicate] at hcount
      rw [require_ok, List.all_eq_true] at htyped hrow
      refine ⟨hp, record, frames, resSl, hrec, hfr, htimes.symm, hlen, fun m hm => ?_, hres,
        hcount.1, fun a ha => ?_, fun k hk => ?_, fun m hm => by simpa using hrow m hm, ?_⟩
      · have hb := forIn_each (by yields) hloop m hm
        obtain ⟨node, hnode, hb⟩ := bind_ok.mp hb
        obtain ⟨⟨⟩, hty, -⟩ := bind_ok.mp hb
        rw [require_ok, beq_iff_eq] at hty
        exact ⟨node, hnode, hty⟩
      · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ha
        have hz : (c.args[j], n.word) ∈ c.args.zip (List.replicate n.words n.word) := by
          apply List.mem_of_getElem? (i := j)
          rw [List.getElem?_zip_eq_some]
          exact ⟨List.getElem?_eq_getElem hj,
            List.getElem?_replicate_of_lt (by omega)⟩
        exact htyped _ hz
      · have hb := forIn_each (by yields) hports k (List.mem_range.mpr hk)
        obtain ⟨⟨⟩, hany, -⟩ := bind_ok.mp hb
        rw [require_ok, List.any_eq_true] at hany
        obtain ⟨r, hr', hd⟩ := hany
        exact ⟨r, hr', by simpa using hd⟩
      · rw [← hes, ← hends]
        exact expand_frames h _ _ rfl false
  · simp [throw, throwThe, MonadExceptOf.throw] at hends

theorem suffix_last {x : List Char} {s : String} (hs : s.toList ≠ []) :
    (String.ofList x ++ s).toList.getLast? = s.toList.getLast? := by
  rw [String.toList_append, String.toList_ofList, List.getLast?_append_of_ne_nil _ hs]

theorem suffix_inj {x y : List Char} {s : String}
    (h : String.ofList x ++ s = String.ofList y ++ s) : x = y := by
  have := congrArg String.toList h
  rw [String.toList_append, String.toList_append, String.toList_ofList,
    String.toList_ofList] at this
  exact List.append_cancel_right this

/-- The buses `requests` and `answers` name, the `args`, `ret` and `pair` buses of a table, end
apart, and name their table. -/
theorem bus_apart {x y : List Char} :
    String.ofList x ++ "::args" ≠ String.ofList y ++ "::ret" ∧
    String.ofList x ++ "::args" ≠ String.ofList y ++ "::pair" ∧
    String.ofList x ++ "::ret" ≠ String.ofList y ++ "::pair" := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩ <;>
  · have := congrArg (fun s => s.toList.getLast?) h
    rw [suffix_last (by decide), suffix_last (by decide)] at this
    exact absurd this (by decide)

/-- The native's bus is none of a table's `args`, `ret` and `pair` buses. -/
theorem native_apart {y : List Char} {name : List Char} {n : Native}
    (hm : nativeOf name = some n) :
    n.bus ≠ String.ofList y ++ "::args" ∧ n.bus ≠ String.ofList y ++ "::ret" ∧
      n.bus ≠ String.ofList y ++ "::pair" := by
  unfold nativeOf at hm
  split at hm
  · simp only [Option.some.injEq] at hm
    subst hm
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩ <;>
    · have := congrArg (fun s => s.toList.getLast?) h
      rw [suffix_last (by decide)] at this
      exact absurd this (by decide)
  · cases hm

/-- No `args`, `ret` or `pair` bus of a table is the tape bus, nor is the Keccak chiplet's bus. -/
theorem tape_apart {cx : Context} {y : List Char} :
    tapeBus cx ≠ String.ofList y ++ "::args" ∧ tapeBus cx ≠ String.ofList y ++ "::ret" ∧
      tapeBus cx ≠ String.ofList y ++ "::pair" ∧ tapeBus cx ≠ keccak.bus := by
  unfold tapeBus
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have := congrArg (fun s => s.toList.getLast?) h
    rw [suffix_last (by decide), suffix_last (by decide)] at this
    exact absurd this (by decide)
  · have := congrArg (fun s => s.toList.getLast?) h
    rw [suffix_last (by decide), suffix_last (by decide)] at this
    exact absurd this (by decide)
  · have := congrArg (fun s => s.toList.getLast?) h
    rw [suffix_last (by decide), suffix_last (by decide)] at this
    exact absurd this (by decide)
  · have := congrArg (fun s => s.toList.getLast?) h
    rw [suffix_last (by decide)] at this
    exact absurd this (by decide)

/-- `answers` accepted for a table function called by `:pair`: no answer where its response opens
no state, else one `pair` answer on the states it opens, on their loop's opening row and on the
row the first is ready on at table top. -/
theorem answers_pair {env : Env} {b : Certificate.Body} {o : Certificate.Offsets}
    {h : Certificate.Height} {opens : List ℕ} {ans : List Wanted}
    (hr : answers env b o h opens = .ok ans) (h0 : env.index ≠ 0)
    (hp : env.table.protocol = .pair) :
    (opens = [] ∧ ans = []) ∨
      ∃ (m : ℕ) (rest : List ℕ) (l : ℕ) (L : Graph.Loop) (exit : ℕ) (fr : Option Iteration)
        (closing : ℕ) (slotsL : List (List Slot)), opens = m :: rest ∧
        (env.scopes[m - env.base.nodes]?).getD none = some l ∧ env.table.loops[l]? = some L ∧
        env.exitOf l 0 = .ok (some exit) ∧ env.frameOf l (exit - L.trip) = .ok fr ∧
        env.ready none (m - env.base.nodes) = some closing ∧
        opens.mapM (ownSlots env b o) = .ok slotsL ∧
        ans = [⟨String.ofList env.table.name ++ "::pair", .response, slotsL.flatten, 0,
          everyBlock h [(fr.map (·.row)).getD 0, closing]⟩] := by
  unfold answers at hr
  obtain ⟨ends, hends, hr⟩ := bind_ok.mp hr
  simp only [pure, Except.pure, Except.ok.injEq] at hr
  subst hr
  unfold answerEnds at hends
  simp only [h0, hp, beq_iff_eq, ↓reduceIte] at hends
  cases hop : opens with
  | nil =>
    rw [hop] at hends
    simp only [List.head?_nil, pure, Except.pure, Except.ok.injEq] at hends
    subst hends
    exact .inl ⟨rfl, rfl⟩
  | cons m rest =>
    rw [hop] at hends
    simp only [List.head?_cons] at hends
    refine .inr ?_
    split at hends
    · rename_i l hl
      split at hends
      · rename_i L hL
        obtain ⟨ox, hox, hends⟩ := bind_ok.mp hends
        cases ox with
        | none => simp [throw, throwThe, MonadExceptOf.throw] at hends
        | some exit =>
          simp only at hends
          obtain ⟨fr, hfr, hends⟩ := bind_ok.mp hends
          split at hends
          · rename_i closing hclose
            obtain ⟨slotsL, hsl, hends⟩ := bind_ok.mp hends
            simp only [pure, Except.pure, Except.ok.injEq] at hends
            subst hends
            exact ⟨m, rest, l, L, exit, fr, closing, slotsL, rfl, hl, hL, hox, hfr, hclose, hsl,
              rfl⟩
          · simp [throw, throwThe, MonadExceptOf.throw] at hends
      · simp [throw, throwThe, MonadExceptOf.throw] at hends
    · simp [throw, throwThe, MonadExceptOf.throw] at hends

/-- Every answer a table gives is a response on one of its own buses; the main table gives none. -/
theorem answers_buses {env : Env} {b : Certificate.Body} {o : Certificate.Offsets}
    {h : Certificate.Height} {opens : List ℕ} {ans : List Wanted}
    (hr : answers env b o h opens = .ok ans) :
    ∀ w ∈ ans, env.index ≠ 0 ∧ w.side = .response ∧
      (w.bus = String.ofList env.table.name ++ "::args" ∨
        w.bus = String.ofList env.table.name ++ "::ret" ∨
        w.bus = String.ofList env.table.name ++ "::pair") := by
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
      obtain ⟨takenSl, givenSl, -, -, -, hans⟩ := answers_args hr h0 hp
      subst hans
      simp only [List.mem_append] at hw
      refine ⟨h0, ?_⟩
      rcases hw with hw | hw <;> (split at hw <;> simp_all)
    | pair =>
      rcases answers_pair hr h0 hp with ⟨-, rfl⟩ |
        ⟨m, rest, l, L, exit, fr, closing, slotsL, -, -, -, -, -, -, -, rfl⟩
      · cases hw
      · simp only [List.mem_singleton] at hw
        subst hw
        exact ⟨h0, rfl, .inr (.inr rfl)⟩

/-- Every request a call makes is a request on a bus of its callee's, `args` and `ret` for a
callee answering by `args`, `pair` for one answering by `:pair`, or the native's. -/
theorem requests_buses {env : Env} {b : Certificate.Body} {o : Certificate.Offsets}
    {h : Certificate.Height} {c : Graph.Call} {i : ℕ} {es : List Wanted} {times : ℕ}
    (hr : requests env b o h c i = .ok (es, times)) :
    ∃ callee, env.cx.graph.tables[c.table]? = some callee ∧ ∀ w ∈ es, w.side = .request ∧
      ((callee.native = none ∧ callee.protocol = .args ∧
          (w.bus = String.ofList callee.name ++ "::args" ∨
            w.bus = String.ofList callee.name ++ "::ret")) ∨
        (callee.native = none ∧ callee.protocol = .pair ∧
          w.bus = String.ofList callee.name ++ "::pair") ∨
        ∃ name n, callee.native = some name ∧ nativeOf name = some n ∧ w.bus = n.bus) := by
  cases hc : env.cx.graph.tables[c.table]? with
  | none =>
    unfold requests at hr
    simp only at hr
    obtain ⟨frames, -, hr⟩ := bind_ok.mp hr
    obtain ⟨ends, hends, -⟩ := bind_ok.mp hr
    unfold callEnds at hends
    simp [hc, throw, throwThe, MonadExceptOf.throw] at hends
  | some callee =>
    refine ⟨callee, rfl, fun w hw => ?_⟩
    cases hn : callee.native with
    | none =>
      cases hp : callee.protocol with
      | args =>
        obtain ⟨record, frames, resSl, argSl, -, -, -, -, -, -, -, -, -, -, hes⟩ :=
          requests_args hr hc hn hp
        subst hes
        simp only [List.mem_append] at hw
        rcases hw with hw | hw <;> (split at hw <;> simp_all)
      | pair =>
        obtain ⟨record, frames, resSl, -, -, -, -, -, -, -, -, -, -, -, hes⟩ :=
          requests_pair hr hc hn hp
        subst hes
        split at hw <;> simp_all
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
        obtain ⟨-, record, frames, resSl, -, -, -, -, -, -, -, -, -, -, hes⟩ :=
          requests_native hr hc hn hm
        subst hes
        split at hw <;> simp_all

/-- Endpoints of a seat, its calls' requests then its answers, carry the requests
on the `args` and `ret` buses of a table that answers by `args`, with an input
no call passes by tape and with results, in pairs. Each call to it asks on both
or on neither, its `args` request just before its `ret` one with as many rows. -/
theorem wanted_paired {env : Env} {b : Certificate.Body} {o : Certificate.Offsets}
    {h : Certificate.Height} {opens : List ℕ} {reqs : List (List Wanted × ℕ)}
    {ans : List Wanted}
    (hreqs : env.table.calls.zipIdx.mapM (fun x =>
      requests env b o h x.1 (env.base.calls + x.2)) = .ok reqs)
    (hans : answers env b o h opens = .ok ans) {U : List Char}
    (hu : ∀ idx T, env.cx.graph.tables[idx]? = some T → T.name = U →
      T.native = none ∧ T.protocol = .args ∧
        (∃ j < (calleeInputs env.cx.graph T idx).length, env.cx.passes idx j = false) ∧
        T.results ≠ []) :
    Paired (fun w => w.bus = String.ofList U ++ "::args" ∧ w.side = .request)
      (fun w => w.bus = String.ofList U ++ "::ret" ∧ w.side = .request)
      (fun w => w.rows.length) (reqs.flatMap (·.1) ++ ans) := by
  refine paired_append (paired_flatMap _ _ fun r hr => ?_) (paired_none
    (fun w hw ha => by rw [(answers_buses hans w hw).2.1] at ha; cases ha.2)
    (fun w hw hb => by rw [(answers_buses hans w hw).2.1] at hb; cases hb.2))
  obtain ⟨⟨c, k⟩, -, hrq⟩ := mapM_ok_mem hreqs r hr
  obtain ⟨es, times⟩ := r
  obtain ⟨callee, hc, hall⟩ := requests_buses hrq
  by_cases hname : callee.name = U
  · obtain ⟨hn, hp, ⟨j, hj, hpass⟩, hres⟩ := hu c.table callee hc hname
    obtain ⟨record, frames, resSl, argSl, -, -, -, hlen, -, -, hargs, -, -, -, hes⟩ :=
      requests_args hrq hc hn hp
    simp only at hes hargs ⊢
    have hargs' : (keyedArgs env.cx c callee).isEmpty = false := by
      rw [List.isEmpty_eq_false_iff]
      refine List.ne_nil_of_mem (a := ((c.args[j]'(by omega),
        (calleeInputs env.cx.graph callee c.table)[j]), j)) ?_
      unfold keyedArgs
      rw [List.mem_filter]
      exact ⟨List.mem_zipIdx_iff_getElem?.mpr (List.getElem?_zip_eq_some.mpr
        ⟨List.getElem?_eq_getElem _, List.getElem?_eq_getElem hj⟩), by simp [hpass]⟩
    have hres' : (c.results.2 == 0) = false := by
      rw [beq_eq_false_iff_ne, ← hlen]
      exact fun h0 => hres (List.length_eq_zero_iff.mp h0)
    rw [hes, hargs', hres', Bool.false_or, Bool.false_or]
    by_cases hrows : (everyBlock h ((frames.map fun q =>
        env.frameRow (c.owner.map (· - env.base.loops)) q).map (· + record.row))).isEmpty = true
    · have hrows' : (everyBlock h ((frames.map fun q =>
          env.frameRow (c.owner.map (· - env.base.loops)) q).map
            (· + env.row (c.results.1 - env.base.nodes)))).isEmpty = true := by
        rw [List.isEmpty_iff, ← List.length_eq_zero_iff, everyBlock_length] at hrows ⊢
        simpa using hrows
      simp only [hrows, hrows', ↓reduceIte, List.append_nil]
      exact paired_none (by simp) (by simp)
    · have hrows' : ¬ (everyBlock h ((frames.map fun q =>
          env.frameRow (c.owner.map (· - env.base.loops)) q).map
            (· + env.row (c.results.1 - env.base.nodes)))).isEmpty = true := by
        rw [List.isEmpty_iff, ← List.length_eq_zero_iff, everyBlock_length] at hrows ⊢
        simpa using hrows
      simp only [hrows, hrows', Bool.false_eq_true, ↓reduceIte, List.singleton_append]
      refine paired_pair ⟨by rw [hname], rfl⟩ ⟨by rw [hname], rfl⟩ ?_ ?_ ?_
      · simp only [everyBlock_length, List.length_map]
      · rintro ⟨hb, -⟩
        simp only [hname] at hb
        exact (bus_apart (x := U) (y := U)).1 hb
      · rintro ⟨hb, -⟩
        simp only [hname] at hb
        exact (bus_apart (x := U) (y := U)).1 hb.symm
  · refine paired_none (fun w hw ha => ?_) (fun w hw hb => ?_)
    · obtain ⟨-, hbus⟩ := hall w hw
      rcases hbus with ⟨-, -, hb' | hb'⟩ | ⟨-, -, hb'⟩ | ⟨name, n, -, hm, hb'⟩
      · exact hname (suffix_inj (hb'.symm.trans ha.1))
      · exact (bus_apart (x := U) (y := callee.name)).1 (ha.1.symm.trans hb')
      · exact (bus_apart (x := U) (y := callee.name)).2.1 (ha.1.symm.trans hb')
      · exact (native_apart (y := U) hm).1 (hb'.symm.trans ha.1)
    · obtain ⟨-, hbus⟩ := hall w hw
      rcases hbus with ⟨-, -, hb' | hb'⟩ | ⟨-, -, hb'⟩ | ⟨name, n, -, hm, hb'⟩
      · exact (bus_apart (x := callee.name) (y := U)).1 (hb'.symm.trans hb.1)
      · exact hname (suffix_inj (hb'.symm.trans hb.1))
      · exact (bus_apart (x := U) (y := callee.name)).2.2 (hb.1.symm.trans hb')
      · exact (native_apart (y := U) hm).2.1 (hb'.symm.trans hb.1)

/-- `natives` accepted: every table of Π it takes is the Keccak chiplet's table at some count of
blocks, as `sameTable` holds it. -/
theorem natives_taken {g : Graph} {π : Program} {c : Certificate} {taken : List ℕ}
    (h : natives g π c = .ok taken) :
    ∀ q ∈ taken, ∃ got blocks, (π.main :: π.chiplets)[q]? = some got ∧
      sameTable q got (HekateKeccak.table blocks) = .ok () := by
  intro q hq
  unfold natives at h
  simp only at h
  obtain ⟨taken', hloop, h⟩ := bind_ok.mp h
  simp only [pure, Except.pure, Except.ok.injEq] at h
  subst h
  obtain ⟨x, -, s, s', hstep, hns, hms⟩ := forIn_added (mem := fun q (s : List ℕ) => q ∈ s)
    (by yields) hloop hq (by simp)
  split at hstep
  · rename_i p count hgt name hseat hnat
    split at hstep
    · rename_i n hn
      obtain ⟨⟨⟩, -, hstep⟩ := bind_ok.mp hstep
      obtain ⟨⟨⟩, -, hstep⟩ := bind_ok.mp hstep
      obtain ⟨inner, hin, hstep⟩ := bind_ok.mp hstep
      simp only [pure, Except.pure, Except.ok.injEq, ForInStep.yield.injEq] at hstep
      subst hstep
      obtain ⟨y, hy, t, t', hstep', hnt, hmt⟩ := forIn_added (mem := fun q (s : List ℕ) => q ∈ s)
        (by yields) hin hms hns
      obtain ⟨⟨⟩, -, hstep'⟩ := bind_ok.mp hstep'
      obtain ⟨⟨⟩, -, hstep'⟩ := bind_ok.mp hstep'
      split at hstep'
      · rename_i got hgot
        obtain ⟨⟨⟩, hsame, hstep'⟩ := bind_ok.mp hstep'
        simp only [pure, Except.pure, Except.ok.injEq, ForInStep.yield.injEq] at hstep'
        subst hstep'
        simp only [List.mem_append, List.mem_singleton] at hmt
        obtain rfl : q = p + y.2 := hmt.resolve_left hnt
        unfold nativeOf at hn
        split at hn
        · simp only [Option.some.injEq] at hn
          subst hn
          have hy' := List.mem_zipIdx_iff_getElem?.mp hy
          simp only [keccak, List.getElem?_singleton] at hy'
          split at hy'
          · simp only [Option.some.injEq] at hy'
            exact ⟨got, hgt.blocks, hgot, by rw [hy']; exact hsame⟩
          · cases hy'
        · cases hn
      · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hstep'
    · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hstep
  all_goals simp_all [throw, throwThe, MonadExceptOf.throw, bind, Except.bind, pure, Except.pure]

/-- Tables of Π that `check` runs `program` on, each
with its place, which are those no native takes. -/
def ownTables (π : Program) (taken : List ℕ) : List (Table × ℕ) :=
  (π.main :: π.chiplets).zipIdx.filter fun x => !taken.contains x.2

/-- `check`'s walk over the tables of Π no native takes, accepted. `rs` holds, in order, what
`program` gives on each table. That is its calls with their callers and times, its lanes,
and the streams passed by tape, which the next table takes. The first table takes none. -/
def Walked (g : Graph) (π : Program) (c : Certificate) (cutBound : ℕ) (taken : List ℕ)
    (rs : List (List (ℕ × ℕ × ℕ) × List Lane × List PassedStream)) : Prop :=
  rs.length = (ownTables π taken).length ∧
    ∀ a (ha : a < (ownTables π taken).length) (hr : a < rs.length), ∃ before,
      (([] : List PassedStream) :: rs.map (·.2.2))[a]? = some before ∧
      program (Context.of g) c π.numPublicInputs (ownTables π taken)[a].2
        (ownTables π taken)[a].1 before cutBound = .ok rs[a]

/-- Each table of Π no native takes passes `program` in the walk, on the streams
passed by tape that the table before it gives, with the walk's result for it. -/
theorem Walked.program {g : Graph} {π : Program} {c : Certificate} {taken : List ℕ}
    {rs : List (List (ℕ × ℕ × ℕ) × List Lane × List PassedStream)}
    (hw : Walked g π c cutBound taken rs) {p : ℕ} (hp : p < (π.main :: π.chiplets).length)
    (hnt : p ∉ taken) :
    ∃ a, ∃ (ha : a < rs.length), ∃ before,
      (([] : List PassedStream) :: rs.map (·.2.2))[a]? = some before ∧
      (ownTables π taken)[a]? = some ((π.main :: π.chiplets)[p], p) ∧
      program (Context.of g) c π.numPublicInputs p (π.main :: π.chiplets)[p] before cutBound =
        .ok rs[a] := by
  obtain ⟨hlen, hstep⟩ := hw
  have hmem : ((π.main :: π.chiplets)[p], p) ∈ ownTables π taken := by
    unfold ownTables
    rw [List.mem_filter]
    exact ⟨List.mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem hp), by simpa using hnt⟩
  obtain ⟨a, ha, hea⟩ := List.getElem_of_mem hmem
  obtain ⟨before, hb, hrun⟩ := hstep a ha (by rw [hlen]; exact ha)
  rw [hea] at hrun
  exact ⟨a, by rw [hlen]; exact ha, before, hb, by rw [List.getElem?_eq_getElem ha, hea], hrun⟩

/-- `check` accepted: G's run has its fuel and its types, C seats every table of G, the tables'
names are distinct, the main table sits first in one block, every table natives take is
the Keccak chiplet's and seats no table of G placed by C, and every table of G sits among Π's.
Every other table of Π passes `program` in one walk (`Walked`), and the walk's lanes pass
`bindings` on the streams passed by tape that it ends with, and its calls pass `ranks`. -/
theorem check_ok {g : Graph} {π : Program} {c : Certificate} (h : check g π c cutBound = .ok ()) :
    fueled g = .ok () ∧ types g = .ok () ∧ c.seats.length = g.tables.length ∧
    (∀ i j (hi : i < g.tables.length) (hj : j < g.tables.length),
      g.tables[i].name = g.tables[j].name → i = j) ∧
    ∃ taken, natives g π c = .ok taken ∧
      (∃ hgt body, c.seats.head? = some (.placed 0 ⟨0, 0, 0, 0, 0⟩ hgt body) ∧ hgt.blocks = 1) ∧
      (∀ s ∈ c.seats, ∀ q o hgt b, s = .placed q o hgt b → q ∉ taken ∧
        q < π.chiplets.length + 1) ∧
      ∃ rs passed, Walked g π c cutBound taken rs ∧
        (([] : List PassedStream) :: rs.map (·.2.2)).getLast? = some passed ∧
        bindings (Context.of g) passed (rs.flatMap (·.2.1)) = .ok () ∧
        ranks (Context.of g) c (rs.flatMap (·.1)) = .ok () := by
  unfold check at h
  simp only at h
  obtain ⟨⟨⟩, hfuel, h⟩ := bind_ok.mp h
  obtain ⟨⟨⟩, -, h⟩ := bind_ok.mp h
  obtain ⟨⟨⟩, htypes, h⟩ := bind_ok.mp h
  obtain ⟨⟨⟩, hseats, h⟩ := bind_ok.mp h
  obtain ⟨⟨⟩, hnames, h⟩ := bind_ok.mp h
  obtain ⟨taken, hnat, h⟩ := bind_ok.mp h
  rw [require_ok, beq_iff_eq] at hseats
  have hdistinct : ∀ i j (hi : i < g.tables.length) (hj : j < g.tables.length),
      g.tables[i].name = g.tables[j].name → i = j := by
    have hone : ∀ i j (hi : i < g.tables.length) (hj : j < g.tables.length), i < j →
        g.tables[i].name ≠ g.tables[j].name := by
      intro i j hi hj hij heq
      have hx := forIn_each (by yields) hnames (g.tables[j], j)
        (List.mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem hj))
      obtain ⟨⟨⟩, hreq, -⟩ := bind_ok.mp hx
      rw [require_ok, Bool.not_eq_true', List.any_eq_false] at hreq
      exact hreq g.tables[i] (List.mem_iff_getElem.mpr ⟨i, by simp; omega, by simp⟩)
        (by simp [heq])
    intro i j hi hj heq
    rcases Nat.lt_trichotomy i j with hlt | rfl | hgt
    · exact absurd heq (hone i j hi hj hlt)
    · rfl
    · exact absurd heq.symm (hone j i hj hi hgt)
  refine ⟨hfuel, htypes, hseats, hdistinct, taken, hnat, ?_⟩
  split at h
  · rename_i hgt body hhead
    obtain ⟨⟨⟩, hblocks, h⟩ := bind_ok.mp h
    obtain ⟨⟨⟩, hplaced, h⟩ := bind_ok.mp h
    obtain ⟨⟨runs, lanes, passed⟩, hprog, h⟩ := bind_ok.mp h
    simp only at h
    obtain ⟨⟨⟩, hbind, hrest⟩ := bind_ok.mp h
    obtain ⟨⟨⟩, hranks, hsits⟩ := bind_ok.mp hrest
    rw [require_ok, beq_iff_eq] at hblocks
    rw [require_ok, List.all_eq_true] at hsits
    have hkept : forIn (ownTables π taken)
        (([], [], []) : List (ℕ × ℕ × ℕ) × List Lane × List PassedStream)
        (fun (x : Table × ℕ) s =>
          program (Context.of g) c π.numPublicInputs x.2 x.1 s.2.2 cutBound >>= fun r =>
            pure (.yield (s.1 ++ r.1, s.2.1 ++ r.2.1, r.2.2))) =
        .ok (runs, lanes, passed) := by
      unfold ownTables
      rw [← forIn_filter (fun x s => rfl)]
      exact hprog
    obtain ⟨rs, hlen, hruns, hlanes, hlast, hstep⟩ := forIn_thread
      (f := fun (x : Table × ℕ) P =>
        program (Context.of g) c π.numPublicInputs x.2 x.1 P cutBound)
      (g := fun (_ : Table × ℕ) (ran : List (ℕ × ℕ × ℕ)) => ran)
      (fun x s => rfl) _ [] [] [] _ hkept
    simp only [List.nil_append] at hruns hlanes
    have hsnd : ((ownTables π taken).zip rs).flatMap (fun xr => xr.2.1) = rs.flatMap (·.1) := by
      have h2 := List.flatMap_map Prod.snd
        (fun r : List (ℕ × ℕ × ℕ) × List Lane × List PassedStream => r.1)
        ((ownTables π taken).zip rs)
      rw [List.map_snd_zip (by omega)] at h2
      exact h2.symm
    rw [hsnd] at hruns
    subst hruns hlanes
    refine ⟨⟨hgt, body, hhead, hblocks⟩, fun s hs q o hgt' b hsq => ⟨?_, ?_⟩, rs, passed,
      ⟨hlen, hstep⟩, hlast, hbind, hranks⟩
    · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hs
      have hx := forIn_each (by yields) hplaced (c.seats[i], i)
        (List.mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem hi))
      simp only [hsq] at hx
      obtain ⟨⟨⟩, hreq, -⟩ := bind_ok.mp hx
      rw [require_ok] at hreq
      simpa using hreq
    · have := hsits q (List.mem_filterMap.mpr ⟨s, hs, by simp [hsq]⟩)
      simpa using this
  · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h

/-- Endpoints of a seat where its table holds them. From the seat's offsets on
come the endpoints it wants, the `k`-th held by `endpoint`, then one for each
of its lanes, held by `bindDemand`, and the seat's endpoints end there. -/
theorem seat_endpoint {env : Env} {fixed : List FixedRead}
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
      next.endpoints - o.endpoints = (reqs.flatMap (·.1) ++ ans).length + lanes.length ∧
      (∀ k (hk : k < (reqs.flatMap (·.1) ++ ans).length), ∃ he : o.endpoints + k < t.buses.length,
        endpoint env.index t o next n (reqs.flatMap (·.1) ++ ans)[k]
          (t.buses[o.endpoints + k]).1 (t.buses[o.endpoints + k]).2 = .ok ()) ∧
      ∀ m (hm : m < lanes.length),
        ∃ he : o.endpoints + ((reqs.flatMap (·.1) ++ ans).length + m) < t.buses.length,
          bindDemand env t o next n b lanes[m]
            (t.buses[o.endpoints + ((reqs.flatMap (·.1) ++ ans).length + m)]).1
            (t.buses[o.endpoints + ((reqs.flatMap (·.1) ++ ans).length + m)]).2 cutBound =
            .ok () := by
  obtain ⟨reqs, ans, hreqs, hans, -, hnext, hheld, hend, hlane⟩ :=
    buses_ok hb hcx hcl hlen hix hord hadm
  refine ⟨reqs, ans, hreqs, hans, hnext, fun k hk => ?_, fun m hm => ?_⟩
  · have hk' : k < ((t.buses.drop o.endpoints).take (next.endpoints - o.endpoints)).length := by
      rw [hheld]
      omega
    have hlt : o.endpoints + k < t.buses.length := by
      simp only [List.length_take, List.length_drop] at hk'
      omega
    refine ⟨hlt, ?_⟩
    have := hend k hk hk'
    simp only [List.getElem_take, List.getElem_drop] at this
    exact this
  · have hm' : (reqs.flatMap (·.1) ++ ans).length + m <
        ((t.buses.drop o.endpoints).take (next.endpoints - o.endpoints)).length := by
      rw [hheld]
      omega
    have hlt : o.endpoints + ((reqs.flatMap (·.1) ++ ans).length + m) < t.buses.length := by
      simp only [List.length_take, List.length_drop] at hm'
      omega
    refine ⟨hlt, ?_⟩
    have := hlane m hm hm'
    simp only [List.getElem_take, List.getElem_drop] at this
    exact this

/-- Table that `program` accepts carries the requests on the `args` and
`ret` buses of a table that answers by `args`, with an input no call passes
by tape and with results, in pairs, at any height its shapes are read at. -/
theorem table_paired {cx : Context} (hcx : cx = Context.of cx.graph) {c : Certificate}
    {declared q : ℕ} {t : Table} {passed : List PassedStream}
    {out : List (ℕ × ℕ × ℕ) × List Lane × List PassedStream}
    (hprog : program cx c declared q t passed cutBound = .ok out) (n : ℕ)
    {U : List Char}
    (hu : ∀ idx T, cx.graph.tables[idx]? = some T → T.name = U →
      T.native = none ∧ T.protocol = .args ∧
        (∃ j < (calleeInputs cx.graph T idx).length, cx.passes idx j = false) ∧
        T.results ≠ []) :
    Paired (fun x : String × BusSpec => x.1 = String.ofList U ++ "::args" ∧
        x.2.rankSide = some .request)
      (fun x : String × BusSpec => x.1 = String.ofList U ++ "::ret" ∧
        x.2.rankSide = some .request)
      (fun x : String × BusSpec => (emitRows n (x.2.selector.bind t.pin)).length) t.buses := by
  obtain ⟨_, _, _, rs, hrl, -, -, -, hseats⟩ := program_tiles hprog
  have hseat : ∀ e (he : e < t.buses.length), (t.buses[e]).1 ≠ tapeBus cx →
      ∃ (i : ℕ) (hi : i < (seated cx.graph c q).length)
      (k : ℕ) (reqs : List (List Wanted × ℕ)) (ans : List Wanted),
      e = ((seated cx.graph c q)[i]).offsets.endpoints + k ∧
        Paired (fun w : Wanted => w.bus = String.ofList U ++ "::args" ∧ w.side = .request)
          (fun w : Wanted => w.bus = String.ofList U ++ "::ret" ∧ w.side = .request)
          (fun w : Wanted => w.rows.length) (reqs.flatMap (·.1) ++ ans) ∧
        ∃ hk : k < (reqs.flatMap (·.1) ++ ans).length,
        (∀ k' (hk' : k' < (reqs.flatMap (·.1) ++ ans).length),
          ∃ (he' : ((seated cx.graph c q)[i]).offsets.endpoints + k' < t.buses.length) (nc : ℕ),
            endpoint (seated cx.graph c q)[i].index t ((seated cx.graph c q)[i]).offsets
              (seatEnd cx c q t i) nc (reqs.flatMap (·.1) ++ ans)[k']
              (t.buses[((seated cx.graph c q)[i]).offsets.endpoints + k']).1
              (t.buses[((seated cx.graph c q)[i]).offsets.endpoints + k']).2 = .ok ()) := by
    intro e he hne
    obtain ⟨i, hi, hlo, hhi⟩ := seat_cover hprog he
    obtain ⟨before, -, hc⟩ := hseats i hi (by rw [hrl]; exact hi)
    obtain ⟨_, -, -, -, -, hrec, -, -, -, -, nc, _, cl, opens, -, -, hadm, hord, hlcs, -, -, -,
      -, -, -, -, -, hbus, -⟩ := checkSeat_ok hc
    obtain ⟨reqs, ans, hreqs, hans, hnext, hall, hlane⟩ :=
      seat_endpoint hbus hcx hlcs (records_loops hrec) rfl hord hadm
    have hpaired := wanted_paired hreqs hans (U := U) (fun idx T hT hname => hu idx T hT hname)
    have hk : e - ((seated cx.graph c q)[i]).offsets.endpoints <
        (reqs.flatMap (·.1) ++ ans).length := by
      by_contra hge
      rw [Nat.not_lt] at hge
      obtain ⟨he', hbd⟩ := hlane (e - ((seated cx.graph c q)[i]).offsets.endpoints -
        (reqs.flatMap (·.1) ++ ans).length) (by omega)
      have hsum : ((seated cx.graph c q)[i]).offsets.endpoints +
          ((reqs.flatMap (·.1) ++ ans).length +
            (e - ((seated cx.graph c q)[i]).offsets.endpoints -
              (reqs.flatMap (·.1) ++ ans).length)) = e := by omega
      simp only [hsum] at hbd
      exact hne (bindDemand_ok hbd).1
    refine ⟨i, hi, e - ((seated cx.graph c q)[i]).offsets.endpoints, reqs, ans, by omega,
      hpaired, hk, fun k' hk' => ?_⟩
    obtain ⟨he', hend⟩ := hall k' hk'
    exact ⟨he', nc, hend⟩
  refine ⟨fun e he ha => ?_, fun e he hb => ?_⟩
  · have hne : (t.buses[e]).1 ≠ tapeBus cx := by
      rw [ha.1]
      exact fun h => (tape_apart (cx := cx) (y := U)).1 h.symm
    obtain ⟨i, hi, k, reqs, ans, rfl, hpaired, hk, hall⟩ := hseat e he hne
    obtain ⟨he₀, nc, hend₀⟩ := hall k hk
    obtain ⟨hbus₀, -, -, -, hside₀, c₀, shape₀, hsel₀, -, -, hpin₀, hbd₀, -, hrows₀⟩ :=
      endpoint_ok hend₀
    obtain ⟨hk1, hb1, he1⟩ := hpaired.1 k hk ⟨by rw [← hbus₀]; exact ha.1, by
      rw [ha.2] at hside₀; exact (Option.some.inj hside₀).symm⟩
    obtain ⟨he₁, nc₁, hend₁⟩ := hall (k + 1) hk1
    obtain ⟨hbus₁, -, -, -, hside₁, c₁, shape₁, hsel₁, -, -, hpin₁, hbd₁, -, hrows₁⟩ :=
      endpoint_ok hend₁
    refine ⟨by omega, ⟨?_, ?_⟩, ?_⟩
    · simp only [← Nat.add_assoc] at hbus₁ ⊢
      rw [hbus₁]
      exact hb1.1
    · simp only [← Nat.add_assoc] at hside₁ ⊢
      rw [hside₁, hb1.2]
    · simp only [← Nat.add_assoc] at hsel₁ ⊢
      rw [hsel₀, hsel₁, Option.bind_some, Option.bind_some, hpin₀, hpin₁,
        emitRows_bounded hbd₀ n nc, emitRows_bounded hbd₁ n nc₁, hrows₀, hrows₁]
      exact he1
  · have hne : (t.buses[e]).1 ≠ tapeBus cx := by
      rw [hb.1]
      exact fun h => (tape_apart (cx := cx) (y := U)).2.1 h.symm
    obtain ⟨i, hi, k, reqs, ans, rfl, hpaired, hk, hall⟩ := hseat e he hne
    obtain ⟨he₀, nc, hend₀⟩ := hall k hk
    obtain ⟨hbus₀, -, -, -, hside₀, -⟩ := endpoint_ok hend₀
    obtain ⟨k', rfl, hk', ha'⟩ := hpaired.2 k hk ⟨by rw [← hbus₀]; exact hb.1, by
      rw [hb.2] at hside₀; exact (Option.some.inj hside₀).symm⟩
    obtain ⟨he', nc', hend'⟩ := hall k' hk'
    obtain ⟨hbus', -, -, -, hside', -⟩ := endpoint_ok hend'
    refine ⟨((seated cx.graph c q)[i]).offsets.endpoints + k', by omega, he', ?_, ?_⟩
    · rw [hbus']
      exact ha'.1
    · rw [hside', ha'.2]

/-- On a program `check` accepts, at any heights, the requests on
the `args` and `ret` buses of a table that answers by `args`, with
an input no call passes by tape and with results, come in pairs. -/
theorem placed_paired {g : Graph} {π : Program} {c : Certificate}
    (hcheck : check g π c cutBound = .ok ()) (h : Heights) {U : List Char}
    (hu : ∀ idx T, g.tables[idx]? = some T → T.name = U →
      T.native = none ∧ T.protocol = .args ∧
        (∃ j < (calleeInputs g T idx).length, (Context.of g).passes idx j = false) ∧
        T.results ≠ []) :
    Paired (fun p : Placed => p.busId = String.ofList U ++ "::args" ∧
        p.spec.rankSide = some .request)
      (fun p : Placed => p.busId = String.ofList U ++ "::ret" ∧ p.spec.rankSide = some .request)
      (fun p : Placed => p.emits) (π.placed h) := by
  obtain ⟨-, -, -, -, taken, hnat, -, -, rs, -, hw, -, -, -⟩ := check_ok hcheck
  rw [placed_eq]
  refine paired_flatMap _ _ fun x hx => ?_
  obtain ⟨q, hq, rfl⟩ := List.getElem_of_mem hx
  obtain ⟨h1, h2, he⟩ := tableList_getElem π h hq
  rw [he]
  unfold tableEndpoints
  apply paired_map
  by_cases ht : q ∈ taken
  · obtain ⟨got, blocks, hgot, hsame⟩ := natives_taken hnat q ht
    rw [List.getElem?_eq_getElem h1, Option.some.injEq] at hgot
    subst hgot
    obtain ⟨-, -, -, -, -, hbuses, -⟩ := sameTable_ok hsame
    simp only
    rw [hbuses]
    have hk : HekateKeccak.busId = keccak.bus := rfl
    have hnk : nativeOf "heka_std::keccak::F1600".toList = some keccak := by
      simp [nativeOf]
    refine paired_none (fun y hy ha => ?_) (fun y hy hb => ?_)
    · simp only [HekateKeccak.table, List.mem_singleton] at hy
      subst hy
      exact (native_apart (y := U) hnk).1 (hk ▸ ha.1)
    · simp only [HekateKeccak.table, List.mem_singleton] at hy
      subst hy
      exact (native_apart (y := U) hnk).2.1 (hk ▸ hb.1)
  · obtain ⟨a, ha, before, -, -, hrun⟩ := hw.program h1 ht
    exact table_paired rfl hrun _ (fun idx T hT hname => hu idx T hT hname)

theorem filterMap_index_nodup {α : Type} (f : α × ℕ → Option Seated)
    (hf : ∀ x y, f x = some y → y.index = x.2) :
    ∀ (L : List (α × ℕ)), (L.map (·.2)).Nodup → ((L.filterMap f).map (·.index)).Nodup
  | [], _ => by simp
  | x :: L, hnd => by
    rw [List.map_cons, List.nodup_cons] at hnd
    have ih := filterMap_index_nodup f hf L hnd.2
    rw [List.filterMap_cons]
    cases hx : f x with
    | none => exact ih
    | some y =>
      rw [List.map_cons, List.nodup_cons]
      refine ⟨fun hy => ?_, ih⟩
      obtain ⟨z, hz, hzy⟩ := List.mem_map.mp hy
      obtain ⟨w, hw, hwz⟩ := List.mem_filterMap.mp hz
      have h1 := hf x y hx
      have h2 := hf w z hwz
      apply hnd.1
      rw [← h1, ← hzy, h2]
      exact List.mem_map_of_mem hw

/-- A table of G sits once among the tables `seated` lists. -/
theorem seated_unique {g : Graph} {c : Certificate} {q : ℕ} {i i' : ℕ}
    (hi : i < (seated g c q).length) (hi' : i' < (seated g c q).length)
    (h : ((seated g c q)[i]).index = ((seated g c q)[i']).index) : i = i' := by
  have hnd : ((seated g c q).map (·.index)).Nodup := by
    unfold seated
    rw [List.Perm.nodup_iff ((List.mergeSort_perm _ _).map _)]
    refine filterMap_index_nodup _ (fun x y hxy => ?_) _ ?_
    · obtain ⟨⟨t, seat⟩, k⟩ := x
      cases seat with
      | placed q' o h b =>
        simp only at hxy
        split at hxy
        · simp only [Option.some.injEq] at hxy
          rw [← hxy]
        · cases hxy
      | native _ _ _ => cases hxy
      | unplaced => cases hxy
    · rw [List.zipIdx_map_snd]
      exact List.nodup_range'
  have hi2 : i < ((seated g c q).map (·.index)).length := by simpa using hi
  have hi2' : i' < ((seated g c q).map (·.index)).length := by simpa using hi'
  exact (List.Nodup.getElem_inj_iff hnd (hi := hi2) (hj := hi2')).mp
    (by simp only [List.getElem_map]; exact h)

/-- Endpoint `e` of Π's table inside a seat `checkSeat` accepts, with the seat's pass
classes and what its buses hold. The endpoint is one the seat wants, held by `endpoint`,
or past those the endpoint of one of the seat's lanes, held by `bindDemand`. -/
theorem seat_source {cx : Context} (hcx : cx = Context.of cx.graph) {declared p : ℕ} {t : Table}
    {ar : Arena} {s : Seated} {next : Certificate.Offsets} {passed found : List PassedStream}
    {calls : List (ℕ × ℕ)} {lanes : List Lane}
    (hc : checkSeat cx declared p t ar s next passed cutBound = .ok (calls, lanes, found))
    {e : ℕ} (hlo : s.offsets.endpoints ≤ e) (hhi : e < next.endpoints) :
    ∃ (links : List ℕ) (nc : ℕ) (lcs : Array LoopClasses) (opens : List ℕ)
      (reqs : List (List Wanted × ℕ)) (ans : List Wanted),
      linkColumns s.index t s.offsets next s.body.binds.length = .ok links ∧
      numVars s.height.height = some nc ∧
      passClasses cx s.index s.table (base cx.graph s.index) s.body (seatReads cx t s links nc)
        cutBound = .ok lcs ∧
      s.body.loops.length = s.table.loops.length ∧
      pairOpened (seatEnv cx s lcs) = .ok opens ∧
      buses (seatEnv cx s lcs) t s.offsets next nc s.height s.body opens lanes cutBound =
        .ok calls ∧
      (seatEnv cx s lcs).table.calls.zipIdx.mapM (fun x =>
        requests (seatEnv cx s lcs) s.body s.offsets s.height x.1
          ((seatEnv cx s lcs).base.calls + x.2)) = .ok reqs ∧
      answers (seatEnv cx s lcs) s.body s.offsets s.height opens = .ok ans ∧
      ∃ he : e < t.buses.length,
        (∃ hk : e - s.offsets.endpoints < (reqs.flatMap (·.1) ++ ans).length,
          endpoint s.index t s.offsets next nc
            (reqs.flatMap (·.1) ++ ans)[e - s.offsets.endpoints] (t.buses[e]).1
            (t.buses[e]).2 = .ok ()) ∨
        ∃ m, ∃ hm : m < lanes.length,
          e = s.offsets.endpoints + ((reqs.flatMap (·.1) ++ ans).length + m) ∧
          bindDemand (seatEnv cx s lcs) t s.offsets next nc s.body lanes[m] (t.buses[e]).1
            (t.buses[e]).2 cutBound = .ok () := by
  obtain ⟨links, hlinks, -, -, -, hrec, -, -, -, -, nc, lcs, cl, opens, hnv, -, hadm, hord, hlcs,
    -, -, -, -, -, -, hpo, -, hbus, -⟩ := checkSeat_ok hc
  obtain ⟨reqs, ans, hreqs, hans, hlen, hall, hlane⟩ :=
    seat_endpoint hbus hcx hlcs (records_loops hrec) rfl hord hadm
  refine ⟨links, nc, lcs, opens, reqs, ans, hlinks, hnv, hlcs, records_loops hrec, hpo, hbus,
    hreqs, hans, ?_⟩
  by_cases hk : e - s.offsets.endpoints < (reqs.flatMap (·.1) ++ ans).length
  · obtain ⟨he', hend⟩ := hall _ hk
    have hsum : s.offsets.endpoints + (e - s.offsets.endpoints) = e := by omega
    refine ⟨by omega, Or.inl ⟨hk, ?_⟩⟩
    simp only [hsum] at hend
    exact hend
  · have hm : e - s.offsets.endpoints - (reqs.flatMap (·.1) ++ ans).length < lanes.length := by
      omega
    obtain ⟨he', hbd⟩ := hlane _ hm
    have hsum : s.offsets.endpoints + ((reqs.flatMap (·.1) ++ ans).length +
        (e - s.offsets.endpoints - (reqs.flatMap (·.1) ++ ans).length)) = e := by omega
    refine ⟨by omega, Or.inr ⟨_, hm, by omega, ?_⟩⟩
    simp only [hsum] at hbd
    exact hbd

/-- Where an endpoint of a program `check` accepts comes from, off the native's bus. It
lies in the seat C places in the endpoint's table of Π, `k` endpoints past the seat's
offsets, and is one the seat wants, held by `endpoint` at C's height on the seat's
pass classes, or past those the endpoint of a lane of the seat, held by `bindDemand`. -/
theorem endpoint_source {g : Graph} {π : Program} {c : Certificate}
    (hcheck : check g π c cutBound = .ok ()) (h : Heights) {j : ℕ} (hj : j < (π.placed h).length)
    (hnn : (π.placed h)[j].busId ≠ HekateKeccak.busId) :
    ∃ q e, ∃ (hq : q < (tableList π h).length) (he : e < (tableList π h)[q].1.1.buses.length),
      j = blockStart (tableList π h) tableEndpoints q + e ∧
      (π.placed h)[j] = ⟨(tableList π h)[q].1.1, q, (tableList π h)[q].1.2,
        ((tableList π h)[q].1.1.buses[e]).1, ((tableList π h)[q].1.1.buses[e]).2⟩ ∧
      ∃ (i : ℕ) (hi : i < (seated g c q).length) (k nc : ℕ)
        (lcs : Array LoopClasses) (opens : List ℕ) (lanes : List Lane) (calls : List (ℕ × ℕ))
        (reqs : List (List Wanted × ℕ)) (ans : List Wanted),
        e = ((seated g c q)[i]).offsets.endpoints + k ∧
        numVars ((seated g c q)[i]).height.height = some nc ∧
        SeatClasses (Context.of g) c π cutBound q i (seated g c q)[i] lcs ∧
        pairOpened (seatEnv (Context.of g) (seated g c q)[i] lcs) = .ok opens ∧
        buses (seatEnv (Context.of g) (seated g c q)[i] lcs) (tableList π h)[q].1.1
          ((seated g c q)[i]).offsets (seatEnd (Context.of g) c q (tableList π h)[q].1.1 i) nc
          ((seated g c q)[i]).height ((seated g c q)[i]).body opens lanes cutBound = .ok calls ∧
        (seatEnv (Context.of g) (seated g c q)[i] lcs).table.calls.zipIdx.mapM (fun x =>
          requests (seatEnv (Context.of g) (seated g c q)[i] lcs) ((seated g c q)[i]).body
            ((seated g c q)[i]).offsets ((seated g c q)[i]).height x.1
            ((seatEnv (Context.of g) (seated g c q)[i] lcs).base.calls + x.2)) = .ok reqs ∧
        answers (seatEnv (Context.of g) (seated g c q)[i] lcs) ((seated g c q)[i]).body
          ((seated g c q)[i]).offsets ((seated g c q)[i]).height opens = .ok ans ∧
        ((∃ hk : k < (reqs.flatMap (·.1) ++ ans).length,
          endpoint ((seated g c q)[i]).index (tableList π h)[q].1.1 ((seated g c q)[i]).offsets
            (seatEnd (Context.of g) c q (tableList π h)[q].1.1 i) nc
            (reqs.flatMap (·.1) ++ ans)[k] ((tableList π h)[q].1.1.buses[e]).1
            ((tableList π h)[q].1.1.buses[e]).2 = .ok ()) ∨
        ∃ m, ∃ hm : m < lanes.length, k = (reqs.flatMap (·.1) ++ ans).length + m ∧
          bindDemand (seatEnv (Context.of g) (seated g c q)[i] lcs) (tableList π h)[q].1.1
            ((seated g c q)[i]).offsets (seatEnd (Context.of g) c q (tableList π h)[q].1.1 i) nc
            ((seated g c q)[i]).body lanes[m] ((tableList π h)[q].1.1.buses[e]).1
            ((tableList π h)[q].1.1.buses[e]).2 cutBound = .ok ()) := by
  obtain ⟨-, -, -, -, taken, hnat, -, -, rs, -, hw, -, -, -⟩ := check_ok hcheck
  obtain ⟨q, e, hq, he, rfl, hpj⟩ := placed_index π h hj
  obtain ⟨h1, h2, htl⟩ := tableList_getElem π h hq
  refine ⟨q, e, hq, he, rfl, hpj, ?_⟩
  have hnt : q ∉ taken := by
    intro ht
    obtain ⟨got, blocks, hgot, hsame⟩ := natives_taken hnat q ht
    obtain ⟨-, -, -, -, -, hbuses, -⟩ := sameTable_ok hsame
    apply hnn
    rw [hpj]
    simp only
    have : (tableList π h)[q].1.1 = got := by
      rw [htl]
      exact Option.some.inj ((List.getElem?_eq_getElem h1).symm.trans hgot)
    have hbe : ((tableList π h)[q].1.1.buses[e]) ∈ (HekateKeccak.table blocks).buses := by
      rw [← hbuses, ← this]
      exact List.getElem_mem he
    simp only [HekateKeccak.table, List.mem_singleton] at hbe
    rw [hbe]
  obtain ⟨a, ha, before, -, -, hrun⟩ := hw.program h1 hnt
  have hrun' : program (Context.of g) c π.numPublicInputs q (tableList π h)[q].1.1 before
      cutBound = .ok rs[a] := by
    rw [htl]
    exact hrun
  obtain ⟨_, _, _, rsq, hrl, -, -, -, hseats⟩ := program_tiles hrun'
  obtain ⟨i, hi, hlo, hhi⟩ := seat_cover hrun' he
  obtain ⟨seen, -, hc⟩ := hseats i hi (by rw [hrl]; exact hi)
  obtain ⟨links, nc, lcs, opens, reqs, ans, hlinks, hnv, hlcs, hloops, hpo, hbus, hreqs, hans,
    _, hsrc⟩ := seat_source rfl hc hlo hhi
  have hcg : (Context.of g).graph = g := rfl
  simp only [hcg] at hi hlo hhi hreqs hans hbus hnv hpo hsrc hlinks hlcs hloops
  refine ⟨i, hi, e - ((seated g c q)[i]).offsets.endpoints, nc, lcs, opens, _, _, reqs,
    ans, by omega, hnv,
    ⟨_, nc, links, by rw [htl]; exact List.getElem?_eq_getElem h1, hnv, hlinks, hlcs, hloops⟩,
    hpo, hbus, hreqs, hans, ?_⟩
  rcases hsrc with ⟨hk, hend⟩ | ⟨m, hm, hem, hbd⟩
  · exact Or.inl ⟨hk, hend⟩
  · exact Or.inr ⟨m, hm, by omega, hbd⟩

/-- A table's answers name each of its buses once at most. -/
theorem answers_nodup {env : Env} {b : Certificate.Body} {o : Certificate.Offsets}
    {h : Certificate.Height} {opens : List ℕ} {ans : List Wanted}
    (hr : answers env b o h opens = .ok ans) : (ans.map (·.bus)).Nodup := by
  by_cases h0 : env.index = 0
  · unfold answers at hr
    obtain ⟨ends, hends, hr⟩ := bind_ok.mp hr
    unfold answerEnds at hends
    simp only [h0, beq_self_eq_true, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at hends hr
    subst hends hr
    simp
  · cases hp : env.table.protocol with
    | args =>
      obtain ⟨takenSl, givenSl, -, -, -, hans⟩ := answers_args hr h0 hp
      subst hans
      have hne := (bus_apart (x := env.table.name) (y := env.table.name)).1
      have hsub : ∀ (cnd : Bool) (w : Wanted),
          ((if cnd = true then [] else [w]).map (·.bus)).Sublist [w.bus] := by
        intro cnd w
        split <;> simp
      rw [List.map_append]
      refine List.Nodup.sublist (List.Sublist.append (hsub _ _) (hsub _ _)) ?_
      simp [hne]
    | pair =>
      rcases answers_pair hr h0 hp with ⟨-, rfl⟩ |
        ⟨m, rest, l, L, exit, fr, closing, slotsL, -, -, -, -, -, -, -, rfl⟩ <;> simp

/-- On a program `check` accepts, a response on a table's `args`, `ret` or `pair` bus is an
answer of the table's seat: its place, the seat C gives the table there, and the answer among
the seat's endpoints, held by `endpoint`. -/
theorem answer_source {g : Graph} {π : Program} {c : Certificate}
    (hcheck : check g π c cutBound = .ok ()) (h : Heights) {U : List Char} {sfx : String}
    (hsfx : sfx = "::args" ∨ sfx = "::ret" ∨ sfx = "::pair")
    {j : ℕ} (hj : j < (π.placed h).length)
    (hb : (π.placed h)[j].busId = String.ofList U ++ sfx)
    (hs : (π.placed h)[j].spec.rankSide = some .response) :
    ∃ q e, ∃ (hq : q < (tableList π h).length) (he : e < (tableList π h)[q].1.1.buses.length),
      j = blockStart (tableList π h) tableEndpoints q + e ∧
      (π.placed h)[j] = ⟨(tableList π h)[q].1.1, q, (tableList π h)[q].1.2,
        ((tableList π h)[q].1.1.buses[e]).1, ((tableList π h)[q].1.1.buses[e]).2⟩ ∧
      ∃ (i : ℕ) (hi : i < (seated g c q).length) (k nc : ℕ)
        (lcs : Array LoopClasses) (opens : List ℕ) (reqs : List (List Wanted × ℕ))
        (ans : List Wanted),
        e = ((seated g c q)[i]).offsets.endpoints + k ∧
        (seated g c q)[i].table.name = U ∧
        numVars ((seated g c q)[i]).height.height = some nc ∧
        SeatClasses (Context.of g) c π cutBound q i (seated g c q)[i] lcs ∧
        pairOpened (seatEnv (Context.of g) (seated g c q)[i] lcs) = .ok opens ∧
        (seatEnv (Context.of g) (seated g c q)[i] lcs).table.calls.zipIdx.mapM (fun x =>
          requests (seatEnv (Context.of g) (seated g c q)[i] lcs) ((seated g c q)[i]).body
            ((seated g c q)[i]).offsets ((seated g c q)[i]).height x.1
            ((seatEnv (Context.of g) (seated g c q)[i] lcs).base.calls + x.2)) = .ok reqs ∧
        answers (seatEnv (Context.of g) (seated g c q)[i] lcs) ((seated g c q)[i]).body
          ((seated g c q)[i]).offsets ((seated g c q)[i]).height opens = .ok ans ∧
        (reqs.flatMap (·.1)).length ≤ k ∧
        ∃ hk : k - (reqs.flatMap (·.1)).length < ans.length,
          ans[k - (reqs.flatMap (·.1)).length].bus = String.ofList U ++ sfx ∧
          endpoint ((seated g c q)[i]).index (tableList π h)[q].1.1 ((seated g c q)[i]).offsets
            (seatEnd (Context.of g) c q (tableList π h)[q].1.1 i) nc
            ans[k - (reqs.flatMap (·.1)).length] ((tableList π h)[q].1.1.buses[e]).1
            ((tableList π h)[q].1.1.buses[e]).2 = .ok () := by
  have hnk : nativeOf "heka_std::keccak::F1600".toList = some keccak := by simp [nativeOf]
  have hkb : HekateKeccak.busId = keccak.bus := rfl
  have hnn : (π.placed h)[j].busId ≠ HekateKeccak.busId := by
    intro hk
    rw [hb, hkb] at hk
    obtain ⟨h1, h2, h3⟩ := native_apart (y := U) hnk
    rcases hsfx with rfl | rfl | rfl
    · exact h1 hk.symm
    · exact h2 hk.symm
    · exact h3 hk.symm
  obtain ⟨q, e, hq, he, rfl, hpj, i, hi, k, nc, lcs, opens, lanes, calls, reqs, ans, hek, hnv,
    hsc, hpo, hbus, hreqs, hans, hsrc⟩ := endpoint_source hcheck h hj hnn
  have hbj := hb
  have hsj := hs
  rw [hpj] at hbj hsj
  simp only at hbj hsj
  obtain ⟨hk, hend⟩ | ⟨m, hm, -, hbd⟩ := hsrc
  swap
  · have htb := (bindDemand_ok hbd).1.symm.trans hbj
    obtain ⟨t1, t2, t3, -⟩ := tape_apart (cx := Context.of g) (y := U)
    rcases hsfx with rfl | rfl | rfl
    · exact absurd htb t1
    · exact absurd htb t2
    · exact absurd htb t3
  obtain ⟨hxb, -, -, -, hxs, -⟩ := endpoint_ok hend
  rw [hxb] at hbj
  rw [hxs, Option.some.injEq] at hsj
  have hge : (reqs.flatMap (·.1)).length ≤ k := by
    by_contra hlt
    rw [Nat.not_le] at hlt
    rw [List.getElem_append_left hlt] at hsj
    obtain ⟨r, hr, hwr⟩ := List.mem_flatMap.mp (List.getElem_mem hlt)
    obtain ⟨x, -, hrq⟩ := mapM_ok_mem hreqs r hr
    obtain ⟨callee, -, hall⟩ := requests_buses hrq
    rw [(hall _ hwr).1] at hsj
    cases hsj
  have hk' : k - (reqs.flatMap (·.1)).length < ans.length := by
    rw [List.length_append] at hk
    omega
  rw [List.getElem_append_right hge] at hbj hsj hend
  obtain ⟨-, -, hname⟩ := answers_buses hans _ (List.getElem_mem hk')
  have htn : (seated g c q)[i].table.name = U := by
    have hb2 := hbj.symm
    rcases hname with hn | hn | hn <;> rw [hn] at hb2 <;> rcases hsfx with rfl | rfl | rfl
    all_goals first
      | exact (suffix_inj hb2).symm
      | exact absurd hb2 (bus_apart (x := U) (y := _)).1
      | exact absurd hb2 (bus_apart (x := U) (y := _)).2.1
      | exact absurd hb2 (bus_apart (x := U) (y := _)).2.2
      | exact absurd hb2.symm (bus_apart (x := _) (y := U)).1
      | exact absurd hb2.symm (bus_apart (x := _) (y := U)).2.1
      | exact absurd hb2.symm (bus_apart (x := _) (y := U)).2.2
  exact ⟨q, e, hq, he, rfl, hpj, i, hi, k, nc, lcs, opens, reqs, ans, hek, htn, hnv, hsc, hpo,
    hreqs, hans, hge, hk', hbj, hend⟩

/-- On a program `check` accepts, a response on a table's `args`, `ret` or `pair` bus stands at
one place: the table's own answer. -/
theorem answer_unique {g : Graph} {π : Program} {c : Certificate}
    (hcheck : check g π c cutBound = .ok ()) (h : Heights) {U : List Char} {sfx : String}
    (hsfx : sfx = "::args" ∨ sfx = "::ret" ∨ sfx = "::pair")
    {j j' : ℕ} (hj : j < (π.placed h).length) (hj' : j' < (π.placed h).length)
    (hb : (π.placed h)[j].busId = String.ofList U ++ sfx)
    (hb' : (π.placed h)[j'].busId = String.ofList U ++ sfx)
    (hs : (π.placed h)[j].spec.rankSide = some .response)
    (hs' : (π.placed h)[j'].spec.rankSide = some .response) : j = j' := by
  obtain ⟨-, -, -, hnames, -⟩ := check_ok hcheck
  obtain ⟨q, e, hq, he, rfl, -, i, hi, k, nc, lcs, opens, reqs, ans, hek, htn, hnv, hsc, hpo,
    hreqs, hans, hge, hk, hbk, -⟩ := answer_source hcheck h hsfx hj hb hs
  obtain ⟨q', e', hq', he', rfl, -, i', hi', k', nc', lcs', opens', reqs', ans', hek',
    htn', hnv', hsc', hpo', hreqs', hans', hge', hk', hbk', -⟩ :=
    answer_source hcheck h hsfx hj' hb' hs'
  obtain ⟨htab, hseat⟩ := seated_spec (List.getElem_mem hi)
  obtain ⟨htab', hseat'⟩ := seated_spec (List.getElem_mem hi')
  have hidx : (seated g c q)[i].index = (seated g c q')[i'].index := by
    have h1 := (List.getElem?_eq_some_iff.mp htab)
    have h2 := (List.getElem?_eq_some_iff.mp htab')
    exact hnames _ _ h1.1 h2.1 (by rw [h1.2, h2.2, htn, htn'])
  rw [hidx, hseat'] at hseat
  simp only [Option.some.injEq, Certificate.Seat.placed.injEq] at hseat
  obtain ⟨rfl, -⟩ := hseat
  obtain rfl := seated_unique hi hi' hidx
  rw [hnv', Option.some.injEq] at hnv
  subst hnv
  obtain rfl := hsc.eq hsc'
  rw [hpo', Except.ok.injEq] at hpo
  subst hpo
  rw [hreqs', Except.ok.injEq] at hreqs
  subst hreqs
  rw [hans', Except.ok.injEq] at hans
  subst hans
  have hkk : k - (reqs'.flatMap (·.1)).length = k' - (reqs'.flatMap (·.1)).length := by
    have hnd := answers_nodup hans'
    have hm : (ans'.map (·.bus))[k - (reqs'.flatMap (·.1)).length]'(by simpa using hk) =
        (ans'.map (·.bus))[k' - (reqs'.flatMap (·.1)).length]'(by simpa using hk') := by
      rw [List.getElem_map, List.getElem_map, hbk, hbk']
    exact (List.Nodup.getElem_inj_iff hnd).mp hm
  have hkk' : k = k' := by omega
  rw [hek, hek', hkk']

/-- An endpoint alone on its bus's side starts at rank zero. -/
theorem rank_zero_of_unique {ps : List Placed} {b : String} {s : Side} {j : ℕ}
    (huniq : ∀ j' (hj' : j' < ps.length), ps[j'].busId = b → ps[j'].spec.rankSide = some s →
      j' = j) :
    rankBase ps j b s = 0 := by
  rw [rankBase_sum]
  apply Finset.sum_eq_zero
  intro j' hj'
  rw [Finset.mem_range] at hj'
  unfold emitsOn
  cases hp : ps[j']? with
  | none => rfl
  | some p =>
    obtain ⟨hl, rfl⟩ := List.getElem?_eq_some_iff.mp hp
    by_cases hon : ps[j'].busId = b ∧ ps[j'].spec.rankSide = some s
    · exact absurd (huniq j' hl hon.1 hon.2) (by omega)
    · simp [hon]

end Heka.Sound
