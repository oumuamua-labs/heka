-- SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
-- SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
-- SPDX-License-Identifier: MIT OR Apache-2.0

module

public import Heka.Sound.Held.Seat
public import Heka.Sound.Keys

/-!
# The callee a call reaches

The step of a call to a table function that answers by `args` needs the block of the callee that
answers it. On a program `check` accepts and traces Π satisfies, such a call meets one block of its
callee's seat (`call_link`). On the call's row, its arguments' slots read as the callee's inputs'
on the row they are keyed on. On their row, its results' slots read as the callee's results' on
the row they are ready on.

The proof splits on what the call carries. A call with both arguments and results meets one block
with both its requests (`args_link`). A call with one of them meets the block its one request
meets (`request_answered`), and a call with neither meets any block of the callee.

That block exists, because such a callee is seated with at least one block (`callee_placed`).
`program` gives each seat's calls among the runs it accepts, with the times they run
(`program_runs`), and `check` holds those runs to `ranks` (`check_ranks`). `ranks` sends a call
that runs to a table other than the main one, which C seats with at least one block
(`ranks_blocks`) at a place among `seated`'s (`seated_of_seat`). `natives` seats no native table
of G in a table of Π (`natives_placed`), and a seat whose table bears the callee's name is the
callee's (`seat_of_callee`), since table names are distinct in G. The step of an `args` call reads
its callee's inputs and results off this block.
-/

@[expose] public section

namespace Heka.Sound

open Statement Hekate Heka.Check

/-- `program` accepted: every call of each of its seats runs, with its times, among the calls it
gives. -/
theorem program_runs {cx : Context} {c : Certificate} {declared p : ℕ} {t : Table}
    {runs : List (ℕ × ℕ × ℕ)} (h : program cx c declared p t = .ok runs) {i : ℕ}
    (hi : i < (seated cx.graph c p).length) {calls : List (ℕ × ℕ)}
    (hc : checkSeat cx declared p t (Arena.of t.ast rootCap tableBudget symbolTerms)
      (seated cx.graph c p)[i] (seatEnd cx c p t i) = .ok calls) :
    ∀ x ∈ calls, ((seated cx.graph c p)[i].index, x.1, x.2) ∈ runs := by
  intro x hx
  unfold program at h
  simp only at h
  obtain ⟨⟨⟩, -, h⟩ := bind_ok.mp h
  obtain ⟨⟨⟩, -, h⟩ := bind_ok.mp h
  split at h
  · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
  · obtain ⟨⟨⟩, -, h⟩ := bind_ok.mp h
    obtain ⟨⟨⟩, -, h⟩ := bind_ok.mp h
    obtain ⟨st, hloop, h⟩ := bind_ok.mp h
    simp only [pure, Except.pure, Except.ok.injEq] at h
    subst h
    have hz : i < ((seated cx.graph c p).zip
        ((List.drop 1 (seated cx.graph c p)).map (·.offsets) ++
          [⟨t.virtualLayout.length, t.ast.roots.length, t.fixed.length, t.boundaries.length,
            t.buses.length⟩])).length := by
      simp only [List.length_zip, List.length_append, List.length_map, List.length_drop,
        List.length_singleton]
      omega
    have he : seatEnd cx c p t i = ((List.drop 1 (seated cx.graph c p)).map (·.offsets) ++
        [⟨t.virtualLayout.length, t.ast.roots.length, t.fixed.length, t.boundaries.length,
          t.buses.length⟩])[i]'(by simp; omega) := by
      unfold seatEnd
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp; omega),
        Option.getD_some]
    refine forIn_adds (fun a s r hr => ?_) (fun s r hr => ?_) _ [] _ (List.getElem_mem hz) hloop
    · obtain ⟨calls', -, hr⟩ := bind_ok.mp hr
      simp only [pure, Except.pure, Except.ok.injEq] at hr
      exact ⟨_, hr.symm, fun y hy => List.mem_append_left _ hy⟩
    · obtain ⟨calls', hc', hr⟩ := bind_ok.mp hr
      simp only [pure, Except.pure, Except.ok.injEq] at hr
      simp only [List.getElem_zip] at hc'
      rw [← he, hc, Except.ok.injEq] at hc'
      subst hc'
      refine ⟨_, hr.symm, List.mem_append_right _ (List.mem_map.mpr ⟨x, hx, ?_⟩)⟩
      simp [List.getElem_zip]

/-- `check` accepted: `ranks` accepts the calls every table `program` accepts gives. -/
theorem check_ranks {g : Graph} {π : Program} {c : Certificate} (h : check g π c = .ok ()) :
    ∃ taken runs, natives g π c = .ok taken ∧ ranks (Context.of g) c runs = .ok () ∧
      ∀ q (hq : q < (π.main :: π.chiplets).length), q ∉ taken → ∀ runsq,
        program (Context.of g) c π.numPublicInputs q (π.main :: π.chiplets)[q] = .ok runsq →
        ∀ x ∈ runsq, x ∈ runs := by
  unfold check at h
  simp only at h
  obtain ⟨⟨⟩, -, h⟩ := bind_ok.mp h
  obtain ⟨⟨⟩, -, h⟩ := bind_ok.mp h
  obtain ⟨⟨⟩, -, h⟩ := bind_ok.mp h
  obtain ⟨⟨⟩, -, h⟩ := bind_ok.mp h
  obtain ⟨⟨⟩, -, h⟩ := bind_ok.mp h
  obtain ⟨taken, hnat, h⟩ := bind_ok.mp h
  split at h
  · obtain ⟨⟨⟩, -, h⟩ := bind_ok.mp h
    obtain ⟨⟨⟩, -, h⟩ := bind_ok.mp h
    obtain ⟨runs, hprog, h⟩ := bind_ok.mp h
    obtain ⟨⟨⟩, hranks, -⟩ := bind_ok.mp h
    refine ⟨taken, runs, hnat, hranks, fun q hq hnt runsq hrun x hx => ?_⟩
    refine forIn_adds (a := ((π.main :: π.chiplets)[q], q)) (fun a s r hr => ?_)
      (fun s r hr => ?_) _ [] _
      (List.mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem hq)) hprog
    · split at hr
      · obtain ⟨rs, -, hr⟩ := bind_ok.mp hr
        simp only [pure, Except.pure, Except.ok.injEq] at hr
        exact ⟨_, hr.symm, fun y hy => List.mem_append_left _ hy⟩
      · simp only [pure, Except.pure, Except.ok.injEq] at hr
        exact ⟨_, hr.symm, fun y hy => hy⟩
    · have hnt' : (!taken.contains q) = true := by simpa using hnt
      simp only [hnt', ↓reduceIte] at hr
      obtain ⟨rs, hrs, hr⟩ := bind_ok.mp hr
      rw [hrun, Except.ok.injEq] at hrs
      subst hrs
      simp only [pure, Except.pure, Except.ok.injEq] at hr
      exact ⟨_, hr.symm, List.mem_append_right _ hx⟩
  · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h

/-- `ranks` accepted: a call that runs at least once reaches a table of G other than the main
one, which C seats in at least one block. -/
theorem ranks_blocks {cx : Context} {c : Certificate} {runs : List (ℕ × ℕ × ℕ)}
    (h : ranks cx c runs = .ok ()) {caller i times : ℕ} (hx : (caller, i, times) ∈ runs)
    (ht : 0 < times) {call : Graph.Call} (hcall : cx.calls[i]? = some call)
    (hu : call.table < c.seats.length) :
    call.table ≠ 0 ∧
      ((∃ q o hh b, c.seats[call.table]? = some (.placed q o hh b) ∧ 0 < hh.blocks) ∨
        (∃ p count hh, c.seats[call.table]? = some (.native p count hh) ∧ 0 < hh.blocks)) := by
  unfold ranks at h
  obtain ⟨⟨⟩, hloop, -⟩ := bind_ok.mp h
  have hy := forIn_each (by yields) hloop (c.seats[call.table], call.table)
    (List.mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem hu))
  simp only at hy
  split at hy
  · rename_i callee hcallee
    obtain ⟨⟨⟩, htot, -⟩ := bind_ok.mp hy
    rw [require_ok, beq_iff_eq] at htot
    have hmem : (caller, i, times) ∈ runs.filter fun x =>
        (cx.calls[x.2.1]?.map (·.table)) == some call.table := by
      rw [List.mem_filter]
      exact ⟨hx, by simp [hcall]⟩
    have hle : times ≤ ((runs.filter fun x =>
        (cx.calls[x.2.1]?.map (·.table)) == some call.table).map (·.2.2)).sum :=
      List.le_sum_of_mem (List.mem_map.mpr ⟨_, hmem, rfl⟩)
    rw [htot] at hle
    have hpos := lt_of_lt_of_le ht hle
    have hS' : c.seats[call.table]? = some c.seats[call.table] := List.getElem?_eq_getElem hu
    revert hpos hS'
    generalize c.seats[call.table] = sv
    generalize call.table = u
    intro hpos hS'
    cases u with
    | zero => simp at hpos
    | succ u =>
      refine ⟨by omega, ?_⟩
      cases sv with
      | placed q o hh b => exact .inl ⟨q, o, hh, b, hS', hpos⟩
      | native p count hh => exact .inr ⟨p, count, hh, hS', hpos⟩
      | unplaced => simp at hpos
  · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hy

/-- A table of G that C places in table `q` of Π sits among the tables `seated` lists there. -/
theorem seated_of_seat {g : Graph} {c : Certificate} {u q : ℕ} {o : Certificate.Offsets}
    {hh : Certificate.Height} {b : Certificate.Body} (hs : c.seats[u]? = some (.placed q o hh b))
    {t : Graph.Table} (ht : g.tables[u]? = some t) :
    ∃ i, ∃ hi : i < (seated g c q).length, (seated g c q)[i] = ⟨u, t, o, hh, b⟩ := by
  have hmem : (⟨u, t, o, hh, b⟩ : Seated) ∈ seated g c q := by
    unfold seated
    rw [List.mem_mergeSort, List.mem_filterMap]
    refine ⟨((t, .placed q o hh b), u), ?_, by simp⟩
    rw [List.mem_zipIdx_iff_getElem?, List.getElem?_zip_eq_some]
    exact ⟨ht, hs⟩
  obtain ⟨i, hi, he⟩ := List.getElem_of_mem hmem
  exact ⟨i, hi, he⟩

/-- `natives` accepted: C places a table of G in a table of Π only where it is no native. -/
theorem natives_placed {g : Graph} {π : Program} {c : Certificate} {taken : List ℕ}
    (h : natives g π c = .ok taken) {u : ℕ} {t : Graph.Table} (ht : g.tables[u]? = some t)
    {seat : Certificate.Seat} (hs : c.seats[u]? = some seat) :
    (∀ p count hh, seat = .native p count hh → t.native ≠ none) ∧
      (∀ q o hh b, seat = .placed q o hh b → t.native = none) := by
  unfold natives at h
  simp only at h
  obtain ⟨taken', hloop, -⟩ := bind_ok.mp h
  have hmem : ((t, seat), u) ∈ (g.tables.zip c.seats).zipIdx := by
    rw [List.mem_zipIdx_iff_getElem?, List.getElem?_zip_eq_some]
    exact ⟨ht, hs⟩
  obtain ⟨s0, r0, hrun⟩ := forIn_ran (by yields) hloop hmem
  refine ⟨fun p count hh hseat hn => ?_, fun q o hh b hseat => ?_⟩
  · subst hseat
    simp only [hn] at hrun
    simp [throw, throwThe, MonadExceptOf.throw] at hrun
  · subst hseat
    cases hn : t.native with
    | none => rfl
    | some name =>
      simp only [hn] at hrun
      simp [throw, throwThe, MonadExceptOf.throw] at hrun

/-- G's call `k` of table `i`, by its global index. -/
theorem context_calls {g : Graph} {i k : ℕ} {t : Graph.Table} (ht : g.tables[i]? = some t)
    (hk : k < t.calls.length) :
    (Context.of g).calls[(base g i).calls + k]? = some t.calls[k] := by
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp ht
  simp only [Context.of, base, List.getElem?_toArray]
  rw [flatMap_getElem?_sum Graph.Table.calls g.tables i k hi hk, List.getElem?_eq_getElem hk]

/-- On a program `check` accepts, a call of a seat that runs at least once reaches a table of G,
no native, that C places in at least one block. -/
theorem callee_placed {g : Graph} {π : Program} {c : Certificate}
    (hcheck : check g π c = .ok ()) {q i : ℕ} (hi : i < (seated g c q).length) {frames : Frames}
    (hiter : iterations (Context.of g) (seated g c q)[i].index (seated g c q)[i].table
      (base g (seated g c q)[i].index) (seated g c q)[i].body = .ok frames)
    {reqs : List (List Wanted × ℕ)}
    (hreqs : (seatEnv (Context.of g) (seated g c q)[i] frames).table.calls.zipIdx.mapM (fun x =>
      requests (seatEnv (Context.of g) (seated g c q)[i] frames) (seated g c q)[i].body
        (seated g c q)[i].offsets (seated g c q)[i].height x.1
        ((seatEnv (Context.of g) (seated g c q)[i] frames).base.calls + x.2)) = .ok reqs)
    {ci : ℕ} (hci : ci < (seated g c q)[i].table.calls.length) (hcr : ci < reqs.length)
    (htimes : 0 < reqs[ci].2) {callee : Graph.Table}
    (hcallee : g.tables[((seated g c q)[i].table.calls[ci]).table]? = some callee)
    (hn : callee.native = none) :
    ∃ qu iu, ∃ hiu : iu < (seated g c qu).length,
      (seated g c qu)[iu].index = ((seated g c q)[i].table.calls[ci]).table ∧
      (seated g c qu)[iu].index ≠ 0 ∧
      (seated g c qu)[iu].table = callee ∧ 0 < (seated g c qu)[iu].height.blocks := by
  obtain ⟨-, -, hseats, -, taken0, hnat0, -, hplaced, -⟩ := check_ok hcheck
  obtain ⟨hq0, runsq, hrun⟩ := seated_program hcheck hi
  obtain ⟨_, _, _, hprogseats⟩ := program_tiles hrun
  obtain ⟨calls, hc⟩ := hprogseats i hi
  obtain ⟨-, -, -, -, -, -, -, -, n, frames', lv, opens, -, -, -, hiter', -, -, -, -, -, -,
    -, -, hbus, -⟩ := checkSeat_ok hc
  have hcg : (Context.of g).graph = g := rfl
  simp only [hcg] at hiter' hbus
  rw [hiter, Except.ok.injEq] at hiter'
  subst hiter'
  obtain ⟨reqs', ans, hreqs', -, hruns, -⟩ := buses_ok hbus
  rw [hreqs, Except.ok.injEq] at hreqs'
  subst hreqs'
  have hzlen : ci < ((seatEnv (Context.of g) (seated g c q)[i] frames).table.calls.zipIdx.zip
      reqs).length := by
    simp only [List.length_zip, List.length_zipIdx]
    exact lt_min hci hcr
  have hcall : ((seatEnv (Context.of g) (seated g c q)[i] frames).base.calls + ci, reqs[ci].2) ∈
      calls := by
    rw [hruns]
    refine List.mem_map.mpr ⟨_, List.getElem_mem hzlen, ?_⟩
    simp [List.getElem_zip, List.getElem_zipIdx]
  have hrq := program_runs hrun hi hc _ hcall
  obtain ⟨taken, runs, hnat, hranks, hall⟩ := check_ranks hcheck
  rw [hnat0, Except.ok.injEq] at hnat
  subst hnat
  obtain ⟨-, hseat⟩ := seated_spec (List.getElem_mem hi)
  obtain ⟨hnt, -⟩ := hplaced _ (List.mem_of_getElem? hseat) q _ _ _ rfl
  have hin := hall q hq0 hnt runsq hrun _ hrq
  obtain ⟨htab, -⟩ := seated_spec (List.getElem_mem hi)
  have hctx := context_calls htab hci
  have hut : ((seated g c q)[i].table.calls[ci]).table < c.seats.length := by
    rw [hseats]
    exact (List.getElem?_eq_some_iff.mp hcallee).1
  obtain ⟨hne0, hkind⟩ := ranks_blocks hranks hin htimes hctx hut
  rcases hkind with ⟨qu, o, hh, b, hs, hb⟩ | ⟨p, count, hh, hs, -⟩
  · obtain ⟨iu, hiu, he⟩ := seated_of_seat hs hcallee
    exact ⟨qu, iu, hiu, by rw [he], by rw [he]; exact hne0, by rw [he], by rw [he]; exact hb⟩
  · exact absurd hn ((natives_placed hnat0 hcallee hs).1 p count hh rfl)

/-- On a program `check` accepts, a seat whose table bears a table's name is that table's. -/
theorem seat_of_callee {g : Graph} {π : Program} {c : Certificate}
    (hcheck : check g π c = .ok ()) {qu iu : ℕ} (hiu : iu < (seated g c qu).length) {u : ℕ}
    {callee : Graph.Table} (hcallee : g.tables[u]? = some callee)
    (hname : (seated g c qu)[iu].table.name = callee.name) :
    (seated g c qu)[iu].index = u ∧ (seated g c qu)[iu].table = callee := by
  obtain ⟨-, -, -, hnames, -⟩ := check_ok hcheck
  obtain ⟨htab, -⟩ := seated_spec (List.getElem_mem hiu)
  have h1 := List.getElem?_eq_some_iff.mp htab
  have h2 := List.getElem?_eq_some_iff.mp hcallee
  have hidx := hnames _ _ h1.1 h2.1 (by rw [h1.2, h2.2, hname])
  refine ⟨hidx, ?_⟩
  have := htab
  rw [hidx, hcallee, Option.some.injEq] at this
  exact this.symm

/-- On a program `check` accepts and traces Π satisfies, a call that runs, to a table function
answering by `args`, meets one block of its callee's seat: its arguments' slots on the call's row
read as the inputs' on the row they are keyed on where it has arguments, and its results' slots
on their row as the callee's results' on the row they are ready on where it has results. -/
theorem call_link {g : Graph} {π : Program} {c : Certificate} (hcheck : check g π c = .ok ())
    {h : Heights} {pub : List GF256} {T : ℕ → ℕ → ℕ → GF256} (hsat : Sat π h pub T)
    {q i : ℕ} (hi : i < (seated g c q).length) {frames : Frames}
    (hiter : iterations (Context.of g) (seated g c q)[i].index (seated g c q)[i].table
      (base g (seated g c q)[i].index) (seated g c q)[i].body = .ok frames)
    {reqs : List (List Wanted × ℕ)}
    (hreqs : (seatEnv (Context.of g) (seated g c q)[i] frames).table.calls.zipIdx.mapM (fun x =>
      requests (seatEnv (Context.of g) (seated g c q)[i] frames) (seated g c q)[i].body
        (seated g c q)[i].offsets (seated g c q)[i].height x.1
        ((seatEnv (Context.of g) (seated g c q)[i] frames).base.calls + x.2)) = .ok reqs)
    {ci : ℕ} (hci : ci < (seated g c q)[i].table.calls.length) (hcr : ci < reqs.length)
    {callee : Graph.Table}
    (hcallee : g.tables[((seated g c q)[i].table.calls[ci]).table]? = some callee)
    (hn : callee.native = none) (hp : callee.protocol = .args)
    (hcin : (calleeInputs g callee ((seated g c q)[i].table.calls[ci]).table).length =
      ((seated g c q)[i].table.calls[ci]).args.length)
    (hrlen : callee.results.length = ((seated g c q)[i].table.calls[ci]).results.2)
    {argSl resSl : List (List Slot)} {rowsA rowsR : List ℕ}
    (hes : reqs[ci].1 =
      (if (((seated g c q)[i].table.calls[ci]).args.isEmpty ||
          (everyBlock (seated g c q)[i].height rowsA).isEmpty) = true then []
        else [⟨String.ofList callee.name ++ "::args", .request, argSl.flatten,
          everyBlock (seated g c q)[i].height rowsA⟩]) ++
      (if (((seated g c q)[i].table.calls[ci]).results.2 == 0 ||
          (everyBlock (seated g c q)[i].height rowsR).isEmpty) = true then []
        else [⟨String.ofList callee.name ++ "::ret", .request, resSl.flatten,
          everyBlock (seated g c q)[i].height rowsR⟩]))
    (htimes : reqs[ci].2 = (seated g c q)[i].height.blocks * rowsA.length)
    (hAR : rowsA.length = rowsR.length) {blk jq : ℕ}
    (hblk : blk < (seated g c q)[i].height.blocks) (hjq : jq < rowsA.length) :
    ∃ (qu iu : ℕ) (hiu : iu < (seated g c qu).length) (hqu : qu < (tableList π h).length)
      (hq : q < (tableList π h).length) (framesU : Frames) (opensU : List ℕ)
      (takenSl givenSl : List (List Slot)) (G : ℕ),
      (seated g c qu)[iu].index = ((seated g c q)[i].table.calls[ci]).table ∧
      iterations (Context.of g) (seated g c qu)[iu].index (seated g c qu)[iu].table
        (base g (seated g c qu)[iu].index) (seated g c qu)[iu].body = .ok framesU ∧
      pairOpened (seatEnv (Context.of g) (seated g c qu)[iu] framesU) = .ok opensU ∧
      (inputsBySlot (seatEnv (Context.of g) (seated g c qu)[iu] framesU).table
          (seatEnv (Context.of g) (seated g c qu)[iu] framesU).base.nodes).mapM
        (ownSlots (seatEnv (Context.of g) (seated g c qu)[iu] framesU) (seated g c qu)[iu].body
          (seated g c qu)[iu].offsets) = .ok takenSl ∧
      givenSl.length = (seated g c qu)[iu].table.results.length ∧
      (∀ k (hk : k < (seated g c qu)[iu].table.results.length) (hg : k < givenSl.length),
        (∀ m, (seated g c qu)[iu].table.results[k] = .node m →
          ownSlots (seatEnv (Context.of g) (seated g c qu)[iu] framesU) (seated g c qu)[iu].body
            (seated g c qu)[iu].offsets m = .ok givenSl[k]) ∧
        (∀ cc, (seated g c qu)[iu].table.results[k] = .const cc → ∃ ty,
          argSlots (seatEnv (Context.of g) (seated g c qu)[iu] framesU) (seated g c qu)[iu].body
            (seated g c qu)[iu].offsets ty (.const cc) = .ok givenSl[k] ∧
          ∀ call ∈ (Context.of g).calls.toList, call.table = (seated g c qu)[iu].index →
            ∀ ty', ((Context.of g).nodes[call.results.1 + k]?).map (·.ty) = some ty' →
              ty' = ty)) ∧
      G < (seated g c qu)[iu].height.blocks ∧
      (((seated g c q)[i].table.calls[ci]).args ≠ [] →
        takenSl.flatten.map (slotOn ((tableList π h)[qu].1.1.virtualTrace (T qu))
            (G * (seated g c qu)[iu].height.block +
              keyedRow (seatEnv (Context.of g) (seated g c qu)[iu] framesU))) =
          argSl.flatten.map (slotOn ((tableList π h)[q].1.1.virtualTrace (T q))
            (blk * (seated g c q)[i].height.block + rowsA[jq]))) ∧
      (((seated g c q)[i].table.calls[ci]).results.2 ≠ 0 →
        givenSl.flatten.map (slotOn ((tableList π h)[qu].1.1.virtualTrace (T qu))
            (G * (seated g c qu)[iu].height.block +
              readyRow (seatEnv (Context.of g) (seated g c qu)[iu] framesU))) =
          resSl.flatten.map (slotOn ((tableList π h)[q].1.1.virtualTrace (T q))
            (blk * (seated g c q)[i].height.block + rowsR[jq]))) := by
  obtain ⟨-, -, -, hnames, -⟩ := check_ok hcheck
  have hlen : h.chiplets.length = π.chiplets.length := hsat.1.1.2.1
  have hpos : 0 < rowsA.length := by omega
  have hbpos : 0 < (seated g c q)[i].height.blocks := by omega
  have hrA : (everyBlock (seated g c q)[i].height rowsA).isEmpty = false := by
    rw [List.isEmpty_eq_false_iff, ← List.length_pos_iff_ne_nil, everyBlock_length]
    exact Nat.mul_pos hbpos hpos
  have hrR : (everyBlock (seated g c q)[i].height rowsR).isEmpty = false := by
    rw [List.isEmpty_eq_false_iff, ← List.length_pos_iff_ne_nil, everyBlock_length]
    exact Nat.mul_pos hbpos (by omega)
  have hanswerOf : ∀ (qu iu : ℕ) (hiu : iu < (seated g c qu).length) (framesU : Frames),
      iterations (Context.of g) (seated g c qu)[iu].index (seated g c qu)[iu].table
        (base g (seated g c qu)[iu].index) (seated g c qu)[iu].body = .ok framesU →
      (seated g c qu)[iu].table = callee → (seated g c qu)[iu].index ≠ 0 →
      ∃ (opensU : List ℕ) (takenSl givenSl : List (List Slot)),
        pairOpened (seatEnv (Context.of g) (seated g c qu)[iu] framesU) = .ok opensU ∧
        (inputsBySlot (seatEnv (Context.of g) (seated g c qu)[iu] framesU).table
            (seatEnv (Context.of g) (seated g c qu)[iu] framesU).base.nodes).mapM
          (ownSlots (seatEnv (Context.of g) (seated g c qu)[iu] framesU)
            (seated g c qu)[iu].body (seated g c qu)[iu].offsets) = .ok takenSl ∧
        givenSl.length = (seated g c qu)[iu].table.results.length ∧
        (∀ k (hk : k < (seated g c qu)[iu].table.results.length) (hg : k < givenSl.length),
          (∀ m, (seated g c qu)[iu].table.results[k] = .node m →
            ownSlots (seatEnv (Context.of g) (seated g c qu)[iu] framesU)
              (seated g c qu)[iu].body (seated g c qu)[iu].offsets m = .ok givenSl[k]) ∧
          (∀ cc, (seated g c qu)[iu].table.results[k] = .const cc → ∃ ty,
            argSlots (seatEnv (Context.of g) (seated g c qu)[iu] framesU)
              (seated g c qu)[iu].body (seated g c qu)[iu].offsets ty (.const cc) =
                .ok givenSl[k] ∧
            ∀ call ∈ (Context.of g).calls.toList, call.table = (seated g c qu)[iu].index →
              ∀ ty', ((Context.of g).nodes[call.results.1 + k]?).map (·.ty) = some ty' →
                ty' = ty)) := by
    intro qu iu hiu framesU hiterU htabU hidx0
    obtain ⟨-, -, opensU, reqsU, ansU, -, hpoU, -, hansU, -⟩ := wanted_placed hcheck hlen hiu hiterU
    have hpU : (seatEnv (Context.of g) (seated g c qu)[iu] framesU).table.protocol = .args := by
      show (seated g c qu)[iu].table.protocol = .args
      rw [htabU]
      exact hp
    obtain ⟨takenSl, givenSl, htaken, hglen, hgiven, -⟩ := answers_args hansU hidx0 hpU
    exact ⟨opensU, takenSl, givenSl, hpoU, htaken, hglen, hgiven⟩
  obtain ⟨hq, -⟩ := wanted_placed hcheck hlen hi hiter
  have hU : ∀ (qu iu : ℕ) (hiu : iu < (seated g c qu).length),
      (seated g c qu)[iu].table.name = callee.name →
      (seated g c qu)[iu].index = ((seated g c q)[i].table.calls[ci]).table ∧
        (seated g c qu)[iu].table = callee :=
    fun qu iu hiu hname => seat_of_callee hcheck hiu hcallee hname
  by_cases hA : ((seated g c q)[i].table.calls[ci]).args = []
  · by_cases hR : ((seated g c q)[i].table.calls[ci]).results.2 = 0
    · have htpos : 0 < reqs[ci].2 := by rw [htimes]; exact Nat.mul_pos hbpos hpos
      obtain ⟨qu, iu, hiu, hidx, hne0, htabU, hbU⟩ :=
        callee_placed hcheck hi hiter hreqs hci hcr htpos hcallee hn
      obtain ⟨Hu, hSu, -⟩ := Held.seat_exists hcheck hsat hiu (blk := 0) hbU
      obtain ⟨opensU, takenSl, givenSl, hpoU, htaken, hglen, hgiven⟩ :=
        hanswerOf qu iu hiu _ hSu.iters htabU hne0
      exact ⟨qu, iu, hiu, hSu.hq, hq, Hu.env.frames, opensU, takenSl, givenSl, 0, hidx,
        hSu.iters, hpoU, htaken, hglen, hgiven, hbU, fun h => absurd hA h,
        fun h => absurd hR h⟩
    · have hAe : ((seated g c q)[i].table.calls[ci]).args.isEmpty = true := List.isEmpty_iff.mpr hA
      have hrR' : everyBlock (seated g c q)[i].height rowsR ≠ [] := by
        rw [← List.isEmpty_eq_false_iff]
        exact hrR
      have hRb : (((seated g c q)[i].table.calls[ci]).results.2 == 0) = false := by
        simpa using hR
      have hes' : reqs[ci].1 = [⟨String.ofList callee.name ++ "::ret", .request, resSl.flatten,
          everyBlock (seated g c q)[i].height rowsR⟩] := by
        rw [hes]
        simp [hAe, hrR', hR]
      have hw := blockStart_getElem? (fun r : List Wanted × ℕ => r.1) reqs hcr (i := 0)
        (by simp [hes'])
      simp only [hes', List.getElem_cons_zero, Nat.add_zero] at hw
      have hjqR : jq < rowsR.length := by omega
      have ht : blk * rowsR.length + jq < (everyBlock (seated g c q)[i].height rowsR).length := by
        rw [everyBlock_length]
        nlinarith
      obtain ⟨hq', j, hj, -, -, -, qu, iu, hiu, hqu, framesU, opensU', reqsU, ansU, htn, hiteru,
        -, -, hansu, w', hw', hbw', hG, hkeq⟩ :=
        request_answered hcheck hsat hi hiter hreqs hw (U := callee.name) (sfx := "::ret")
          (.inr (.inl rfl)) rfl ht
      obtain ⟨hidx, htabU⟩ := hU qu iu hiu htn
      have hne0 := (answers_buses hansu w' hw').1
      have hpU : (seatEnv (Context.of g) (seated g c qu)[iu] framesU).table.protocol = .args := by
        show (seated g c qu)[iu].table.protocol = .args
        rw [htabU]
        exact hp
      obtain ⟨givenSl, hglen, hgiven, hsl, hrows⟩ := answer_ret_eq hansu hne0 hpU hw'
        (by rw [hbw']; show _ = String.ofList (seated g c qu)[iu].table.name ++ _; rw [htn])
      obtain ⟨opensU, takenSl, -, hpoU, htaken, -, -⟩ :=
        hanswerOf qu iu hiu framesU hiteru htabU hne0
      obtain ⟨hGlt, hrowG⟩ := everyBlock_one hrows hG
      dsimp only at hkeq
      rw [hrowG, hsl, everyBlock_at (seated g c q)[i].height rowsR hblk hjqR ht] at hkeq
      exact ⟨qu, iu, hiu, hqu, hq, framesU, opensU, takenSl, givenSl, _, hidx, hiteru, hpoU,
        htaken, hglen, hgiven, hGlt, fun h => absurd hA h, fun _ => hkeq.symm⟩
  · by_cases hR : ((seated g c q)[i].table.calls[ci]).results.2 = 0
    · have hAe : ((seated g c q)[i].table.calls[ci]).args.isEmpty = false := by
        cases he : ((seated g c q)[i].table.calls[ci]).args.isEmpty
        · rfl
        · exact absurd (List.isEmpty_iff.mp he) hA
      have hrA' : everyBlock (seated g c q)[i].height rowsA ≠ [] := by
        rw [← List.isEmpty_eq_false_iff]
        exact hrA
      have hes' : reqs[ci].1 = [⟨String.ofList callee.name ++ "::args", .request, argSl.flatten,
          everyBlock (seated g c q)[i].height rowsA⟩] := by
        rw [hes]
        simp [hAe, hrA', hR]
      have hw := blockStart_getElem? (fun r : List Wanted × ℕ => r.1) reqs hcr (i := 0)
        (by simp [hes'])
      simp only [hes', List.getElem_cons_zero, Nat.add_zero] at hw
      have ht : blk * rowsA.length + jq < (everyBlock (seated g c q)[i].height rowsA).length := by
        rw [everyBlock_length]
        nlinarith
      obtain ⟨hq', j, hj, -, -, -, qu, iu, hiu, hqu, framesU, opensU', reqsU, ansU, htn, hiteru,
        -, -, hansu, w', hw', hbw', hG, hkeq⟩ :=
        request_answered hcheck hsat hi hiter hreqs hw (U := callee.name) (sfx := "::args")
          (.inl rfl) rfl ht
      obtain ⟨hidx, htabU⟩ := hU qu iu hiu htn
      have hne0 := (answers_buses hansu w' hw').1
      have hpU : (seatEnv (Context.of g) (seated g c qu)[iu] framesU).table.protocol = .args := by
        show (seated g c qu)[iu].table.protocol = .args
        rw [htabU]
        exact hp
      obtain ⟨takenSl, htaken, hsl, hrows⟩ := answer_args_eq hansu hne0 hpU hw'
        (by rw [hbw']; show _ = String.ofList (seated g c qu)[iu].table.name ++ _; rw [htn])
      obtain ⟨opensU, -, givenSl, hpoU, -, hglen, hgiven⟩ :=
        hanswerOf qu iu hiu framesU hiteru htabU hne0
      obtain ⟨hGlt, hrowG⟩ := everyBlock_one hrows hG
      dsimp only at hkeq
      rw [hrowG, hsl, everyBlock_at (seated g c q)[i].height rowsA hblk hjq ht] at hkeq
      exact ⟨qu, iu, hiu, hqu, hq, framesU, opensU, takenSl, givenSl, _, hidx, hiteru, hpoU,
        htaken, hglen, hgiven, hGlt, fun _ => hkeq.symm, fun h => absurd hR h⟩
    · have hAe : ((seated g c q)[i].table.calls[ci]).args.isEmpty = false := by
        cases he : ((seated g c q)[i].table.calls[ci]).args.isEmpty
        · rfl
        · exact absurd (List.isEmpty_iff.mp he) hA
      have hrA' : everyBlock (seated g c q)[i].height rowsA ≠ [] := by
        rw [← List.isEmpty_eq_false_iff]
        exact hrA
      have hrR' : everyBlock (seated g c q)[i].height rowsR ≠ [] := by
        rw [← List.isEmpty_eq_false_iff]
        exact hrR
      have hes' : reqs[ci].1 = [⟨String.ofList callee.name ++ "::args", .request, argSl.flatten,
          everyBlock (seated g c q)[i].height rowsA⟩, ⟨String.ofList callee.name ++ "::ret",
          .request, resSl.flatten, everyBlock (seated g c q)[i].height rowsR⟩] := by
        rw [hes]
        simp [hAe, hrA', hrR', hR]
      have hu : ∀ idx T, g.tables[idx]? = some T → T.name = callee.name →
          T.native = none ∧ T.protocol = .args ∧ calleeInputs g T idx ≠ [] ∧ T.results ≠ [] := by
        intro idx T hT hname
        have h1 := List.getElem?_eq_some_iff.mp hT
        have h2 := List.getElem?_eq_some_iff.mp hcallee
        have hidx := hnames _ _ h1.1 h2.1 (by rw [h1.2, h2.2, hname])
        subst hidx
        rw [hcallee, Option.some.injEq] at hT
        subst hT
        refine ⟨hn, hp, fun h0 => hA ?_, fun h0 => hR ?_⟩
        · rw [h0, List.length_nil] at hcin
          exact List.length_eq_zero_iff.mp hcin.symm
        · rw [h0, List.length_nil] at hrlen
          exact hrlen.symm
      obtain ⟨qu, iu, hiu, hqu, hq'', framesU, opensU, takenSl, givenSl, G, htn, hiteru, hpoU,
        htaken, hglen, hgiven, hGlt, heqA, heqR⟩ :=
        args_link hcheck hsat hi hiter hreqs hcr hes' hu hAR hblk hjq
      obtain ⟨hidx, -⟩ := hU qu iu hiu htn
      exact ⟨qu, iu, hiu, hqu, hq, framesU, opensU, takenSl, givenSl, G, hidx, hiteru, hpoU,
        htaken, hglen, hgiven, hGlt, fun _ => heqA, fun _ => heqR⟩

end Heka.Sound
