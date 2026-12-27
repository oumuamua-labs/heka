-- SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
-- SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
-- SPDX-License-Identifier: MIT OR Apache-2.0

module

public import Heka.Sound.Held.Seat
public import Heka.Sound.Keys
public import Heka.Sound.Ranks

/-!
# The callee a call reaches

The step of a call to a table function that answers by `args` needs the block of the callee that
answers each of its runs. On a program `check` accepts and traces Π satisfies, run `j` of such
a call meets block `first + j` of the seat of its callee, where `first` is the rank C records
for the call (`call_link`). On the row of the call, the slots of the arguments it keys read
there as the slots of the inputs its callee keys, on the row they are keyed on. On the row of its
results, their slots read as the slots of the results of the callee on the row they are ready on.

The proof splits on what the call carries. A call with keyed arguments and results meets one
block with both its requests (`args_link`), and a call with one of the two meets the block
its one request meets (`request_answered`). Either request meets its answer as many emits
past the first as its rank, and its rank base is the rank C records (`call_rank`), which
makes the block `first + j`. A call with neither ties no slot, and block `first + j` is
still one of its callee, since `ranks` holds the blocks of a table to the runs of its calls.

A seat whose table bears the name of the callee is the seat of the callee (`seat_of_callee`),
since table names are distinct in G. The step of an `args` call reads the inputs and
the results of its callee off this block. The block does not depend on what the call keys,
and an argument the call passes by tape is read off the cell of its input in the same block.
-/

@[expose] public section

namespace Heka.Sound

open Statement Hekate Heka.Check

variable {cutBound : ℕ}

/-- On a program `check` accepts, a seat whose table bears a table's name is that table's. -/
theorem seat_of_callee {g : Graph} {π : Program} {c : Certificate}
    (hcheck : check g π c cutBound = .ok ()) {qu iu : ℕ} (hiu : iu < (seated g c qu).length) {u : ℕ}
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

/-- On a program `check` accepts and traces Π satisfies, each run of a call to a table
function answering by `args` meets the block of the seat of its callee that lies as many
past the first rank C records for the call as the run. Where the call keys an argument,
the slots of its keyed arguments on its row read there as the slots of the keyed
inputs on the row they are keyed on. Where it has results, their slots on their
row read as the slots of the results of the callee on the row they are ready on. -/
theorem call_link {g : Graph} {π : Program} {c : Certificate}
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
    {ci : ℕ} (hci : ci < (seated g c q)[i].table.calls.length) (hcr : ci < reqs.length)
    {callee : Graph.Table}
    (hcallee : g.tables[((seated g c q)[i].table.calls[ci]).table]? = some callee)
    (hn : callee.native = none) (hp : callee.protocol = .args)
    (hrlen : callee.results.length = ((seated g c q)[i].table.calls[ci]).results.2)
    {argSl resSl : List (List Slot)} {rowsA rowsR : List ℕ}
    (hes : reqs[ci].1 =
      (if ((keyedArgs (Context.of g) ((seated g c q)[i].table.calls[ci]) callee).isEmpty ||
          (everyBlock (seated g c q)[i].height rowsA).isEmpty) = true then []
        else [⟨String.ofList callee.name ++ "::args", .request, argSl.flatten,
          (handedArgs (Context.of g) ((seated g c q)[i].table.calls[ci]) callee).length,
          everyBlock (seated g c q)[i].height rowsA⟩]) ++
      (if (((seated g c q)[i].table.calls[ci]).results.2 == 0 ||
          (everyBlock (seated g c q)[i].height rowsR).isEmpty) = true then []
        else [⟨String.ofList callee.name ++ "::ret", .request, resSl.flatten, 0,
          everyBlock (seated g c q)[i].height rowsR⟩]))
    (htimes : reqs[ci].2 = (seated g c q)[i].height.blocks * rowsA.length)
    (hAR : rowsA.length = rowsR.length) {blk jq : ℕ}
    (hblk : blk < (seated g c q)[i].height.blocks) (hjq : jq < rowsA.length) :
    ∃ (record : Certificate.Call) (qu iu : ℕ) (hiu : iu < (seated g c qu).length)
      (hqu : qu < (tableList π h).length) (hq : q < (tableList π h).length)
      (lcsU : Array LoopClasses) (opensU : List ℕ) (takenSl givenSl : List (List Slot)),
      (seated g c q)[i].body.calls.find?
        (·.index == (seatEnv (Context.of g) (seated g c q)[i] lcs).base.calls + ci) =
          some record ∧
      (seated g c qu)[iu].index = ((seated g c q)[i].table.calls[ci]).table ∧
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
      record.first + (blk * rowsA.length + jq) < (seated g c qu)[iu].height.blocks ∧
      (keyedArgs (Context.of g) ((seated g c q)[i].table.calls[ci]) callee ≠ [] →
        takenSl.flatten.map (slotOn ((tableList π h)[qu].1.1.virtualTrace (T qu))
            ((record.first + (blk * rowsA.length + jq)) * (seated g c qu)[iu].height.block +
              keyedRow (seatEnv (Context.of g) (seated g c qu)[iu] lcsU))) =
          argSl.flatten.map (slotOn ((tableList π h)[q].1.1.virtualTrace (T q))
            (blk * (seated g c q)[i].height.block + rowsA[jq]))) ∧
      (((seated g c q)[i].table.calls[ci]).results.2 ≠ 0 →
        givenSl.flatten.map (slotOn ((tableList π h)[qu].1.1.virtualTrace (T qu))
            ((record.first + (blk * rowsA.length + jq)) * (seated g c qu)[iu].height.block +
              readyRow (seatEnv (Context.of g) (seated g c qu)[iu] lcsU))) =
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
  have htpos : 0 < reqs[ci].2 := by rw [htimes]; exact Nat.mul_pos hbpos hpos
  obtain ⟨record, S, hrec, hfirst, hrank, hblocks⟩ :=
    call_rank hcheck hlen hi hlcs hreqs hci hcr hcallee hn
  obtain rfl : record.first = S := by simpa [hp] using hfirst
  have hrank := hrank hp
  have hanswerOf : ∀ (qu iu : ℕ) (hiu : iu < (seated g c qu).length)
      (lcsU : Array LoopClasses),
      SeatClasses (Context.of g) c π cutBound qu iu (seated g c qu)[iu] lcsU →
      (seated g c qu)[iu].table = callee → (seated g c qu)[iu].index ≠ 0 →
      ∃ (opensU : List ℕ) (takenSl givenSl : List (List Slot)),
        pairOpened (seatEnv (Context.of g) (seated g c qu)[iu] lcsU) = .ok opensU ∧
        (seatEnv (Context.of g) (seated g c qu)[iu] lcsU).keyed.mapM
          (ownSlots (seatEnv (Context.of g) (seated g c qu)[iu] lcsU)
            (seated g c qu)[iu].body (seated g c qu)[iu].offsets) = .ok takenSl ∧
        givenSl.length = (seated g c qu)[iu].table.results.length ∧
        (∀ k (hk : k < (seated g c qu)[iu].table.results.length) (hg : k < givenSl.length),
          (∀ m, (seated g c qu)[iu].table.results[k] = .node m →
            ownSlots (seatEnv (Context.of g) (seated g c qu)[iu] lcsU)
              (seated g c qu)[iu].body (seated g c qu)[iu].offsets m = .ok givenSl[k]) ∧
          (∀ cc, (seated g c qu)[iu].table.results[k] = .const cc → ∃ ty,
            argSlots (seatEnv (Context.of g) (seated g c qu)[iu] lcsU)
              (seated g c qu)[iu].body (seated g c qu)[iu].offsets ty (.const cc) =
                .ok givenSl[k] ∧
            ∀ call ∈ (Context.of g).calls.toList, call.table = (seated g c qu)[iu].index →
              ∀ ty', ((Context.of g).nodes[call.results.1 + k]?).map (·.ty) = some ty' →
                ty' = ty)) := by
    intro qu iu hiu lcsU hscU htabU hidx0
    obtain ⟨-, -, opensU, reqsU, ansU, -, hpoU, -, hansU, -⟩ :=
      wanted_placed hcheck hlen hiu hscU
    have hpU : (seatEnv (Context.of g) (seated g c qu)[iu] lcsU).table.protocol =
        .args := by
      show (seated g c qu)[iu].table.protocol = .args
      rw [htabU]
      exact hp
    obtain ⟨takenSl, givenSl, htaken, hglen, hgiven, -⟩ := answers_args hansU hidx0 hpU
    exact ⟨opensU, takenSl, givenSl, hpoU, htaken, hglen, hgiven⟩
  obtain ⟨hq, -⟩ := wanted_placed hcheck hlen hi hlcs
  have hU : ∀ (qu iu : ℕ) (hiu : iu < (seated g c qu).length),
      (seated g c qu)[iu].table.name = callee.name →
      (seated g c qu)[iu].index = ((seated g c q)[i].table.calls[ci]).table ∧
        (seated g c qu)[iu].table = callee :=
    fun qu iu hiu hname => seat_of_callee hcheck hiu hcallee hname
  by_cases hA : keyedArgs (Context.of g) ((seated g c q)[i].table.calls[ci]) callee = []
  · by_cases hR : ((seated g c q)[i].table.calls[ci]).results.2 = 0
    · obtain ⟨hne0, qu, iu, hiu, hidx, htabU, hbU⟩ := hblocks htpos
      have hrun : blk * rowsA.length + jq <
          (seated g c q)[i].height.blocks * rowsA.length := by
        have := Nat.mul_le_mul_right rowsA.length (Nat.succ_le_of_lt hblk)
        rw [Nat.succ_mul] at this
        omega
      have hGlt : record.first + (blk * rowsA.length + jq) <
          (seated g c qu)[iu].height.blocks := by
        rw [htimes] at hbU
        omega
      obtain ⟨Hu, hSu, -⟩ := Held.seat_exists hcheck hsat hiu hGlt
      obtain ⟨opensU, takenSl, givenSl, hpoU, htaken, hglen, hgiven⟩ :=
        hanswerOf qu iu hiu _ hSu.classes htabU (by rw [hidx]; exact hne0)
      exact ⟨record, qu, iu, hiu, hSu.hq, hq, Hu.env.lcs, opensU, takenSl, givenSl, hrec,
        hidx, hSu.classes, hpoU, htaken, hglen, hgiven, hGlt, fun h => absurd hA h,
        fun h => absurd hR h⟩
    · have hrR' : everyBlock (seated g c q)[i].height rowsR ≠ [] := by
        rw [← List.isEmpty_eq_false_iff]
        exact hrR
      have hes' : reqs[ci].1 = [⟨String.ofList callee.name ++ "::ret", .request, resSl.flatten,
          0, everyBlock (seated g c q)[i].height rowsR⟩] := by
        rw [hes]
        simp [hA, hrR', hR]
      have hw := blockStart_getElem? (fun r : List Wanted × ℕ => r.1) reqs hcr (i := 0)
        (by simp [hes'])
      simp only [hes', List.getElem_cons_zero, Nat.add_zero] at hw
      have hjqR : jq < rowsR.length := by omega
      have ht : blk * rowsR.length + jq < (everyBlock (seated g c q)[i].height rowsR).length := by
        rw [everyBlock_length]
        nlinarith
      obtain ⟨hq', j, hj, rfl, -, -, qu, iu, hiu, hqu, lcsU, opensU', reqsU, ansU, htn,
        hscu, -, -, hansu, w', hw', hbw', hG, hkeq⟩ :=
        request_answered hcheck hsat hi hlcs hreqs hw (U := callee.name) (sfx := "::ret")
          (.inr (.inl rfl)) rfl ht
      obtain ⟨hidx, htabU⟩ := hU qu iu hiu htn
      have hne0 := (answers_buses hansu w' hw').1
      have hpU : (seatEnv (Context.of g) (seated g c qu)[iu] lcsU).table.protocol =
          .args := by
        show (seated g c qu)[iu].table.protocol = .args
        rw [htabU]
        exact hp
      obtain ⟨givenSl, hglen, hgiven, hsl, hrows⟩ := answer_ret_eq hansu hne0 hpU hw'
        (by rw [hbw']; show _ = String.ofList (seated g c qu)[iu].table.name ++ _; rw [htn])
      obtain ⟨opensU, takenSl, -, hpoU, htaken, -, -⟩ :=
        hanswerOf qu iu hiu lcsU hscu htabU hne0
      obtain ⟨hGlt, hrowG⟩ := everyBlock_one hrows hG
      dsimp only at hkeq
      rw [hrowG, hsl, everyBlock_at (seated g c q)[i].height rowsR hblk hjqR ht] at hkeq
      have hres : callee.results ≠ [] := by
        intro h0
        rw [h0, List.length_nil] at hrlen
        exact hR hrlen.symm
      rw [hrank _ (.inr ⟨rfl, hres⟩), ← hAR] at hGlt hkeq
      exact ⟨record, qu, iu, hiu, hqu, hq, lcsU, opensU, takenSl, givenSl, hrec, hidx, hscu,
        hpoU, htaken, hglen, hgiven, hGlt, fun h => absurd hA h, fun _ => hkeq.symm⟩
  · have hAe : (keyedArgs (Context.of g) ((seated g c q)[i].table.calls[ci]) callee).isEmpty =
        false := List.isEmpty_eq_false_iff.mpr hA
    have hrA' : everyBlock (seated g c q)[i].height rowsA ≠ [] := by
      rw [← List.isEmpty_eq_false_iff]
      exact hrA
    have hkeyed := keyedArgs_input hA
    by_cases hR : ((seated g c q)[i].table.calls[ci]).results.2 = 0
    · have hes' : reqs[ci].1 = [⟨String.ofList callee.name ++ "::args", .request, argSl.flatten,
          (handedArgs (Context.of g) ((seated g c q)[i].table.calls[ci]) callee).length,
          everyBlock (seated g c q)[i].height rowsA⟩] := by
        rw [hes]
        simp [hAe, hrA', hR]
      have hw := blockStart_getElem? (fun r : List Wanted × ℕ => r.1) reqs hcr (i := 0)
        (by simp [hes'])
      simp only [hes', List.getElem_cons_zero, Nat.add_zero] at hw
      have ht : blk * rowsA.length + jq < (everyBlock (seated g c q)[i].height rowsA).length := by
        rw [everyBlock_length]
        nlinarith
      obtain ⟨hq', j, hj, rfl, -, -, qu, iu, hiu, hqu, lcsU, opensU', reqsU, ansU, htn,
        hscu, -, -, hansu, w', hw', hbw', hG, hkeq⟩ :=
        request_answered hcheck hsat hi hlcs hreqs hw (U := callee.name) (sfx := "::args")
          (.inl rfl) rfl ht
      obtain ⟨hidx, htabU⟩ := hU qu iu hiu htn
      have hne0 := (answers_buses hansu w' hw').1
      have hpU : (seatEnv (Context.of g) (seated g c qu)[iu] lcsU).table.protocol =
          .args := by
        show (seated g c qu)[iu].table.protocol = .args
        rw [htabU]
        exact hp
      obtain ⟨takenSl, htaken, hsl, hrows⟩ := answer_args_eq hansu hne0 hpU hw'
        (by rw [hbw']; show _ = String.ofList (seated g c qu)[iu].table.name ++ _; rw [htn])
      obtain ⟨opensU, -, givenSl, hpoU, -, hglen, hgiven⟩ :=
        hanswerOf qu iu hiu lcsU hscu htabU hne0
      obtain ⟨hGlt, hrowG⟩ := everyBlock_one hrows hG
      dsimp only at hkeq
      rw [hrowG, hsl, everyBlock_at (seated g c q)[i].height rowsA hblk hjq ht] at hkeq
      rw [hrank _ (.inl ⟨rfl, hkeyed⟩)] at hGlt hkeq
      exact ⟨record, qu, iu, hiu, hqu, hq, lcsU, opensU, takenSl, givenSl, hrec, hidx, hscu,
        hpoU, htaken, hglen, hgiven, hGlt, fun _ => hkeq.symm, fun h => absurd hR h⟩
    · have hrR' : everyBlock (seated g c q)[i].height rowsR ≠ [] := by
        rw [← List.isEmpty_eq_false_iff]
        exact hrR
      have hes' : reqs[ci].1 = [⟨String.ofList callee.name ++ "::args", .request, argSl.flatten,
          (handedArgs (Context.of g) ((seated g c q)[i].table.calls[ci]) callee).length,
          everyBlock (seated g c q)[i].height rowsA⟩, ⟨String.ofList callee.name ++ "::ret",
          .request, resSl.flatten, 0, everyBlock (seated g c q)[i].height rowsR⟩] := by
        rw [hes]
        simp [hAe, hrA', hrR', hR]
      have hu : ∀ idx T, g.tables[idx]? = some T → T.name = callee.name →
          T.native = none ∧ T.protocol = .args ∧
            (∃ j < (calleeInputs g T idx).length, (Context.of g).passes idx j = false) ∧
            T.results ≠ [] := by
        intro idx T hT hname
        have h1 := List.getElem?_eq_some_iff.mp hT
        have h2 := List.getElem?_eq_some_iff.mp hcallee
        have hidx := hnames _ _ h1.1 h2.1 (by rw [h1.2, h2.2, hname])
        subst hidx
        rw [hcallee, Option.some.injEq] at hT
        subst hT
        refine ⟨hn, hp, hkeyed, fun h0 => hR ?_⟩
        rw [h0, List.length_nil] at hrlen
        exact hrlen.symm
      obtain ⟨qu, iu, hiu, hqu, hq'', lcsU, opensU, takenSl, givenSl, G, hGdef, htn, hscu, hpoU,
        htaken, hglen, hgiven, hGlt, heqA, heqR⟩ :=
        args_link hcheck hsat hi hlcs hreqs hcr hes' hu hAR hblk hjq
      rw [hrank _ (.inl ⟨rfl, hkeyed⟩)] at hGdef
      subst hGdef
      obtain ⟨hidx, -⟩ := hU qu iu hiu htn
      exact ⟨record, qu, iu, hiu, hqu, hq, lcsU, opensU, takenSl, givenSl, hrec, hidx, hscu,
        hpoU, htaken, hglen, hgiven, hGlt, fun _ => heqA, fun _ => heqR⟩

end Heka.Sound
