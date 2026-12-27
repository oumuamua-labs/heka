-- SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
-- SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
-- SPDX-License-Identifier: MIT OR Apache-2.0

module

public import Heka.Sound.Gated
public import Heka.Sound.Held.States
public import Heka.Sound.Link

/-!
# Every seat holds

The steps are proved on a held seat, and the end theorems need one in every block C
gives each table. On a program `check` accepts and traces Π satisfies, every seat holds
in every block C gives it (`Held.seat_exists`). A seat is a table of G that C places in
a table of Π (`Held.Seat`). It carries its environment on the pass classes `checkSeat`
builds for it, the trace and height of its table of Π, C's offsets and height for it,
and the facts its acceptance and the trace give it. Π's table holds the trace at its
height (`table_holds`), and that height fits every block of the seat (`program_fit`).

A held seat's run simulation is well formed (`Held.Seat.wf`). G places the table where `base`
puts it (`placed_getElem?`). `types` makes a node a state or a call's result exactly where a loop
carries it or a call returns into it (`types_table`). `records` lists the table's loops and calls
in order (`records_index`), and `ordered` keeps each call and loop inside its table and scope
(`ordered_call`, `ordered_loop_range`).
-/

@[expose] public section

namespace Heka.Sound

open Statement Hekate Heka.Check

variable {cutBound : ℕ}

/-- `program` accepted: every height at which Π admits the table, its fixed shapes valid and its
boundaries inside, holds every block of each seat. -/
theorem program_fit {cx : Context} {c : Certificate} {declared p : ℕ} {t : Table}
    {passed : List PassedStream} {out : List (ℕ × ℕ × ℕ) × List Lane × List PassedStream}
    (h : program cx c declared p t passed cutBound = .ok out) {s : Seated}
    (hs : s ∈ seated cx.graph c p) {v : ℕ} (hv : v ≤ maxTableVars)
    (hvalid : FixedColumn.ValidAll t.fixed t.virtualLayout v)
    (hb : ∀ b ∈ t.boundaries, b.row < 2 ^ v) :
    s.height.blocks * s.height.block ≤ 2 ^ v := by
  unfold program at h
  simp only at h
  obtain ⟨⟨⟩, -, h⟩ := bind_ok.mp h
  obtain ⟨⟨⟩, -, h⟩ := bind_ok.mp h
  split at h
  · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
  · obtain ⟨⟨⟩, -, h⟩ := bind_ok.mp h
    obtain ⟨⟨⟩, hloop, -⟩ := bind_ok.mp h
    have hx := forIn_each (by yields) hloop s hs
    split at hx
    · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hx
    · rename_i hfind
      by_contra hlt
      have := List.find?_eq_none.mp hfind v (List.mem_range.mpr (by omega))
      rw [Bool.and_eq_true, admits_iff, decide_eq_true_eq] at this
      exact this ⟨by omega, hvalid, hb⟩

/-- Traces Π satisfies hold each table of Π at its height, the main table under the public
inputs and a chiplet under none, and Π admits each table at its height. -/
theorem table_holds {π : Program} {hs : Heights} {pub : List GF256} {T : ℕ → ℕ → ℕ → GF256}
    (hsat : Sat π hs pub T) {q : ℕ} (hq : q < (tableList π hs).length) :
    (tableList π hs)[q].1.1.Holds (T q) (tableList π hs)[q].1.2 (if q = 0 then pub else []) ∧
      (tableList π hs)[q].1.1.Admits (tableList π hs)[q].1.2 ∧
      (tableList π hs)[q].1.2 ≤ maxTableVars := by
  obtain ⟨h1, h2, htl⟩ := tableList_getElem π hs hq
  rw [htl]
  cases q with
  | zero => exact ⟨hsat.2.1, hsat.1.2.2.1, hsat.1.1.1⟩
  | succ k =>
    have hk : k < π.chiplets.length := by simpa using h1
    have hk' : k < hs.chiplets.length := by simpa using h2
    have hget : hs.chiplets.getD k 0 = hs.chiplets[k] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk', Option.getD_some]
    have hh := hsat.2.2.1 k hk
    have ha := (hsat.1.2.2.2.1 k hk).1
    rw [hget] at hh ha
    exact ⟨by simpa using hh, by simpa using ha,
      hsat.1.1.2.2 _ (by simp)⟩

/-- `H` holds the seat `seated` lists `i`-th in table `q` of Π, on traces `T`
that Π satisfies at heights `hs` under public inputs `pub`, with the seat's environment on
the pass classes `checkSeat` builds for it under bound `cutBound`, the table with its trace
and height, the seat's offsets and height, its boundaries accepted under the program's
count of public inputs, and the facts the checker's acceptance and the trace give it. -/
structure Held.Seat (g : Graph) (π : Program) (c : Certificate) (cutBound : ℕ) (hs : Heights)
    (pub : List GF256) (T : ℕ → ℕ → ℕ → GF256) (q i : ℕ) (H : Held) : Prop where
  hi : i < (seated g c q).length
  hq : q < (tableList π hs).length
  env : H.env = seatEnv (Context.of g) (seated g c q)[i] H.env.lcs
  classes : SeatClasses (Context.of g) c π cutBound q i (seated g c q)[i] H.env.lcs
  table : H.t = (tableList π hs)[q].1.1
  trace : H.P = T q
  vars : H.nv = (tableList π hs)[q].1.2
  offsets : H.o = (seated g c q)[i].offsets
  height : H.h = (seated g c q)[i].height
  recordsOk : records (Context.of g) (seated g c q)[i].index (seated g c q)[i].table
    (seated g c q)[i].body = .ok ()
  paths : PathsTake H.env
  declared : ∃ next opens, pairOpened H.env = .ok opens ∧
    boundaries H.env H.cl H.t H.o next π.numPublicInputs H.env.body opens = .ok ()
  facts : H.Facts

/-- Where `ordered` accepts, a loop runs nodes of its table and carries states among them. -/
theorem ordered_loop_range {index : ℕ} {table : Graph.Table} {base : Base}
    (h : ordered index table base = .ok ()) {e : ℕ} {L : Graph.Loop}
    (hL : table.loops[e]? = some L) :
    base.nodes ≤ L.nodes.1 ∧ L.nodes.1 + L.nodes.2 ≤ base.nodes + table.nodes.length ∧
      ∀ st ∈ L.states, L.nodes.1 ≤ st.node ∧ st.node < L.nodes.1 + L.nodes.2 := by
  unfold ordered at h
  simp only at h
  obtain ⟨⟨⟩, -, h⟩ := bind_ok.mp h
  obtain ⟨⟨⟩, -, h⟩ := bind_ok.mp h
  obtain ⟨⟨⟩, -, h⟩ := bind_ok.mp h
  obtain ⟨⟨⟩, hloop, -⟩ := bind_ok.mp h
  have hx := forIn_each (by yields) hloop (L, e) (List.mem_zipIdx_iff_getElem?.mpr hL)
  simp only at hx
  obtain ⟨⟨⟩, h1, hx⟩ := bind_ok.mp hx
  obtain ⟨⟨⟩, h2, -⟩ := bind_ok.mp hx
  rw [require_ok] at h1 h2
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
  rw [List.all_eq_true] at h2
  refine ⟨h1.1.2, h1.2, fun st hst => ?_⟩
  simpa using h2 st hst

/-- On a program `check` accepts and traces Π satisfies, every seat holds in every one of its
blocks. -/
theorem Held.seat_exists {g : Graph} {π : Program} {c : Certificate}
    (hcheck : check g π c cutBound = .ok ()) {hs : Heights} {pub : List GF256}
    {T : ℕ → ℕ → ℕ → GF256} (hsat : Sat π hs pub T) {q i : ℕ} (hi : i < (seated g c q).length)
    {blk : ℕ} (hblk : blk < (seated g c q)[i].height.blocks) :
    ∃ H : Held, H.Seat g π c cutBound hs pub T q i ∧ H.blk = blk := by
  obtain ⟨-, htypes, -, -, taken, -, hhead, -, -⟩ := check_ok hcheck
  obtain ⟨hq0, before, out, hrun⟩ := seated_program hcheck hi
  have hlen : hs.chiplets.length = π.chiplets.length := hsat.1.1.2.1
  have hql : q < (tableList π hs).length := by
    simp only [tableList, List.length_zipIdx, List.length_zip, List.length_cons, hlen]
    simpa using hq0
  obtain ⟨h1, h2, htl⟩ := tableList_getElem π hs hql
  have hrun' : program (Context.of g) c π.numPublicInputs q (tableList π hs)[q].1.1 before
      cutBound = .ok out := by
    rw [htl]
    exact hrun
  obtain ⟨hlay, hshp⟩ := program_seats hrun'
  obtain ⟨_, _, _, rsq, hrl, -, -, -, hseats⟩ := program_tiles hrun'
  obtain ⟨seen, -, hc⟩ := hseats i hi (by rw [hrl]; exact hi)
  obtain ⟨links, hlinks, -, -, -, hrec, hfits, -, -, -, n, lcs, cl, opens, hnv, -, hadmits, hord,
    hlcs, hpaths, hcl, hval, hcop, hinb, hgat, hpo, hbnd, -, hroots, hguarded, -, -⟩ :=
    checkSeat_ok hc
  have hloopsLen := records_loops hrec
  obtain ⟨hhold, hadm, hmax⟩ := table_holds hsat hql
  obtain ⟨faces, entries, hpass, -, hgroups, hdem, hfh⟩ := roots_hold hroots hhold.2.1
  obtain ⟨htabg, hseatg⟩ := seated_spec (List.getElem_mem hi)
  obtain ⟨hinc, hrange⟩ := (records_faces hrec).2
  have harith : ∀ node ∈ (seated g c q)[i].table.nodes, arithmetic node.ty = true :=
    fun node hn => types_arith htypes (List.mem_of_getElem? htabg) hn
  have hcx : ∀ k, k < (seated g c q)[i].table.nodes.length →
      (Context.of g).nodes[(base g (seated g c q)[i].index).nodes + k]? =
        (seated g c q)[i].table.nodes[k]? := by
    intro k hk
    rw [context_nodes htabg hk, List.getElem?_eq_getElem hk]
  have hbound : ∀ b ∈ (tableList π hs)[q].1.1.boundaries, b.row < 2 ^ (tableList π hs)[q].1.2 :=
    fun b hb => (List.forall_iff_forall_mem.mp hhold.2.2.1 b hb).2.1
  refine ⟨⟨seatEnv (Context.of g) (seated g c q)[i] lcs, cl, (tableList π hs)[q].1.1,
    (seated g c q)[i].offsets, (seated g c q)[i].height, n, cutBound, T q, (tableList π hs)[q].1.2,
    if q = 0 then pub else [], faces, entries,
    (seatEnd (Context.of g) c q (tableList π hs)[q].1.1 i).columns -
      (seated g c q)[i].offsets.columns, links, blk⟩,
    ⟨hi, hql, rfl, ⟨_, n, links, by rw [htl]; exact List.getElem?_eq_getElem h1, hnv, hlinks,
      hlcs, hloopsLen⟩,
      rfl, rfl, rfl, rfl, rfl, hrec, paths_frames rfl hlcs hloopsLen hpaths,
      ⟨_, opens, hpo, hbnd⟩, ?_⟩, rfl⟩
  exact {
    trace := hhold
    expander := hadm.2.2.1
    layout := hlay
    shapes := hshp
    fit := program_fit hrun' (List.getElem_mem hi) hmax hadm.2.2.2.1 hbound
    inside := hblk
    pass := hpass
    facesOk := hfh
    pinsOk := ⟨fun _ hf =>
      List.mem_of_mem_drop (List.mem_of_mem_take (List.mem_of_mem_filter hf)),
      (admits_iff.mp hadmits).1.2⟩
    copiesOk := hcop
    valuesOk := hval
    rootsOk := hroots
    liveOk := hcl
    classesOk := hlcs
    guardedOk := guarded_frames rfl hlcs hloopsLen hguarded
    blockOk := hinb
    gatedOk := gated_frames (by exact ⟨fun _ hf =>
        List.mem_of_mem_drop (List.mem_of_mem_take (List.mem_of_mem_filter hf)),
        (admits_iff.mp hadmits).1.2⟩) rfl htabg hlcs hloopsLen hrec
      (fun _ _ hL => (ordered_loop_range hord hL).1) hgat
    claimsOk := hfits
    inc := hinc
    range := hrange
    count := fun p hp => by
      obtain ⟨node, hnode, -, hcnt⟩ := facesHold_face hfh hp
      have := arith_bits_le (harith node (List.mem_of_getElem? hnode))
      omega
    placedSome := fun p hp node hnode R hR =>
      placed_some hhold hadm.2.2.1 hlay hshp hfh hgroups hdem hfits hinc hcx hrange harith hp
        hnode hR
    arith := harith
    context := rfl
    tableAt := htabg
    baseOf := rfl
    typesOk := htypes
    orderedOk := hord
    blocks := records_blocks hrec
    boundariesOk := ⟨_, _, opens, hpo, hbnd⟩
    main := fun h0 => by
      obtain ⟨hgt, body, hh, hb1⟩ := hhead
      have h0' : (seated g c q)[i].index = 0 := h0
      rw [h0'] at hseatg
      rw [List.head?_eq_getElem?] at hh
      rw [hh, Option.some.injEq] at hseatg
      simp only [Certificate.Seat.placed.injEq] at hseatg
      obtain ⟨-, -, rfl, -⟩ := hseatg
      exact hb1
    loopsLen := hloopsLen
    envOf := rfl }

/-- `Graph.placed`'s fold over tables: it pushes one placed table for each, at the node and loop
counts of the tables before it. -/
theorem placed_fold (L : List Graph.Table) (ps : Array Graph.Placed) (n l : ℕ) :
    (L.foldl (init := (ps, n, l)) fun (acc : Array Graph.Placed × ℕ × ℕ) t =>
      (acc.1.push ⟨t, acc.2.1, acc.2.2⟩, acc.2.1 + t.nodes.length,
        acc.2.2 + t.loops.length)).1.size = ps.size + L.length ∧
    (∀ j, j < ps.size →
      (L.foldl (init := (ps, n, l)) fun (acc : Array Graph.Placed × ℕ × ℕ) t =>
        (acc.1.push ⟨t, acc.2.1, acc.2.2⟩, acc.2.1 + t.nodes.length,
          acc.2.2 + t.loops.length)).1[j]? = ps[j]?) ∧
    ∀ i (hi : i < L.length),
      (L.foldl (init := (ps, n, l)) fun (acc : Array Graph.Placed × ℕ × ℕ) t =>
        (acc.1.push ⟨t, acc.2.1, acc.2.2⟩, acc.2.1 + t.nodes.length,
          acc.2.2 + t.loops.length)).1[ps.size + i]? =
        some ⟨L[i], n + ((L.take i).map (·.nodes.length)).sum,
          l + ((L.take i).map (·.loops.length)).sum⟩ := by
  induction L generalizing ps n l with
  | nil => simp
  | cons t L ih =>
    obtain ⟨hs, hp, hn⟩ := ih (ps.push ⟨t, n, l⟩) (n + t.nodes.length) (l + t.loops.length)
    simp only [List.foldl_cons, Array.size_push] at hs hp hn ⊢
    refine ⟨by rw [hs, List.length_cons]; omega, fun j hj => ?_, fun i hi => ?_⟩
    · rw [hp j (by omega), Array.getElem?_push_lt hj, Array.getElem?_eq_getElem hj]
    · cases i with
      | zero =>
        rw [Nat.add_zero, hp ps.size (by omega), Array.getElem?_push_size]
        simp
      | succ i =>
        have := hn i (by simpa using hi)
        rw [show ps.size + (i + 1) = ps.size + 1 + i by omega, this]
        simp [Nat.add_assoc]

/-- G's table `i`, placed by `Graph.placed`, starts at the node and loop `base` gives it. -/
theorem placed_getElem? (g : Graph) {i : ℕ} (hi : i < g.tables.length) :
    g.placed[i]? = some ⟨g.tables[i], (base g i).nodes, (base g i).loops⟩ := by
  have h := (placed_fold g.tables #[] 0 0).2.2 i hi
  simp only [Array.size_empty, Nat.zero_add] at h
  exact h

theorem placed_size (g : Graph) : g.placed.size = g.tables.length := by
  have h := (placed_fold g.tables #[] 0 0).1
  simp only [Array.size_empty, Nat.zero_add] at h
  exact h

/-- `types` accepted, a table's carried and returned nodes and its loops: a node keeps state
where a loop carries it and a returned value where a call returns into it, each loop carries
each node once, and each of its paths passes every state. -/
theorem types_table {g : Graph} (h : types g = .ok ()) {i : ℕ} {t : Graph.Table}
    (ht : g.tables[i]? = some t) :
    (∀ k (hk : k < t.nodes.length), (t.nodes[k].op matches .state) =
      (t.loops.flatMap fun L => L.states.map (·.node)).contains ((base g i).nodes + k)) ∧
    (∀ k (hk : k < t.nodes.length), (t.nodes[k].op matches .returned _) =
      (t.calls.flatMap fun c => List.range' c.results.1 c.results.2).contains
        ((base g i).nodes + k)) ∧
    ∀ L ∈ t.loops, (L.states.map (·.node)).Nodup ∧
      ∀ p ∈ L.paths, p.next.length = L.states.length := by
  unfold types at h
  simp only at h
  obtain ⟨⟨⟩, -, h⟩ := bind_ok.mp h
  obtain ⟨⟨⟩, -, h⟩ := bind_ok.mp h
  obtain ⟨⟨⟩, hloop, -⟩ := bind_ok.mp h
  have hx := forIn_each (by yields) hloop (t, i) (List.mem_zipIdx_iff_getElem?.mpr ht)
  simp only at hx
  obtain ⟨⟨⟩, -, hx⟩ := bind_ok.mp hx
  obtain ⟨⟨⟩, -, hx⟩ := bind_ok.mp hx
  obtain ⟨⟨⟩, hnodes, hx⟩ := bind_ok.mp hx
  obtain ⟨⟨⟩, -, hx⟩ := bind_ok.mp hx
  obtain ⟨⟨⟩, hloops, -⟩ := bind_ok.mp hx
  have hnode : ∀ k (hk : k < t.nodes.length),
      (t.nodes[k].op matches .state) =
        (t.loops.flatMap fun L => L.states.map (·.node)).contains ((base g i).nodes + k) ∧
      (t.nodes[k].op matches .returned _) =
        (t.calls.flatMap fun c => List.range' c.results.1 c.results.2).contains
          ((base g i).nodes + k) := by
    intro k hk
    have hy := forIn_each (by yields) hnodes (t.nodes[k], k)
      (List.mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem hk))
    simp only at hy
    obtain ⟨⟨⟩, -, hy⟩ := bind_ok.mp hy
    obtain ⟨⟨⟩, -, hy⟩ := bind_ok.mp hy
    obtain ⟨⟨⟩, h3, hy⟩ := bind_ok.mp hy
    obtain ⟨⟨⟩, h4, -⟩ := bind_ok.mp hy
    rw [require_ok, beq_iff_eq] at h3 h4
    exact ⟨h3, h4⟩
  refine ⟨fun k hk => (hnode k hk).1, fun k hk => (hnode k hk).2, fun L hL => ?_⟩
  obtain ⟨e, he, rfl⟩ := List.getElem_of_mem hL
  have hy := forIn_each (by yields) hloops (t.loops[e], e)
    (List.mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem he))
  simp only at hy
  obtain ⟨⟨⟩, -, hy⟩ := bind_ok.mp hy
  obtain ⟨⟨⟩, hnd, hy⟩ := bind_ok.mp hy
  obtain ⟨⟨⟩, -, hy⟩ := bind_ok.mp hy
  obtain ⟨⟨⟩, hpaths, -⟩ := bind_ok.mp hy
  rw [require_ok, decide_eq_true_eq] at hnd
  refine ⟨hnd, fun p hp => ?_⟩
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hp
  have hz := forIn_each (by yields) hpaths (t.loops[e].paths[j], j)
    (List.mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem hj))
  simp only at hz
  obtain ⟨⟨⟩, hlen, -⟩ := bind_ok.mp hz
  rw [require_ok, Bool.and_eq_true, beq_iff_eq] at hlen
  exact hlen.2

namespace Held.Seat

variable {g : Graph} {π : Program} {c : Certificate} {hs : Heights} {pub : List GF256}
  {T : ℕ → ℕ → ℕ → GF256} {q i : ℕ} {H : Held}

theorem cx_eq (hS : H.Seat g π c cutBound hs pub T q i) : H.env.cx = Context.of g := by
  rw [hS.env]
  rfl

theorem index_eq (hS : H.Seat g π c cutBound hs pub T q i) :
    H.env.index = ((seated g c q)[i]'hS.hi).index := by
  rw [hS.env]
  rfl

theorem table_eq (hS : H.Seat g π c cutBound hs pub T q i) :
    H.env.table = ((seated g c q)[i]'hS.hi).table := by
  rw [hS.env]
  rfl

theorem base_eq (hS : H.Seat g π c cutBound hs pub T q i) :
    H.env.base = base g ((seated g c q)[i]'hS.hi).index := by
  rw [hS.env]
  rfl

theorem body_eq (hS : H.Seat g π c cutBound hs pub T q i) :
    H.env.body = ((seated g c q)[i]'hS.hi).body := by
  rw [hS.env]
  rfl

/-- Loops the certificate of a held seat records carry
the indices of the loops of its table in order. -/
theorem loops_index (hS : H.Seat g π c cutBound hs pub T q i) :
    H.env.body.loops.map (·.index) = List.range' H.env.base.loops H.env.table.loops.length := by
  obtain ⟨hloops, -⟩ := records_index hS.recordsOk
  rw [show (Context.of g).graph = g from rfl, ← hS.base_eq, ← hS.table_eq, ← hS.body_eq]
    at hloops
  exact hloops

/-- The run simulation of a held seat's table is well formed: G's table placed where `base`
puts it, its loops a forest, its calls, states and returned nodes in their scopes, its records
the table's, its paths decided. -/
theorem wf (hS : H.Seat g π c cutBound hs pub T q i) {pl : Graph.Placed}
    (hpl : g.placed[H.env.index]? = some pl) (tape : List (Option Graph.Value)) :
    (H.sim g pl tape).WF := by
  have hf := hS.facts
  have hcx := hS.cx_eq
  have hidx := hS.index_eq
  have htab := hS.table_eq
  have hbase := hS.base_eq
  have hbody := hS.body_eq
  have hlen := hf.loopsLen
  have hiter := iterations_eq hf.context hf.classesOk hlen
  have hloops := hS.loops_index
  have htabg : g.tables[H.env.index]? = some H.env.table := by
    have := hf.tableAt
    rw [hcx] at this
    exact this
  have hil : H.env.index < g.tables.length := (List.getElem?_eq_some_iff.mp htabg).1
  have hpl' := placed_getElem? g hil
  rw [hpl, Option.some.injEq] at hpl'
  subst hpl'
  have hgt : g.tables[H.env.index] = H.env.table :=
    Option.some.inj ((List.getElem?_eq_getElem hil).symm.trans htabg)
  have hbg : base g H.env.index = H.env.base := by
    rw [hbase, hidx]
  have htypes : types g = .ok () := by
    have := hf.typesOk
    rw [hcx] at this
    exact this
  obtain ⟨hstate, hret, hloopsT⟩ := types_table htypes htabg
  rw [hbg] at hstate hret
  have hord := hf.orderedOk
  exact {
    forest := ordered_forest hord hiter hlen
    node := by
      dsimp only [sim]
      rw [hbg]
    loop := by
      dsimp only [sim]
      rw [hbg]
    table := by
      dsimp only [sim]
      rw [hgt]
    scopes := fun k hk => by
      dsimp only [Sim.scopeOf, sim] at hk ⊢
      rw [hS.env]
      simp [seatEnv, Env.of, ← htab, hk]
    results := fun c' hc' _ m h1 h2 => by
      obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hc'
      exact (ordered_call hord hk).2.2.2.2 m h1 h2
    callsIn := fun c' hc' => by
      obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hc'
      obtain ⟨-, h1, h2, -⟩ := ordered_call hord hk
      exact ⟨h1, h2⟩
    owners := fun c' hc' l hl => by
      obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hc'
      exact (ordered_call hord hk).1 l hl
    parents := fun e L hL p hp => ((ordered_loop hord hL).1 p hp).1
    returnedIn := fun k node hk ⟨j, hj⟩ => by
      dsimp only [sim] at hk ⊢
      obtain ⟨hkl, rfl⟩ := List.getElem?_eq_some_iff.mp hk
      have := hret k hkl
      rw [hj] at this
      have hmem : H.env.base.nodes + k ∈
          H.env.table.calls.flatMap fun c => List.range' c.results.1 c.results.2 := by
        simpa using this.symm
      obtain ⟨c', hc', hd⟩ := List.mem_flatMap.mp hmem
      obtain ⟨d, hd, he⟩ := List.mem_range'.mp hd
      exact ⟨c', hc', by omega, by omega⟩
    statesIn := fun k node hk hop => by
      dsimp only [sim] at hk ⊢
      obtain ⟨hkl, rfl⟩ := List.getElem?_eq_some_iff.mp hk
      have := hstate k hkl
      rw [hop] at this
      have hmem : H.env.base.nodes + k ∈
          H.env.table.loops.flatMap fun L => L.states.map (·.node) := by
        simpa using this.symm
      obtain ⟨L, hL, hst⟩ := List.mem_flatMap.mp hmem
      obtain ⟨st, hst, hnode⟩ := List.mem_map.mp hst
      obtain ⟨e, he, rfl⟩ := List.getElem_of_mem hL
      refine ⟨e, _, List.getElem?_eq_getElem he, ⟨st, hst, hnode⟩, ?_⟩
      rw [← hnode]
      exact ordered_states hord (List.getElem?_eq_getElem he) st hst
    envOf := by
      dsimp only [sim]
      conv_lhs => rw [hS.env]
      rw [hcx, hidx, htab, hbase, hbody]
      rfl
    graph := by
      dsimp only [sim]
      rw [hcx]
      rfl
    iters := hiter
    loopsLen := hlen
    loopIndex := fun e he => by
      dsimp only [sim] at he ⊢
      have he' : e < H.env.table.loops.length := hlen ▸ he
      have := congrArg (·[e]?) hloops
      simp only [List.getElem?_map, List.getElem?_eq_getElem he, Option.map_some] at this
      simpa [List.getElem?_range', he'] using this
    paths := hS.paths
    pathLen := fun e L hL p hp => ((hloopsT L (List.mem_of_getElem? hL)).2 p hp)
    statesNodup := fun e L hL => (hloopsT L (List.mem_of_getElem? hL)).1
    statesRange := fun e L hL => (ordered_loop_range hord hL).2.2
    loopsIn := fun e L hL => ⟨(ordered_loop_range hord hL).1, (ordered_loop_range hord hL).2.1⟩
    arith := hf.arith }

end Held.Seat

end Heka.Sound
