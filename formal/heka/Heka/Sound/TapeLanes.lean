-- SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
-- SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
-- SPDX-License-Identifier: MIT OR Apache-2.0

module

public import Heka.Sound.Held.Calls
public import Heka.Sound.Passed
public import Heka.Sound.TapeWalk

/-!
# Lanes whose keys agree

`check` accepts lanes on the tape bus, and the proof of the bus must know which of their
emits can carry one key. It reads the balance of the bus one key at a time, and for the key of
a follower's emit it has to find a holder that emits that key too. This module proves the two
facts that step needs, from the checker's rules alone. Two emits of followers whose keys open
with the same three numbers are one emit of one lane (`TapeWalk.follower_unique`), and two
holders whose keys open alike hold one cell, on one row of one seat (`TapeWalk.holders_agree`).

Both facts rest on what a lane binds. `TapeWalk.Checked` gathers what the walk's acceptance
gives of a seat, and `Checked.lane_kind` reads a lane off its bind. In the circuit's body
a lane binds a stream that reads its tape in a loop at table top, each emit on the row of one
pass, or an input on its own row. In a table function it binds a stream passed to the table by
tape, each emit in the block that answers the call on one pass. Those passes lie in the window
of the stream's tape (`TapeWalk.passed_window`), the call's operand being live on every pass
the call runs on, and a stream is passed by one call at one operand (`TapeWalk.passed_unique`),
`named` counting its node once among the operands of the body (`named_once`).

Lanes that name one reader therefore sit in one seat and read one cell, and two of their
emits on one row read one slot (`TapeWalk.lanes_agree`). A holder's key opens with the row of
its emit, the row of its followers and a channel. `bindings` holds a channel below `2 ^ 64`
to one holder for each row of followers, and `bindLane` holds any other channel to carry
the number of its reader, which makes two holders whose keys open alike name one reader. For
followers, `bindings` holds every emit to read a slot that the follower's reader shares with
one holder's (`TapeWalk.follower_bound`). The holder's key gives the slot back, no three
readers are bound on one slot, and the follower is the one lane of its reader on that slot.

The proof of the tape bus counts each key with these facts. No other follower
emits the key of a follower's emit, hence a holder emits it, and every
holder whose key opens alike holds the cell that one holds, on the same row.
-/

@[expose] public section

namespace Heka.Sound

open Statement Hekate Heka.Check

variable {cutBound : ℕ}

theorem base_zero (g : Graph) : base g 0 = ⟨0, 0, 0, 0⟩ := by
  simp [base]

/-- Node that `offered` gives for a call's operand is that operand, a `stream` node with a tape
record in the loop the call runs in, a loop at table top, and `counts` holds one for it. -/
theorem offered_spec {main : Graph.Table} {counts : Array ℕ} {c : Graph.Call} {a : Graph.Arg}
    {m : ℕ} (h : offered main counts c a = some m) :
    ∃ l, c.owner = some l ∧ a = .node m ∧ (main.loops[l]?).any (·.parent.isNone) = true ∧
      scope main m = some l ∧ (main.nodes[m]?).any (·.op matches .stream) = true ∧
      main.tapes.any (·.1 == m) = true ∧ counts[m]? = some 1 := by
  unfold offered at h
  split at h
  · rename_i l m' hown
    split at h
    · rename_i hcond
      simp only [Option.some.injEq] at h
      subst h
      simp only [Bool.and_eq_true, beq_iff_eq] at hcond
      obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := hcond
      exact ⟨l, hown, rfl, h1, h2, h3, h4, h5⟩
    · cases h
  · cases h

/-- Fold that adds one at a node's place for each operand naming the node holds,
at each place, what it started with and the count of the operands that name it. -/
theorem foldl_counts {f : Array ℕ → Graph.Arg → Array ℕ}
    (hnode : ∀ counts k, f counts (.node k) = counts.modify k (· + 1))
    (hconst : ∀ counts k, f counts (.const k) = counts) (m : ℕ) :
    ∀ (ops : List Graph.Arg) (init : Array ℕ),
      (ops.foldl f init)[m]? = (init[m]?).map (· + ops.countP (isNode m))
  | [], init => by simp
  | a :: ops, init => by
    rw [List.foldl_cons, foldl_counts hnode hconst m ops, List.countP_cons]
    cases a with
    | node k =>
      rw [hnode, Array.getElem?_modify]
      by_cases hk : k = m
      · subst hk
        simp only [isNode, beq_self_eq_true, ↓reduceIte, Option.map_map]
        congr 1
        funext x
        simp only [Function.comp_apply]
        omega
      · have hb : (k == m) = false := by simpa using hk
        simp [isNode, hb, hk]
    | const k =>
      rw [hconst]
      simp [isNode]

/-- Count that `named` holds for a node, in a table whose first node is node
`0`, is the count of the operands in the table's records that name the node. -/
theorem named_count {table : Graph.Table} {m n : ℕ} (h : (named table 0)[m]? = some n) :
    n = (table.nodes.flatMap (·.args) ++ table.effects.flatMap (·.args) ++
      table.calls.flatMap (·.args) ++
      table.loops.flatMap (fun L => L.states.map (·.start) ++ L.paths.flatMap (·.next) ++
        L.exit) ++ table.results).countP (isNode m) := by
  unfold named at h
  simp only at h
  rw [foldl_counts (fun counts k => by simp) (fun counts k => rfl) m] at h
  rw [Array.getElem?_replicate] at h
  split at h
  · simpa using h.symm
  · cases h

/-- Node that `named` counts once is an operand of one call of the table at most, at one place. -/
theorem named_once {table : Graph.Table} {m : ℕ} (h : (named table 0)[m]? = some 1)
    {i i' j j' : ℕ} {c c' : Graph.Call} (hc : table.calls[i]? = some c)
    (hc' : table.calls[i']? = some c') (hj : c.args[j]? = some (.node m))
    (hj' : c'.args[j']? = some (.node m)) : i = i' ∧ j = j' := by
  have hn := named_count h
  have hle : (table.calls.flatMap (·.args)).countP (isNode m) ≤ 1 := by
    rw [List.countP_append, List.countP_append, List.countP_append, List.countP_append] at hn
    omega
  have hm : isNode m (.node m) = true := by simp [isNode]
  obtain ⟨rfl, hle'⟩ := countP_flatMap_once hle hc hc' (List.mem_of_getElem? hj)
    (List.mem_of_getElem? hj') hm hm
  rw [hc, Option.some.injEq] at hc'
  subst hc'
  exact ⟨rfl, countP_once hle' hj hj' hm hm⟩

/-- Table of a seat of the circuit's body is G's first table. -/
theorem main_table {g : Graph} {c : Certificate} {q i : ℕ} (hi : i < (seated g c q).length)
    (h0 : (seated g c q)[i].index = 0) {main : Graph.Table} (hmain : g.tables[0]? = some main) :
    (seated g c q)[i].table = main := by
  have h := (seated_spec (List.getElem_mem hi)).1
  rw [h0, hmain] at h
  exact (Option.some.inj h).symm

/-- Number that a holder's key opens with on an emit is the emit's row. -/
theorem ownRow_at {count row rows u : ℕ} (hu : u < count) :
    (ownRow count row rows).at u = ((row + rows * u : ℕ) : ℤ) := by
  unfold ownRow Affine.at
  by_cases hc : count = 1
  · obtain rfl : u = 0 := by omega
    simp [hc]
  · simp [hc]

/-- Two emits of a lane that reads each of its slots once read different slots. -/
theorem emits_inj {L : Lane}
    (hnd : (List.range' L.emits.first L.emits.count L.emits.step).Nodup) {t t' : ℕ}
    (ht : t < L.count) (ht' : t' < L.count)
    (h : (L.slot : ℤ) + L.stride * t = L.slot + L.stride * t') : t = t' := by
  by_cases h0 : L.stride = 0
  · have he : L.emits = ⟨L.slot, 0, L.count⟩ := by
      unfold Lane.emits slotProgression
      simp [h0]
    rw [he] at hnd
    have hlen : (List.range' L.slot L.count 0).length = L.count := List.length_range' ..
    exact (hnd.getElem_inj_iff (hi := by rw [hlen]; exact ht)
      (hj := by rw [hlen]; exact ht')).mp (by simp)
  · have h2 : L.stride * (t : ℤ) = L.stride * (t' : ℤ) := by linarith
    exact_mod_cast mul_left_cancel₀ h0 h2

namespace TapeWalk

variable {g : Graph} {π : Program} {c : Certificate}

/-- Facts the walk's acceptance of a seat gives of it, the seat in place `i` of table `q` of
Π. `t` is that table, `n` the height the checker reads the seat at, `lcs` its pass classes
and `cl` its class liveness. The seat's lanes are those `bindLanes` gives it on the streams
the circuit's body passes by tape, and Π holds the endpoint of each (`bindDemand`). -/
structure Checked (W : TapeWalk g π c cutBound) {q i : ℕ} (hi : i < (seated g c q).length)
    (t : Table) (n : ℕ) (lcs : Array LoopClasses) (cl : ClassLiveness) : Prop where
  table : (π.main :: π.chiplets)[q]? = some t
  classes : SeatClasses (Context.of g) c π cutBound q i (seated g c q)[i] lcs
  recorded : records (Context.of g) (seated g c q)[i].index (seated g c q)[i].table
    (seated g c q)[i].body = .ok ()
  order : ordered (seated g c q)[i].index (seated g c q)[i].table
    (base g (seated g c q)[i].index) = .ok ()
  live : classLiveness (seatEnv (Context.of g) (seated g c q)[i] lcs) = .ok cl
  bounded : ∃ opens, boundaries (seatEnv (Context.of g) (seated g c q)[i] lcs) cl t
    (seated g c q)[i].offsets (seatEnd (Context.of g) c q t i) π.numPublicInputs
    (seated g c q)[i].body opens = .ok ()
  block : 0 < (seated g c q)[i].height.block
  lanes : bindLanes (seatEnv (Context.of g) (seated g c q)[i] lcs) t (seated g c q)[i].offsets
    (seatEnd (Context.of g) c q t i) n (seated g c q)[i].height W.passed cutBound =
      .ok (W.lanes q i)
  demands : ∀ m (hm : m < (W.lanes q i).length),
    ∃ he : (seatEnd (Context.of g) c q t i).endpoints - (W.lanes q i).length + m <
        t.buses.length,
      bindDemand (seatEnv (Context.of g) (seated g c q)[i] lcs) t (seated g c q)[i].offsets
        (seatEnd (Context.of g) c q t i) n (seated g c q)[i].body (W.lanes q i)[m]
        (t.buses[(seatEnd (Context.of g) c q t i).endpoints - (W.lanes q i).length + m]).1
        (t.buses[(seatEnd (Context.of g) c q t i).endpoints - (W.lanes q i).length + m]).2
        cutBound = .ok ()

/-- Every seat of the walk has the facts of `Checked`,
for one table, height, classes and liveness. -/
theorem checked (W : TapeWalk g π c cutBound) {q i : ℕ} (hi : i < (seated g c q).length) :
    ∃ t n lcs cl, W.Checked hi t n lcs cl := by
  obtain ⟨t, before, calls, found, ht, hc, -, -⟩ := W.seat q i hi
  obtain ⟨links, hlinks, -, -, -, hrec, -, -, -, -, n, lcs, cl, opens, hnv, -, -, hord, hlcs,
    -, hlive, -, -, -, -, -, hbd, -, -, -, -, -, hblock⟩ := checkSeat_ok hc
  have hcls : SeatClasses (Context.of g) c π cutBound q i (seated g c q)[i] lcs :=
    ⟨t, n, links, ht, hnv, hlinks, hlcs, records_loops hrec⟩
  obtain ⟨t1, n1, lcs1, ht1, hn1, hcls1, hlanes⟩ := W.seat_lanes hi
  obtain ⟨t2, n2, lcs2, ht2, hn2, hcls2, -, -, hdem⟩ := W.seat_demands hi
  obtain rfl : t1 = t := Option.some.inj (ht1.symm.trans ht)
  obtain rfl : t2 = t1 := Option.some.inj (ht2.symm.trans ht)
  obtain rfl : n1 = n := Option.some.inj (hn1.symm.trans hnv)
  obtain rfl : n2 = n1 := Option.some.inj (hn2.symm.trans hnv)
  obtain rfl := hcls1.eq hcls
  obtain rfl := hcls2.eq hcls
  exact ⟨_, _, _, cl, ⟨ht, hcls, hrec, hord, hlive, ⟨opens, hbd⟩, hblock, hlanes, hdem⟩⟩

/-- Lane of a seat is the lane `bindLane` gives one bind C lists for the seat with
one of the seat's last endpoints in Π, the endpoint `bindDemand` holds to the lane. -/
theorem Checked.lane {W : TapeWalk g π c cutBound} {q i : ℕ} {hi : i < (seated g c q).length}
    {t : Table} {n : ℕ} {lcs : Array LoopClasses} {cl : ClassLiveness}
    (hC : W.Checked hi t n lcs cl) {m : ℕ} {L : Lane} (hL : (W.lanes q i)[m]? = some L) :
    ∃ d, (seated g c q)[i].body.binds[m]? = some d ∧
      ∃ he : (seatEnd (Context.of g) c q t i).endpoints - (W.lanes q i).length + m <
          t.buses.length,
        bindLane (seatEnv (Context.of g) (seated g c q)[i] lcs) t n (seated g c q)[i].height
          W.passed d
          (t.buses[(seatEnd (Context.of g) c q t i).endpoints - (W.lanes q i).length + m]).2
          cutBound = .ok L ∧
        bindDemand (seatEnv (Context.of g) (seated g c q)[i] lcs) t (seated g c q)[i].offsets
          (seatEnd (Context.of g) c q t i) n (seated g c q)[i].body L
          (t.buses[(seatEnd (Context.of g) c q t i).endpoints - (W.lanes q i).length + m]).1
          (t.buses[(seatEnd (Context.of g) c q t i).endpoints - (W.lanes q i).length + m]).2
          cutBound = .ok () := by
  obtain ⟨hm, rfl⟩ := List.getElem?_eq_some_iff.mp hL
  obtain ⟨-, hall⟩ := bindLanes_ok hC.lanes
  obtain ⟨d, he, hd, hbl⟩ := hall m hm
  obtain ⟨_, hdem⟩ := hC.demands m hm
  exact ⟨d, hd, he, hbl, hdem⟩

/-- Some seat is the circuit's body, and `passedStreams` on it gives the walk's streams. -/
theorem main_checked (W : TapeWalk g π c cutBound) :
    ∃ i, ∃ hi : i < (seated g c 0).length, ∃ t n lcs cl, (seated g c 0)[i].index = 0 ∧
      W.Checked hi t n lcs cl ∧
      passedStreams (seatEnv (Context.of g) (seated g c 0)[i] lcs) (seated g c 0)[i].body =
        .ok W.passed := by
  obtain ⟨i, hi, lcs, hidx, hcls, hps⟩ := W.main_passed
  obtain ⟨t, n, lcs', cl, hC⟩ := W.checked hi
  obtain rfl := hcls.eq hC.classes
  exact ⟨i, hi, t, n, _, cl, hidx, hC, hps⟩

/-- Stream of the walk is one a call of the circuit's body passes by tape at an operand. -/
theorem passed_at (W : TapeWalk g π c cutBound) {H : PassedStream} (hH : H ∈ W.passed) :
    ∃ i, ∃ hi : i < (seated g c 0).length, ∃ t n lcs cl a j, (seated g c 0)[i].index = 0 ∧
      W.Checked hi t n lcs cl ∧
      PassedAt (seatEnv (Context.of g) (seated g c 0)[i] lcs) (seated g c 0)[i].body a j H := by
  obtain ⟨i, hi, t, n, lcs, cl, hidx, hC, hps⟩ := W.main_checked
  obtain ⟨a, j, hP⟩ := (passedStreams_ok hps).1 H hH
  exact ⟨i, hi, t, n, lcs, cl, a, j, hidx, hC, hP⟩

/-- Stream that a call of the circuit's body passes by tape is a `stream` node of the loop the call
runs in, a loop at table top, and `named` counts it once among the operands of the body. -/
theorem passed_offered {i : ℕ} (hi : i < (seated g c 0).length)
    (hidx : (seated g c 0)[i].index = 0) {lcs : Array LoopClasses} {a j : ℕ} {H : PassedStream}
    (hP : PassedAt (seatEnv (Context.of g) (seated g c 0)[i] lcs) (seated g c 0)[i].body a j H) :
    ∃ cl l, (seated g c 0)[i].table.calls[a]? = some cl ∧
      cl.args[j]? = some (.node H.stream) ∧ cl.owner = some l ∧
      ((seated g c 0)[i].table.loops[l]?).any (·.parent.isNone) = true ∧
      scope (seated g c 0)[i].table H.stream = some l ∧
      ((seated g c 0)[i].table.nodes[H.stream]?).any (·.op matches .stream) = true ∧
      (named (seated g c 0)[i].table 0)[H.stream]? = some 1 := by
  obtain ⟨cl, -, -, -, -, -, hcl, harg, hpass, -⟩ := hP
  have hpass' : (Context.of g).passes cl.table j = true := hpass
  obtain ⟨main, rest, tu, hg, -, -, -, -, -, hoff⟩ := passes_spec hpass'
  have h0 := (seated_spec (List.getElem_mem hi)).1
  rw [hidx, hg, List.getElem?_cons_zero, Option.some.injEq] at h0
  have hcl' : (seated g c 0)[i].table.calls[a]? = some cl := hcl
  obtain ⟨a0, m, ha0, hoffered⟩ := hoff cl (by rw [h0]; exact List.mem_of_getElem? hcl') rfl
  rw [harg, Option.some.injEq] at ha0
  subst ha0
  obtain ⟨l, hown, hnode, hpar, hscope, hstream, -, hcount⟩ := offered_spec hoffered
  obtain rfl : H.stream = m := by simpa using hnode
  rw [h0] at hpar hscope hstream hcount
  exact ⟨cl, l, hcl', harg, hown, hpar, hscope, hstream, hcount⟩

/-- Streams of the walk on one node are one, a stream being passed by one call at one operand. -/
theorem passed_unique (W : TapeWalk g π c cutBound) {H H' : PassedStream} (hH : H ∈ W.passed)
    (hH' : H' ∈ W.passed) (hs : H.stream = H'.stream) : H = H' := by
  obtain ⟨i, hi, t, n, lcs, cl, hidx, hC, hps⟩ := W.main_checked
  obtain ⟨a, j, hP⟩ := (passedStreams_ok hps).1 H hH
  obtain ⟨a', j', hP'⟩ := (passedStreams_ok hps).1 H' hH'
  obtain ⟨cl, l, hcl, harg, -, -, -, -, hcount⟩ := passed_offered hi hidx hP
  obtain ⟨cl', l', hcl', harg', -⟩ := passed_offered hi hidx hP'
  rw [← hs] at harg'
  obtain ⟨rfl, rfl⟩ := named_once hcount hcl hcl' harg harg'
  exact hP.unique hP'

/-- Stream passed by tape reads a slot of its tape on each pass its call runs on. -/
theorem passed_window (W : TapeWalk g π c cutBound) {H : PassedStream} (hH : H ∈ W.passed)
    {p : ℕ} (hp : p ∈ H.runs.flatMap passesOf) :
    H.tape.first ≤ p ∧ p < H.tape.first + H.tape.count ∧ 0 ≤ tapeSlot H.tape p := by
  obtain ⟨i, hi, t, n, lcs, cl, a, j, hidx, hC, hP⟩ := W.passed_at hH
  obtain ⟨t', n', links, -, -, -, hcl, hlen⟩ := hC.classes
  have hbase : base (Context.of g).graph (seated g c 0)[i].index = ⟨0, 0, 0, 0⟩ := by
    rw [hidx]
    exact base_zero g
  have hbn : (seatEnv (Context.of g) (seated g c 0)[i] lcs).base.nodes = 0 := by
    show (base (Context.of g).graph (seated g c 0)[i].index).nodes = 0
    rw [hbase]
  have hbl : (seatEnv (Context.of g) (seated g c 0)[i] lcs).base.loops = 0 := by
    show (base (Context.of g).graph (seated g c 0)[i].index).loops = 0
    rw [hbase]
  obtain ⟨c0, l, hcall, harg, hown, hpar, hscope, hstream, -⟩ := passed_offered hi hidx hP
  obtain ⟨-, -, -, -, x, -, -, -, -, -, -, -, -, -, hx, htape, -⟩ := id hP
  obtain ⟨c1, frames, hc1, -, -, -, hframes, -, -, hpasses, -⟩ :=
    hP.runs rfl hcl hlen rfl hC.order
  obtain rfl : c1 = c0 := Option.some.inj (hc1.symm.trans hcall)
  obtain ⟨jq, hjq, hpl, -⟩ := hpasses p hp
  have howner : c1.owner.map (· - (seatEnv (Context.of g) (seated g c 0)[i] lcs).base.loops) =
      some l := by
    rw [hown, Option.map_some, hbl]
    rfl
  have hll : l < (seated g c 0)[i].table.loops.length := by
    by_contra hge
    rw [List.getElem?_eq_none (by omega)] at hpar
    simp at hpar
  have hsize := (passClasses_at hcl hlen).1
  have hlk : l < lcs.size := by omega
  obtain ⟨-, -, -, -, hparK, -⟩ := loop_at hcl hlen hll hlk
  have hparN : lcs[l].parent = none := by
    rw [List.getElem?_eq_getElem hll] at hpar
    simp only [Option.any_some, Option.isNone_iff_eq_none] at hpar
    rw [hparK, hpar]
    rfl
  have hpq : [p] = [frames[jq]] := by
    rw [howner] at hpl
    exact passList_top hcl hlen hlk hparN hpl
  have hpq' : p = frames[jq] := by simpa using hpq
  have hqmem : p ∈ frames := hpq' ▸ List.getElem_mem hjq
  rw [hframes] at hqmem
  obtain ⟨hqr, hqm⟩ := List.mem_filter.mp hqmem
  have hclosed : cl.Closed (seatEnv (Context.of g) (seated g c 0)[i] lcs) :=
    classLiveness_closed rfl hcl hlen hC.order (records_blocks hC.recorded) rfl hC.live
  obtain ⟨seeds, hseeds, -, hseed, hreads⟩ := hclosed
  obtain ⟨it, b, hit, hmk, hread⟩ := seeds_call hseeds hcall (List.mem_range.mp hqr)
  rw [hit, Option.bind_some, beq_iff_eq] at hqm
  rw [hmk, Option.some.injEq] at hqm
  obtain ⟨tg, htg, hall⟩ := hseed _ (hread hqm j H.stream harg)
  obtain ⟨k, p', rfl⟩ := target_some rfl htg
  obtain ⟨mm, hmm, hkm, -, hhi, hloc, -⟩ := target_spec htg
  simp only [Graph.Arg.node.injEq] at hmm
  subst mm
  rw [hbn] at hkm hhi
  obtain rfl : k = H.stream := by omega
  have hkn : H.stream < (seated g c 0)[i].table.nodes.length := by
    rw [Nat.zero_add] at hhi
    exact hhi
  have hsc : ((seatEnv (Context.of g) (seated g c 0)[i] lcs).scopes[H.stream]?).getD none =
      some l := by
    rw [seatEnv, scopes_of hkn, hbase]
    simpa using hscope
  rw [hsc, howner, locate_self, Option.some.injEq] at hloc
  subst hloc
  obtain ⟨hlive, -⟩ := hall _ _ rfl
  obtain ⟨rs, hrs, -⟩ := hreads _ _ hlive
  have hop : (seated g c 0)[i].table.nodes[H.stream].op = .stream := by
    rw [List.getElem?_eq_getElem hkn] at hstream
    simp only [Option.any_some] at hstream
    generalize (seated g c 0)[i].table.nodes[H.stream].op = op at hstream ⊢
    cases op <;> first | rfl | simp at hstream
  rw [howner] at hit
  have hit' : (seatEnv (Context.of g) (seated g c 0)[i] lcs).frames.at
      (((seatEnv (Context.of g) (seated g c 0)[i] lcs).scopes[H.stream]?).getD none) p =
        some it := by
    rw [hsc]
    exact hit
  obtain ⟨l', -, htp | ⟨hnone, -⟩⟩ := stepReads_stream
    (env := seatEnv (Context.of g) (seated g c 0)[i] lcs) hkn hop hit' hrs
  · obtain ⟨m, tp, hfind, h1, h2, h3⟩ := htp
    rw [hbn, Nat.zero_add] at hfind
    rw [hx, Option.some.injEq] at hfind
    have hidx' := at_index (iterations_eq
      (env := seatEnv (Context.of g) (seated g c 0)[i] lcs) rfl hcl hlen) hlen hit
    rw [htape, hfind]
    rw [hidx'] at h1 h2 h3
    exact ⟨h1, h2, h3⟩
  · rw [hbn, Nat.zero_add] at hnone
    rw [hx] at hnone
    cases hnone

/-- Two passes of a stream passed by tape that its runs rank alike are one pass. -/
theorem passed_rank_inj (W : TapeWalk g π c cutBound) {H : PassedStream} (hH : H ∈ W.passed)
    {p p' : ℕ} (hp : p ∈ H.runs.flatMap passesOf) (hp' : p' ∈ H.runs.flatMap passesOf)
    (h : runRank H.runs p = runRank H.runs p') : p = p' := by
  obtain ⟨i, hi, t, n, lcs, cl, a, j, hidx, hC, hP⟩ := W.passed_at hH
  obtain ⟨t', n', links, -, -, -, hcl, hlen⟩ := hC.classes
  obtain ⟨c1, frames, -, -, -, -, -, -, -, hpasses, -⟩ := hP.runs rfl hcl hlen rfl hC.order
  obtain ⟨jq, hjq, hpl, hr⟩ := hpasses p hp
  obtain ⟨jq', hjq', hpl', hr'⟩ := hpasses p' hp'
  rw [hr, hr', Option.some.injEq] at h
  subst h
  rw [hpl, Option.some.injEq] at hpl'
  simpa using hpl'

/-- `bindings` checks the readers of the tape of
the circuit's body, its inputs and streams apart. -/
theorem readers (W : TapeWalk g π c cutBound) :
    ∃ main, g.tables[0]? = some main ∧ ∃ R : Readers (Context.of g) W.passed W.all main,
      (R.inputs ++ R.streams).Pairwise Apart := by
  obtain ⟨i, hi, t, n, lcs, cl, hidx, hC, -⟩ := W.main_checked
  have h0 := (seated_spec (List.getElem_mem hi)).1
  rw [hidx] at h0
  obtain ⟨R⟩ := (bindings_ok W.bound).2 _ h0
  obtain ⟨opens, hbd⟩ := hC.bounded
  have htape := boundaries_tape hbd
  exact ⟨_, h0, R, R.pairwise (R.inputs_apart fun k k' node node' slot slot' v hk hk' hop hop'
    hv hv' => tape_inputs htape hk hk' hop hop' hv hv')⟩

/-- Reader a lane of a seat binds, by the seat and the node the lane names. In the circuit's
body it is a stream that reads a tape in a loop at table top and that no call passes by tape,
each emit on the row of one pass of that loop, or an input at table top, on its own row.
In a table function it is a stream passed to it by tape, each emit in the cell of the input
the stream is passed at, on that input's row in the block that answers the call on one pass. -/
theorem Checked.lane_kind {W : TapeWalk g π c cutBound} {q i : ℕ}
    {hi : i < (seated g c q).length} {t : Table} {n : ℕ} {lcs : Array LoopClasses}
    {cl : ClassLiveness} (hC : W.Checked hi t n lcs cl) {m : ℕ} {L : Lane}
    (hL : (W.lanes q i)[m]? = some L) :
    0 < L.count ∧
    (((seated g c q)[i].index = 0 ∧ ∃ x l, ∃ hl : l < lcs.size,
        (seated g c q)[i].table.tapes.find? (·.1 == L.node) = some x ∧
        W.passed.any (·.stream == L.node) = false ∧
        ((seatEnv (Context.of g) (seated g c q)[i] lcs).scopes[L.node]?).getD none = some l ∧
        lcs[l].parent = none ∧ 0 < lcs[l].block ∧ L.cell = L.node ∧
        ∀ u < L.count, ∃ p, x.2.first ≤ p ∧ p < x.2.first + x.2.count ∧
          (L.slot : ℤ) + L.stride * u = tapeSlot x.2 p ∧
          L.row + L.rows * u = lcs[l].start + p * lcs[l].block +
            (seatEnv (Context.of g) (seated g c q)[i] lcs).row L.node) ∨
      ((seated g c q)[i].index = 0 ∧ ∃ node,
        (seated g c q)[i].table.tapes.find? (·.1 == L.node) = none ∧
        (seated g c q)[i].table.nodes[L.node]? = some node ∧ node.op = .input L.slot ∧
        ((seatEnv (Context.of g) (seated g c q)[i] lcs).scopes[L.node]?).getD none = none ∧
        L.count = 1 ∧ L.cell = L.node ∧
        L.row = (seatEnv (Context.of g) (seated g c q)[i] lcs).row L.node) ∨
      ((seated g c q)[i].index ≠ 0 ∧ ∃ H ∈ W.passed, H.stream = L.node ∧
        H.callee = (seated g c q)[i].index ∧ L.cell = H.input ∧
        ∀ u < L.count, ∃ p rank, p ∈ H.runs.flatMap passesOf ∧
          runRank H.runs p = some rank ∧ (L.slot : ℤ) + L.stride * u = tapeSlot H.tape p ∧
          L.row + L.rows * u = (H.first + rank) * (seated g c q)[i].height.block +
            (seatEnv (Context.of g) (seated g c q)[i] lcs).row
              (H.input - (seatEnv (Context.of g) (seated g c q)[i] lcs).base.nodes))) := by
  obtain ⟨d, -, _, hbl, -⟩ := hC.lane hL
  obtain ⟨hnode, -, hcount, hbe, -⟩ := bindLane_ok hbl
  obtain ⟨t', n', links, -, -, -, hcl, hlen⟩ := hC.classes
  have hbn : (seated g c q)[i].index = 0 →
      (seatEnv (Context.of g) (seated g c q)[i] lcs).base.nodes = 0 := by
    intro h0
    show (base (Context.of g).graph (seated g c q)[i].index).nodes = 0
    rw [h0]
    simp [base]
  obtain ⟨hpos, hstep, h1 | h2 | h3⟩ := bindEmits_ok hbe
  all_goals refine ⟨by omega, ?_⟩
  · obtain ⟨hidx, x, lc, hfind, hany, hlc, hpar, hon1, hon2, hcell, hslot, hstride, hrow,
      hrows⟩ := h1
    rw [hbn hidx, Nat.sub_zero] at hlc hrow
    rw [← hnode] at hfind hany hlc hrow hcell
    obtain ⟨l, hsc, hl⟩ := Option.bind_eq_some_iff.mp hlc
    have hl' : lcs[l]? = some lc := hl
    obtain ⟨hlk, rfl⟩ := Array.getElem?_eq_some_iff.mp hl'
    have hsize := (passClasses_at hcl hlen).1
    have hll : l < (seated g c q)[i].table.loops.length := by omega
    obtain ⟨-, -, -, hblk, -⟩ := loop_at hcl hlen hll hlk
    have hbpos : 0 < lcs[l].block := by
      rw [hblk]
      exact records_blocks hC.recorded _ (List.getElem_mem _)
    simp only [streamsOn, decide_eq_true_eq] at hon1 hon2
    refine .inl ⟨hidx, x, l, hlk, hfind, hany, hsc, hpar, hbpos, hcell, fun u hu => ?_⟩
    have hmul : d.step * u ≤ d.step * (d.count - 1) := Nat.mul_le_mul_left _ (by omega)
    have hcomm : d.step * (d.count - 1) = (d.count - 1) * d.step := Nat.mul_comm _ _
    refine ⟨d.first + d.step * u, by omega, by omega, ?_, ?_⟩
    · rw [hslot, hstride, Int.toNat_of_nonneg hon1.2.2]
      unfold tapeSlot
      push_cast
      ring
    · rw [hrow, hrows]
      ring
  · obtain ⟨hidx, hfind, hle, hop, hsc, hfirst, hcount1, hcell, hstride, hrow, hrows⟩ := h2
    rw [hbn hidx, Nat.sub_zero] at hop hsc hrow
    rw [← hnode] at hfind hop hsc hrow hcell
    rw [show (seatEnv (Context.of g) (seated g c q)[i] lcs).nodes =
      (seated g c q)[i].table.nodes.toArray from rfl, List.getElem?_toArray] at hop
    obtain ⟨node, hn, hno⟩ := Option.map_eq_some_iff.mp hop
    exact .inr (.inl ⟨hidx, node, hfind, hn, hno, hsc, by rw [hcount, hcount1], hcell, hrow⟩)
  · obtain ⟨hidx, H, rank, hfind, hrank, hcov, hends, hcell, hslot, hstride, hrow, hrows⟩ := h3
    have hH : H ∈ W.passed := List.mem_of_find?_eq_some hfind
    have hpred := List.find?_some hfind
    simp only [Bool.and_eq_true, beq_iff_eq] at hpred
    obtain ⟨i0, hi0, t0, n0, lcs0, cl0, a, j, hidx0, hC0, hP⟩ := W.passed_at hH
    obtain ⟨t0', n0', links0, -, -, -, hcl0, hlen0⟩ := hC0.classes
    obtain ⟨c1, frames, -, -, -, -, -, hnd, ⟨ρ, hρ⟩, -, -⟩ :=
      hP.runs rfl hcl0 hlen0 rfl hC0.order
    have hbr := bind_ranks hρ hnd hstep hcov hends
    have h0 := (W.passed_window hH (by simpa using (hbr 0 hpos).1)).2.2
    refine .inr (.inr ⟨hidx, H, hH, hpred.1.trans hnode.symm, hpred.2, hcell, fun u hu => ?_⟩)
    obtain ⟨hmem, hrk⟩ := hbr u (by omega)
    refine ⟨_, _, hmem, hrk, ?_, ?_⟩
    · rw [hslot, hstride, Int.toNat_of_nonneg h0]
      unfold tapeSlot
      push_cast
      ring
    · rw [hrow, hrows]
      ring

/-- Two lanes that name one reader sit in one seat and read one cell,
and two of their emits on one row of that seat read one tape slot. -/
theorem lanes_agree (W : TapeWalk g π c cutBound) {q i m q' i' m' : ℕ} {L L' : Lane}
    (hi : i < (seated g c q).length) (hi' : i' < (seated g c q').length)
    (hL : (W.lanes q i)[m]? = some L) (hL' : (W.lanes q' i')[m']? = some L')
    (hnode : L.node = L'.node) :
    q = q' ∧ i = i' ∧ L.cell = L'.cell ∧
      ∀ u < L.count, ∀ u' < L'.count, L.row + L.rows * u = L'.row + L'.rows * u' →
        (L.slot : ℤ) + L.stride * u = L'.slot + L'.stride * u' := by
  obtain ⟨t, n, lcs, cl, hC⟩ := W.checked hi
  obtain ⟨t', n', lcs', cl', hC'⟩ := W.checked hi'
  rcases (hC.lane_kind hL).2 with
    ⟨hidx, x, l, hl, hfind, hany, hsc, hpar, hblk, hcell, hemit⟩ |
    ⟨hidx, node, hfind, hn, hop, hsc, hcount, hcell, hrow⟩ |
    ⟨hidx, H, hH, hstream, hcallee, hcell, hemit⟩ <;>
  rcases (hC'.lane_kind hL').2 with
    ⟨hidx', x', l', hl', hfind', hany', hsc', hpar', hblk', hcell', hemit'⟩ |
    ⟨hidx', node', hfind', hn', hop', hsc', hcount', hcell', hrow'⟩ |
    ⟨hidx', H', hH', hstream', hcallee', hcell', hemit'⟩
  · obtain ⟨rfl, rfl⟩ := seat_index_unique hi hi' (hidx.trans hidx'.symm)
    obtain rfl := hC.classes.eq hC'.classes
    rw [hnode, hfind', Option.some.injEq] at hfind
    subst hfind
    rw [hnode, hsc', Option.some.injEq] at hsc
    subst hsc
    refine ⟨rfl, rfl, hcell.trans (hnode.trans hcell'.symm), fun u hu u' hu' hrows => ?_⟩
    obtain ⟨p, -, -, hs, hr⟩ := hemit u hu
    obtain ⟨p', -, -, hs', hr'⟩ := hemit' u' hu'
    rw [hnode] at hr
    have hpp : p * lcs[l'].block = p' * lcs[l'].block := by omega
    rw [hs, hs', Nat.eq_of_mul_eq_mul_right hblk hpp]
  · obtain ⟨rfl, rfl⟩ := seat_index_unique hi hi' (hidx.trans hidx'.symm)
    rw [hnode, hfind'] at hfind
    cases hfind
  · exact absurd (by simpa [hstream', hnode] using List.any_eq_false.mp hany H' hH') id
  · obtain ⟨rfl, rfl⟩ := seat_index_unique hi hi' (hidx.trans hidx'.symm)
    rw [hnode, hfind'] at hfind
    cases hfind
  · obtain ⟨rfl, rfl⟩ := seat_index_unique hi hi' (hidx.trans hidx'.symm)
    rw [hnode, hn', Option.some.injEq] at hn
    subst hn
    rw [hop', Graph.Op.input.injEq] at hop
    refine ⟨rfl, rfl, hcell.trans (hnode.trans hcell'.symm), fun u hu u' hu' _ => ?_⟩
    obtain rfl : u = 0 := by omega
    obtain rfl : u' = 0 := by omega
    simp [hop]
  · obtain ⟨i0, hi0, t0, n0, lcs0, cl0, a, j, hidx0, hC0, hP⟩ := W.passed_at hH'
    obtain ⟨-, -, -, -, x, -, -, -, -, -, -, -, -, -, hx, -⟩ := hP
    obtain ⟨rfl, rfl⟩ := seat_index_unique hi hi0 (hidx.trans hidx0.symm)
    have hx' : (seated g c 0)[i].table.tapes.find? (·.1 == L.node) = some x := by
      rw [hnode, ← hstream']
      exact hx
    rw [hfind] at hx'
    cases hx'
  · exact absurd (by simpa [hstream, hnode] using List.any_eq_false.mp hany' H hH) id
  · obtain ⟨i0, hi0, t0, n0, lcs0, cl0, a, j, hidx0, hC0, hP⟩ := W.passed_at hH
    obtain ⟨-, -, -, -, x, -, -, -, -, -, -, -, -, -, hx, -⟩ := hP
    obtain ⟨rfl, rfl⟩ := seat_index_unique hi' hi0 (hidx'.trans hidx0.symm)
    have hx' : (seated g c 0)[i'].table.tapes.find? (·.1 == L'.node) = some x := by
      rw [← hnode, ← hstream]
      exact hx
    rw [hfind'] at hx'
    cases hx'
  · obtain rfl := W.passed_unique hH hH' (hstream.trans (hnode.trans hstream'.symm))
    obtain ⟨rfl, rfl⟩ := seat_index_unique hi hi' (hcallee.symm.trans hcallee')
    obtain rfl := hC.classes.eq hC'.classes
    refine ⟨rfl, rfl, hcell.trans hcell'.symm, fun u hu u' hu' hrows => ?_⟩
    obtain ⟨p, rank, hp, hrk, hs, hr⟩ := hemit u hu
    obtain ⟨p', rank', hp', hrk', hs', hr'⟩ := hemit' u' hu'
    have hmul : (H.first + rank) * (seated g c q)[i].height.block =
        (H.first + rank') * (seated g c q)[i].height.block := by omega
    have hrr : rank = rank' := by
      have := Nat.eq_of_mul_eq_mul_right hC.block hmul
      omega
    rw [hs, hs', W.passed_rank_inj hH hp hp' (by rw [hrk, hrk', hrr])]

/-- Two holders whose keys open with the same three numbers on two emits hold one reader's
cell there. They sit in one seat, on one row of it, and read one cell and one tape slot. -/
theorem holders_agree (W : TapeWalk g π c cutBound) {q i m q' i' m' : ℕ} {h h' : Lane}
    (hi : i < (seated g c q).length) (hi' : i' < (seated g c q').length)
    (hL : (W.lanes q i)[m]? = some h) (hL' : (W.lanes q' i')[m']? = some h')
    (hr : h.role = .holder) (hr' : h'.role = .holder) {u u' : ℕ} (hu : u < h.count)
    (hu' : u' < h'.count) (hkey : h.keyAt u = h'.keyAt u') :
    q = q' ∧ i = i' ∧ h.cell = h'.cell ∧ h.row + h.rows * u = h'.row + h'.rows * u' ∧
      (h.slot : ℤ) + h.stride * u = h'.slot + h'.stride * u' := by
  obtain ⟨t, n, lcs, cl, hC⟩ := W.checked hi
  obtain ⟨t', n', lcs', cl', hC'⟩ := W.checked hi'
  obtain ⟨d, -, _, hbl, -⟩ := hC.lane hL
  obtain ⟨d', -, _, hbl', -⟩ := hC'.lane hL'
  obtain ⟨-, -, -, -, -, hh⟩ := bindLane_ok hbl
  obtain ⟨-, -, -, -, -, hh'⟩ := bindLane_ok hbl'
  obtain ⟨hx, hzs, hlow, hown⟩ := hh hr
  obtain ⟨hx', hzs', hlow', hown'⟩ := hh' hr'
  simp only [Lane.keyAt, Prod.mk.injEq] at hkey
  obtain ⟨hkx, hky, hkz⟩ := hkey
  have hrow : h.row + h.rows * u = h'.row + h'.rows * u' := by
    rw [hx, hx', ownRow_at hu, ownRow_at hu'] at hkx
    exact_mod_cast hkx
  have hz : h.z.first = h'.z.first := by
    simp only [Affine.at, hzs, hzs', zero_mul, add_zero] at hkz
    exact_mod_cast hkz
  have hnode : h.node = h'.node := by
    by_cases hlt : h.z.first < 2 ^ 64
    · obtain ⟨hys, -⟩ := hlow hlt
      obtain ⟨hys', -⟩ := hlow' (by rw [← hz]; exact hlt)
      have hy : h.y.first = h'.y.first := by
        simp only [Affine.at, hys, hys', zero_mul, add_zero] at hky
        exact_mod_cast hky
      have hnd := (bindings_ok W.bound).1
      rw [List.nodup_iff_count_le_one] at hnd
      have hcnt := hnd (h.z.first * 2 ^ 64 + h.y.first)
      rw [List.count_filterMap] at hcnt
      obtain ⟨rfl, rfl, rfl⟩ := W.once hcnt hi hi' hL hL' (by simpa [hr] using hlt)
        (by simpa [hr', ← hz, ← hy] using hlt)
      rw [Option.some.inj (hL.symm.trans hL')]
    · have h1 := hown hlt
      have h2 := hown' (by rw [← hz]; exact hlt)
      omega
  obtain ⟨rfl, rfl, hcell, hslots⟩ := W.lanes_agree hi hi' hL hL' hnode
  exact ⟨rfl, rfl, hcell, hrow, hslots u hu u' hu' hrow⟩

/-- Lane of the walk names the node of a reader of the circuit's body, an input or a stream. -/
theorem lane_reader (W : TapeWalk g π c cutBound) {main : Graph.Table}
    (hmain : g.tables[0]? = some main) (R : Readers (Context.of g) W.passed W.all main)
    {q i m : ℕ} {L : Lane} (hi : i < (seated g c q).length)
    (hL : (W.lanes q i)[m]? = some L) : ∃ B ∈ R.inputs ++ R.streams, B.node = L.node := by
  obtain ⟨t, n, lcs, cl, hC⟩ := W.checked hi
  obtain ⟨hpos, h1 | h2 | h3⟩ := hC.lane_kind hL
  · obtain ⟨hidx, x, l, hl, hfind, hany, -⟩ := h1
    rw [main_table hi hidx hmain] at hfind
    have hx := List.mem_of_find?_eq_some hfind
    have hx1 : x.1 = L.node := by simpa using List.find?_some hfind
    refine ⟨_, List.mem_append_right _ ((R.mem_streams _).mpr ⟨x, hx, .inl ⟨?_, rfl⟩⟩), hx1⟩
    rw [List.find?_eq_none]
    intro H hH
    rw [hx1]
    exact List.any_eq_false.mp hany H hH
  · obtain ⟨hidx, node, -, hn, hop, -⟩ := h2
    rw [main_table hi hidx hmain] at hn
    exact ⟨_, List.mem_append_left _
      ((R.mem_inputs _).mpr ⟨L.node, node, L.slot, hn, hop, rfl⟩), rfl⟩
  · obtain ⟨hidx, H, hH, hstream, -, -, hemit⟩ := h3
    obtain ⟨p, rank, hp, -⟩ := hemit 0 hpos
    obtain ⟨r, hr, -⟩ := List.mem_flatMap.mp hp
    obtain ⟨i0, hi0, t0, n0, lcs0, cl0, a, j, hidx0, hC0, hP⟩ := W.passed_at hH
    obtain ⟨-, -, -, -, x, -, -, -, -, -, -, -, -, -, hx, -⟩ := hP
    have hx' : main.tapes.find? (·.1 == H.stream) = some x := by
      rw [← main_table hi0 hidx0 hmain]
      exact hx
    have hxm := List.mem_of_find?_eq_some hx'
    have hx1 : x.1 = H.stream := by simpa using List.find?_some hx'
    cases hfind : W.passed.find? (·.stream == x.1) with
    | none =>
      exact absurd (by simpa using hx1.symm) (List.find?_eq_none.mp hfind H hH)
    | some H' =>
      have hH' := List.mem_of_find?_eq_some hfind
      have hs' : H'.stream = x.1 := by simpa using List.find?_some hfind
      obtain rfl := W.passed_unique hH' hH (hs'.trans hx1)
      exact ⟨_, List.mem_append_right _
        ((R.mem_streams _).mpr ⟨x, hxm, .inr ⟨H', hfind, r, hr, rfl⟩⟩), hx1.trans hstream⟩

/-- Each emit of a follower reads a slot that a reader of its node and a reader of another
node both read as the first slot of an element. The follower is the one lane of the first
that reads the slot, and the one lane of the second that reads it is a holder, whose
key opens there with the three numbers the follower's key opens with on its emit. -/
theorem follower_bound (W : TapeWalk g π c cutBound) {main : Graph.Table}
    (hmain : g.tables[0]? = some main) (R : Readers (Context.of g) W.passed W.all main)
    (hap : (R.inputs ++ R.streams).Pairwise Apart) {q i m : ℕ} {f : Lane}
    (hi : i < (seated g c q).length) (hL : (W.lanes q i)[m]? = some f)
    (hr : f.role = .follower) {t : ℕ} (ht : t < f.count) :
    ∃ s : ℕ, (s : ℤ) = f.slot + f.stride * t ∧ f.emitOf s = t ∧
      ∃ P ∈ R.inputs ++ R.streams, ∃ A ∈ R.inputs ++ R.streams, P.low s ∧ A.low s ∧
        P.node ≠ A.node ∧ P.lanes.filter (·.emits.contains s) = [f] ∧
        ∃ h, A.lanes.filter (·.emits.contains s) = [h] ∧ h.role = .holder ∧
          h.keyAt (h.emitOf s) = f.keyAt t := by
  obtain ⟨B, hB, hBn⟩ := W.lane_reader hmain R hi hL
  have hfall : f ∈ W.all := W.mem_all.mpr ⟨q, i, hi, List.mem_of_getElem? hL⟩
  have hfB : f ∈ B.lanes := by
    rw [R.lanes_eq hB]
    exact List.mem_filter.mpr ⟨hfall, by simpa using hBn.symm⟩
  obtain ⟨hnd, hcount, hcover⟩ := loose_cover hap R.loose hB hfB hr
  have hnn : 0 ≤ (f.slot : ℤ) + f.stride * t :=
    slotProgression_full (t := ⟨0, f.slot, f.stride, f.count⟩) hcount ht
  obtain ⟨s, hs⟩ := Int.eq_ofNat_of_zero_le hnn
  have hmem : s ∈ List.range' f.emits.first f.emits.count f.emits.step :=
    (mem_emits f s).mpr ⟨t, ht, hs.symm⟩
  obtain ⟨ht0, hs0⟩ := emitOf_mem hmem
  have hemit : f.emitOf s = t := emits_inj hnd ht0 ht (by rw [← hs0, hs])
  obtain ⟨P, hP, A, hA, hPn, hAn, hPl, hAl, -, a, b, hfa, hfb, hrole, hkey⟩ := hcover s hmem
  have hfP : f ∈ P.lanes.filter (·.emits.contains s) := by
    rw [R.lanes_eq hP]
    exact List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨hfall, by simpa using (hPn.trans hBn).symm⟩,
      contains_iff_mem.mpr hmem⟩
  rw [hfa, List.mem_singleton] at hfP
  subst hfP
  refine ⟨s, hs.symm, hemit, P, hP, A, hA, hPl, hAl, fun e => hAn (e ▸ hPn), hfa, b, hfb, ?_, ?_⟩
  · rw [hr] at hrole
    cases hb : b.role with
    | holder => rfl
    | follower => exact absurd hb.symm hrole
  · rw [← hkey, hemit]

/-- Two emits of followers whose keys open with the same three numbers are one emit of one lane. -/
theorem follower_unique (W : TapeWalk g π c cutBound) {main : Graph.Table}
    (hmain : g.tables[0]? = some main) (R : Readers (Context.of g) W.passed W.all main)
    (hap : (R.inputs ++ R.streams).Pairwise Apart) {q i m q' i' m' : ℕ} {f f' : Lane}
    (hi : i < (seated g c q).length) (hi' : i' < (seated g c q').length)
    (hL : (W.lanes q i)[m]? = some f) (hL' : (W.lanes q' i')[m']? = some f')
    (hr : f.role = .follower) (hr' : f'.role = .follower) {t t' : ℕ} (ht : t < f.count)
    (ht' : t' < f'.count) (hkey : f.keyAt t = f'.keyAt t') :
    q = q' ∧ i = i' ∧ m = m' ∧ t = t' := by
  obtain ⟨s, hs, hemit, P, hP, A, hA, hPl, hAl, hPA, hfP, h, hfA, hh, hhk⟩ :=
    W.follower_bound hmain R hap hi hL hr ht
  obtain ⟨s', hs', hemit', P', hP', A', hA', hPl', hAl', hPA', hfP', h', hfA', hh', hhk'⟩ :=
    W.follower_bound hmain R hap hi' hL' hr' ht'
  have hocc : ∀ {X : TapeReader} {L : Lane} {v : ℕ}, X ∈ R.inputs ++ R.streams →
      X.lanes.filter (·.emits.contains v) = [L] →
      (∃ (qh ih mh : ℕ), ih < (seated g c qh).length ∧ (W.lanes qh ih)[mh]? = some L) ∧
        L.emitOf v < L.count ∧ (v : ℤ) = L.slot + L.stride * (L.emitOf v : ℕ) := by
    intro X L v hX hf
    have hmemf : L ∈ X.lanes.filter (·.emits.contains v) := by
      rw [hf]
      exact List.mem_singleton_self _
    obtain ⟨hLX, hcon⟩ := List.mem_filter.mp hmemf
    rw [R.lanes_eq hX] at hLX
    obtain ⟨qh, ih, hih, hLm⟩ := W.mem_all.mp (List.mem_filter.mp hLX).1
    obtain ⟨mh, hmh⟩ := List.getElem?_of_mem hLm
    exact ⟨⟨qh, ih, mh, hih, hmh⟩, emitOf_mem (contains_iff_mem.mp hcon)⟩
  obtain ⟨⟨qh, ih, mh, hih, hLh⟩, hu, hsu⟩ := hocc hA hfA
  obtain ⟨⟨qh', ih', mh', hih', hLh'⟩, hu', hsu'⟩ := hocc hA' hfA'
  obtain ⟨-, -, -, -, hslot⟩ := W.holders_agree hih hih' hLh hLh' hh hh' hu hu'
    (by rw [hhk, hhk', hkey])
  obtain rfl : s = s' := by
    have : (s : ℤ) = s' := by rw [hsu, hsu', hslot]
    exact_mod_cast this
  have hPP : P = P' := by
    rcases bound_of_pairwise hap hP hP' hPl hPl' with e | b1
    · exact e
    · have b2 := (bound_of_pairwise hap hP hA hPl hAl).resolve_left fun e => hPA (e ▸ rfl)
      rcases bound_of_pairwise hap hP' hA hPl' hAl with e | b3
      · subst e
        rw [hfP', List.cons.injEq] at hfA
        rw [← hfA.1, hr'] at hh
        cases hh
      · exact (bound_three b1 b2 b3).elim
  subst hPP
  rw [hfP, List.cons.injEq] at hfP'
  obtain rfl := hfP'.1
  have hfilter : W.all.filter (fun L => L.emits.contains s && L.node == P.node) = [f] := by
    rw [← List.filter_filter, ← R.lanes_eq hP]
    exact hfP
  have hcnt : W.all.countP (fun L => L.emits.contains s && L.node == P.node) ≤ 1 := by
    rw [List.countP_eq_length_filter, hfilter]
    exact le_refl _
  have hpf : (f.emits.contains s && f.node == P.node) = true := by
    have : f ∈ W.all.filter (fun L => L.emits.contains s && L.node == P.node) := by
      rw [hfilter]
      exact List.mem_singleton_self _
    exact (List.mem_filter.mp this).2
  obtain ⟨rfl, rfl, rfl⟩ := W.once hcnt hi hi' hL hL' hpf hpf
  exact ⟨rfl, rfl, rfl, by rw [← hemit, ← hemit']⟩

end TapeWalk

end Heka.Sound
