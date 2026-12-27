-- SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
-- SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
-- SPDX-License-Identifier: MIT OR Apache-2.0

module

public import Heka.Sound.Callee
public import Heka.Sound.Copies
public import Heka.Sound.Local
public import Heka.Sound.Native
public import Heka.Sound.Program

/-!
# A `:pair` call on Π's buses

The step of a call to a table function that answers by `:pair` needs the block of the callee that
answers it. Such a call passes its arguments and takes its results on one bus, with two emits per
run. The request keys the call's result slots on the call's row and on the row after. The callee's
answer keys its opened states on its loop's opening row and on the row where the states are ready
(`answers_pair`). We show that the two emits of one run meet the two rows of one block of the
answer (`pair_link`).

An ordered bus pairs each emit of a request with the emit of the bus's one answer at the same
rank (`request_answered`). The answer emits two rows per block, which puts the rows of block
`k` at ranks `2k` and `2k + 1`. A request's ranks start at the count of emits of the requests
before it on the bus. Every request on a bus other than the tape bus and the `args` and
`ret` buses emits an even count, because each run of its call emits twice (`wanted_even`,
`table_even`, `placed_even`). The endpoints of a seat's lanes sit on the tape bus, and
the Keccak chiplet's endpoint does not break this count, since it answers. Every request's
first rank is therefore even (`rankBase_even`), and the two emits of one run land on one block.

The step also needs the arguments in the call's result cells on the call's row, where the request
reads them. The rows a request emits on lie on its trace (`request_rows_lt`), where the roots
hold. On the call's row, the `port` roots put each argument into its result's cells
(`port_template`, `needed_port`, `port_hold`), each group of roots being of the kind its demand
names (`records_serves`). The step of a `:pair` call takes these facts to carry each argument to
the callee's opened state and each result back.
-/

@[expose] public section

namespace Heka.Sound

open Statement Hekate Heka.Check

variable {cutBound : ℕ}

variable {ast : ConstraintAst GF256}

/-- `records` accepted: every group of roots is of a kind that serves the demand it names. -/
theorem records_serves {cx : Context} {index : ℕ} {table : Graph.Table} {b : Certificate.Body}
    (h : records cx index table b = .ok ()) {r : Certificate.Roots} (hr : r ∈ b.roots) :
    serves r.kind r.demand = true := by
  unfold records at h
  simp only at h
  obtain ⟨⟨⟩, -, h⟩ := bind_ok.mp h
  obtain ⟨⟨⟩, -, h⟩ := bind_ok.mp h
  obtain ⟨⟨⟩, -, h⟩ := bind_ok.mp h
  obtain ⟨⟨⟩, -, h⟩ := bind_ok.mp h
  obtain ⟨⟨⟩, -, h⟩ := bind_ok.mp h
  obtain ⟨⟨⟩, -, h⟩ := bind_ok.mp h
  obtain ⟨⟨⟩, -, h⟩ := bind_ok.mp h
  obtain ⟨⟨⟩, -, h⟩ := bind_ok.mp h
  obtain ⟨⟨⟩, -, h⟩ := bind_ok.mp h
  obtain ⟨⟨⟩, h, -⟩ := bind_ok.mp h
  have hx := forIn_each (by yields) h r hr
  obtain ⟨⟨⟩, hreq, -⟩ := bind_ok.mp hx
  rwa [require_ok] at hreq

/-- The template of a group of port roots: the call's result node's word against its argument's
word, under the group's gate. -/
theorem port_template {env : Env} {o : Certificate.Offsets} {faces : Array Faces}
    {entries : Array (Option Lowered)} {r : Certificate.Roots} {c k : ℕ}
    (hk : r.kind = .port) (hd : r.demand = .port c k) {wants : List (List Poly)}
    (h : groupTemplates env o faces entries r = .ok wants) :
    ∃ call a w₁ w₂ ws, env.cx.calls[c]? = some call ∧ call.args[k]? = some a ∧
      argWord env faces (.node (call.results.1 + k)) = .ok w₁ ∧ argWord env faces a = .ok w₂ ∧
      wants = [ws] ∧ gatedBy env o r.gate [w₁ + w₂] = .ok ws := by
  unfold groupTemplates at h
  simp only [hk, hd] at h
  cases hcall : env.cx.calls[c]? with
  | none =>
    rw [hcall] at h
    cases h
  | some call =>
    simp only [hcall] at h
    cases ha : call.args[k]? with
    | none =>
      simp only [ha] at h
      cases h
    | some a =>
      simp only [ha] at h
      obtain ⟨w₁, hw₁, h⟩ := bind_ok.mp h
      obtain ⟨w₂, hw₂, h⟩ := bind_ok.mp h
      obtain ⟨ws, hws, h⟩ := bind_ok.mp h
      simp only [pure, Except.pure, Except.ok.injEq] at h
      exact ⟨call, a, w₁, w₂, ws, rfl, ha, hw₁, hw₂, h.symm, hws⟩

/-- A port group is needed on the call's row in each frame of its owner its selector marks. -/
theorem needed_port {env : Env} {r : Certificate.Roots} (hk : r.kind = .port) {c k : ℕ}
    (hd : r.demand = .port c k) {call : Graph.Call} (hcall : env.cx.calls[c]? = some call)
    {record : Certificate.Call} (hrec : env.body.calls.find? (·.index == c) = some record)
    {q : ℕ} {it : Iteration}
    (hit : env.frames.at (call.owner.map (· - env.base.loops)) q = some it)
    (hmk : Graph.marks env.cx.graph it.inside call.selector = some true)
    {rows : List ℕ} (hn : needed env env.body r = .ok rows) :
    it.row + record.row ∈ rows := by
  obtain ⟨scope, at_, hin, hall⟩ := needed_mem hn
  unfold neededIn at hin
  simp only [hk, hd, hcall, hrec, Option.map_some, Option.getD_some] at hin
  obtain ⟨rfl, rfl, -⟩ := within_ok hin
  obtain ⟨o, ho, hmem⟩ := hall it (List.mem_of_getElem? (list_of_at hit))
  simp only [hmk, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at ho
  exact hmem _ ho.symm

/-- On a row where the gate of a call's `port` roots is set, the placement of the call's result
node holds the value its argument's word holds there. This needs the placement to hold some
fitting value of that type on the row. -/
theorem port_hold {env : Env} {o : Certificate.Offsets} {faces : Array Faces}
    {entries : Array (Option Lowered)} {VT : ℕ → ℕ → GF256} {height : ℕ}
    (hgroups : ∀ r ∈ env.body.roots, (∀ m, r.kind = .entry → r.demand = .node m → False) →
      ∃ wants, groupTemplates env o faces entries r = .ok wants ∧ ∃ w ∈ wants,
        (∀ p ∈ w, Proper p.terms) ∧
          ∀ row, row < height → ∀ p ∈ w, eval (rowView ast VT height row) p = 0)
    {r : Certificate.Roots} (hr : r ∈ env.body.roots) (hkind : r.kind = .port) {c k : ℕ}
    (hd : r.demand = .port c k) {call : Graph.Call} (hcall : env.cx.calls[c]? = some call)
    {R : ℕ} (hR : R < height)
    (hon : ∀ s cc, r.gate = .bit s → Check.control env o s = .ok cc →
      eval (rowView ast VT height R) cc ≠ 0)
    {p : Certificate.Place} {ty : Graph.Scalar} {cap budget least : ℕ}
    (hface : faces[call.results.1 + k - env.base.nodes]? =
      some ((placed o p ty false).through (Arena.of ast cap budget least)))
    (hcount : p.count ≤ 256) {out : Graph.Value} (hout : Fits out)
    (hword : ∀ a w, call.args[k]? = some a → argWord env faces a = .ok w →
      eval (rowView ast VT height R) w = face out ∧ Proper w.terms)
    (hsome : ∃ val : Graph.Value, val.scalar = out.scalar ∧ Fits val ∧
      Hold (rowView ast VT height R) (placed o p ty false) val) :
    Hold (rowView ast VT height R) (placed o p ty false) out := by
  obtain ⟨wants, hwants, w', hw', -, hvan⟩ :=
    hgroups r hr (fun m' hk' _ => by rw [hkind] at hk'; cases hk')
  obtain ⟨call', a, w₁, w₂, ws, hcall', ha, hw₁, hw₂, rfl, hgated⟩ := port_template hkind hd hwants
  rw [hcall, Option.some.injEq] at hcall'
  subst hcall'
  have hw₁' : w₁ = ((placed o p ty false).through (Arena.of ast cap budget least)).wordOf := by
    unfold argWord at hw₁
    simp only [hface] at hw₁
    split at hw₁
    · simp only [pure, Except.pure, Except.ok.injEq] at hw₁
      exact hw₁.symm
    · cases hw₁
  subst hw₁'
  rw [List.mem_singleton] at hw'
  subst hw'
  obtain ⟨ew, pw⟩ := hword a w₂ ha hw₂
  obtain ⟨ea, pa⟩ := add_eval (rowView ast VT height R)
    (placed_through_proper o p _ false hcount _) pw
  have hx := gated_vanish hgated pa (hvan R hR) hon
  rw [ea] at hx
  obtain ⟨val, hs, hfit, hhold⟩ := hsome
  refine committed_hold _ hhold hfit hout hs fun _ => ?_
  rw [← eval_wordOf_through (f := placed o p ty false) _
    (fun _ _ hq => rowView_form ast cap budget least VT height R hq)
    (fun b hb => by
      obtain ⟨j, -, rfl⟩ := List.mem_map.mp hb
      exact (cell_eval (fun _ => 0) _ false).2)
    (by simp [placed, hcount]), ← ew]
  exact CharTwo.add_eq_zero.mp hx

/-- On traces Π satisfies, a seat's request emits on rows of its table's trace: every row of the
request, an emit of its ordered selector, lies below the table's height. -/
theorem request_rows_lt {g : Graph} {π : Program} {c : Certificate}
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
    (hq : q < (tableList π h).length) :
    ∀ x ∈ w.rows, x < 2 ^ (tableList π h)[q].1.2 := by
  obtain ⟨hpos, rfl⟩ := List.getElem?_eq_some_iff.mp hw
  have hlen : h.chiplets.length = π.chiplets.length := hsat.1.1.2.1
  obtain ⟨hq', n, opens, reqs', ans, -, -, hreqs', -, hW⟩ :=
    wanted_placed hcheck hlen hi hlcs
  rw [hreqs, Except.ok.injEq] at hreqs'
  subst hreqs'
  have hposW : pos < (reqs.flatMap (·.1) ++ ans).length := by
    rw [List.length_append]
    omega
  have hWpos : (reqs.flatMap (·.1) ++ ans)[pos] = (reqs.flatMap (·.1) : List Wanted)[pos] :=
    List.getElem_append_left hpos
  obtain ⟨j, hj, -, -, -, hnvj, -, hsd, -, hrows⟩ := hW pos hposW
  rw [hWpos] at hsd hrows
  obtain ⟨-, -, -, -, -, hrecv, hsel, -⟩ := ordered_facts hsat.1.2.2.2.2 hj hsd hj rfl
  obtain ⟨-, -, hlt⟩ := endpoint_marks hsat hj hrecv hsel
  intro x hx
  rw [← hrows] at hx
  have := hlt x hx
  rwa [hnvj] at this

theorem pairRows_even (h : Certificate.Height) (L : List ℕ) (a : ℕ) :
    Even (everyBlock h (L.flatMap fun r => [r + a, r + a + 1])).length := by
  rw [everyBlock_length, List.length_flatMap]
  simp only [List.length_cons, List.length_nil, List.map_const', List.sum_replicate, smul_eq_mul]
  exact Nat.even_mul.mpr (.inr (Nat.even_mul.mpr (.inr even_two)))

/-- On a bus other than a table's `args` or `ret` bus, each request among a seat's endpoints emits
twice on every run of its call, an even count. -/
theorem wanted_even {env : Env} {b : Certificate.Body} {o : Certificate.Offsets}
    {h : Certificate.Height} {opens : List ℕ} {reqs : List (List Wanted × ℕ)}
    {ans : List Wanted}
    (hreqs : env.table.calls.zipIdx.mapM (fun x =>
      requests env b o h x.1 (env.base.calls + x.2)) = .ok reqs)
    (hans : answers env b o h opens = .ok ans) {bus : String}
    (hbus : ∀ U : List Char, bus ≠ String.ofList U ++ "::args" ∧
      bus ≠ String.ofList U ++ "::ret") :
    ∀ w ∈ reqs.flatMap (·.1) ++ ans, w.bus = bus → w.side = .request → Even w.rows.length := by
  intro w hw hb hs
  rcases List.mem_append.mp hw with hw | hw
  · obtain ⟨r, hr, hwr⟩ := List.mem_flatMap.mp hw
    obtain ⟨x, -, hrq⟩ := mapM_ok_mem hreqs r hr
    obtain ⟨callee, hcallee, hall⟩ := requests_buses hrq
    rcases (hall w hwr).2 with ⟨-, -, hab⟩ | ⟨hn, hp, -⟩ | ⟨name, n, hn, hm, -⟩
    · rcases hab with hab | hab
      · exact absurd (hb.symm.trans hab) (hbus callee.name).1
      · exact absurd (hb.symm.trans hab) (hbus callee.name).2
    · obtain ⟨record, frames, resSl, hpair⟩ := requests_pair hrq hcallee hn hp
      rw [hpair.2.2.2.2.2.2.2.2.2.2.2] at hwr
      rw [mem_ite_single hwr]
      exact pairRows_even _ _ _
    · obtain ⟨-, record, frames, resSl, hnat⟩ := requests_native hrq hcallee hn hm
      rw [hnat.2.2.2.2.2.2.2.2.2.2] at hwr
      rw [mem_ite_single hwr]
      exact pairRows_even _ _ _
  · rw [(answers_buses hans w hw).2.1] at hs
    cases hs

/-- Each request of a table `program` accepts, on a bus that is neither the tape
bus nor a table's `args` or `ret` bus, emits an even count of times at any height
its shapes are read at. The endpoints of its seats' lanes sit on the tape bus. -/
theorem table_even {cx : Context} (hcx : cx = Context.of cx.graph) {c : Certificate}
    {declared q : ℕ} {t : Table} {before : List PassedStream}
    {out : List (ℕ × ℕ × ℕ) × List Lane × List PassedStream}
    (hprog : program cx c declared q t before cutBound = .ok out) (n : ℕ)
    {bus : String} (hbus : ∀ U : List Char, bus ≠ String.ofList U ++ "::args" ∧
      bus ≠ String.ofList U ++ "::ret") (htape : bus ≠ tapeBus cx) :
    ∀ x ∈ t.buses, x.1 = bus → x.2.rankSide = some .request →
      Even (emitRows n (x.2.selector.bind t.pin)).length := by
  intro x hx hb hs
  obtain ⟨e, he, rfl⟩ := List.getElem_of_mem hx
  obtain ⟨_, _, _, rsq, hrl, -, -, -, hseats⟩ := program_tiles hprog
  obtain ⟨i, hi, hlo, hhi⟩ := seat_cover hprog he
  obtain ⟨seen, -, hc⟩ := hseats i hi (by rw [hrl]; exact hi)
  obtain ⟨links, -, -, -, -, hrec, -, -, -, -, nc, lcs, cl, opens, -, -, hadm, hord, hlcs,
    -, -, -, -, -, -, -, -, hbusOk, -⟩ := checkSeat_ok hc
  obtain ⟨reqs, ans, hreqs, hans, hnext, hall, hlane⟩ :=
    seat_endpoint hbusOk hcx hlcs (records_loops hrec) rfl hord hadm
  obtain ⟨k, rfl⟩ : ∃ k, e = ((seated cx.graph c q)[i]).offsets.endpoints + k :=
    ⟨e - ((seated cx.graph c q)[i]).offsets.endpoints, by omega⟩
  by_cases hk : k < (reqs.flatMap (·.1) ++ ans).length
  · obtain ⟨he', hend⟩ := hall k hk
    obtain ⟨hbus₀, -, -, -, hside₀, c₀, shape₀, hsel₀, -, -, hpin₀, hbd₀, -, hrows₀⟩ :=
      endpoint_ok hend
    rw [hsel₀, Option.bind_some, hpin₀, emitRows_bounded hbd₀ n nc, hrows₀]
    refine wanted_even hreqs hans hbus _ (List.getElem_mem hk) (by rw [← hbus₀]; exact hb) ?_
    rw [hs] at hside₀
    exact (Option.some.inj hside₀).symm
  · obtain ⟨m, rfl⟩ : ∃ m, k = (reqs.flatMap (·.1) ++ ans).length + m :=
      ⟨k - (reqs.flatMap (·.1) ++ ans).length, by omega⟩
    obtain ⟨he', hbd⟩ := hlane m (by omega)
    obtain ⟨hbus', -⟩ := bindDemand_ok hbd
    exact absurd (hb.symm.trans hbus') htape

theorem linkingSpec_response : HekateKeccak.linkingSpec.rankSide = some .response := rfl

/-- On a program `check` accepts, each request of Π on a bus that is neither the tape
bus nor a table's `args` or `ret` bus emits an even count of times, at any heights. -/
theorem placed_even {g : Graph} {π : Program} {c : Certificate}
    (hcheck : check g π c cutBound = .ok ())
    (h : Heights) {bus : String} (hbus : ∀ U : List Char, bus ≠ String.ofList U ++ "::args" ∧
      bus ≠ String.ofList U ++ "::ret") (htape : bus ≠ tapeBus (Context.of g)) :
    ∀ p ∈ π.placed h, p.busId = bus → p.spec.rankSide = some .request → Even p.emits := by
  intro p hp hb hs
  obtain ⟨-, -, -, -, taken, hnat, -, -, rs, -, hw, -, -, -⟩ := check_ok hcheck
  rw [placed_eq] at hp
  obtain ⟨x, hx, hpx⟩ := List.mem_flatMap.mp hp
  obtain ⟨q, hq, rfl⟩ := List.getElem_of_mem hx
  obtain ⟨h1, h2, he⟩ := tableList_getElem π h hq
  rw [he] at hpx
  unfold tableEndpoints at hpx
  obtain ⟨⟨busId, spec⟩, hmem, rfl⟩ := List.mem_map.mp hpx
  by_cases ht : q ∈ taken
  · obtain ⟨got, blocks, hgot, hsame⟩ := natives_taken hnat q ht
    rw [List.getElem?_eq_getElem h1, Option.some.injEq] at hgot
    subst hgot
    obtain ⟨-, -, -, -, -, hbuses, -⟩ := sameTable_ok hsame
    rw [hbuses] at hmem
    simp only [HekateKeccak.table, List.mem_singleton, Prod.mk.injEq] at hmem
    obtain ⟨-, rfl⟩ := hmem
    rw [linkingSpec_response] at hs
    cases hs
  · obtain ⟨a, ha, before, -, -, hrun⟩ := hw.program h1 ht
    exact table_even rfl hrun _ hbus htape _ hmem hb hs

theorem rankBase_even {ps : List Placed} {b : String} {s : Side}
    (h : ∀ p ∈ ps, p.busId = b → p.spec.rankSide = some s → Even p.emits) (k : ℕ) :
    Even (rankBase ps k b s) := by
  rw [rankBase_sum]
  refine Finset.even_sum _ fun j _ => ?_
  unfold emitsOn
  cases hj : ps[j]? with
  | none => exact ⟨0, rfl⟩
  | some p =>
    simp only
    split
    · rename_i hc
      exact h p (List.mem_of_getElem? hj) hc.1 hc.2
    · exact ⟨0, rfl⟩

theorem flatMap_two_length (L : List ℕ) (f g : ℕ → ℕ) :
    (L.flatMap fun r => [f r, g r]).length = 2 * L.length := by
  rw [List.length_flatMap]
  simp only [List.length_cons, List.length_nil, List.map_const', List.sum_replicate, smul_eq_mul]
  ring

theorem flatMap_two_getElem? (L : List ℕ) (f g : ℕ → ℕ) {j : ℕ} (hj : j < L.length) :
    (L.flatMap fun r => [f r, g r])[2 * j]? = some (f L[j]) ∧
      (L.flatMap fun r => [f r, g r])[2 * j + 1]? = some (g L[j]) := by
  induction L generalizing j with
  | nil => exact absurd hj (Nat.not_lt_zero _)
  | cons x L ih =>
    cases j with
    | zero => simp
    | succ j =>
      have := ih (j := j) (by simpa using hj)
      simp only [List.flatMap_cons, List.cons_append, List.nil_append,
        show 2 * (j + 1) = 2 * j + 1 + 1 by ring, List.getElem?_cons_succ, List.getElem_cons_succ]
      exact this

/-- On a program `check` accepts and traces Π satisfies, a run of a call to a table function that
answers by `:pair` meets one block of its callee's seat. On the call's row, the call's result
slots read as the opened states' slots on their loop's opening row. On the row after, they read
as the states' slots on the row where the states are ready at the table's top. -/
theorem pair_link {g : Graph} {π : Program} {c : Certificate}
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
    {ci : ℕ} (hcr : ci < reqs.length) {u : ℕ} {callee : Graph.Table}
    (hcallee : g.tables[u]? = some callee) (hp : callee.protocol = .pair)
    {resSl : List (List Slot)} {L : List ℕ} {a : ℕ}
    (hes : reqs[ci].1 = [⟨String.ofList callee.name ++ "::pair", .request, resSl.flatten, 0,
      everyBlock (seated g c q)[i].height (L.flatMap fun r => [r + a, r + a + 1])⟩])
    {blk jq : ℕ} (hblk : blk < (seated g c q)[i].height.blocks) (hjq : jq < L.length) :
    ∃ (qu iu : ℕ) (hiu : iu < (seated g c qu).length) (hqu : qu < (tableList π h).length)
      (hq : q < (tableList π h).length) (lcsU : Array LoopClasses)
      (opensU : List ℕ) (m : ℕ) (rest : List ℕ) (slotsL : List (List Slot)) (l : ℕ)
      (LL : Graph.Loop) (exit closing G : ℕ),
      (seated g c qu)[iu].index = u ∧ (seated g c qu)[iu].table = callee ∧
      SeatClasses (Context.of g) c π cutBound qu iu (seated g c qu)[iu] lcsU ∧
      pairOpened (seatEnv (Context.of g) (seated g c qu)[iu] lcsU) = .ok opensU ∧
      opensU = m :: rest ∧
      ((seatEnv (Context.of g) (seated g c qu)[iu] lcsU).scopes[m -
        (seatEnv (Context.of g) (seated g c qu)[iu] lcsU).base.nodes]?).getD none = some l ∧
      (seatEnv (Context.of g) (seated g c qu)[iu] lcsU).table.loops[l]? = some LL ∧
      (seatEnv (Context.of g) (seated g c qu)[iu] lcsU).frames.exitAt l 0 = some exit ∧
      (seatEnv (Context.of g) (seated g c qu)[iu] lcsU).ready none
        (m - (seatEnv (Context.of g) (seated g c qu)[iu] lcsU).base.nodes) = some closing ∧
      opensU.mapM (ownSlots (seatEnv (Context.of g) (seated g c qu)[iu] lcsU)
        (seated g c qu)[iu].body (seated g c qu)[iu].offsets) = .ok slotsL ∧
      G < (seated g c qu)[iu].height.blocks ∧
      resSl.flatten.map (slotOn ((tableList π h)[q].1.1.virtualTrace (T q))
          (blk * (seated g c q)[i].height.block + (L[jq] + a))) =
        slotsL.flatten.map (slotOn ((tableList π h)[qu].1.1.virtualTrace (T qu))
          (G * (seated g c qu)[iu].height.block +
            (seatEnv (Context.of g) (seated g c qu)[iu] lcsU).frameRow (some l)
              (exit - LL.trip))) ∧
      resSl.flatten.map (slotOn ((tableList π h)[q].1.1.virtualTrace (T q))
          (blk * (seated g c q)[i].height.block + (L[jq] + a + 1))) =
        slotsL.flatten.map (slotOn ((tableList π h)[qu].1.1.virtualTrace (T qu))
          (G * (seated g c qu)[iu].height.block + closing)) := by
  have hlen : h.chiplets.length = π.chiplets.length := hsat.1.1.2.1
  obtain ⟨hq, -⟩ := wanted_placed hcheck hlen hi hlcs
  have hPlen := flatMap_two_length L (· + a) (· + a + 1)
  obtain ⟨hP0, hP1⟩ := flatMap_two_getElem? L (· + a) (· + a + 1) hjq
  have hw := blockStart_getElem? (fun r : List Wanted × ℕ => r.1) reqs hcr (i := 0)
    (by simp [hes])
  simp only [hes, List.getElem_cons_zero, Nat.add_zero] at hw
  have ht₀ : blk * (L.flatMap fun r => [r + a, r + a + 1]).length + 2 * jq <
      (everyBlock (seated g c q)[i].height (L.flatMap fun r => [r + a, r + a + 1])).length := by
    rw [everyBlock_length, hPlen]
    nlinarith
  have ht₁ : blk * (L.flatMap fun r => [r + a, r + a + 1]).length + (2 * jq + 1) <
      (everyBlock (seated g c q)[i].height (L.flatMap fun r => [r + a, r + a + 1])).length := by
    rw [everyBlock_length, hPlen]
    nlinarith
  obtain ⟨hq₀, j, hj, hjdef, -, -, qu, iu, hiu, hqu, lcsU, opensU, reqsU, ansU, htn,
    hscu, hpou, -, hansu, w', hw', hbw', hG, hkeq⟩ :=
    request_answered hcheck hsat hi hlcs hreqs hw (U := callee.name) (sfx := "::pair")
      (.inr (.inr rfl)) rfl ht₀
  obtain ⟨hq₁, j', hj', hjdef', -, -, qu', iu', hiu', hqu', lcsU', opensU', reqsU', ansU',
    htn', hscu', hpou', -, hansu', w'', hw'', hbw'', hG', hkeq'⟩ :=
    request_answered hcheck hsat hi hlcs hreqs hw (U := callee.name) (sfx := "::pair")
      (.inr (.inr rfl)) rfl ht₁
  obtain ⟨rfl, rfl⟩ := seat_of_name hcheck hiu hiu' (htn.trans htn'.symm)
  obtain rfl := hscu.eq hscu'
  rw [hpou, Except.ok.injEq] at hpou'
  subst hpou'
  rw [hansu, Except.ok.injEq] at hansu'
  subst hansu'
  obtain rfl : j = j' := hjdef.trans hjdef'.symm
  obtain ⟨hidx, htabU⟩ := seat_of_callee hcheck hiu hcallee htn
  have hne0 := (answers_buses hansu w' hw').1
  have hpU : (seatEnv (Context.of g) (seated g c qu)[iu] lcsU).table.protocol = .pair := by
    show (seated g c qu)[iu].table.protocol = .pair
    rw [htabU]
    exact hp
  rcases answers_pair hansu hne0 hpU with ⟨-, rfl⟩ |
    ⟨m, rest, l, LL, exit, fr, closing, slotsL, hops, hl, hLL, hexitOf, hfr, hclose, hsl, hansEq⟩
  · cases hw'
  · obtain ⟨_, _, _, _, _, _, hclU, hloopsU⟩ := id hscu
    have hexit : (seatEnv (Context.of g) (seated g c qu)[iu] lcsU).frames.exitAt l 0 = some exit :=
      (exitOf_at (env := seatEnv (Context.of g) (seated g c qu)[iu] lcsU) hclU
        hloopsU hexitOf).symm
    have hopen : (fr.map (·.row)).getD 0 =
        (seatEnv (Context.of g) (seated g c qu)[iu] lcsU).frameRow (some l)
          (exit - LL.trip) := by
      rw [frameOf_at (env := seatEnv (Context.of g) (seated g c qu)[iu] lcsU)
        hclU hloopsU hfr]
      rfl
    rw [hopen] at hansEq
    subst hansEq
    rw [List.mem_singleton] at hw' hw''
    subst hw' hw''
    have hbus : ∀ U : List Char,
        String.ofList callee.name ++ "::pair" ≠ String.ofList U ++ "::args" ∧
          String.ofList callee.name ++ "::pair" ≠ String.ofList U ++ "::ret" :=
      fun U => ⟨fun h' => (bus_apart (x := U) (y := callee.name)).2.1 h'.symm,
        fun h' => (bus_apart (x := U) (y := callee.name)).2.2 h'.symm⟩
    obtain ⟨r, hr⟩ := rankBase_even
      (placed_even hcheck h hbus fun h' => tape_apart.2.2.1 h'.symm) j
    dsimp only at hkeq hkeq' hG hG'
    have hGlt : r + blk * L.length + jq < (seated g c qu)[iu].height.blocks := by
      have := hG
      simp only [everyBlock_length, List.length_cons, List.length_nil, hPlen] at this
      rw [hr] at this
      nlinarith
    have hrowU : ∀ e (he : e < 2) (hlt : rankBase (π.placed h) j
        (String.ofList callee.name ++ "::pair") .request +
          (blk * (L.flatMap fun r => [r + a, r + a + 1]).length + (2 * jq + e)) <
        (everyBlock (seated g c qu)[iu].height
          [(seatEnv (Context.of g) (seated g c qu)[iu] lcsU).frameRow (some l)
            (exit - LL.trip), closing]).length),
        (everyBlock (seated g c qu)[iu].height
          [(seatEnv (Context.of g) (seated g c qu)[iu] lcsU).frameRow (some l)
            (exit - LL.trip), closing])[rankBase (π.placed h) j
              (String.ofList callee.name ++ "::pair") .request +
              (blk * (L.flatMap fun r => [r + a, r + a + 1]).length + (2 * jq + e))]'hlt =
          (r + blk * L.length + jq) * (seated g c qu)[iu].height.block +
            [(seatEnv (Context.of g) (seated g c qu)[iu] lcsU).frameRow (some l)
              (exit - LL.trip), closing][e]'(by simpa using he) := by
      intro e he hlt
      have := everyBlock_getElem? (seated g c qu)[iu].height
        [(seatEnv (Context.of g) (seated g c qu)[iu] lcsU).frameRow (some l)
          (exit - LL.trip), closing] hGlt (j := e) (by simpa using he)
      rw [show (r + blk * L.length + jq) * List.length
          [(seatEnv (Context.of g) (seated g c qu)[iu] lcsU).frameRow (some l)
            (exit - LL.trip), closing] + e =
          rankBase (π.placed h) j (String.ofList callee.name ++ "::pair") .request +
            (blk * (L.flatMap fun r => [r + a, r + a + 1]).length + (2 * jq + e)) by
        simp only [List.length_cons, List.length_nil, hPlen, hr]
        ring] at this
      exact (List.getElem?_eq_some_iff.mp this).2
    have hrowC : ∀ e (he : e < 2) (hlt : blk * (L.flatMap fun r => [r + a, r + a + 1]).length +
          (2 * jq + e) <
        (everyBlock (seated g c q)[i].height (L.flatMap fun r => [r + a, r + a + 1])).length),
        (everyBlock (seated g c q)[i].height (L.flatMap fun r => [r + a, r + a + 1]))[
          blk * (L.flatMap fun r => [r + a, r + a + 1]).length + (2 * jq + e)]'hlt =
          blk * (seated g c q)[i].height.block + (L[jq] + a + e) := by
      intro e he hlt
      have hPe : (L.flatMap fun r => [r + a, r + a + 1])[2 * jq + e]? = some (L[jq] + a + e) := by
        rcases (by omega : e = 0 ∨ e = 1) with rfl | rfl
        · simpa using hP0
        · simpa using hP1
      have hlt' : 2 * jq + e < (L.flatMap fun r => [r + a, r + a + 1]).length :=
        (List.getElem?_eq_some_iff.mp hPe).1
      have := everyBlock_getElem? (seated g c q)[i].height (L.flatMap fun r => [r + a, r + a + 1])
        hblk hlt'
      rw [(List.getElem?_eq_some_iff.mp hPe).2] at this
      exact (List.getElem?_eq_some_iff.mp this).2
    have hu0 := hrowU 0 (by omega) hG
    have hc0 := hrowC 0 (by omega) ht₀
    have hu1 := hrowU 1 (by omega) hG'
    have hc1 := hrowC 1 (by omega) ht₁
    simp only [Nat.add_zero, List.getElem_cons_zero, List.getElem_cons_succ] at hu0 hc0 hu1 hc1
    rw [hu0, hc0] at hkeq
    rw [hu1, hc1] at hkeq'
    exact ⟨qu, iu, hiu, hqu, hq, lcsU, opensU, m, rest, slotsL, l, LL, exit, closing,
      r + blk * L.length + jq, hidx, htabU, hscu, hpou, hops, hl, hLL, hexit, hclose,
      hsl, hGlt, hkeq, hkeq'⟩

end Heka.Sound
