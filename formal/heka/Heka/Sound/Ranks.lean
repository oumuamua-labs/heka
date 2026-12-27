-- SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
-- SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
-- SPDX-License-Identifier: MIT OR Apache-2.0

module

public import Heka.Sound.Link

/-!
# The rank a call's requests start at

The step of a call to a table function needs the block of the callee that answers each run of
the call. A request meets the answer as many emits past the first as the rank of the request
(`request_meets`), and C records, for every call, the rank its requests start at. This module proves
that record against the program. On a program `check` accepts, the requests of a call to a table
that answers by `args` have the recorded first rank as their rank base on the buses of the callee
(`call_rank`). The block that answers run `j` of the call is then block `first + j` of its callee.

The proof counts the same requests twice. `ranks` walks the calls to one table in the order
of the program and holds the first rank of each record to the times the calls before it run
(`ranks_first`). A rank base counts the emits of the requests placed before an endpoint on its
bus (`rankBase_sum`), and a call to an `args` table asks on the buses of that table once for
each time it runs (`call_asks`). The two counts agree over the calls of a seat (`seat_asks`),
over the seats of a table (`table_asks`) and over the tables that `check` walks before
the one its caller sits in (`program_asks`), where a table a native takes asks on no such bus.

`ranks` also holds the blocks of a table to the times its calls run. A call that runs therefore
reaches a table function seated in at least one block, whether the table answers by `args`
or by `:pair` (`callee_placed`), and an `args` call has a block of its callee for each of its
runs. The step of an `args` call reads the inputs and the results of its callee off that block.
-/

@[expose] public section

namespace Heka.Sound

open Statement Hekate Heka.Check

variable {cutBound : ℕ}

theorem take_blockStart {α β : Type} (f : α → List β) :
    ∀ (L : List α) (q : ℕ), (L.flatMap f).take (blockStart L f q) = (L.take q).flatMap f
  | [], q => by simp [blockStart]
  | x :: L, 0 => by simp [blockStart]
  | x :: L, q + 1 => by
    have ih := take_blockStart f L q
    simp only [blockStart, List.take_succ_cons, List.map_cons, List.sum_cons, List.flatMap_cons]
      at ih ⊢
    rw [List.take_length_add_append, ih]

theorem blockStart_succ {α β : Type} (f : α → List β) {L : List α} {q : ℕ} (hq : q < L.length) :
    blockStart L f (q + 1) = blockStart L f q + (f L[q]).length := by
  unfold blockStart
  rw [List.take_succ_eq_append_getElem hq, List.map_append, List.sum_append, List.map_singleton,
    List.sum_singleton]

theorem blockStart_le {α β : Type} (f : α → List β) :
    ∀ (L : List α) (q : ℕ), blockStart L f q ≤ (L.flatMap f).length
  | [], q => by simp [blockStart]
  | x :: L, 0 => by simp [blockStart]
  | x :: L, q + 1 => by
    have ih := blockStart_le f L q
    simp only [blockStart, List.take_succ_cons, List.map_cons, List.sum_cons, List.flatMap_cons,
      List.length_append] at ih ⊢
    omega

theorem flatMap_split {α β : Type} (f : α → List β) {L : List α} {k : ℕ} (hk : k < L.length) :
    L.flatMap f = (L.take k).flatMap f ++ (f L[k] ++ (L.drop (k + 1)).flatMap f) := by
  conv_lhs => rw [← List.take_append_drop k L, List.drop_eq_getElem_cons hk]
  rw [List.flatMap_append, List.flatMap_cons]

theorem sum_range_getElem? {α : Type} (f : α → ℕ) (l : List α) :
    ∀ m, ∑ k ∈ Finset.range m, ((l[k]?).map f).getD 0 = ((l.take m).map f).sum
  | 0 => by simp
  | m + 1 => by
    rw [Finset.sum_range_succ, sum_range_getElem? f l m, List.take_add_one, List.map_append,
      List.sum_append]
    cases l[m]? <;> simp

theorem sum_map_flatMap {α β : Type} (f : α → List β) (w : β → ℕ) (L : List α) :
    ((L.flatMap f).map w).sum = (L.map fun x => ((f x).map w).sum).sum := by
  induction L with
  | nil => rfl
  | cons x L ih => simp [List.flatMap_cons, ih]

theorem sum_filter_map {α : Type} (p : α → Bool) (f : α → ℕ) (l : List α) :
    ((l.filter p).map f).sum = (l.map fun x => if p x = true then f x else 0).sum := by
  induction l with
  | nil => rfl
  | cons x l ih => by_cases h : p x = true <;> simp [h, ih]

theorem filter_take_succ {α : Type} (p : α → Bool) {l : List α} {q : ℕ} (hq : q < l.length) :
    (l.take (q + 1)).filter p = (l.take q).filter p ++ if p l[q] = true then [l[q]] else [] := by
  rw [List.take_succ_eq_append_getElem hq, List.filter_append]
  by_cases hp : p l[q] = true <;> simp [hp]

theorem filter_take_getElem? {α : Type} (p : α → Bool) {l : List α} {q : ℕ} (hq : q < l.length)
    (hp : p l[q] = true) : (l.filter p)[((l.take q).filter p).length]? = some l[q] := by
  have hl : l.filter p = (l.take q).filter p ++ l[q] :: (l.drop (q + 1)).filter p := by
    conv_lhs => rw [← List.take_append_drop q l, List.drop_eq_getElem_cons hq]
    rw [List.filter_append, List.filter_cons_of_pos hp]
  rw [hl, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero]

/-- In a loop that adds `w x` to a running count at each item `x`
and checks `P x` of the count there, every item is checked against
the start of the count plus the weights of the items before it. -/
theorem forIn_running {α ε : Type} {w : α → ℕ} {P : α → ℕ → Prop}
    {F : α → ℕ → Except ε (ForInStep ℕ)}
    (hF : ∀ x s r, F x s = .ok r → r = .yield (s + w x) ∧ P x s) :
    ∀ (l : List α) (s res : ℕ), forIn l s F = .ok res →
      ∀ pre x post, l = pre ++ x :: post → P x (s + (pre.map w).sum)
  | [], _, _, _, pre, x, post, hl => by simp at hl
  | y :: l, s, res, h, pre, x, post, hl => by
    rw [List.forIn_cons] at h
    obtain ⟨r, hr, h⟩ := bind_ok.mp h
    obtain ⟨rfl, hP⟩ := hF y s r hr
    cases pre with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at hl
      obtain ⟨rfl, -⟩ := hl
      simpa using hP
    | cons z pre =>
      simp only [List.cons_append, List.cons.injEq] at hl
      obtain ⟨rfl, rfl⟩ := hl
      have := forIn_running hF _ _ res h pre x post rfl
      simpa [Nat.add_assoc] using this

/-- Where consecutive pieces tile a range from zero and `F` sums over piece `i`
to the weight of item `i`, `F` sums up to the start of piece `i` to the weights
of the items before it, and through its end to those and its own. -/
theorem tiles_sum {α : Type} (F : ℕ → ℕ) (L : List α) (off fin : ℕ → ℕ) (W : α → ℕ)
    (h0 : off 0 = 0) (hnext : ∀ i, i + 1 < L.length → off (i + 1) = fin i)
    (hle : ∀ i, i < L.length → off i ≤ fin i)
    (hsum : ∀ i (hi : i < L.length),
      ∑ k ∈ Finset.range (fin i - off i), F (off i + k) = W L[i]) :
    ∀ i, i < L.length →
      ∑ e ∈ Finset.range (off i), F e = ((L.take i).map W).sum ∧
      ∑ e ∈ Finset.range (fin i), F e = ((L.take (i + 1)).map W).sum := by
  have step : ∀ i (hi : i < L.length),
      ∑ e ∈ Finset.range (off i), F e = ((L.take i).map W).sum →
      ∑ e ∈ Finset.range (fin i), F e = ((L.take (i + 1)).map W).sum := by
    intro i hi hst
    rw [← Nat.add_sub_of_le (hle i hi), Finset.sum_range_add, hst, hsum i hi,
      List.take_succ_eq_append_getElem hi, List.map_append, List.sum_append, List.map_singleton,
      List.sum_singleton]
  intro i
  induction i with
  | zero =>
    intro hi
    have : ∑ e ∈ Finset.range (off 0), F e = ((L.take 0).map W).sum := by simp [h0]
    exact ⟨this, step 0 hi this⟩
  | succ i ih =>
    intro hi
    have : ∑ e ∈ Finset.range (off (i + 1)), F e = ((L.take (i + 1)).map W).sum := by
      rw [hnext i hi]
      exact (ih (by omega)).2
    exact ⟨this, step (i + 1) hi this⟩

/-- Count of the emits that endpoint `w`, one a seat wants, adds to the requests of bus `B`. -/
def wantedOn (B : String) (w : Wanted) : ℕ :=
  if w.bus = B ∧ w.side = .request then w.rows.length else 0

/-- Blocks of table `u` that the runs of one call take,
which are the times it runs where it calls `u`. -/
def timesTo (cx : Context) (u : ℕ) (x : ℕ × ℕ × ℕ) : ℕ :=
  if (cx.calls[x.2.1]?.map (·.table)) = some u then x.2.2 else 0

/-- Bus `B` is one the calls to `args` table `u` ask on, which is the `args` bus
of the table where an input is keyed, or its `ret` bus where it has results. -/
def AsksOn (cx : Context) (u : ℕ) (callee : Graph.Table) (B : String) : Prop :=
  (B = String.ofList callee.name ++ "::args" ∧
      ∃ j < (calleeInputs cx.graph callee u).length, cx.passes u j = false) ∨
    (B = String.ofList callee.name ++ "::ret" ∧ callee.results ≠ [])

/-- Call that keys an argument has a callee with an input that no call passes by tape. -/
theorem keyedArgs_input {cx : Context} {cl : Graph.Call} {callee : Graph.Table}
    (h : keyedArgs cx cl callee ≠ []) :
    ∃ j < (calleeInputs cx.graph callee cl.table).length, cx.passes cl.table j = false := by
  obtain ⟨⟨x, j⟩, hx⟩ := List.exists_mem_of_ne_nil _ h
  unfold keyedArgs at hx
  obtain ⟨hz, hpass⟩ := List.mem_filter.mp hx
  have hj := (List.getElem?_eq_some_iff.mp (List.mem_zipIdx_iff_getElem?.mp hz)).1
  rw [List.length_zip] at hj
  exact ⟨j, by omega, by simpa using hpass⟩

/-- No `args` or `ret` bus of a table is the bus of the Keccak chiplet. -/
theorem keccak_apart {y : List Char} :
    HekateKeccak.busId ≠ String.ofList y ++ "::args" ∧
      HekateKeccak.busId ≠ String.ofList y ++ "::ret" :=
  have hm : nativeOf "heka_std::keccak::F1600".toList = some keccak := by simp [nativeOf]
  ⟨(native_apart hm).1, (native_apart hm).2.1⟩

/-- Endpoints that `requests` gives a call ask on a bus of `args` table `u` (`AsksOn`) as
many times as the call runs where it calls `u`, and never where it calls another table. -/
theorem call_asks {env : Env} {b : Certificate.Body} {o : Certificate.Offsets}
    {h : Certificate.Height} {cl : Graph.Call} {i : ℕ} {es : List Wanted} {times : ℕ}
    (hr : requests env b o h cl i = .ok (es, times))
    (hnames : ∀ i j (hi : i < env.cx.graph.tables.length) (hj : j < env.cx.graph.tables.length),
      env.cx.graph.tables[i].name = env.cx.graph.tables[j].name → i = j)
    {u : ℕ} {callee : Graph.Table} (hu : env.cx.graph.tables[u]? = some callee)
    (hn : callee.native = none) (hp : callee.protocol = .args) {B : String}
    (hB : AsksOn env.cx u callee B) :
    (es.map (wantedOn B)).sum = if cl.table = u then times else 0 := by
  by_cases htab : cl.table = u
  · subst htab
    simp only [↓reduceIte]
    obtain ⟨record, frames, resSl, argSl, -, -, htimes, hlen, -, -, hargs, -, -, -, hes⟩ :=
      requests_args hr hu hn hp
    have hone : ∀ (cond : Bool) (w : Wanted), wantedOn B w = 0 →
        (((if cond = true then [] else [w]) : List Wanted).map (wantedOn B)).sum = 0 := by
      intro cond w hw
      split <;> simp [hw]
    have hrun : ∀ (R : List ℕ) (w : Wanted), R.length = frames.length →
        w.rows = everyBlock h R → wantedOn B w = w.rows.length →
        (((if (everyBlock h R).isEmpty = true then [] else [w]) : List Wanted).map
          (wantedOn B)).sum = times := by
      intro R w hR hw hon
      have hl : (everyBlock h R).length = times := by rw [everyBlock_length, hR, htimes]
      split
      · rename_i he
        rw [List.isEmpty_iff] at he
        rw [he] at hl
        simpa using hl
      · simp [hon, hw, hl]
    rw [hes, List.map_append, List.sum_append]
    rcases hB with ⟨rfl, j, hj, hpass⟩ | ⟨rfl, hres⟩
    · have hk : (keyedArgs env.cx cl callee).isEmpty = false := by
        rw [List.isEmpty_eq_false_iff]
        refine List.ne_nil_of_mem (a := ((cl.args[j]'(by omega),
          (calleeInputs env.cx.graph callee cl.table)[j]), j)) ?_
        unfold keyedArgs
        rw [List.mem_filter]
        exact ⟨List.mem_zipIdx_iff_getElem?.mpr (List.getElem?_zip_eq_some.mpr
          ⟨List.getElem?_eq_getElem _, List.getElem?_eq_getElem hj⟩), by simp [hpass]⟩
      rw [hk, Bool.false_or, hrun _ _ (by simp) rfl (by simp [wantedOn]),
        hone _ _ (by simp [wantedOn, (bus_apart (x := callee.name) (y := callee.name)).1.symm]),
        Nat.add_zero]
    · have hk : (cl.results.2 == 0) = false := by
        rw [beq_eq_false_iff_ne, ← hlen]
        exact fun h0 => hres (List.length_eq_zero_iff.mp h0)
      rw [hk, Bool.false_or, hrun _ _ (by simp) rfl (by simp [wantedOn]),
        hone _ _ (by simp [wantedOn, (bus_apart (x := callee.name) (y := callee.name)).1]),
        Nat.zero_add]
  · simp only [htab, ↓reduceIte]
    obtain ⟨callee', hc', hall⟩ := requests_buses hr
    obtain ⟨hlt', rfl⟩ := List.getElem?_eq_some_iff.mp hc'
    obtain ⟨hlt, rfl⟩ := List.getElem?_eq_some_iff.mp hu
    have hne : env.cx.graph.tables[cl.table].name ≠ env.cx.graph.tables[u].name :=
      fun he => htab (hnames _ _ hlt' hlt he)
    refine List.sum_eq_zero (List.forall_mem_map.mpr fun w hw => ?_)
    obtain ⟨-, hbus⟩ := hall w hw
    have hwb : w.bus ≠ B := by
      intro hb
      rcases hB with ⟨rfl, -⟩ | ⟨rfl, -⟩
      · rcases hbus with ⟨-, -, hb' | hb'⟩ | ⟨-, -, hb'⟩ | ⟨name, n, -, hm, hb'⟩
        · exact hne (suffix_inj (hb'.symm.trans hb))
        · exact bus_apart.1 (hb.symm.trans hb')
        · exact bus_apart.2.1 (hb.symm.trans hb')
        · exact (native_apart hm).1 (hb'.symm.trans hb)
      · rcases hbus with ⟨-, -, hb' | hb'⟩ | ⟨-, -, hb'⟩ | ⟨name, n, -, hm, hb'⟩
        · exact bus_apart.1 (hb'.symm.trans hb)
        · exact hne (suffix_inj (hb'.symm.trans hb))
        · exact bus_apart.2.2 (hb.symm.trans hb')
        · exact (native_apart hm).2.1 (hb'.symm.trans hb)
    simp [wantedOn, hwb]

/-- Where `ranks` accepts runs that hold a call after the runs `pre`, C records
the call, and the first rank of the record is the times the runs of `pre` reach
the table called, doubled on the `pair` protocol. A call that runs reaches a table other
than the main one, seated in at least as many blocks as those times and its own. -/
theorem ranks_first {cx : Context} {c : Certificate} {runs : List (ℕ × ℕ × ℕ)}
    (h : ranks cx c runs = .ok ()) {pre post : List (ℕ × ℕ × ℕ)} {caller i times : ℕ}
    (hruns : runs = pre ++ (caller, i, times) :: post) {call : Graph.Call}
    (hcall : cx.calls[i]? = some call) (hu : call.table < c.seats.length)
    {callee : Graph.Table} (hcallee : cx.graph.tables[call.table]? = some callee) :
    ∃ r, (match c.seats[caller]? with
        | some (.placed _ _ _ b) => b.calls.find? (·.index == i)
        | _ => none) = some r ∧
      r.first = (pre.map (timesTo cx call.table)).sum *
        (if callee.protocol matches .pair then 2 else 1) ∧
      (0 < times → call.table ≠ 0 ∧
        ((∃ q o hh b, c.seats[call.table]? = some (.placed q o hh b) ∧
            (pre.map (timesTo cx call.table)).sum + times ≤ hh.blocks) ∨
          (∃ p count hh, c.seats[call.table]? = some (.native p count hh) ∧
            (pre.map (timesTo cx call.table)).sum + times ≤ hh.blocks))) := by
  unfold ranks at h
  obtain ⟨⟨⟩, hloop, -⟩ := bind_ok.mp h
  have hy := forIn_each (by yields) hloop (c.seats[call.table], call.table)
    (List.mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem hu))
  simp only [hcallee] at hy
  obtain ⟨⟨⟩, htot, hy⟩ := bind_ok.mp hy
  obtain ⟨⟨⟩, -, hy⟩ := bind_ok.mp hy
  obtain ⟨fin, hin, -⟩ := bind_ok.mp hy
  rw [require_ok, beq_iff_eq] at htot
  have hsum : ∀ l : List (ℕ × ℕ × ℕ), ((l.filter fun x => match x with
      | (_, i, _) => Option.map (fun x => x.table) cx.calls[i]? == some call.table).map
        (·.2.2)).sum = (l.map (timesTo cx call.table)).sum := by
    intro l
    rw [sum_filter_map]
    refine congrArg List.sum (List.map_congr_left fun x _ => ?_)
    obtain ⟨a, b, d⟩ := x
    simp [timesTo]
  have hfilter : (runs.filter fun x => match x with
      | (_, i, _) => Option.map (fun x => x.table) cx.calls[i]? == some call.table) =
      (pre.filter fun x => match x with
        | (_, i, _) => Option.map (fun x => x.table) cx.calls[i]? == some call.table) ++
      (caller, i, times) :: (post.filter fun x => match x with
        | (_, i, _) => Option.map (fun x => x.table) cx.calls[i]? == some call.table) := by
    rw [hruns, List.filter_append, List.filter_cons_of_pos (by simp [hcall])]
  obtain ⟨r, hrec, hfirst⟩ := forIn_running
    (w := fun y : ℕ × ℕ × ℕ => y.2.2 * (if callee.protocol matches .pair then 2 else 1))
    (P := fun y s => ∃ r, (match c.seats[y.1]? with
        | some (.placed _ _ _ b) => b.calls.find? (·.index == y.2.1)
        | _ => none) = some r ∧ r.first = s) (fun y s r hr => by
      obtain ⟨a, b, d⟩ := y
      simp only at hr
      split at hr
      · rename_i rec hrec
        obtain ⟨⟨⟩, hreq, hr⟩ := bind_ok.mp hr
        simp only [pure, Except.pure, Except.ok.injEq] at hr
        rw [require_ok, Bool.and_eq_true, beq_iff_eq, beq_iff_eq] at hreq
        exact ⟨hr.symm, rec, hrec, hreq.1⟩
      · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hr) _ _ _ hin _ _ _
    hfilter
  rw [Nat.zero_add, List.sum_map_mul_right, hsum] at hfirst
  refine ⟨r, hrec, hfirst, fun hpos => ?_⟩
  rw [hfilter, List.map_append, List.sum_append, List.map_cons, List.sum_cons, hsum, hsum] at htot
  have hS' : c.seats[call.table]? = some c.seats[call.table] := List.getElem?_eq_getElem hu
  revert htot hS'
  generalize c.seats[call.table] = sv
  generalize (pre.map (timesTo cx call.table)).sum = S
  generalize (post.map (timesTo cx call.table)).sum = S'
  generalize call.table = u
  intro htot hS'
  cases u with
  | zero => simp at htot; omega
  | succ u =>
    refine ⟨by omega, ?_⟩
    cases sv with
    | placed q o hh b => exact .inl ⟨q, o, hh, b, hS', by simp at htot; omega⟩
    | native p count hh => exact .inr ⟨p, count, hh, hS', by simp at htot; omega⟩
    | unplaced => simp at htot; omega

/-- Seat that `checkSeat` accepts gives its calls with the times their requests run,
and counts its emits on a bus of `args` table `u` (`AsksOn`) by them. The requests
before each call emit as many times as the calls before it reach `u`, and the whole
seat as many as all its calls do, since its answers and its lanes ask on no such bus. -/
theorem seat_asks {g : Graph} {π : Program} {c : Certificate}
    (hcheck : check g π c cutBound = .ok ())
    {h : Heights} (hlen : h.chiplets.length = π.chiplets.length) {q i : ℕ}
    (hi : i < (seated g c q).length) (hql : q < (tableList π h).length)
    {declared : ℕ} {ar : Arena} {before found : List PassedStream} {calls : List (ℕ × ℕ)}
    {lanes : List Lane}
    (hc : checkSeat (Context.of g) declared q (tableList π h)[q].1.1 ar (seated g c q)[i]
      (seatEnd (Context.of g) c q (tableList π h)[q].1.1 i) before cutBound =
        .ok (calls, lanes, found)) :
    ∃ lcs reqs,
      SeatClasses (Context.of g) c π cutBound q i (seated g c q)[i] lcs ∧
      (seatEnv (Context.of g) (seated g c q)[i] lcs).table.calls.zipIdx.mapM (fun x =>
        requests (seatEnv (Context.of g) (seated g c q)[i] lcs) (seated g c q)[i].body
          (seated g c q)[i].offsets (seated g c q)[i].height x.1
          ((seatEnv (Context.of g) (seated g c q)[i] lcs).base.calls + x.2)) = .ok reqs ∧
      calls = ((seatEnv (Context.of g) (seated g c q)[i] lcs).table.calls.zipIdx.zip reqs).map
        (fun (x, r) => ((seatEnv (Context.of g) (seated g c q)[i] lcs).base.calls + x.2, r.2)) ∧
      (seated g c q)[i].offsets.endpoints ≤
        (seatEnd (Context.of g) c q (tableList π h)[q].1.1 i).endpoints ∧
      ∀ (u : ℕ) (callee : Graph.Table) (B : String), g.tables[u]? = some callee →
        callee.native = none → callee.protocol = .args → AsksOn (Context.of g) u callee B →
        (∀ ci ≤ reqs.length,
          ∑ k ∈ Finset.range (blockStart reqs (·.1) ci),
            emitsOn (π.placed h) B .request (blockStart (tableList π h) tableEndpoints q +
              ((seated g c q)[i].offsets.endpoints + k)) =
          (((calls.take ci).map fun y => ((seated g c q)[i].index, y.1, y.2)).map
            (timesTo (Context.of g) u)).sum) ∧
        ∑ k ∈ Finset.range ((seatEnd (Context.of g) c q (tableList π h)[q].1.1 i).endpoints -
            (seated g c q)[i].offsets.endpoints),
          emitsOn (π.placed h) B .request (blockStart (tableList π h) tableEndpoints q +
            ((seated g c q)[i].offsets.endpoints + k)) =
        ((calls.map fun y => ((seated g c q)[i].index, y.1, y.2)).map
          (timesTo (Context.of g) u)).sum := by
  obtain ⟨-, -, -, hnames, -⟩ := check_ok hcheck
  obtain ⟨h1, h2, htl⟩ := tableList_getElem π h hql
  obtain ⟨htab, -⟩ := seated_spec (List.getElem_mem hi)
  obtain ⟨links, hlinks, -, -, hle, hrec, -, -, -, -, n, lcs, cl, opens, hnv, -, hadm, hord, hlcs',
    -, -, -, -, -, -, hpo, -, hbus, -⟩ := checkSeat_ok hc
  have hcg : (Context.of g).graph = g := rfl
  simp only [hcg] at hrec hord hnv hpo hbus hlcs'
  have hsc : SeatClasses (Context.of g) c π cutBound q i (seated g c q)[i] lcs :=
    ⟨_, n, links, by rw [htl]; exact List.getElem?_eq_getElem h1, hnv, hlinks, hlcs',
      records_loops hrec⟩
  obtain ⟨reqs, ans, hreqs, hans, hruns, -⟩ :=
    buses_ok hbus rfl hlcs' (records_loops hrec) rfl hord hadm
  obtain ⟨reqs', ans', hreqs', hans', hnext, -, hlane⟩ :=
    seat_endpoint hbus rfl hlcs' (records_loops hrec) rfl hord hadm
  obtain rfl : reqs = reqs' := Except.ok.inj (hreqs.symm.trans hreqs')
  obtain rfl : ans = ans' := Except.ok.inj (hans.symm.trans hans')
  obtain ⟨_, n', opens', reqs'', ans'', hnv', hpo', hreqs'', hans'', hW⟩ :=
    wanted_placed hcheck hlen hi hsc
  obtain rfl : reqs = reqs'' := Except.ok.inj (hreqs.symm.trans hreqs'')
  obtain rfl : opens = opens' := Except.ok.inj (hpo.symm.trans hpo')
  obtain rfl : ans = ans'' := Except.ok.inj (hans.symm.trans hans'')
  refine ⟨lcs, reqs, hsc, hreqs, hruns, hle, fun u callee B hu hn hp hB => ?_⟩
  have hFW : ∀ k, k < (reqs.flatMap (·.1) ++ ans).length →
      emitsOn (π.placed h) B .request (blockStart (tableList π h) tableEndpoints q +
        ((seated g c q)[i].offsets.endpoints + k)) =
      (((reqs.flatMap (·.1) ++ ans)[k]?).map (wantedOn B)).getD 0 := by
    intro k hk
    obtain ⟨j, hj, rfl, -, -, -, hb, hs, -, hrows⟩ := hW k hk
    unfold emitsOn
    rw [List.getElem?_eq_getElem hj, List.getElem?_eq_getElem hk]
    simp only [Option.map_some, Option.getD_some, wantedOn, hb, hs, Option.some.injEq,
      Placed.emits, hrows]
  have hne : tapeBus (Context.of g) ≠ B := by
    rcases hB with ⟨rfl, -⟩ | ⟨rfl, -⟩
    · exact tape_apart.1
    · exact tape_apart.2.1
  have hFL : ∀ m, m < lanes.length →
      emitsOn (π.placed h) B .request (blockStart (tableList π h) tableEndpoints q +
        ((seated g c q)[i].offsets.endpoints + ((reqs.flatMap (·.1) ++ ans).length + m))) =
        0 := by
    intro m hm
    obtain ⟨he, hbd⟩ := hlane m hm
    obtain ⟨hbus', -⟩ := bindDemand_ok hbd
    have hbus'' : ((tableList π h)[q].1.1.buses[(seated g c q)[i].offsets.endpoints +
        ((reqs.flatMap (·.1) ++ ans).length + m)]).1 = tapeBus (Context.of g) := hbus'
    obtain ⟨hj, hP⟩ := placed_at π h hql he
    have hbid : (π.placed h)[blockStart (tableList π h) tableEndpoints q +
        ((seated g c q)[i].offsets.endpoints + ((reqs.flatMap (·.1) ++ ans).length + m))].busId =
        tapeBus (Context.of g) := by
      rw [hP]
      exact hbus''
    unfold emitsOn
    rw [List.getElem?_eq_getElem hj]
    simp only [hbid, hne, false_and, ↓reduceIte]
  have hans0 : (ans.map (wantedOn B)).sum = 0 :=
    List.sum_eq_zero (List.forall_mem_map.mpr fun w hw => by
      simp [wantedOn, (answers_buses hans w hw).2.1])
  have hterm : reqs.map (fun r => (r.1.map (wantedOn B)).sum) =
      calls.map (fun y => timesTo (Context.of g) u ((seated g c q)[i].index, y.1, y.2)) := by
    obtain ⟨hrl, hrq⟩ := mapM_ok_getElem hreqs
    rw [hruns]
    apply List.ext_getElem
    · simp [hrl]
    · intro ci h1 h2
      have hcr : ci < reqs.length := by simpa using h1
      have hci : ci < (seated g c q)[i].table.calls.length := by
        have := hcr
        rw [hrl, List.length_zipIdx] at this
        exact this
      have hreq := hrq ci (by rw [List.length_zipIdx]; exact hci) hcr
      simp only [List.getElem_zipIdx, Nat.zero_add] at hreq
      simp only [List.getElem_map, List.getElem_zip, List.getElem_zipIdx, Nat.zero_add]
      rw [call_asks (es := reqs[ci].1) (times := reqs[ci].2) hreq hnames hu hn hp hB]
      have hcx : (Context.of g).calls[
          (seatEnv (Context.of g) (seated g c q)[i] lcs).base.calls + ci]? =
          some ((seatEnv (Context.of g) (seated g c q)[i] lcs).table.calls[ci]'hci) :=
        context_calls htab hci
      unfold timesTo
      simp only [hcx, Option.map_some, Option.some.injEq]
      rfl
  have hpre : ∀ ci, (reqs.take ci).map (fun r => (r.1.map (wantedOn B)).sum) =
      (calls.take ci).map
        (fun y => timesTo (Context.of g) u ((seated g c q)[i].index, y.1, y.2)) := fun ci => by
    rw [List.map_take, List.map_take, hterm]
  refine ⟨fun ci hci => ?_, ?_⟩
  · have hm : blockStart reqs (·.1) ci ≤ (reqs.flatMap (·.1)).length := blockStart_le _ _ _
    rw [Finset.sum_congr rfl fun k hk => hFW k (by
      have := Finset.mem_range.mp hk
      simp only [List.length_append]
      omega)]
    rw [sum_range_getElem?, List.take_append_of_le_length hm, take_blockStart,
      sum_map_flatMap (fun r : List Wanted × ℕ => r.1) (wantedOn B), hpre, List.map_map]
    rfl
  · have h1 : ∑ k ∈ Finset.range (reqs.flatMap (·.1) ++ ans).length,
        emitsOn (π.placed h) B .request (blockStart (tableList π h) tableEndpoints q +
          ((seated g c q)[i].offsets.endpoints + k)) =
        ((reqs.flatMap (·.1)).map (wantedOn B)).sum := by
      rw [Finset.sum_congr rfl fun k hk => hFW k (Finset.mem_range.mp hk), sum_range_getElem?,
        List.take_length, List.map_append, List.sum_append, hans0, Nat.add_zero]
    have h2 : ∑ m ∈ Finset.range lanes.length,
        emitsOn (π.placed h) B .request (blockStart (tableList π h) tableEndpoints q +
          ((seated g c q)[i].offsets.endpoints + ((reqs.flatMap (·.1) ++ ans).length + m))) =
        0 := Finset.sum_eq_zero fun m hm => hFL m (Finset.mem_range.mp hm)
    rw [hnext, Finset.sum_range_add, h1, h2, Nat.add_zero,
      sum_map_flatMap (fun r : List Wanted × ℕ => r.1) (wantedOn B), hterm, List.map_map]
    rfl

/-- Seats with a head that starts at nothing have a first seat, and its endpoints start at zero. -/
theorem head_offsets {l : List Seated} {first : Seated} (hf : l.head? = some first)
    (h0 : first.offsets = ⟨0, 0, 0, 0, 0⟩) :
    ∃ hpos : 0 < l.length, l[0].offsets.endpoints = 0 := by
  cases l with
  | nil => cases hf
  | cons x l =>
    simp only [List.head?_cons, Option.some.injEq] at hf
    subst hf
    exact ⟨by simp, by simp [h0]⟩

/-- Seats of a table `program` accepts count the emits of the table on a bus of `args` table
`u` (`AsksOn`). The endpoints before seat `i` emit as many times as the calls of the seats
before it reach `u`, and the whole table as many as the calls of all its seats do. -/
theorem table_asks {g : Graph} {π : Program} {c : Certificate}
    (hcheck : check g π c cutBound = .ok ())
    {h : Heights} (hlen : h.chiplets.length = π.chiplets.length) {q : ℕ}
    (hql : q < (tableList π h).length) {declared : ℕ}
    {rsq : List (List (ℕ × ℕ) × List Lane × List PassedStream)}
    (hrl : rsq.length = (seated g c q).length) (hpos : 0 < (seated g c q).length)
    (h0 : ((seated g c q)[0]).offsets.endpoints = 0)
    (hseats : ∀ i (hi : i < (seated g c q).length) (hr : i < rsq.length), ∃ seen,
      checkSeat (Context.of g) declared q (tableList π h)[q].1.1
        (Arena.of (tableList π h)[q].1.1.ast rootCap tableBudget symbolTerms)
        (seated g c q)[i] (seatEnd (Context.of g) c q (tableList π h)[q].1.1 i) seen cutBound =
          .ok rsq[i])
    {u : ℕ} {callee : Graph.Table} (hu : g.tables[u]? = some callee)
    (hn : callee.native = none) (hp : callee.protocol = .args) {B : String}
    (hB : AsksOn (Context.of g) u callee B) :
    (∀ i (hi : i < (seated g c q).length),
      ∑ e ∈ Finset.range (seated g c q)[i].offsets.endpoints,
        emitsOn (π.placed h) B .request (blockStart (tableList π h) tableEndpoints q + e) =
      ((((seated g c q).zip rsq).take i).flatMap
        (fun x => x.2.1.map fun y => (x.1.index, y.1, y.2)) |>.map
          (timesTo (Context.of g) u)).sum) ∧
    ∑ e ∈ Finset.range (tableList π h)[q].1.1.buses.length,
      emitsOn (π.placed h) B .request (blockStart (tableList π h) tableEndpoints q + e) =
    ((((seated g c q).zip rsq).flatMap
      (fun x => x.2.1.map fun y => (x.1.index, y.1, y.2))).map (timesTo (Context.of g) u)).sum := by
  have hzl : ((seated g c q).zip rsq).length = (seated g c q).length := by
    rw [List.length_zip, hrl, Nat.min_self]
  have hseat : ∀ i (hi : i < (seated g c q).length),
      (seated g c q)[i].offsets.endpoints ≤
        (seatEnd (Context.of g) c q (tableList π h)[q].1.1 i).endpoints ∧
      ∑ k ∈ Finset.range ((seatEnd (Context.of g) c q (tableList π h)[q].1.1 i).endpoints -
          (seated g c q)[i].offsets.endpoints),
        emitsOn (π.placed h) B .request (blockStart (tableList π h) tableEndpoints q +
          ((seated g c q)[i].offsets.endpoints + k)) =
      (((rsq[i]'(by rw [hrl]; exact hi)).1.map fun y => ((seated g c q)[i].index, y.1, y.2)).map
        (timesTo (Context.of g) u)).sum := by
    intro i hi
    obtain ⟨seen, hc⟩ := hseats i hi (by rw [hrl]; exact hi)
    obtain ⟨lcs, reqs, -, -, -, hle, hsum⟩ := seat_asks hcheck hlen hi hql
      (calls := (rsq[i]'(by rw [hrl]; exact hi)).1) (lanes := (rsq[i]'(by rw [hrl]; exact hi)).2.1)
      (found := (rsq[i]'(by rw [hrl]; exact hi)).2.2) hc
    exact ⟨hle, (hsum u callee B hu hn hp hB).2⟩
  have hT := tiles_sum
    (fun e => emitsOn (π.placed h) B .request (blockStart (tableList π h) tableEndpoints q + e))
    ((seated g c q).zip rsq)
    (fun i => (((seated g c q)[i]?).map (·.offsets.endpoints)).getD 0)
    (fun i => (seatEnd (Context.of g) c q (tableList π h)[q].1.1 i).endpoints)
    (fun x => ((x.2.1.map fun y => (x.1.index, y.1, y.2)).map (timesTo (Context.of g) u)).sum)
    (by simp [List.getElem?_eq_getElem hpos, h0])
    (fun i hi => by
      rw [hzl] at hi
      simp only [List.getElem?_eq_getElem hi, Option.map_some, Option.getD_some]
      exact (congrArg (·.endpoints)
        (seatEnd_next (cx := Context.of g) (t := (tableList π h)[q].1.1) hi)).symm)
    (fun i hi => by
      rw [hzl] at hi
      simp only [List.getElem?_eq_getElem hi, Option.map_some, Option.getD_some]
      exact (hseat i hi).1)
    (fun i hi => by
      have hi' : i < (seated g c q).length := by rw [hzl] at hi; exact hi
      simp only [List.getElem?_eq_getElem hi', Option.map_some, Option.getD_some,
        List.getElem_zip]
      exact (hseat i hi').2)
  refine ⟨fun i hi => ?_, ?_⟩
  · have := (hT i (by rw [hzl]; exact hi)).1
    simp only [List.getElem?_eq_getElem hi, Option.map_some, Option.getD_some] at this
    rw [this, sum_map_flatMap]
  · have hlast := (hT ((seated g c q).length - 1) (by rw [hzl]; omega)).2
    rw [seatEnd_last (cx := Context.of g) (by show _ = (seated g c q).length; omega)] at hlast
    rw [hlast, sum_map_flatMap, List.take_of_length_le (by rw [hzl]; omega)]

/-- On a program `check` accepts, the endpoints of the tables before table `q` of Π
emit on a bus of `args` table `u` (`AsksOn`) as many times as the calls of the tables
the walk passes before `q` reach `u`. A table a native takes emits on no such bus. -/
theorem program_asks {g : Graph} {π : Program} {c : Certificate}
    (hcheck : check g π c cutBound = .ok ())
    {h : Heights} (hlen : h.chiplets.length = π.chiplets.length)
    {taken : List ℕ} {rs : List (List (ℕ × ℕ × ℕ) × List Lane × List PassedStream)}
    (hnat : natives g π c = .ok taken) (hw : Walked g π c cutBound taken rs)
    {u : ℕ} {callee : Graph.Table} (hu : g.tables[u]? = some callee)
    (hn : callee.native = none) (hp : callee.protocol = .args) {B : String}
    (hB : AsksOn (Context.of g) u callee B) :
    ∀ q ≤ (tableList π h).length,
      ∑ j ∈ Finset.range (blockStart (tableList π h) tableEndpoints q),
        emitsOn (π.placed h) B .request j =
      (((rs.take (((π.main :: π.chiplets).zipIdx.take q).filter
        fun x => !taken.contains x.2).length).flatMap (·.1)).map
          (timesTo (Context.of g) u)).sum := by
  intro q
  induction q with
  | zero => intro _; simp [blockStart]
  | succ q ih =>
    intro hq1
    have hql : q < (tableList π h).length := by omega
    obtain ⟨h1, h2, htl⟩ := tableList_getElem π h hql
    have hqz : q < (π.main :: π.chiplets).zipIdx.length := by simpa using h1
    have hzq : (π.main :: π.chiplets).zipIdx[q] = ((π.main :: π.chiplets)[q], q) := by
      rw [List.getElem_zipIdx, Nat.zero_add]
    rw [blockStart_succ tableEndpoints hql, Finset.sum_range_add, ih (by omega),
      filter_take_succ _ hqz, hzq]
    have hbl : (tableEndpoints (tableList π h)[q]).length =
        (tableList π h)[q].1.1.buses.length := by
      simp [tableEndpoints]
    rw [hbl]
    by_cases ht : q ∈ taken
    · have hzero : ∑ k ∈ Finset.range (tableList π h)[q].1.1.buses.length,
          emitsOn (π.placed h) B .request (blockStart (tableList π h) tableEndpoints q + k) =
            0 := by
        refine Finset.sum_eq_zero fun k hk => ?_
        have hk' := Finset.mem_range.mp hk
        obtain ⟨hj, hP⟩ := placed_at π h hql hk'
        obtain ⟨got, blocks, hgot, hsame⟩ := natives_taken hnat q ht
        obtain ⟨-, -, -, -, -, hbuses, -⟩ := sameTable_ok hsame
        have hT : (tableList π h)[q].1.1 = got := by
          rw [htl]
          exact Option.some.inj ((List.getElem?_eq_getElem h1).symm.trans hgot)
        have hbe : ((tableList π h)[q].1.1.buses[k]) ∈ (HekateKeccak.table blocks).buses := by
          rw [← hbuses, ← hT]
          exact List.getElem_mem hk'
        simp only [HekateKeccak.table, List.mem_singleton] at hbe
        have hne : HekateKeccak.busId ≠ B := by
          rcases hB with ⟨rfl, -⟩ | ⟨rfl, -⟩
          · exact keccak_apart.1
          · exact keccak_apart.2
        have hbid : (π.placed h)[blockStart (tableList π h) tableEndpoints q + k].busId =
            HekateKeccak.busId := by
          rw [hP, hbe]
        unfold emitsOn
        rw [List.getElem?_eq_getElem hj]
        simp only [hbid, hne, false_and, ↓reduceIte]
      have hc : (!taken.contains ((π.main :: π.chiplets)[q], q).2) = false := by simpa using ht
      rw [hzero, hc]
      simp
    · have hc : (!taken.contains ((π.main :: π.chiplets)[q], q).2) = true := by simpa using ht
      obtain ⟨hrl, hstep⟩ := hw
      have hown : (ownTables π taken)[(((π.main :: π.chiplets).zipIdx.take q).filter
          fun x => !taken.contains x.2).length]? = some ((π.main :: π.chiplets)[q], q) := by
        unfold ownTables
        rw [filter_take_getElem? _ hqz (by rw [hzq]; exact hc), hzq]
      obtain ⟨ha, hea⟩ := List.getElem?_eq_some_iff.mp hown
      obtain ⟨before, -, hrun⟩ := hstep _ ha (by rw [hrl]; exact ha)
      rw [hea] at hrun
      have hrun' : program (Context.of g) c π.numPublicInputs q (tableList π h)[q].1.1 before
          cutBound = .ok (rs[(((π.main :: π.chiplets).zipIdx.take q).filter
            fun x => !taken.contains x.2).length]'(by rw [hrl]; exact ha)) := by
        rw [htl]
        exact hrun
      obtain ⟨first, hfirst, h0, rsq, hrsl, hruns, -, -, hseats⟩ := program_tiles hrun'
      have hcg : (Context.of g).graph = g := rfl
      simp only [hcg] at hfirst hrsl hruns hseats
      obtain ⟨hpos, h0'⟩ := head_offsets hfirst h0
      obtain ⟨-, htot⟩ := table_asks hcheck hlen hql hrsl hpos h0'
        (fun i hi hr => (hseats i hi hr).imp fun _ hx => hx.2) hu hn hp hB
      rw [htot, ← hruns, hc]
      simp only [↓reduceIte, List.length_append, List.length_singleton]
      rw [List.take_succ_eq_append_getElem (by rw [hrl]; exact ha), List.flatMap_append,
        List.map_append, List.sum_append]
      simp

/-- `seated` lists, for table `q` of Π, every table of G that C places there. -/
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

/-- Where `natives` accepts, a table of G that C seats as a native
is one, and a table that C places in a table of Π is none. -/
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

/-- On a program `check` accepts, C records each call of a seat, and the first rank
of the record is `S`, the times the calls before it in the order of the program reach
its callee, doubled on the `pair` protocol. Where the callee answers by `args`, `S`
is the rank base of the requests of the call on each bus it asks on (`AsksOn`), which
makes run `j` of the call meet block `S + j`. A call that runs reaches a table other
than the main one, seated in at least `S` blocks and one more for each of its runs. -/
theorem call_rank {g : Graph} {π : Program} {c : Certificate}
    (hcheck : check g π c cutBound = .ok ())
    {h : Heights} (hlen : h.chiplets.length = π.chiplets.length) {q i : ℕ}
    (hi : i < (seated g c q).length)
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
    (hn : callee.native = none) :
    ∃ (record : Certificate.Call) (S : ℕ),
      (seated g c q)[i].body.calls.find?
        (·.index == (seatEnv (Context.of g) (seated g c q)[i] lcs).base.calls + ci) =
          some record ∧
      record.first = S * (if callee.protocol matches .pair then 2 else 1) ∧
      (callee.protocol = .args → ∀ B : String,
        AsksOn (Context.of g) ((seated g c q)[i].table.calls[ci]).table callee B →
        rankBase (π.placed h) (blockStart (tableList π h) tableEndpoints q +
          ((seated g c q)[i].offsets.endpoints +
            blockStart reqs (fun r : List Wanted × ℕ => r.1) ci)) B .request = S) ∧
      (0 < reqs[ci].2 → ((seated g c q)[i].table.calls[ci]).table ≠ 0 ∧
        ∃ qu iu, ∃ hiu : iu < (seated g c qu).length,
          (seated g c qu)[iu].index = ((seated g c q)[i].table.calls[ci]).table ∧
          (seated g c qu)[iu].table = callee ∧
          S + reqs[ci].2 ≤ (seated g c qu)[iu].height.blocks) := by
  obtain ⟨-, -, hseatsLen, -, taken, hnat, -, hplaced, rs, _, hw, -, -, hranks⟩ :=
    check_ok hcheck
  obtain ⟨htab, hseat⟩ := seated_spec (List.getElem_mem hi)
  obtain ⟨hnt, hlt⟩ := hplaced _ (List.mem_of_getElem? hseat) q _ _ _ rfl
  have hq : q < (π.main :: π.chiplets).length := by simpa using hlt
  have hql : q < (tableList π h).length := by
    simp only [tableList, List.length_zipIdx, List.length_zip, List.length_cons, hlen]
    simpa using hq
  obtain ⟨h1, h2, htl⟩ := tableList_getElem π h hql
  have hqz : q < (π.main :: π.chiplets).zipIdx.length := by simpa using h1
  have hzq : (π.main :: π.chiplets).zipIdx[q] = ((π.main :: π.chiplets)[q], q) := by
    rw [List.getElem_zipIdx, Nat.zero_add]
  have hkeep : (!taken.contains ((π.main :: π.chiplets)[q], q).2) = true := by simpa using hnt
  have hrl := hw.1
  have hstep := hw.2
  have hown : (ownTables π taken)[(((π.main :: π.chiplets).zipIdx.take q).filter
      fun x => !taken.contains x.2).length]? = some ((π.main :: π.chiplets)[q], q) := by
    unfold ownTables
    rw [filter_take_getElem? _ hqz (by rw [hzq]; exact hkeep), hzq]
  obtain ⟨ha, hea⟩ := List.getElem?_eq_some_iff.mp hown
  have har : (((π.main :: π.chiplets).zipIdx.take q).filter
      fun x => !taken.contains x.2).length < rs.length := by rw [hrl]; exact ha
  obtain ⟨before, -, hrun⟩ := hstep _ ha har
  rw [hea] at hrun
  have hrun' : program (Context.of g) c π.numPublicInputs q (tableList π h)[q].1.1 before
      cutBound = .ok (rs[(((π.main :: π.chiplets).zipIdx.take q).filter
        fun x => !taken.contains x.2).length]'har) := by
    rw [htl]
    exact hrun
  obtain ⟨first, hfirst, h0, rsq, hrsl, hruns, -, -, hseats⟩ := program_tiles hrun'
  have hcg : (Context.of g).graph = g := rfl
  simp only [hcg] at hfirst hrsl hruns hseats
  obtain ⟨hpos, h0'⟩ := head_offsets hfirst h0
  have hir : i < rsq.length := by rw [hrsl]; exact hi
  obtain ⟨seen, -, hc⟩ := hseats i hi hir
  obtain ⟨lcs', reqs', hsc, hreqs', hcalls, -, hsum⟩ := seat_asks hcheck hlen hi hql
    (calls := rsq[i].1) (lanes := rsq[i].2.1) (found := rsq[i].2.2) hc
  obtain rfl := hlcs.eq hsc
  obtain rfl : reqs = reqs' := Except.ok.inj (hreqs.symm.trans hreqs')
  have hzl : ((seated g c q).zip rsq).length = (seated g c q).length := by
    rw [List.length_zip, hrsl, Nat.min_self]
  have hiz : i < ((seated g c q).zip rsq).length := by rw [hzl]; exact hi
  have hcl : ci < rsq[i].1.length := by
    rw [hcalls, List.length_map, List.length_zip, List.length_zipIdx]
    exact lt_min hci hcr
  have hcci : rsq[i].1[ci] =
      ((seatEnv (Context.of g) (seated g c q)[i] lcs).base.calls + ci, reqs[ci].2) := by
    rw [List.getElem_of_eq hcalls hcl]
    simp only [List.getElem_map, List.getElem_zip, List.getElem_zipIdx, Nat.zero_add]
  have hsplit : rsq[i].1.map (fun y => ((seated g c q)[i].index, y.1, y.2)) =
      (rsq[i].1.take ci).map (fun y => ((seated g c q)[i].index, y.1, y.2)) ++
        ((seated g c q)[i].index,
            (seatEnv (Context.of g) (seated g c q)[i] lcs).base.calls + ci, reqs[ci].2) ::
          (rsq[i].1.drop (ci + 1)).map (fun y => ((seated g c q)[i].index, y.1, y.2)) := by
    have := congrArg (List.map fun y : ℕ × ℕ => ((seated g c q)[i].index, y.1, y.2))
      (List.take_append_drop ci rsq[i].1).symm
    rw [List.map_append, List.drop_eq_getElem_cons hcl, List.map_cons, hcci] at this
    exact this
  have hruns' : rs.flatMap (·.1) =
      ((rs.take (((π.main :: π.chiplets).zipIdx.take q).filter
          fun x => !taken.contains x.2).length).flatMap (·.1) ++
        (((seated g c q).zip rsq).take i).flatMap
          (fun x => x.2.1.map fun y => (x.1.index, y.1, y.2)) ++
        (rsq[i].1.take ci).map (fun y => ((seated g c q)[i].index, y.1, y.2))) ++
      ((seated g c q)[i].index,
          (seatEnv (Context.of g) (seated g c q)[i] lcs).base.calls + ci, reqs[ci].2) ::
        ((rsq[i].1.drop (ci + 1)).map (fun y => ((seated g c q)[i].index, y.1, y.2)) ++
          (((seated g c q).zip rsq).drop (i + 1)).flatMap
            (fun x => x.2.1.map fun y => (x.1.index, y.1, y.2)) ++
          (rs.drop ((((π.main :: π.chiplets).zipIdx.take q).filter
            fun x => !taken.contains x.2).length + 1)).flatMap (·.1)) := by
    rw [flatMap_split (fun r : List (ℕ × ℕ × ℕ) × List Lane × List PassedStream => r.1) har,
      hruns, flatMap_split (fun x : Seated × List (ℕ × ℕ) × List Lane × List PassedStream =>
        x.2.1.map fun y => (x.1.index, y.1, y.2)) hiz]
    simp only [List.getElem_zip, hsplit, List.append_assoc, List.cons_append]
  have hctx : (Context.of g).calls[
      (seatEnv (Context.of g) (seated g c q)[i] lcs).base.calls + ci]? =
      some ((seated g c q)[i].table.calls[ci]) := context_calls htab hci
  have hut : ((seated g c q)[i].table.calls[ci]).table < c.seats.length := by
    rw [hseatsLen]
    exact (List.getElem?_eq_some_iff.mp hcallee).1
  obtain ⟨record, hrec, hfirst', hblocks⟩ := ranks_first hranks hruns' hctx hut hcallee
  simp only [hseat] at hrec
  refine ⟨record, _, hrec, hfirst', fun hp B hB => ?_, fun htimes => ?_⟩
  · obtain ⟨hsum1, -⟩ := hsum _ callee B hcallee hn hp hB
    obtain ⟨hsum2, -⟩ := table_asks hcheck hlen hql hrsl hpos h0'
      (fun i hi hr => (hseats i hi hr).imp fun _ hx => hx.2) hcallee hn hp hB
    have hsum3 := program_asks hcheck hlen hnat hw hcallee hn hp hB q (Nat.le_of_lt hql)
    rw [rankBase_sum, Finset.sum_range_add, Finset.sum_range_add, hsum3, hsum2 i hi,
      hsum1 ci (Nat.le_of_lt hcr), List.map_append, List.map_append, List.sum_append,
      List.sum_append, Nat.add_assoc]
  · obtain ⟨hne0, hkind⟩ := hblocks htimes
    refine ⟨hne0, ?_⟩
    rcases hkind with ⟨qu, o, hh, b, hs, hb⟩ | ⟨p, count, hh, hs, -⟩
    · obtain ⟨iu, hiu, he⟩ := seated_of_seat hs hcallee
      exact ⟨qu, iu, hiu, by rw [he], by rw [he], by rw [he]; exact hb⟩
    · exact absurd hn ((natives_placed hnat hcallee hs).1 p count hh rfl)

/-- On a program `check` accepts, a call of a seat that runs at least once
reaches a table of G, no native, that C places in at least one block. -/
theorem callee_placed {g : Graph} {π : Program} {c : Certificate}
    (hcheck : check g π c cutBound = .ok ())
    {h : Heights} (hlen : h.chiplets.length = π.chiplets.length) {q i : ℕ}
    (hi : i < (seated g c q).length)
    {lcs : Array LoopClasses}
    (hlcs : SeatClasses (Context.of g) c π cutBound q i (seated g c q)[i] lcs)
    {reqs : List (List Wanted × ℕ)}
    (hreqs : (seatEnv (Context.of g) (seated g c q)[i] lcs).table.calls.zipIdx.mapM (fun x =>
      requests (seatEnv (Context.of g) (seated g c q)[i] lcs) (seated g c q)[i].body
        (seated g c q)[i].offsets (seated g c q)[i].height x.1
        ((seatEnv (Context.of g) (seated g c q)[i] lcs).base.calls + x.2)) = .ok reqs)
    {ci : ℕ} (hci : ci < (seated g c q)[i].table.calls.length) (hcr : ci < reqs.length)
    (htimes : 0 < reqs[ci].2) {callee : Graph.Table}
    (hcallee : g.tables[((seated g c q)[i].table.calls[ci]).table]? = some callee)
    (hn : callee.native = none) :
    ∃ qu iu, ∃ hiu : iu < (seated g c qu).length,
      (seated g c qu)[iu].index = ((seated g c q)[i].table.calls[ci]).table ∧
      (seated g c qu)[iu].index ≠ 0 ∧
      (seated g c qu)[iu].table = callee ∧ 0 < (seated g c qu)[iu].height.blocks := by
  obtain ⟨record, S, -, -, -, hblocks⟩ :=
    call_rank hcheck hlen hi hlcs hreqs hci hcr hcallee hn
  obtain ⟨hne0, qu, iu, hiu, hidx, htabU, hb⟩ := hblocks htimes
  exact ⟨qu, iu, hiu, hidx, by rw [hidx]; exact hne0, htabU, by omega⟩

end Heka.Sound
