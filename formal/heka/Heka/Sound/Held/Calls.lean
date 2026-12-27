-- SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
-- SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
-- SPDX-License-Identifier: MIT OR Apache-2.0

module

public import Heka.Sound.Callee
public import Heka.Sound.Held.Effects

/-!
# A call's step

A held seat's block runs only if each of its calls takes G's step (`Sim.CallOne`). In that step G
runs the callee on the call's arguments and writes the callee's results into the call's result
nodes. The step holds when those results are the values the trace holds. We prove the part of the
step that every callee shares (`Held.callOne_of`), and then the whole step for a callee that
answers by `args` (`Held.Seat.callOne_args`).

Where the call's selector leaves a frame unmarked, G clears the call's results, and no live
node reads them (`result_marked`). Where the selector marks a frame, `Env.seeds` reads each node
among the call's operands there, on the call's row where the call keys the node and on the node's
own row where the call passes it by tape (`seeds_call`, `call_record`, `Held.call_reads`).
Suppose the callee's run takes a fixed list of choices, leaves the caller's run as it was,
and returns values that each result's key slots hold whole on the result's row. G then writes
those values into the result nodes (`results_written`), and the faces of the nodes hold them
(`own_keyed_hold`). This is `Held.callOne_of`, and each kind of callee supplies its premises.

A callee that answers by `args` takes the arguments its callers key and returns its results on
two buses, and an argument passed by tape reaches it on no bus. The call meets one block of its
callee (`call_link`). A keyed argument's slots hold its value whole (`arg_keyed`), and the slots
of the input that takes it read the same value in that block (`filter_places`, `Held.keyed_want`).
For an argument passed by tape, the step takes as a premise that the readers of its input hold
in that block the value G's run gives the node passed (`Held.PassedHeld`). Only the circuit's
body passes arguments by tape, and only to callees that answer by `args` (`passes_spec`), and on
every other seat the premise holds for every tape (`Held.Seat.passedHeld_function`). The block's
trace then holds the tape G binds the arguments to (`tapeHeld_args`). Wherever the callee's
table runs at the call's fuel (`Held.Runs`), its run returns values that its `ret` key reads
whole on the caller's row (`Held.Seat.callOne_args`). The steps of `:pair` and native calls,
which key every argument (`Held.call_reads_keyed`), use `Held.callOne_of` in the same way.
-/

@[expose] public section

namespace Heka.Sound

open Statement Hekate Heka.Check

variable {cutBound : ℕ}

/-- G's step of one call `c` of scope `sc`'s block, run in frame `q` at fuel `f`, as
`Sim.CallStep` asks it of every call there. -/
def Sim.CallOne (sim : Sim) (f : ℕ) (sc : Option ℕ) (q : ℕ) (it : Iteration)
    (c : Graph.Call) : Prop :=
  ∀ r n, min c.results.1 (sim.hi sc) ≤ sim.env.base.nodes + n →
    sim.Agrees r sc q n → sim.Typed r → sim.Sized r →
    ∃ cs r', (∀ rest, Graph.runCall sim.scope it.inside c
        (Graph.callWith sim.g.placed c.table · (Graph.runTable f sim.g sim.g.placed) ·)
        { r with hints := cs ++ rest } = some { r' with hints := rest }) ∧
      r'.runs = r.runs ∧ r'.publics = r.publics ∧ sim.Typed r' ∧ sim.Sized r' ∧
      (∀ m, (m < c.results.1 ∨ c.results.1 + c.results.2 ≤ m) →
        r'.value sim.pl m = r.value sim.pl m) ∧
      (∀ m, c.results.1 ≤ m → m < c.results.1 + c.results.2 → sim.GoodAt r' q m)

/-- A held seat's table function runs at fuel `f`: on every tape the seat's trace holds and under
every caller's run, G's run of it succeeds. The run takes a fixed list of choices and keeps the
caller's run, its publics included. It returns one operand per result, which the result's key
slots read whole on the row where the results are ready, as every type a key takes it as. -/
def Held.Runs (g : Graph) (H : Held) (pl : Graph.Placed) (f : ℕ) : Prop :=
  ∀ tape, H.TapeHeld tape → ∀ r : Graph.Run, ∃ (cs : List Graph.Value)
    (results : List Graph.Operand),
    (∀ rest, Graph.runTable f g g.placed pl tape { r with hints := cs ++ rest } =
      some (results, { r with hints := rest })) ∧
    results.length = H.env.table.results.length ∧
    ∀ k (hk : k < H.env.table.results.length) (hk' : k < results.length) ty sl,
      arithmetic ty = true →
      argSlots H.env H.env.body H.o ty H.env.table.results[k] = .ok sl →
      ∃ v, results[k].typed ty = some v ∧ Fits v ∧
        wholeOf ty (sl.map (slotOn (H.t.virtualTrace H.P)
          (H.blk * H.h.block + readyRow H.env))) = face v

/-- Values the calls of a held seat pass by tape, held by their callees. Each run of a call
has a seat of its callee holding the block that answers it, as many blocks past the first rank
C records for the call as runs of the call come before that run. Each input the call passes
by tape takes a node among its operands, and every value good for that node in the frame of
the run (`Held.good`) is one the readers of the input hold in that block (`Held.InputWant`). -/
def Held.PassedHeld (g : Graph) (π : Program) (c : Certificate) (cutBound : ℕ) (hs : Heights)
    (pub : List GF256) (T : ℕ → ℕ → ℕ → GF256) (H : Held)
    (tape : List (Option Graph.Value)) : Prop :=
  ∀ (ci : ℕ) (cl : Graph.Call) (record : Certificate.Call) (what : String) (frames : List ℕ)
    (jq qu iu : ℕ) (hjq : jq < frames.length) (hiu : iu < (seated g c qu).length),
    H.env.table.calls[ci]? = some cl → H.env.body.calls[ci]? = some record →
    H.env.runsOn (cl.owner.map (· - H.env.base.loops)) cl.selector what = .ok frames →
    (seated g c qu)[iu].index = cl.table →
    record.first + (H.blk * frames.length + jq) < (seated g c qu)[iu].height.blocks →
    ∃ Hu : Held, Hu.Seat g π c cutBound hs pub T qu iu ∧
      Hu.blk = record.first + (H.blk * frames.length + jq) ∧
      ∀ ℓ, H.env.cx.passes cl.table ℓ = true → ∃ m, cl.args[ℓ]? = some (.node m) ∧
        ∀ k p v,
          (inputsBySlot Hu.env.table Hu.env.base.nodes)[ℓ]? = some (Hu.env.base.nodes + k) →
          H.env.frames.locate H.env.table H.env.base (cl.owner.map (· - H.env.base.loops))
            frames[jq] ((H.env.scopes[m - H.env.base.nodes]?).getD none) = some p →
          H.cl.Live H.env (m - H.env.base.nodes) p →
          H.good tape (m - H.env.base.nodes) p v → Hu.InputWant k v

/-- Where `Env.seeds` accepts, G's `marks` decides a call's selector in each frame of its scope.
Where it marks the frame, each node among the call's operands is read there, on the node's
own row where the call passes it by tape and on the call's row where the call keys it. -/
theorem seeds_call {env : Env} {seeds : List Read} (h : env.seeds = .ok seeds) {i : ℕ}
    {c : Graph.Call} (hc : env.table.calls[i]? = some c) {q : ℕ}
    (hq : q < env.frames.size (c.owner.map (· - env.base.loops))) :
    ∃ it b, env.frames.at (c.owner.map (· - env.base.loops)) q = some it ∧
      Graph.marks env.cx.graph it.inside c.selector = some b ∧
      (b = true → ∀ j m, c.args[j]? = some (.node m) →
        (⟨c.owner.map (· - env.base.loops), q,
          env.frameRow (c.owner.map (· - env.base.loops)) q +
            (if env.cx.passes c.table j then env.row (m - env.base.nodes)
              else ((env.body.calls[i]?).map (·.row)).getD 0), .node m⟩ : Read) ∈ seeds) := by
  unfold Env.seeds at h
  simp only at h
  obtain ⟨r1, h1, h⟩ := bind_ok.mp h
  obtain ⟨r2, h2, h⟩ := bind_ok.mp h
  obtain ⟨r3, h3, h⟩ := bind_ok.mp h
  have hfin : ∀ x ∈ r3, x ∈ seeds := by
    intro x hx
    split at h
    · split at h
      · simp only [↓reduceIte, pure, Except.pure, Except.ok.injEq] at h
        rw [← h]
        exact List.mem_append_left _ (List.mem_append_left _ hx)
      · simp only [Bool.false_eq_true, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at h
        rw [← h]
        exact List.mem_append_left _ hx
    · simp only [pure, Except.pure, Except.ok.injEq] at h
      rw [← h]
      exact hx
  have k3 : ∀ x ∈ r2, x ∈ r3 := forIn_keeps (fun a s r hr => by
    split at hr
    · obtain ⟨inner, hin, hr⟩ := bind_ok.mp hr
      simp only [pure, Except.pure, Except.ok.injEq] at hr
      refine ⟨_, hr.symm, forIn_keeps (fun q s r hr' => ?_) _ s inner hin⟩
      split at hr'
      · simp only [pure, Except.pure, Except.ok.injEq] at hr'
        exact ⟨_, hr'.symm, fun x hx => List.mem_append_left _ hx⟩
      · simp only [pure, Except.pure, Except.ok.injEq] at hr'
        exact ⟨_, hr'.symm, fun x hx => hx⟩
    · simp only [pure, Except.pure, Except.ok.injEq] at hr
      exact ⟨_, hr.symm, fun x hx => hx⟩) _ r2 r3 h3
  have hmem : (c, i) ∈ env.table.calls.zipIdx := List.mem_zipIdx_iff_getElem?.mpr hc
  obtain ⟨s0, r0, hran⟩ := forIn_ran (fun a s s' hd => by
    obtain ⟨qs, -, hd⟩ := bind_ok.mp hd
    obtain ⟨inner, -, hd⟩ := bind_ok.mp hd
    simp [pure, Except.pure] at hd) h2 hmem
  obtain ⟨qs, hqs, -⟩ := bind_ok.mp hran
  obtain ⟨it, b, hit, hmk, hin⟩ := runsOn_spec hqs hq
  refine ⟨it, b, hit, hmk, fun hb j m hj => hfin _ (k3 _ ?_)⟩
  have hqin := hin hb
  refine forIn_adds (fun a s r hr => ?_) (a := (c, i)) (fun s r hr => ?_) _ r1 r2 hmem h2
  · obtain ⟨qs', -, hr⟩ := bind_ok.mp hr
    obtain ⟨inner, hin', hr⟩ := bind_ok.mp hr
    simp only [pure, Except.pure, Except.ok.injEq] at hr
    refine ⟨_, hr.symm, forIn_keeps (fun q' s r hr' => ?_) _ s inner hin'⟩
    simp only [pure, Except.pure, Except.ok.injEq] at hr'
    exact ⟨_, hr'.symm, fun x hx => List.mem_append_left _ hx⟩
  · obtain ⟨qs', hqs', hr⟩ := bind_ok.mp hr
    rw [hqs, Except.ok.injEq] at hqs'
    subst hqs'
    obtain ⟨inner, hin', hr⟩ := bind_ok.mp hr
    simp only [pure, Except.pure, Except.ok.injEq] at hr
    refine ⟨_, hr.symm, ?_⟩
    refine forIn_adds (fun q' s r hr' => ?_) (a := q) (fun s r hr' => ?_) _ s inner hqin hin'
    · simp only [pure, Except.pure, Except.ok.injEq] at hr'
      exact ⟨_, hr'.symm, fun x hx => List.mem_append_left _ hx⟩
    · simp only [pure, Except.pure, Except.ok.injEq] at hr'
      exact ⟨_, hr'.symm, List.mem_append_right _ (List.mem_map.mpr
        ⟨(.node m, j), List.mem_zipIdx_iff_getElem?.mpr hj, rfl⟩)⟩

/-- `records` accepted: the record `requests` finds for a call is the call's own, at its
position. -/
theorem call_record {cx : Context} {index : ℕ} {table : Graph.Table} {b : Certificate.Body}
    (h : records cx index table b = .ok ()) {ci : ℕ} (hci : ci < table.calls.length)
    {record : Certificate.Call}
    (hrec : b.calls.find? (·.index == (base cx.graph index).calls + ci) = some record) :
    b.calls[ci]? = some record := by
  obtain ⟨-, hcalls⟩ := records_index h
  have hlen : b.calls.length = table.calls.length := by
    have := congrArg List.length hcalls
    simpa using this
  have hidx : ∀ j (hj : j < b.calls.length),
      b.calls[j].index = (base cx.graph index).calls + j := by
    intro j hj
    have := congrArg (·[j]?) hcalls
    simp only [List.getElem?_map, List.getElem?_eq_getElem hj, Option.map_some] at this
    simpa [List.getElem?_range', show j < table.calls.length by omega] using this
  have hmem := List.mem_of_find?_eq_some hrec
  have hri : record.index = (base cx.graph index).calls + ci := by simpa using List.find?_some hrec
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hmem
  rw [hidx j hj] at hri
  have : j = ci := by omega
  subst this
  exact List.getElem?_eq_getElem hj

/-- A call's writes of its results into consecutive nodes from `start`: each node holds its
result as its type, every other node its own value, and the run keeps its size, counters,
publics and choices. -/
theorem results_written (p : Graph.Placed) (w : Graph.Run → Graph.Operand × ℕ → Graph.Run)
    (hw : ∀ r o n, w r (o, n) = r.write p n (p.ty n >>= o.typed)) :
    ∀ (os : List Graph.Operand) (start : ℕ) (r : Graph.Run), p.node ≤ start →
      start + os.length ≤ p.node + r.values.size →
      (∀ k (hk : k < os.length), ((os.zipIdx start).foldl w r).value p (start + k) =
        (p.ty (start + k) >>= os[k].typed)) ∧
      (∀ m, (m < start ∨ start + os.length ≤ m) →
        ((os.zipIdx start).foldl w r).value p m = r.value p m) ∧
      ((os.zipIdx start).foldl w r).values.size = r.values.size ∧
      ((os.zipIdx start).foldl w r).runs = r.runs ∧
      ((os.zipIdx start).foldl w r).publics = r.publics ∧
      ∀ H, (os.zipIdx start).foldl w { r with hints := H } =
        { (os.zipIdx start).foldl w r with hints := H }
  | [], start, r, _, _ => by simp
  | o :: os, start, r, hlo, hhi => by
    simp only [List.length_cons] at hhi
    have hsz : start - p.node < r.values.size := by omega
    have ih := results_written p w hw os (start + 1) (r.write p start (p.ty start >>= o.typed))
      (by omega) (by rw [write_values_size]; omega)
    obtain ⟨ih1, ih2, ih3, ih4, ih5, ih6⟩ := ih
    rw [List.zipIdx_cons, List.foldl_cons, hw]
    refine ⟨fun k hk => ?_, fun m hm => ?_, by rw [ih3, write_values_size], by
      rw [ih4, Sim.write_runs], by rw [ih5, Sim.write_publics], fun H => ?_⟩
    · cases k with
      | zero =>
        simp only [Nat.add_zero, List.getElem_cons_zero]
        rw [ih2 start (.inl (by omega)), value_write hlo hsz]
        simp
      | succ k =>
        rw [show start + (k + 1) = start + 1 + k by omega, ih1 k (by simpa using hk)]
        simp
    · simp only [List.length_cons] at hm
      rw [ih2 m (by omega), value_write hlo hsz]
      simp only [show m ≠ start by omega, ↓reduceIte]
    · have hwH : w { r with hints := H } (o, start) =
          { r.write p start (p.ty start >>= o.typed) with hints := H } := by
        rw [hw]
        unfold Graph.Run.write
        split <;> rfl
      rw [List.foldl_cons, hwH, ih6 H]

theorem mapM_option_getElem {α β : Type} {f : α → Option β} :
    ∀ {l : List α} {bs : List β}, l.mapM f = some bs →
      bs.length = l.length ∧ ∀ i (hl : i < l.length) (hb : i < bs.length), f l[i] = some bs[i]
  | [], bs, h => by
    simp only [List.mapM_nil, pure, Option.some.injEq] at h
    subst h
    exact ⟨rfl, fun i hl => absurd hl (Nat.not_lt_zero _)⟩
  | a :: l, bs, h => by
    rw [List.mapM_cons] at h
    simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
    obtain ⟨b, hb, bs', hbs', rfl⟩ := h
    obtain ⟨hlen, hall⟩ := mapM_option_getElem hbs'
    refine ⟨by simp [hlen], fun i hl hb' => ?_⟩
    cases i with
    | zero => simpa using hb
    | succ i => simpa using hall i (by simpa using hl) (by simpa using hb')

theorem mapM_option_of_getElem {α β : Type} {f : α → Option β} :
    ∀ {l : List α} {bs : List β}, bs.length = l.length →
      (∀ i (hl : i < l.length) (hb : i < bs.length), f l[i] = some bs[i]) → l.mapM f = some bs
  | [], [], _, _ => rfl
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h
  | a :: l, b :: bs, h, hall => by
    rw [List.mapM_cons]
    have ha := hall 0 (by simp) (by simp)
    simp only [List.getElem_cons_zero] at ha
    have ih := mapM_option_of_getElem (l := l) (bs := bs) (by simpa using h) fun i hl hb => by
      have := hall (i + 1) (by simp only [List.length_cons]; omega)
        (by simp only [List.length_cons]; omega)
      simpa only [List.getElem_cons_succ] using this
    simp [ha, ih]

/-- Entries of two lists of one length that a filter on places keeps sit at
the same places. The `t`-th entries kept of the two sit at one place, and each
place the filter keeps is that of the `t`-th entry kept of both for some `t`. -/
theorem filter_places {α β : Type} (P : ℕ → Bool) {as : List α} {bs : List β}
    (h : as.length = bs.length) :
    (∀ (t : ℕ) (x : α × ℕ) (y : β × ℕ), (as.zipIdx.filter fun x => P x.2)[t]? = some x →
      (bs.zipIdx.filter fun x => P x.2)[t]? = some y →
      x.2 = y.2 ∧ as[x.2]? = some x.1 ∧ bs[x.2]? = some y.1) ∧
    (as.zipIdx.filter fun x => P x.2).length = (bs.zipIdx.filter fun x => P x.2).length ∧
    ∀ (ℓ : ℕ) a b, as[ℓ]? = some a → bs[ℓ]? = some b → P ℓ = true →
      ∃ t : ℕ, (as.zipIdx.filter fun x => P x.2)[t]? = some (a, ℓ) ∧
        (bs.zipIdx.filter fun x => P x.2)[t]? = some (b, ℓ) := by
  have hidx : ∀ (as : List α) (bs : List β) (s : ℕ), as.length = bs.length →
      ((as.zipIdx s).filter fun x => P x.2).map (·.2) =
        ((bs.zipIdx s).filter fun x => P x.2).map (·.2) := by
    intro as
    induction as with
    | nil =>
      intro bs s h
      cases bs with
      | nil => rfl
      | cons b bs => simp at h
    | cons a as ih =>
      intro bs s h
      cases bs with
      | nil => simp at h
      | cons b bs =>
        have := ih bs (s + 1) (by simpa using h)
        simp only [List.zipIdx_cons, List.filter_cons]
        cases P s <;> simp [this]
  have hI := hidx as bs 0 h
  have hlen : (as.zipIdx.filter fun x => P x.2).length =
      (bs.zipIdx.filter fun x => P x.2).length := by
    simpa using congrArg List.length hI
  have h1 : ∀ (t : ℕ) (x : α × ℕ) (y : β × ℕ), (as.zipIdx.filter fun x => P x.2)[t]? = some x →
      (bs.zipIdx.filter fun x => P x.2)[t]? = some y →
      x.2 = y.2 ∧ as[x.2]? = some x.1 ∧ bs[x.2]? = some y.1 := by
    rintro t ⟨a, ℓ⟩ ⟨b, ℓ'⟩ hx hy
    have hxy : ℓ = ℓ' := by
      have := congrArg (·[t]?) hI
      simp only [List.getElem?_map, hx, hy, Option.map_some, Option.some.injEq] at this
      exact this
    subst hxy
    exact ⟨rfl, List.mem_zipIdx_iff_getElem?.mp (List.mem_filter.mp (List.mem_of_getElem? hx)).1,
      List.mem_zipIdx_iff_getElem?.mp (List.mem_filter.mp (List.mem_of_getElem? hy)).1⟩
  refine ⟨h1, hlen, fun ℓ a b ha hb hP => ?_⟩
  have hmem : (a, ℓ) ∈ as.zipIdx.filter fun x => P x.2 :=
    List.mem_filter.mpr ⟨List.mem_zipIdx_iff_getElem?.mpr ha, hP⟩
  obtain ⟨t, ht, hte⟩ := List.getElem_of_mem hmem
  have hAt : (as.zipIdx.filter fun x => P x.2)[t]? = some (a, ℓ) := by
    rw [List.getElem?_eq_getElem ht, hte]
  have htB : t < (bs.zipIdx.filter fun x => P x.2).length := by rw [← hlen]; exact ht
  obtain ⟨hxy, -, hby⟩ := h1 t (a, ℓ) _ hAt (List.getElem?_eq_getElem htB)
  refine ⟨t, hAt, ?_⟩
  rw [List.getElem?_eq_getElem htB, Option.some.injEq]
  rw [hb, Option.some.injEq] at hby
  exact Prod.ext hby.symm hxy.symm

/-- `returnsInto` accepted: the node is the call's result, in the call's loop. -/
theorem returnsInto_ok {env : Env} {owner : Option ℕ} {what : String} {i m : ℕ}
    {node : Graph.Node} (h : returnsInto env owner what i m = .ok node) :
    env.table.nodes[m - env.base.nodes]? = some node ∧ node.op = .returned i ∧
      (env.scopes[m - env.base.nodes]?).getD none = owner := by
  unfold returnsInto at h
  simp only at h
  split at h
  · rename_i nd hnd
    rw [Env.nodes_getElem?] at hnd
    obtain ⟨⟨⟩, h1, h⟩ := bind_ok.mp h
    obtain ⟨⟨⟩, h2, h⟩ := bind_ok.mp h
    simp only [pure, Except.pure, Except.ok.injEq] at h
    subst h
    rw [require_ok] at h1 h2
    refine ⟨hnd, ?_, by simpa using h2⟩
    revert h1
    cases nd.op <;> simp
  · simp [throw, throwThe, MonadExceptOf.throw] at h

/-- A result of a call, live in a frame of the call's loop: the call's selector marks it. -/
theorem result_marked {H : Held} (hf : H.Facts) {ci : ℕ} {cl : Graph.Call}
    (hci : H.env.table.calls[ci]? = some cl) {what : String} {m : ℕ} {node : Graph.Node}
    (hret : returnsInto H.env (cl.owner.map (· - H.env.base.loops)) what
      (H.env.base.calls + ci) m = .ok node) {q : ℕ} {it : Iteration}
    (hit : H.env.frames.at (cl.owner.map (· - H.env.base.loops)) q = some it)
    (hlive : H.cl.Live H.env (m - H.env.base.nodes) q) :
    Graph.marks H.env.cx.graph it.inside cl.selector = some true := by
  obtain ⟨seeds, -, hlruns, -, -⟩ := Held.closed hf
  have hr := hlruns _ q hlive
  obtain ⟨hnode, hop, hsc⟩ := returnsInto_ok hret
  unfold Env.runs at hr
  rw [hsc, hit] at hr
  simp only [Env.runsAt, Env.nodes_getElem?, hnode, Option.map_some, hop, Bool.and_eq_true] at hr
  obtain ⟨-, hr⟩ := hr
  have hcx : H.env.cx.calls[H.env.base.calls + ci]? = some cl := by
    rw [hf.context, hf.baseOf]
    have := context_calls (g := H.env.cx.graph) hf.tableAt (List.getElem?_eq_some_iff.mp hci).1
    rw [this, (List.getElem?_eq_some_iff.mp hci).2]
  rw [hcx] at hr
  simpa using hr

/-- Table `u` of G with an input that `passedInputs` marks as passed by tape is
a table function answering by `args` that the circuit's body alone calls, and each
call of the body to it passes at that input a stream the body offers (`offered`). -/
theorem passes_spec {g : Graph} {u j : ℕ} (h : (Context.of g).passes u j = true) :
    ∃ main rest t, g.tables = main :: rest ∧ u ≠ 0 ∧ g.tables[u]? = some t ∧
      t.protocol = .args ∧ t.native = none ∧
      (∀ t' ∈ rest, ∀ c ∈ t'.calls, c.table ≠ u) ∧
      ∀ c ∈ main.calls, c.table = u →
        ∃ a m, c.args[j]? = some a ∧ offered main (named main 0) c a = some m := by
  unfold Context.passes at h
  have hp : (Context.of g).passed = passedInputs g := rfl
  rw [hp] at h
  unfold passedInputs at h
  cases hg : g.tables with
  | nil =>
    rw [hg] at h
    simp at h
  | cons main rest =>
    rw [hg] at h
    simp only at h
    cases u with
    | zero => simp at h
    | succ u' =>
      rw [Array.getElem?_append] at h
      simp only [List.size_toArray, List.length_cons, List.length_nil, Nat.zero_add,
        show ¬ (u' + 1 < 1) by omega, ↓reduceIte, Nat.add_sub_cancel,
        List.getElem?_toArray, List.getElem?_map, List.getElem?_zipIdx] at h
      cases ht : rest[u']? with
      | none =>
        rw [ht] at h
        simp at h
      | some t =>
        rw [ht] at h
        simp only [Option.map_some, Option.bind_some] at h
        refine ⟨main, rest, t, rfl, by omega, by rw [List.getElem?_cons_succ]; exact ht, ?_⟩
        split at h
        · split at h
          · rename_i hprot hcond
            simp only [Bool.true_and, Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem,
              decide_eq_false_iff_not, Option.isNone_iff_eq_none] at hcond
            obtain ⟨⟨hnat, -⟩, hout⟩ := hcond
            simp only [List.getElem?_toArray, List.getElem?_map] at h
            refine ⟨hprot, hnat, fun t' ht' c hc hcu => hout ?_, fun c hc hcu => ?_⟩
            · rw [← hcu]
              exact List.mem_flatMap.mpr ⟨t', ht', List.mem_map.mpr ⟨c, hc, rfl⟩⟩
            · generalize hj : (List.range _)[j]? = o at h
              cases o with
              | none => simp at h
              | some j' =>
                obtain ⟨hlt, heq⟩ := List.getElem?_eq_some_iff.mp hj
                rw [List.getElem_range] at heq
                subst heq
                simp only [Option.map_some, Option.getD_some] at h
                have hc' := List.all_eq_true.mp h c
                  (List.mem_filter.mpr ⟨hc, by simpa using hcu⟩)
                obtain ⟨m, hm⟩ := Option.isSome_iff_exists.mp hc'
                obtain ⟨a, ha, hoff⟩ := Option.bind_eq_some_iff.mp hm
                exact ⟨a, m, ha, hoff⟩
          · simp at h
        · simp at h

/-- Call of a held seat's block whose selector marks its frame reads each node
among its operands live there, below the frame's reach, on the node's own row
where the call passes it by tape and on the call's row where the call keys it. -/
theorem Held.call_reads {H : Held} (hf : H.Facts) {g : Graph} {pl : Graph.Placed}
    {tape : List (Option Graph.Value)} (wf : (H.sim g pl tape).WF)
    {sc : Option ℕ} {q0 : ℕ} {it : Iteration} (hit : H.env.frames.at sc q0 = some it)
    {cl : Graph.Call} {ci : ℕ} (hci : H.env.table.calls[ci]? = some cl)
    (hsc : cl.owner.map (· - H.env.base.loops) = sc)
    (hmk : Graph.marks g it.inside cl.selector = some true) {n : ℕ}
    (hmin : min cl.results.1 ((H.sim g pl tape).hi sc) ≤ H.env.base.nodes + n)
    {j m : ℕ} (hj : cl.args[j]? = some (.node m)) :
    ∃ k p, H.env.target ⟨sc, q0, H.env.frameRow sc q0 +
        (if H.env.cx.passes cl.table j then H.env.row (m - H.env.base.nodes)
          else ((H.env.body.calls[ci]?).map (·.row)).getD 0), .node m⟩ = .ok (some (k, p)) ∧
      k < n ∧ H.cl.Live H.env k p ∧ H.cl.Reads H.env k p (H.env.frameRow sc q0 +
        (if H.env.cx.passes cl.table j then H.env.row (m - H.env.base.nodes)
          else ((H.env.body.calls[ci]?).map (·.row)).getD 0)) := by
  have hgr : H.env.cx.graph = g := wf.graph
  obtain ⟨seeds, hseeds, -, hseed, -⟩ := Held.closed hf
  obtain ⟨it', b, hit', hmkb, hreadC⟩ := seeds_call hseeds hci (by rw [hsc]; exact at_size hit)
  rw [hsc, hit, Option.some.injEq] at hit'
  subst hit'
  rw [hgr, hmk, Option.some.injEq] at hmkb
  subst hmkb
  rw [hsc] at hreadC
  obtain ⟨t, ht, hall⟩ := hseed _ (hreadC rfl j m hj)
  obtain ⟨k, p, rfl⟩ := target_some rfl ht
  obtain ⟨mm, hmm, hkm, hlo, -, -, -⟩ := target_spec ht
  simp only [Graph.Arg.node.injEq] at hmm
  subst mm
  obtain ⟨hlive, hrec⟩ := hall k p rfl
  refine ⟨k, p, ht, ?_, hlive, hrec⟩
  obtain ⟨hownR, -, -, hargs, -⟩ := ordered_call hf.orderedOk hci
  obtain ⟨-, hafter, hnone, hsome⟩ := hargs m (List.mem_of_getElem? hj)
  have hhi : m < (H.sim g pl tape).hi sc := by
    cases ho : cl.owner with
    | none =>
      have : sc = none := by rw [← hsc, ho]; rfl
      subst this
      exact hnone ho
    | some l =>
      have : sc = some (l - H.env.base.loops) := by rw [← hsc, ho]; rfl
      subst this
      obtain ⟨hl1, hl2⟩ := hownR l ho
      obtain ⟨L, hL⟩ : ∃ L, H.env.table.loops[l - H.env.base.loops]? = some L :=
        ⟨_, List.getElem?_eq_getElem (by omega)⟩
      simp only [Sim.hi, Sim.loops, Held.sim, hL, Option.map_some, Option.getD_some]
      exact hsome l L ho hL
  have hmn : m < H.env.base.nodes + n := lt_of_lt_of_le (lt_min hafter hhi) hmin
  omega

/-- Call of a held seat's block to a table function answering by `:pair` or to
a native keys every argument. Where its selector marks its frame, each node among
its operands is read live on the call's row there, below the frame's reach. -/
theorem Held.call_reads_keyed {H : Held} (hf : H.Facts) {g : Graph} {pl : Graph.Placed}
    {tape : List (Option Graph.Value)} (wf : (H.sim g pl tape).WF)
    {sc : Option ℕ} {q0 : ℕ} {it : Iteration} (hit : H.env.frames.at sc q0 = some it)
    {cl : Graph.Call} {ci : ℕ} (hci : H.env.table.calls[ci]? = some cl)
    (hsc : cl.owner.map (· - H.env.base.loops) = sc)
    (hmk : Graph.marks g it.inside cl.selector = some true) {n : ℕ}
    (hmin : min cl.results.1 ((H.sim g pl tape).hi sc) ≤ H.env.base.nodes + n)
    {callee : Graph.Table} (hcallee : g.tables[cl.table]? = some callee)
    (hkind : callee.protocol = .pair ∨ ∃ name, callee.native = some name) :
    ∀ a ∈ cl.args, ∀ m, a = .node m → ∃ k p,
      H.env.target ⟨sc, q0, H.env.frameRow sc q0 +
        ((H.env.body.calls[ci]?).map (·.row)).getD 0, a⟩ = .ok (some (k, p)) ∧
      k < n ∧ H.cl.Live H.env k p ∧ H.cl.Reads H.env k p
        (H.env.frameRow sc q0 + ((H.env.body.calls[ci]?).map (·.row)).getD 0) := by
  have hgr : H.env.cx.graph = g := wf.graph
  intro a ha m hm
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ha
  have hpass : H.env.cx.passes cl.table j = false := by
    cases hpj : H.env.cx.passes cl.table j with
    | false => rfl
    | true =>
      exfalso
      rw [hf.context, hgr] at hpj
      obtain ⟨main, rest, t, -, -, ht, hpt, hnt, -⟩ := passes_spec hpj
      rw [hcallee, Option.some.injEq] at ht
      subst ht
      rcases hkind with hk | ⟨name, hk⟩
      · rw [hk] at hpt
        cases hpt
      · rw [hk] at hnt
        cases hnt
  have hrd := Held.call_reads hf wf hit hci hsc hmk hmin (j := j) (m := m)
    (by rw [List.getElem?_eq_getElem hj, hm])
  simp only [hpass, Bool.false_eq_true, ↓reduceIte] at hrd
  rw [hm]
  exact hrd

/-- G's step of a call of a held seat's block, given what the call's protocol supplies. Where the
call's selector leaves the frame unmarked, G clears the call's results, and no live node reads
them. Where it marks the frame, the protocol supplies the operands G passes, a run of the callee
that takes fixed choices and keeps the caller's run, and for each result a fitting value that its
key slots hold whole on the result's row. G then writes these values into the result nodes, which
are good there. -/
theorem Held.callOne_of {H : Held} (hf : H.Facts) {g : Graph} {pl : Graph.Placed}
    {tape : List (Option Graph.Value)} (wf : (H.sim g pl tape).WF) {f : ℕ}
    {sc : Option ℕ} {q0 : ℕ} {it : Iteration} (hit : H.env.frames.at sc q0 = some it)
    {cl : Graph.Call} (hcl : cl ∈ (H.sim g pl tape).callsOf sc)
    (hresult : ∀ ci : ℕ, H.env.table.calls[ci]? = some cl → ∀ m, cl.results.1 ≤ m →
      m < cl.results.1 + cl.results.2 → ∃ what node,
        returnsInto H.env (cl.owner.map (· - H.env.base.loops)) what (H.env.base.calls + ci) m =
          .ok node)
    (hmarked : ∀ ci : ℕ, H.env.table.calls[ci]? = some cl →
      Graph.marks g it.inside cl.selector = some true → ∀ r n,
      min cl.results.1 ((H.sim g pl tape).hi sc) ≤ H.env.base.nodes + n →
      (H.sim g pl tape).Agrees r sc q0 n → (H.sim g pl tape).Typed r →
      ∃ args cs results, cl.args.mapM (Graph.operand g.consts pl r) = some args ∧
        (∀ rest, Graph.callWith g.placed cl.table args (Graph.runTable f g g.placed)
          { r with hints := cs ++ rest } = some (results, { r with hints := rest })) ∧
        results.length = cl.results.2 ∧
        ∀ j (hj : j < results.length), ∃ (node : Graph.Node) (v : Graph.Value) (sl : List Slot),
          H.env.table.nodes[cl.results.1 + j - H.env.base.nodes]? = some node ∧
          (∃ i, node.op = .returned i) ∧
          (H.env.scopes[cl.results.1 + j - H.env.base.nodes]?).getD none = sc ∧
          ownSlots H.env H.env.body H.o (cl.results.1 + j) = .ok sl ∧
          results[j].typed node.ty = some v ∧ Fits v ∧
          wholeOf node.ty (sl.map (slotOn (H.t.virtualTrace H.P) (H.blk * H.h.block +
            (H.env.frameRow sc q0 + H.env.row (cl.results.1 + j - H.env.base.nodes))))) =
            face v) :
    (H.sim g pl tape).CallOne f sc q0 it cl := by
  intro r n hmin ha htyped hsized
  have hgr : H.env.cx.graph = g := wf.graph
  have htab : pl.table = H.env.table := wf.table
  have hpn : pl.node = H.env.base.nodes := wf.node
  have hcl' := hcl
  simp only [Sim.callsOf, Held.sim, List.mem_filter, beq_iff_eq, Sim.owner] at hcl'
  rw [htab] at hcl'
  obtain ⟨hmem, hown⟩ := hcl'
  obtain ⟨ci, hci⟩ := List.mem_iff_getElem?.mp hmem
  have hsc : cl.owner.map (· - H.env.base.loops) = sc := by
    rw [hown]
    cases sc <;> simp
  obtain ⟨seeds, hseeds, -, -, -⟩ := Held.closed hf
  obtain ⟨it', b, hit', hmk, -⟩ := seeds_call hseeds hci (by rw [hsc]; exact at_size hit)
  rw [hsc, hit, Option.some.injEq] at hit'
  subst hit'
  rw [hgr] at hmk
  have hstart : pl.node ≤ cl.results.1 := by rw [hpn]; exact (wf.callsIn cl hmem).1
  have hsz : r.values.size = H.env.table.nodes.length := hsized
  have hend : cl.results.1 + cl.results.2 ≤ pl.node + r.values.size := by
    rw [hpn, hsz]
    exact (wf.callsIn cl hmem).2
  cases b with
  | false =>
    obtain ⟨hcr, hcp⟩ := clear_runs pl cl.results.2 r cl.results.1
    refine ⟨[], r.clear pl cl.results.1 cl.results.2, fun rest => ?_, hcr,
      hcp, fun k v hv => ?_, ?_, fun m hm => ?_, fun m h1 h2 hlive => ?_⟩
    · unfold Graph.runCall
      simp [Held.sim, Sim.scope, hmk, clear_hints]
    · have hv' : (r.clear pl cl.results.1 cl.results.2).value pl
          (H.env.base.nodes + k) = some v := hv
      rw [clear_value pl _ r _ _ hstart hend] at hv'
      split at hv'
      · cases hv'
      · exact htyped k v hv'
    · show (r.clear pl cl.results.1 cl.results.2).values.size = H.env.table.nodes.length
      rw [clear_size, hsz]
    · show (r.clear pl cl.results.1 cl.results.2).value pl m = r.value pl m
      rw [clear_value pl _ r _ _ hstart hend]
      simp only [show ¬ (cl.results.1 ≤ m ∧ m < cl.results.1 + cl.results.2) by omega,
        ↓reduceIte]
    · exfalso
      obtain ⟨what, node, hrn⟩ := hresult ci hci m h1 h2
      have := result_marked hf hci hrn (by rw [hsc]; exact hit) hlive
      rw [hgr, hmk] at this
      cases this
  | true =>
    obtain ⟨args, cs, results, hargs, hcall, hcount, hper⟩ :=
      hmarked ci hci hmk r n hmin ha htyped
    obtain ⟨hw1, hw2, hw3, hw4, hw5, hw6⟩ := results_written pl
      (fun (r : Graph.Run) (x : Graph.Operand × ℕ) => r.write pl x.2 (pl.ty x.2 >>= x.1.typed))
      (fun _ _ _ => rfl) results cl.results.1 r hstart (by rw [hcount]; exact hend)
    have hplty : ∀ j (node : Graph.Node),
        H.env.table.nodes[cl.results.1 + j - H.env.base.nodes]? = some node →
        pl.ty (cl.results.1 + j) = some node.ty := by
      intro j node hnode
      unfold Graph.Placed.ty
      have hle : H.env.base.nodes ≤ cl.results.1 + j := by
        have := hstart
        rw [hpn] at this
        omega
      simp only [htab, hpn, hnode, Option.map_some, hle, ↓reduceIte]
    have hval : ∀ j (hj : j < cl.results.2), ∃ (node : Graph.Node) (v : Graph.Value)
        (sl : List Slot),
        H.env.table.nodes[cl.results.1 + j - H.env.base.nodes]? = some node ∧
        (∃ i, node.op = .returned i) ∧
        (H.env.scopes[cl.results.1 + j - H.env.base.nodes]?).getD none = sc ∧
        ownSlots H.env H.env.body H.o (cl.results.1 + j) = .ok sl ∧
        ((results.zipIdx cl.results.1).foldl
          (fun (r : Graph.Run) (x : Graph.Operand × ℕ) => r.write pl x.2 (pl.ty x.2 >>= x.1.typed))
          r).value pl (cl.results.1 + j) = some v ∧
        v.scalar = node.ty ∧ Fits v ∧
        wholeOf node.ty (sl.map (slotOn (H.t.virtualTrace H.P) (H.blk * H.h.block +
          (H.env.frameRow sc q0 + H.env.row (cl.results.1 + j - H.env.base.nodes))))) =
          face v := by
      intro j hj
      obtain ⟨node, v, sl, hnode, hop, hscj, hsl, htyped', hfit, hwhole⟩ := hper j (by omega)
      refine ⟨node, v, sl, hnode, hop, hscj, hsl, ?_, typed_scalar htyped', hfit, hwhole⟩
      rw [hw1 j (by omega), hplty j node hnode]
      exact htyped'
    refine ⟨cs, (results.zipIdx cl.results.1).foldl
      (fun (r : Graph.Run) (x : Graph.Operand × ℕ) => r.write pl x.2 (pl.ty x.2 >>= x.1.typed))
      r, fun rest => ?_, hw4, hw5, fun k v hv => ?_, hw3.trans hsz, fun m hm => ?_,
      fun m h1 h2 hlive => ?_⟩
    · have hops' : cl.args.mapM (Graph.operand g.consts pl { r with hints := cs ++ rest }) =
          some args := hargs
      unfold Graph.runCall
      simp only [Held.sim, Sim.scope, hmk, hops', hcall rest, hcount, Option.bind_some,
        Bool.not_true, Bool.false_eq_true, ↓reduceIte, Option.bind_eq_bind]
      exact congrArg some (hw6 rest)
    · have hv' : ((results.zipIdx cl.results.1).foldl
          (fun (r : Graph.Run) (x : Graph.Operand × ℕ) => r.write pl x.2 (pl.ty x.2 >>= x.1.typed))
          r).value pl (H.env.base.nodes + k) = some v := hv
      by_cases hin : cl.results.1 ≤ H.env.base.nodes + k ∧
          H.env.base.nodes + k < cl.results.1 + cl.results.2
      · obtain ⟨node, v', sl, hnode, -, -, -, hvalue, hsc', hfit, -⟩ :=
          hval (H.env.base.nodes + k - cl.results.1) (by omega)
        rw [show cl.results.1 + (H.env.base.nodes + k - cl.results.1) = H.env.base.nodes + k by
          omega] at hvalue hnode
        rw [hvalue, Option.some.injEq] at hv'
        subst hv'
        rw [Nat.add_sub_cancel_left] at hnode
        refine ⟨?_, hfit⟩
        show v'.scalar = ((H.env.table.nodes[k]?).map (·.ty)).getD (.int 0)
        rw [hnode, hsc']
        rfl
      · rw [hw2 _ (by rw [hcount]; omega)] at hv'
        exact htyped k v hv'
    · exact hw2 m (by rw [hcount]; exact hm)
    · dsimp only [Held.sim] at hlive ⊢
      obtain ⟨node, v, sl, hnode, ⟨i, hop⟩, hscj, hsl, hvalue, hvs, hfit, hwhole⟩ :=
        hval (m - cl.results.1) (by omega)
      rw [show cl.results.1 + (m - cl.results.1) = m by omega] at hvalue hnode hscj hsl hwhole
      have hk : m - H.env.base.nodes < H.env.table.nodes.length :=
        (List.getElem?_eq_some_iff.mp hnode).1
      have hnk : H.env.table.nodes[m - H.env.base.nodes] = node :=
        (List.getElem?_eq_some_iff.mp hnode).2
      refine ⟨v, hvalue, hfit, ?_, fun c it' hc _ => ?_, fun slot hs => ?_,
        fun _ _ _ hst _ _ => ?_, fun x y wx wy hna _ _ _ => ?_, fun _ _ _ _ hb => ?_⟩
      · have hR := Held.row_lt hf hlive
        have hrowm : H.row (m - H.env.base.nodes) q0 = H.blk * H.h.block +
            (H.env.frameRow sc q0 + H.env.row (m - H.env.base.nodes)) := by
          unfold Held.row
          rw [hscj]
        rw [hrowm] at hR ⊢
        have hbm : H.env.base.nodes + (m - H.env.base.nodes) = m := by
          have := hstart
          rw [hpn] at this
          omega
        refine own_keyed_hold hf hk (fun c hc => by rw [hnk, hop] at hc; cases hc)
          (by rw [hbm]; exact hsl) hR (by rw [hnk]; exact hvs) hfit (by rw [hnk]; exact hwhole)
      · rw [hnode] at hc
        simp only [Option.map_some, hop, Option.some.injEq] at hc
        cases hc
      · rw [hnode] at hs
        simp only [Option.map_some, hop, Option.some.injEq] at hs
        cases hs
      · rw [hnode] at hst
        simp only [Option.map_some, hop, Option.some.injEq] at hst
        cases hst
      · obtain ⟨name, hname⟩ := asserted_prim hnode hna
        rw [hop] at hname
        cases hname
      · rw [hnode] at hb
        simp only [Option.map_some, hop, Option.some.injEq] at hb
        cases hb

/-- Calls of the seat of a table function pass nothing by tape
(`passes_spec`), and what they pass is held by their callees on every tape. -/
theorem Held.Seat.passedHeld_function {g : Graph} {π : Program} {c : Certificate}
    {hs : Heights} {pub : List GF256} {T : ℕ → ℕ → ℕ → GF256}
    (hcheck : check g π c cutBound = .ok ()) (hsat : Sat π hs pub T) {q i : ℕ} {H : Held}
    (hS : H.Seat g π c cutBound hs pub T q i) (h0 : H.env.index ≠ 0)
    (tape : List (Option Graph.Value)) : Held.PassedHeld g π c cutBound hs pub T H tape := by
  intro ci cl record what frames jq qu iu hjq hiu hci hrec hfr hidx hlt
  obtain ⟨Hu, hSu, hblk⟩ := Held.seat_exists hcheck hsat hiu hlt
  refine ⟨Hu, hSu, hblk, fun ℓ hpass => ?_⟩
  exfalso
  rw [hS.cx_eq] at hpass
  obtain ⟨main, rest, t, hg, -, -, -, -, hrest, -⟩ := passes_spec hpass
  have htab : g.tables[H.env.index]? = some H.env.table := by
    have := hS.facts.tableAt
    rw [hS.cx_eq] at this
    exact this
  obtain ⟨k, hk⟩ : ∃ k, H.env.index = k + 1 := ⟨H.env.index - 1, by omega⟩
  rw [hg, hk, List.getElem?_cons_succ] at htab
  exact hrest _ (List.mem_of_getElem? htab) cl (List.mem_of_getElem? hci) rfl

/-- G's step of a call to a table function that answers by `args`, on
a held seat whose tape gives the callees what its calls pass by tape
(`Held.PassedHeld`) and whose callee's table runs at fuel `f`. -/
theorem Held.Seat.callOne_args {g : Graph} {π : Program} {c : Certificate} {hs : Heights}
    {pub : List GF256} {T : ℕ → ℕ → ℕ → GF256} (hcheck : check g π c cutBound = .ok ())
    (hsat : Sat π hs pub T) {q i : ℕ} {H : Held} (hS : H.Seat g π c cutBound hs pub T q i)
    {pl : Graph.Placed} (hpl : g.placed[H.env.index]? = some pl)
    (tape : List (Option Graph.Value))
    (hpassed : Held.PassedHeld g π c cutBound hs pub T H tape) {f : ℕ}
    {sc : Option ℕ} {q0 : ℕ} {it : Iteration} (hit : H.env.frames.at sc q0 = some it)
    {cl : Graph.Call} (hcl : cl ∈ (H.sim g pl tape).callsOf sc) {callee : Graph.Table}
    (hcallee : g.tables[cl.table]? = some callee) (hn : callee.native = none)
    (hp : callee.protocol = .args)
    (hruns : ∀ qu iu (Hu : Held), Hu.Seat g π c cutBound hs pub T qu iu → Hu.env.index = cl.table →
      Hu.env.index ≠ 0 → ∀ plu, g.placed[Hu.env.index]? = some plu → Hu.Runs g plu f) :
    (H.sim g pl tape).CallOne f sc q0 it cl := by
  have hf := hS.facts
  have wf := hS.wf hpl tape
  have hgr : H.env.cx.graph = g := wf.graph
  have hcx : H.env.cx = Context.of g := hS.cx_eq
  have htab : pl.table = H.env.table := wf.table
  have hpn : pl.node = H.env.base.nodes := wf.node
  have hcl' := hcl
  simp only [Sim.callsOf, Held.sim, List.mem_filter, beq_iff_eq, Sim.owner] at hcl'
  rw [htab] at hcl'
  obtain ⟨hmem, hown⟩ := hcl'
  have hsc : cl.owner.map (· - H.env.base.loops) = sc := by
    rw [hown]
    cases sc <;> simp
  have hlen : hs.chiplets.length = π.chiplets.length := hsat.1.1.2.1
  obtain ⟨hq, -, -, reqs, -, -, -, hreqs, -, -⟩ :=
    wanted_placed hcheck hlen hS.hi hS.classes
  have hreqs0 := hreqs
  rw [← hS.env, ← hS.body_eq, ← hS.offsets, ← hS.height] at hreqs
  obtain ⟨hrl, hreqi⟩ := mapM_ok_getElem hreqs
  have hcal : H.env.cx.graph.tables[cl.table]? = some callee := by rw [hgr]; exact hcallee
  refine Held.callOne_of hf wf hit hcl (fun ci hci m h1 h2 => ?_)
    (fun ci hci hmk r n hmin ha htyped => ?_)
  · have hci2 : ci < H.env.table.calls.length := (List.getElem?_eq_some_iff.mp hci).1
    have hclci : H.env.table.calls[ci] = cl := (List.getElem?_eq_some_iff.mp hci).2
    have hreq := hreqi ci (by simpa using hci2) (by rw [hrl]; simpa using hci2)
    simp only [List.getElem_zipIdx, Nat.zero_add, hclci] at hreq
    obtain ⟨record, framesC, resSl, argSl, -, -, -, hrlen, hret, -⟩ :=
      requests_args hreq hcal hn hp
    have hk : m - cl.results.1 < callee.results.length := by omega
    have hz : (callee.results[m - cl.results.1], m) ∈
        callee.results.zip (List.range' cl.results.1 cl.results.2) := by
      apply List.mem_of_getElem? (i := m - cl.results.1)
      rw [List.getElem?_zip_eq_some]
      refine ⟨List.getElem?_eq_getElem hk, ?_⟩
      rw [List.getElem?_range' (by omega)]
      congr 1
      omega
    obtain ⟨node, hrn, -⟩ := hret _ hz
    exact ⟨_, node, hrn⟩
  · have hi := hS.hi
    have hci2 : ci < H.env.table.calls.length := (List.getElem?_eq_some_iff.mp hci).1
    have hclci : H.env.table.calls[ci] = cl := (List.getElem?_eq_some_iff.mp hci).2
    have hcr : ci < reqs.length := by rw [hrl]; simpa using hci2
    have hci3 : ci < (seated g c q)[i].table.calls.length := by rw [← hS.table_eq]; exact hci2
    have hreq := hreqi ci (by simpa using hci2) (by rw [hrl]; simpa using hci2)
    simp only [List.getElem_zipIdx, Nat.zero_add, hclci] at hreq
    obtain ⟨record, framesC, resSl, argSl, hrec, hfr, htimes, hrlen, hret, hres, hcin, hhand,
      harg, hrow, hes⟩ := requests_args hreq hcal hn hp
    have hresult : ∀ m, cl.results.1 ≤ m → m < cl.results.1 + cl.results.2 →
        ∃ node, returnsInto H.env (cl.owner.map (· - H.env.base.loops))
          (toString "call " ++ toString (H.env.base.calls + ci)) (H.env.base.calls + ci) m =
          .ok node := by
      intro m h1 h2
      have hk : m - cl.results.1 < callee.results.length := by omega
      have hz : (callee.results[m - cl.results.1], m) ∈
          callee.results.zip (List.range' cl.results.1 cl.results.2) := by
        apply List.mem_of_getElem? (i := m - cl.results.1)
        rw [List.getElem?_zip_eq_some]
        refine ⟨List.getElem?_eq_getElem hk, ?_⟩
        rw [List.getElem?_range' (by omega)]
        congr 1
        omega
      obtain ⟨node, hrn, -⟩ := hret _ hz
      exact ⟨node, hrn⟩
    have hstart : pl.node ≤ cl.results.1 := by rw [hpn]; exact (wf.callsIn cl hmem).1
    obtain ⟨it'', b', hit'', hmk', hinC⟩ := runsOn_spec hfr (by rw [hsc]; exact at_size hit)
    rw [hsc, hit, Option.some.injEq] at hit''
    subst hit''
    rw [hgr, hmk, Option.some.injEq] at hmk'
    subst hmk'
    have hq0C : q0 ∈ framesC := hinC rfl
    obtain ⟨jq, hjq, hjqe⟩ := List.getElem_of_mem hq0C
    have hrecB : H.env.body.calls[ci]? = some record := by
      have hrec' : H.env.body.calls.find? (·.index ==
          (base g (seated g c q)[i].index).calls + ci) = some record := by
        rw [← hS.base_eq]
        exact hrec
      rw [hS.body_eq] at hrec' ⊢
      exact call_record hS.recordsOk (by rw [← hS.table_eq]; exact hci2) hrec'
    have hrow0 : ((H.env.body.calls[ci]?).map (·.row)).getD 0 = record.row := by
      rw [hrecB]
      rfl
    rw [hgr] at hcin
    rw [hcx] at harg hhand hes
    obtain ⟨halen, harg'⟩ := mapM_ok_getElem harg
    obtain ⟨htypes⟩ : ∃ _ : types g = .ok (), True := ⟨by rw [← hgr]; exact hf.typesOk, trivial⟩
    have hcalleeMem : callee ∈ g.tables := List.mem_of_getElem? hcallee
    have harith : ∀ ℓ (hℓi : ℓ < (calleeInputs g callee cl.table).length),
        arithmetic (calleeInputs g callee cl.table)[ℓ] = true := by
      intro ℓ hℓi
      obtain ⟨node, hnode, hty⟩ : ∃ node ∈ callee.nodes,
          node.ty = (calleeInputs g callee cl.table)[ℓ] := by
        have hm := List.getElem_mem hℓi
        unfold calleeInputs at hm
        obtain ⟨m, -, hm⟩ := List.mem_filterMap.mp hm
        cases hnm : callee.nodes[m - (base g cl.table).nodes]? with
        | none => rw [hnm] at hm; cases hm
        | some node =>
          rw [hnm, Option.map_some, Option.some.injEq] at hm
          exact ⟨node, List.mem_of_getElem? hnm, hm⟩
      rw [← hty]
      exact types_arith htypes hcalleeMem hnode
    have hcl_eq : (seated g c q)[i].table.calls[ci]'(by rw [← hS.table_eq]; exact hci2) = cl := by
      have key : ∀ (t : Graph.Table), t = H.env.table → ∀ (hc : ci < t.calls.length),
          t.calls[ci] = cl := by
        intro t ht hc
        subst ht
        exact hclci
      exact key _ hS.table_eq.symm _
    have hblk : H.blk < (seated g c q)[i].height.blocks := by rw [← hS.height]; exact hf.inside
    have hjqA : jq < ((framesC.map fun q => H.env.frameRow (cl.owner.map
        (· - H.env.base.loops)) q).map (· + record.row)).length := by simpa using hjq
    obtain ⟨recordL, qu, iu, hiu, hqu, hq', lcsU, opensU, takenSl, givenSl, hrecL, hidxU, hscU,
      hpoU, htakenU, hglenU, hgivenU, hGlt, heqA, heqR⟩ :=
      call_link hcheck hsat hS.hi hS.classes hreqs0 (ci := ci)
        (by rw [← hS.table_eq]; exact hci2)
        (by rw [hrl]; simpa using hci2) (callee := callee) (by rw [hcl_eq]; exact hcallee) hn hp
        (by rw [hcl_eq]; exact hrlen)
        (argSl := argSl) (resSl := resSl)
        (by rw [hcl_eq, ← hS.height]; exact hes)
        (by rw [← hS.height]; simpa using htimes)
        (by simp) hblk hjqA
    have hrr : record = recordL := by
      rw [← hS.env, ← hS.body_eq] at hrecL
      exact Option.some.inj (hrec.symm.trans hrecL)
    subst hrr
    simp only [List.length_map] at hGlt heqA heqR
    obtain ⟨Hu, hSu, hblkU, hpassU⟩ := hpassed ci cl record _ framesC jq qu iu hjq hiu hci hrecB
      hfr (by rw [hidxU, hcl_eq]) hGlt
    have hfU := hSu.facts
    have hclassesU : Hu.env.lcs = lcsU := hSu.classes.eq hscU
    have htabU : (seated g c qu)[iu].table = callee := by
      obtain ⟨htabg, -⟩ := seated_spec (List.getElem_mem hiu)
      rw [hidxU, hcl_eq, hcallee, Option.some.injEq] at htabg
      exact htabg.symm
    have hidxH : Hu.env.index = cl.table := by rw [hSu.index_eq, hidxU, hcl_eq]
    have htabH : Hu.env.table = callee := by rw [hSu.table_eq, htabU]
    have hbaseH : Hu.env.base = base g cl.table := by rw [hSu.base_eq, hidxU, hcl_eq]
    have hclt : cl.table < g.tables.length := (List.getElem?_eq_some_iff.mp hcallee).1
    have hgt : g.tables[cl.table] = callee :=
      Option.some.inj ((List.getElem?_eq_getElem hclt).symm.trans hcallee)
    have hcxU : Hu.env.cx = Context.of g := hSu.cx_eq
    have hcin2 := calleeInputs_get (g := g) (callee := callee) (u := cl.table)
    have htpos : 0 < reqs[ci].2 := by
      have := htimes
      simp only [List.get_eq_getElem] at this
      rw [this]
      have hin := hf.inside
      exact Nat.mul_pos (by omega) (by omega)
    have h0U : Hu.env.index ≠ 0 := by
      obtain ⟨_, _, _, hidx0, hne0, -, -⟩ := callee_placed hcheck hlen hS.hi hS.classes hreqs0
        (by rw [← hS.table_eq]; exact hci2) (by rw [hrl]; simpa using hci2) htpos
        (by rw [hcl_eq]; exact hcallee) hn
      rw [hidxH, ← hcl_eq, ← hidx0]
      exact hne0
    have hpU : Hu.env.table.protocol = .args := by rw [htabH]; exact hp
    have henvU : seatEnv (Context.of g) (seated g c qu)[iu] lcsU = Hu.env := by
      rw [← hclassesU]
      exact hSu.env.symm
    rw [henvU] at htakenU hgivenU heqA heqR
    rw [← hSu.body_eq, ← hSu.offsets] at htakenU hgivenU
    have hcinH : ∀ ℓ (h1 : ℓ < (inputsBySlot Hu.env.table Hu.env.base.nodes).length)
        (h2 : ℓ < (calleeInputs g callee cl.table).length) k (hk : k < Hu.env.table.nodes.length),
        (inputsBySlot Hu.env.table Hu.env.base.nodes)[ℓ] = Hu.env.base.nodes + k →
        (calleeInputs g callee cl.table)[ℓ] = Hu.env.table.nodes[k].ty := by
      have key : ∀ (t : Graph.Table) (bs : Base), t = callee → bs = base g cl.table →
          ∀ ℓ (h1 : ℓ < (inputsBySlot t bs.nodes).length)
            (h2 : ℓ < (calleeInputs g callee cl.table).length) k (hk : k < t.nodes.length),
            (inputsBySlot t bs.nodes)[ℓ] = bs.nodes + k →
            (calleeInputs g callee cl.table)[ℓ] = t.nodes[k].ty := by
        intro t bs ht hb
        subst ht hb
        exact hcin2.2
      exact key _ _ htabH hbaseH
    have hinlen : (inputsBySlot Hu.env.table Hu.env.base.nodes).length = cl.args.length := by
      rw [htabH, hbaseH, ← hcin2.1, hcin]
    obtain ⟨htlen, htk⟩ := mapM_ok_getElem htakenU
    have hrowA : ∀ (hj : jq < ((framesC.map fun q => H.env.frameRow (cl.owner.map
        (· - H.env.base.loops)) q).map (· + record.row)).length),
        ((framesC.map fun q => H.env.frameRow (cl.owner.map
          (· - H.env.base.loops)) q).map (· + record.row))[jq] =
        H.env.frameRow sc q0 + record.row := by
      intro hj
      simp only [List.getElem_map, hjqe, hsc]
    have hkeyedU : Hu.env.keyed = ((inputsBySlot Hu.env.table Hu.env.base.nodes).zipIdx.filter
        fun x => !(Context.of g).passes cl.table x.2).map (·.1) := by
      unfold Env.keyed
      rw [hcxU, hidxH]
    obtain ⟨hplT, hplL, hplE⟩ := filter_places (fun j => !(Context.of g).passes cl.table j)
      (as := inputsBySlot Hu.env.table Hu.env.base.nodes)
      (bs := cl.args.zip (calleeInputs g callee cl.table))
      (by rw [hinlen, List.length_zip, hcin, Nat.min_self])
    have hkl : Hu.env.keyed.length = (keyedArgs (Context.of g) cl callee).length := by
      rw [hkeyedU, List.length_map]
      exact hplL
    have hlenTA : takenSl.length = argSl.length := by rw [htlen, hkl, halen]
    have hplace : ∀ t (hA : t < Hu.env.keyed.length)
        (hB : t < (keyedArgs (Context.of g) cl callee).length),
        ∃ ℓ, ∃ (h1 : ℓ < (inputsBySlot Hu.env.table Hu.env.base.nodes).length)
          (h2 : ℓ < cl.args.length) (h3 : ℓ < (calleeInputs g callee cl.table).length),
          Hu.env.keyed[t] = (inputsBySlot Hu.env.table Hu.env.base.nodes)[ℓ] ∧
          (keyedArgs (Context.of g) cl callee)[t] =
            ((cl.args[ℓ], (calleeInputs g callee cl.table)[ℓ]), ℓ) := by
      intro t hA hB
      obtain ⟨x, hx⟩ : ∃ x, ((inputsBySlot Hu.env.table Hu.env.base.nodes).zipIdx.filter
          fun x => !(Context.of g).passes cl.table x.2)[t]? = some x := by
        rw [hkeyedU, List.length_map] at hA
        exact ⟨_, List.getElem?_eq_getElem hA⟩
      obtain ⟨hxy, hax, hby⟩ := hplT t x _ hx (List.getElem?_eq_getElem hB)
      obtain ⟨h1, hax'⟩ := List.getElem?_eq_some_iff.mp hax
      obtain ⟨hz, hby'⟩ := List.getElem?_eq_some_iff.mp hby
      have hz' := hz
      rw [List.length_zip] at hz'
      have hkt : Hu.env.keyed[t]? = some x.1 := by
        rw [hkeyedU, List.getElem?_map, hx]
        rfl
      refine ⟨x.2, h1, by omega, by omega, ?_, ?_⟩
      · rw [hax']
        exact (List.getElem?_eq_some_iff.mp hkt).2
      · rw [List.getElem_zip] at hby'
        exact Prod.ext hby'.symm hxy.symm
    have hgl : ∀ t (hA : t < takenSl.length) (hB : t < argSl.length),
        takenSl[t].length = argSl[t].length := by
      intro t hA hB
      have hA' : t < Hu.env.keyed.length := by rw [← htlen]; exact hA
      have hB' : t < (keyedArgs (Context.of g) cl callee).length := by rw [← halen]; exact hB
      obtain ⟨ℓ, h1, h2, h3, hkt, hat⟩ := hplace t hA' hB'
      obtain ⟨nd, hnd, hlenT⟩ := ownSlots_length hfU (htk t hA' hA)
      have hsl := harg' t hB' hB
      rw [hat] at hsl
      rw [hlenT, argSlots_length hf hsl]
      obtain ⟨kj, hkj, hej, -⟩ := inputsBySlot_node (table := Hu.env.table)
        (first := Hu.env.base.nodes) (j := ℓ) h1
      rw [hkt, hej, Nat.add_sub_cancel_left, List.getElem?_eq_getElem hkj,
        Option.some.injEq] at hnd
      subst hnd
      exact congrArg limbs (hcinH ℓ h1 h3 kj hkj hej).symm
    have hval : ∀ ℓ (hℓ : ℓ < cl.args.length)
        (hℓi : ℓ < (calleeInputs g callee cl.table).length),
        ∃ v, Graph.argOf g.consts pl r (calleeInputs g callee cl.table)[ℓ] cl.args[ℓ] = some v ∧
          ∀ k, (inputsBySlot Hu.env.table Hu.env.base.nodes)[ℓ]? =
            some (Hu.env.base.nodes + k) → Hu.InputWant k v := by
      intro ℓ hℓ hℓi
      have hℓu : ℓ < (inputsBySlot Hu.env.table Hu.env.base.nodes).length := by omega
      have hℓz : ℓ < (cl.args.zip (calleeInputs g callee cl.table)).length := by
        rw [List.length_zip]
        omega
      cases hpassℓ : (Context.of g).passes cl.table ℓ with
      | false =>
        have hpassH : H.env.cx.passes cl.table ℓ = false := by rw [hcx]; exact hpassℓ
        obtain ⟨t, htA, htB⟩ := hplE ℓ _ _ (List.getElem?_eq_getElem hℓu)
          (List.getElem?_eq_getElem hℓz) (by simp [hpassℓ])
        have htB' : (keyedArgs (Context.of g) cl callee)[t]? =
            some ((cl.args.zip (calleeInputs g callee cl.table))[ℓ], ℓ) := htB
        obtain ⟨htk1, htk2⟩ := List.getElem?_eq_some_iff.mp htB'
        have htS : t < argSl.length := by rw [halen]; exact htk1
        have hsl := harg' t htk1 htS
        rw [htk2] at hsl
        simp only [List.getElem_zip] at hsl
        obtain ⟨v, hv, hfit, hwhole⟩ := arg_keyed hf wf ha (harith ℓ hℓi) hsl
          (row := H.env.frameRow sc q0 + record.row) (fun m hm => by
            have hrd := Held.call_reads hf wf hit hci hsc hmk hmin (j := ℓ) (m := m)
              (by rw [List.getElem?_eq_getElem hℓ, hm])
            simp only [hpassH, Bool.false_eq_true, ↓reduceIte, hrow0] at hrd
            rw [hm]
            exact hrd)
        refine ⟨v, hv, fun k he => ?_⟩
        obtain ⟨kj, hkj, hej, slot, hop⟩ := inputsBySlot_node (table := Hu.env.table)
          (first := Hu.env.base.nodes) (j := ℓ) hℓu
        have hkk : k = kj := by
          rw [List.getElem?_eq_getElem hℓu, Option.some.injEq, hej] at he
          omega
        subst hkk
        have hty := hcinH ℓ hℓu hℓi k hkj hej
        obtain ⟨o, -, hot⟩ := argOf_operand hv
        have htK : Hu.env.keyed[t]? = some (Hu.env.base.nodes + k) := by
          rw [hkeyedU, List.getElem?_map, htA, Option.map_some, hej]
        obtain ⟨htK1, htK2⟩ := List.getElem?_eq_some_iff.mp htK
        have htT : t < takenSl.length := by rw [htlen]; exact htK1
        have hslU := htk t htK1 htT
        rw [htK2] at hslU
        have heqA' := heqA (by
          rw [hcl_eq]
          exact List.ne_nil_of_length_pos (by omega))
        rw [← hSu.table, ← hSu.trace, ← hS.table, ← hS.trace, ← hblkU, ← hSu.height,
          ← hS.height, hrowA] at heqA'
        have hgroups := groups_of_flatten heqA' hlenTA hgl t htT htS
        refine Held.keyed_want hfU h0U hpU hkj hop
          (mem_keyed.mpr ⟨ℓ, by rw [List.getElem?_eq_getElem hℓu, hej], by
            rw [hcxU, hidxH]
            exact hpassℓ⟩) hslU (by rw [← hty]; exact typed_scalar hot) hfit ?_
        rw [← hty]
        show wholeOf _ (takenSl[t].map (slotOn (Hu.t.virtualTrace Hu.P)
          (Hu.blk * Hu.h.block + keyedRow Hu.env))) = face v
        rw [hgroups]
        exact hwhole
      | true =>
        have hpassH : H.env.cx.passes cl.table ℓ = true := by rw [hcx]; exact hpassℓ
        obtain ⟨m, ham, hwant⟩ := hpassU ℓ hpassH
        have hrd := Held.call_reads hf wf hit hci hsc hmk hmin ham
        simp only [hpassH, ↓reduceIte] at hrd
        obtain ⟨k0, p, ht, hkn, hlive, -⟩ := hrd
        obtain ⟨mm, hmm, hkm, hlo, hhi, hloc, -⟩ := target_spec ht
        simp only [Graph.Arg.node.injEq] at hmm
        subst mm
        subst hkm
        obtain ⟨v, hv, hvs, hgood⟩ := ha _ hkn p hloc hlive
        have hk0 : m - H.env.base.nodes < H.env.table.nodes.length := by omega
        have ham' : cl.args[ℓ] = .node m := by
          rw [List.getElem?_eq_getElem hℓ, Option.some.injEq] at ham
          exact ham
        have hmemH : ((cl.args[ℓ], (calleeInputs g callee cl.table)[ℓ]), ℓ) ∈
            handedArgs (Context.of g) cl callee := by
          refine List.mem_filter.mpr ⟨List.mem_zipIdx_iff_getElem?.mpr ?_, hpassℓ⟩
          show (cl.args.zip (calleeInputs g callee cl.table))[ℓ]? = _
          rw [List.getElem?_eq_getElem hℓz, List.getElem_zip]
        have htyped := hhand _ hmemH
        have hnty : H.env.table.nodes[m - H.env.base.nodes].ty =
            (calleeInputs g callee cl.table)[ℓ] := by
          simp only [ham', typedAs, Env.nodes_getElem?, List.getElem?_eq_getElem hk0,
            Option.any_some, beq_iff_eq] at htyped
          exact htyped
        have hvty : v.scalar = (calleeInputs g callee cl.table)[ℓ] := by
          have hvs' : v.scalar =
              ((H.env.table.nodes[m - H.env.base.nodes]?).map (·.ty)).getD (.int 0) := hvs
          rw [List.getElem?_eq_getElem hk0] at hvs'
          exact hvs'.trans hnty
        have hv' : r.value pl (H.env.base.nodes + (m - H.env.base.nodes)) = some v := hv
        rw [show H.env.base.nodes + (m - H.env.base.nodes) = m by omega] at hv'
        refine ⟨v, ?_, fun k he => hwant k p v he (by rw [hsc, hjqe]; exact hloc) hlive hgood⟩
        rw [ham']
        simp [Graph.argOf, Graph.operand, hv', Graph.Operand.typed, hvty]
    have hops : ∀ a ∈ cl.args, ∃ o, Graph.operand g.consts pl r a = some o := by
      intro a ha
      obtain ⟨ℓ, hℓ, rfl⟩ := List.getElem_of_mem ha
      obtain ⟨v, hv, -⟩ := hval ℓ hℓ (by omega)
      obtain ⟨o, ho, -⟩ := argOf_operand hv
      exact ⟨o, ho⟩
    obtain ⟨args, hargs⟩ := mapM_of_forall hops
    obtain ⟨hargslen, hargsi⟩ := mapM_option_getElem hargs
    obtain ⟨tapeU, hbind⟩ := bind_some (p := ⟨g.tables[cl.table], (base g cl.table).nodes,
      (base g cl.table).loops⟩) (args := args) (by
        show (inputsBySlot g.tables[cl.table] (base g cl.table).nodes).length = args.length
        rw [hgt, ← hcin2.1, hcin, hargslen])
    have htapeU : Hu.TapeHeld tapeU := by
      refine tapeHeld_args hfU h0U hpU (by show g.tables[cl.table] = _; rw [hgt, htabH])
        (by show (base g cl.table).nodes = _; rw [hbaseH]) hbind
        fun ℓ h1 h2 k hk he => ?_
      obtain ⟨v, hv, hw⟩ := hval ℓ (by omega) (by omega)
      have hty := hcinH ℓ h1 (by omega) k hk he
      obtain ⟨o, ho, hot⟩ := argOf_operand hv
      rw [hargsi ℓ (by omega) h2, Option.some.injEq] at ho
      subst ho
      exact ⟨v, by rw [← hty]; exact hot, hw k (by rw [List.getElem?_eq_getElem h1, he])⟩
    have hplu : g.placed[Hu.env.index]? = some ⟨g.tables[cl.table], (base g cl.table).nodes,
        (base g cl.table).loops⟩ := by
      rw [hidxH]
      exact placed_getElem? g hclt
    obtain ⟨cs, results, hrunT, hlenR, hresR⟩ :=
      hruns qu iu Hu hSu hidxH h0U _ hplu tapeU htapeU r
    have hcount : results.length = cl.results.2 := by rw [hlenR, htabH, hrlen]
    obtain ⟨hrsl, hrsk⟩ := mapM_ok_getElem hres
    simp only [List.length_range'] at hrsl
    have htabg : g.tables[H.env.index]? = some H.env.table := by rw [← hgr]; exact hf.tableAt
    have hbaseg : (base g H.env.index).nodes = H.env.base.nodes := by
      rw [hf.baseOf, hgr]
    have hclmem : cl ∈ (Context.of g).calls.toList := by
      have := context_calls htabg hci2
      rw [hclci] at this
      exact List.mem_of_getElem? (by simpa using this)
    have hnodeR : ∀ j (hj : j < cl.results.2), ∃ node : Graph.Node,
        H.env.table.nodes[cl.results.1 + j - H.env.base.nodes]? = some node ∧
        node.op = .returned (H.env.base.calls + ci) ∧
        (H.env.scopes[cl.results.1 + j - H.env.base.nodes]?).getD none = sc ∧
        argSlots Hu.env Hu.env.body Hu.o node.ty (Hu.env.table.results[j]'(by
          rw [htabH, hrlen]; exact hj)) =
          .ok (givenSl[j]'(by rw [hglenU, htabU, hrlen]; exact hj)) ∧
        ownSlots H.env H.env.body H.o (cl.results.1 + j) =
          .ok (resSl[j]'(by rw [hrsl]; exact hj)) := by
      intro j hj
      obtain ⟨node, hrn⟩ := hresult (cl.results.1 + j) (by omega) (by omega)
      obtain ⟨hnode, hop, hsco⟩ := returnsInto_ok hrn
      refine ⟨node, hnode, hop, by rw [hsco, hsc], ?_, ?_⟩
      · have hjc : j < callee.results.length := by rw [hrlen]; exact hj
        have hz : (callee.results[j], cl.results.1 + j) ∈
            callee.results.zip (List.range' cl.results.1 cl.results.2) := by
          apply List.mem_of_getElem? (i := j)
          rw [List.getElem?_zip_eq_some]
          exact ⟨List.getElem?_eq_getElem hjc, by rw [List.getElem?_range' (by omega)]; simp⟩
        obtain ⟨node', hrn', hty'⟩ := hret _ hz
        rw [hrn, Except.ok.injEq] at hrn'
        subst hrn'
        have hresj : Hu.env.table.results[j]'(by rw [htabH]; exact hjc) = callee.results[j] := by
          simp only [htabH]
        obtain ⟨hgn, hgc⟩ := hgivenU j (by rw [htabU]; exact hjc) (by rw [hglenU, htabU]; exact hjc)
        have hreseq : (seated g c qu)[iu].table.results[j]'(by rw [htabU]; exact hjc) =
            callee.results[j] := by
          simp only [htabU]
        cases hcr : callee.results[j] with
        | node u =>
          have hown := hgn u (hreseq.trans hcr)
          unfold ownSlots at hown
          rw [Env.nodes_getElem?] at hown
          have hty := hty' u hcr
          rw [hgr] at hty
          rw [hresj, hcr]
          cases hnu : Hu.env.table.nodes[u - Hu.env.base.nodes]? with
          | none => rw [hnu] at hown; simp [throw, throwThe, MonadExceptOf.throw] at hown
          | some nd =>
            rw [hnu] at hown
            have hnd : nd.ty = node.ty := by
              rw [htabH, hbaseH] at hnu
              rw [hnu] at hty
              simpa using hty
            rw [← hnd]
            exact hown
        | const cc =>
          obtain ⟨ty, hargc, hall⟩ := hgc cc (hreseq.trans hcr)
          have hctx := context_nodes htabg (k := cl.results.1 + j - H.env.base.nodes)
            (List.getElem?_eq_some_iff.mp hnode).1
          rw [hbaseg, Nat.add_sub_cancel' (by omega),
            (List.getElem?_eq_some_iff.mp hnode).2] at hctx
          have hty := hall cl hclmem (by rw [hidxU, hcl_eq]) node.ty (by rw [hctx]; rfl)
          rw [hresj, hcr, hty]
          exact hargc
      · have := hrsk j (by simp; omega) (by omega)
        simpa [List.getElem_range'] using this
    have hper : ∀ j (hj : j < cl.results.2), ∃ (node : Graph.Node) (v : Graph.Value),
        H.env.table.nodes[cl.results.1 + j - H.env.base.nodes]? = some node ∧
        node.op = .returned (H.env.base.calls + ci) ∧
        (H.env.scopes[cl.results.1 + j - H.env.base.nodes]?).getD none = sc ∧
        (results[j]'(by omega)).typed node.ty = some v ∧ Fits v ∧
        wholeOf node.ty ((resSl[j]'(by
          have := (mapM_ok_getElem hres).1; simp at this; omega)).map
          (slotOn (H.t.virtualTrace H.P) (H.blk * H.h.block +
            (H.env.frameRow sc q0 + H.env.row (cl.results.1 - H.env.base.nodes))))) = face v := by
      intro j hj
      obtain ⟨node, hnode, hop, hscj, hslg, hslr⟩ := hnodeR j hj
      have harith := hf.arith node (List.mem_of_getElem? hnode)
      obtain ⟨v, htyped, hfit, hwholeU⟩ := hresR j (by rw [htabH, hrlen]; exact hj) (by omega)
        node.ty _ harith hslg
      refine ⟨node, v, hnode, hop, hscj, htyped, hfit, ?_⟩
      have hRne : ((seated g c q)[i].table.calls[ci]).results.2 ≠ 0 := by rw [hcl_eq]; omega
      have heqR' := heqR hRne
      have hrowR : ∀ (hj' : jq < ((framesC.map fun q => H.env.frameRow (cl.owner.map
          (· - H.env.base.loops)) q).map (· + H.env.row (cl.results.1 - H.env.base.nodes))).length),
          ((framesC.map fun q => H.env.frameRow (cl.owner.map
            (· - H.env.base.loops)) q).map (· + H.env.row (cl.results.1 - H.env.base.nodes)))[jq] =
          H.env.frameRow sc q0 + H.env.row (cl.results.1 - H.env.base.nodes) := by
        intro hj'
        simp only [List.getElem_map, hjqe, hsc]
      rw [← hSu.table, ← hSu.trace, ← hS.table, ← hS.trace, ← hblkU, ← hSu.height,
        ← hS.height, hrowR] at heqR'
      have hgl : ∀ k (hA : k < givenSl.length) (hB : k < resSl.length),
          givenSl[k].length = resSl[k].length := by
        intro k hA hB
        have hk : k < cl.results.2 := by omega
        obtain ⟨nk, hnk, -, -, hslgk, hslrk⟩ := hnodeR k hk
        rw [argSlots_length hfU hslgk]
        obtain ⟨nd, hnd, hlen⟩ := ownSlots_length hf hslrk
        rw [hnk, Option.some.injEq] at hnd
        subst hnd
        exact hlen.symm
      have hgl1 : givenSl.length = cl.results.2 := by rw [hglenU, htabU, hrlen]
      have hgroups := groups_of_flatten heqR' (by omega) hgl j (by omega) (by omega)
      rw [← hgroups]
      exact hwholeU
    refine ⟨args, cs, results, hargs, fun rest => ?_, hcount, fun j hj => ?_⟩
    · unfold Graph.callWith
      rw [hidxH] at hplu
      have hnat : g.tables[cl.table].native = none := by rw [hgt]; exact hn
      simp only [hplu, Option.bind_eq_bind, Option.bind_some, hnat, hbind]
      exact hrunT rest
    · obtain ⟨node, hnode, hop, hscj, -, hslr⟩ := hnodeR j (by omega)
      obtain ⟨node', v, hnode', -, -, htyped', hfit, hwhole⟩ := hper j (by omega)
      rw [hnode, Option.some.injEq] at hnode'
      subst hnode'
      refine ⟨node, v, _, hnode, ⟨_, hop⟩, hscj, hslr, htyped', hfit, ?_⟩
      rw [hrow (cl.results.1 + j) (List.mem_range'.mpr ⟨j, by omega, by omega⟩)]
      exact hwhole

end Heka.Sound
