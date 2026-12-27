-- SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
-- SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
-- SPDX-License-Identifier: MIT OR Apache-2.0

module

public import Heka.Sound.Held.Pair
public import Heka.Sound.NativeLink

/-!
# A call's step by its callee

Every call of a held seat's block takes G's step (`Held.Seat.callStep`). The proof splits on the
callee, which is a table function that answers by `args`, one that answers by `:pair`, or a
native. Each case supplies the premises of the step every callee shares (`Held.callOne_of`), and
the `args` case is already done (`Held.Seat.callOne_args`).

A `:pair` call and a native call both pass their arguments through the call's own result cells.
On the call's row, a node argument's word holds its value (`arg_worded`), the `port` roots put
that value in the result's cells (`Held.port_whole`), and the result's key slots read it whole
(`Held.keyed_whole`). The bus ties these cells to the callee's.

A `:pair` call meets one block of its callee (`pair_link`). The opened states of that block hold
the arguments, and its trace holds the tape G binds them to (`Held.tapeHeld_pair`). The callee's
run returns its states, which its trace holds on the row where they are ready. The request's
second row meets that row, and the call's result slots read the results there
(`Held.Seat.callOne_pair`).

A native call meets one block of a Keccak chiplet table (`native_link`). The block's
last row is Keccak-f[1600] of its first (`keccak_permutes`), which is the value G's
run gives the call (`Held.Seat.callOne_native`). With all three cases, `callStep`
holds wherever the callees' tables run and the seat's tape gives the callees what its
calls pass by tape (`Held.PassedHeld`). The induction over fuel in `Heka.Sound.Runs`
supplies the first, and takes the second for the circuit's body as a premise.
-/

@[expose] public section

namespace Heka.Sound

open Statement Hekate Heka.Check

variable {cutBound : ℕ}

/-- Every call of a held seat's block calls a table of G. -/
theorem Held.Seat.call_callee {g : Graph} {π : Program} {c : Certificate} {hs : Heights}
    {pub : List GF256} {T : ℕ → ℕ → ℕ → GF256} (hcheck : check g π c cutBound = .ok ())
    (hsat : Sat π hs pub T) {q i : ℕ} {H : Held} (hS : H.Seat g π c cutBound hs pub T q i)
    {cl : Graph.Call} (hcl : cl ∈ H.env.table.calls) :
    ∃ callee, g.tables[cl.table]? = some callee := by
  have hlen : hs.chiplets.length = π.chiplets.length := hsat.1.1.2.1
  obtain ⟨-, -, -, reqs, -, -, -, hreqs, -, -⟩ :=
    wanted_placed hcheck hlen hS.hi hS.classes
  rw [← hS.env, ← hS.body_eq, ← hS.offsets, ← hS.height] at hreqs
  obtain ⟨hrl, hreqi⟩ := mapM_ok_getElem hreqs
  obtain ⟨ci, hci⟩ := List.mem_iff_getElem?.mp hcl
  have hci2 : ci < H.env.table.calls.length := (List.getElem?_eq_some_iff.mp hci).1
  have hclci : H.env.table.calls[ci] = cl := (List.getElem?_eq_some_iff.mp hci).2
  have hreq := hreqi ci (by simpa using hci2) (by rw [hrl]; simpa using hci2)
  simp only [List.getElem_zipIdx, Nat.zero_add, hclci] at hreq
  obtain ⟨callee, hcallee, -⟩ := requests_buses hreq
  rw [hS.cx_eq] at hcallee
  exact ⟨callee, hcallee⟩

/-- Where the faces of a node that reads no fixed column hold a value of its type on a row, the
node's own key slots read that value whole there. -/
theorem Held.keyed_whole {H : Held} (hf : H.Facts) {k : ℕ} (hk : k < H.env.table.nodes.length)
    (hcol : ∀ c, H.env.table.nodes[k].op ≠ .column c) {sl : List Slot}
    (hsl : ownSlots H.env H.env.body H.o (H.env.base.nodes + k) = .ok sl) {R : ℕ}
    {v : Graph.Value} (hvs : v.scalar = H.env.table.nodes[k].ty) (hfit : Fits v)
    (hh : Hold (H.view R) (H.faces.getD k default) v) :
    wholeOf H.env.table.nodes[k].ty (sl.map (slotOn (H.t.virtualTrace H.P) R)) = face v := by
  unfold ownSlots at hsl
  simp only [Nat.add_sub_cancel_left, Env.nodes_getElem?, List.getElem?_eq_getElem hk] at hsl
  obtain ⟨-, cs, hkc, hsl'⟩ := argSlots_node hsl
  rw [Nat.add_sub_cancel_left] at hkc
  obtain ⟨pf, hfo, hcs⟩ := keyColumns_face hk hcol hkc
  rw [faceOf_eq] at hfo
  have hpmem : pf ∈ H.env.body.faces := List.mem_of_find?_eq_some hfo
  have hpidx : pf.index = H.env.base.nodes + k := by simpa using List.find?_some hfo
  rw [faces_committed hf.pass hf.facesOk hk hpmem hpidx hfo, Held.view_through] at hh
  rw [hsl', List.map_map]
  have hcomp : (slotOn (H.t.virtualTrace H.P) R ∘ fun c => Slot.column (H.o.columns + c)) =
      fun c => H.t.virtualTrace H.P (H.o.columns + c) R := rfl
  rw [hcomp]
  exact hold_keyed hh hvs hfit hcs

/-- Take an operand that a call passes as a value of type `ty`, read live on `row` where it is a
node. G's run gives it a fitting value of that type, and its word holds that value on `row`. -/
theorem arg_worded {H : Held} (hf : H.Facts) {g : Graph} {pl : Graph.Placed}
    {tape : List (Option Graph.Value)} (wf : (H.sim g pl tape).WF) {r : Graph.Run}
    {sc : Option ℕ} {q n : ℕ} (ha : (H.sim g pl tape).Agrees r sc q n) {a : Graph.Arg}
    {ty : Graph.Scalar} (harith : arithmetic ty = true) (htyped : typedAs H.env ty a = true)
    {row : ℕ}
    (hread : ∀ m, a = .node m → ∃ k p, H.env.target ⟨sc, q, row, a⟩ = .ok (some (k, p)) ∧
      k < n ∧ H.cl.Live H.env k p ∧ H.cl.Reads H.env k p row) :
    ∃ v, Graph.argOf g.consts pl r ty a = some v ∧ Fits v ∧
      ∀ w, argWord H.env H.faces a = .ok w →
        eval (H.view (H.blk * H.h.block + row)) w = face v ∧ Proper w.terms := by
  have hgr : H.env.cx.graph = g := wf.graph
  have hc : H.env.cx.consts = g.consts.toArray := by rw [Held.consts_of hf, hgr]
  cases a with
  | node m =>
    obtain ⟨k, p, ht, hkn, hlive, hrec⟩ := hread m rfl
    obtain ⟨v, hv, hvs, hfit, hhold⟩ := read_hold hf.trace hf.shapes hf.fit hf.pass hf.facesOk
      (Held.copied hf) hf.rootsOk hf.inc hf.range hf.count hf.placedSome hf.inside
      (Held.fixed_hold hf) (Held.agrees_reads ha) (rd := ⟨sc, q, row, .node m⟩) rfl rfl ht hkn
      hlive hrec
    obtain ⟨mm, hmm, hkm, hlo, hhi, -, -⟩ := target_spec ht
    simp only [Graph.Arg.node.injEq] at hmm
    subst mm
    have hk : k < H.env.table.nodes.length := by omega
    have hbk : H.env.base.nodes + k = m := by omega
    have hnty : H.env.table.nodes[k].ty = ty := by
      simp only [typedAs, ← hkm, Env.nodes_getElem?, List.getElem?_eq_getElem hk,
        Option.any_some, beq_iff_eq] at htyped
      exact htyped
    have hvty : v.scalar = ty := by
      rw [hvs, ← hnty]
      simp [List.getElem?_eq_getElem hk]
    have hargv : Graph.argOf g.consts pl r ty (.node m) = some v := by
      rw [hbk] at hv
      simp [Graph.argOf, Graph.operand, hv, Graph.Operand.typed, hvty]
    refine ⟨v, hargv, hfit, fun w hw => argWord_hold hw hc hargv hfit fun m' hm' => ?_⟩
    simp only [Graph.Arg.node.injEq] at hm'
    subst hm'
    refine ⟨v, by rw [← hbk]; exact hv, hfit, ?_⟩
    rw [← hkm]
    exact hhold
  | const cc =>
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp htyped
    have hargOf : Graph.argOf g.consts pl r ty (.const cc) = some v := by
      rw [← hv]
      unfold constAs
      rw [hgr]
      rfl
    have hfit : Fits v := argOf_fits harith (fun _ _ h => by cases h) hargOf
    exact ⟨v, hargOf, hfit, fun w hw => argWord_hold hw hc hargOf hfit fun m hm => by cases hm⟩

/-- Take a result of a call of a held seat's block that a group of `port` roots carries from its
argument. On the call's row in a frame the call's selector marks, below the trace's height, the
result's key slots hold whole the value the argument's word holds there. -/
theorem Held.port_whole {H : Held} (hf : H.Facts) {g : Graph} {pl : Graph.Placed}
    {tape : List (Option Graph.Value)} (wf : (H.sim g pl tape).WF)
    (hserves : ∀ r ∈ H.env.body.roots, serves r.kind r.demand = true)
    {cl : Graph.Call} {ci : ℕ} (hci : H.env.table.calls[ci]? = some cl)
    {record : Certificate.Call}
    (hrec : H.env.body.calls.find? (·.index == H.env.base.calls + ci) = some record)
    {q0 : ℕ} {it : Iteration}
    (hit : H.env.frames.at (cl.owner.map (· - H.env.base.loops)) q0 = some it)
    (hmk : Graph.marks g it.inside cl.selector = some true)
    (hR : H.blk * H.h.block + (it.row + record.row) < 2 ^ H.nv) {ℓ : ℕ}
    (hport : ∃ r ∈ H.env.body.roots, r.demand = .port (H.env.base.calls + ci) ℓ)
    {node : Graph.Node}
    (hnode : H.env.table.nodes[cl.results.1 + ℓ - H.env.base.nodes]? = some node)
    (hop : ∃ i, node.op = .returned i) (hbr : H.env.base.nodes ≤ cl.results.1 + ℓ)
    {sl : List Slot} (hsl : ownSlots H.env H.env.body H.o (cl.results.1 + ℓ) = .ok sl)
    {v : Graph.Value} (hvs : v.scalar = node.ty) (hfit : Fits v)
    (hword : ∀ a w, cl.args[ℓ]? = some a → argWord H.env H.faces a = .ok w →
      eval (H.view (H.blk * H.h.block + (it.row + record.row))) w = face v ∧ Proper w.terms) :
    wholeOf node.ty (sl.map (slotOn (H.t.virtualTrace H.P)
      (H.blk * H.h.block + (it.row + record.row)))) = face v := by
  have hgr : H.env.cx.graph = g := wf.graph
  obtain ⟨i, hop⟩ := hop
  have hkr : cl.results.1 + ℓ - H.env.base.nodes < H.env.table.nodes.length :=
    (List.getElem?_eq_some_iff.mp hnode).1
  have hnk : H.env.table.nodes[cl.results.1 + ℓ - H.env.base.nodes] = node :=
    (List.getElem?_eq_some_iff.mp hnode).2
  have hcol : ∀ c, H.env.table.nodes[cl.results.1 + ℓ - H.env.base.nodes].op ≠ .column c := by
    intro c hc
    rw [hnk, hop] at hc
    cases hc
  have hslk : ownSlots H.env H.env.body H.o
      (H.env.base.nodes + (cl.results.1 + ℓ - H.env.base.nodes)) = .ok sl := by
    rw [Nat.add_sub_cancel' hbr]
    exact hsl
  have hslk' := hslk
  unfold ownSlots at hslk'
  simp only [Nat.add_sub_cancel_left, Env.nodes_getElem?, List.getElem?_eq_getElem hkr] at hslk'
  obtain ⟨-, cs, hkc, -⟩ := argSlots_node hslk'
  rw [Nat.add_sub_cancel_left] at hkc
  obtain ⟨pf, hfo, -⟩ := keyColumns_face hkr hcol hkc
  rw [faceOf_eq] at hfo
  have hpmem : pf ∈ H.env.body.faces := List.mem_of_find?_eq_some hfo
  have hpidx : pf.index = H.env.base.nodes + (cl.results.1 + ℓ - H.env.base.nodes) := by
    simpa using List.find?_some hfo
  have hfaces := faces_committed hf.pass hf.facesOk hkr hpmem hpidx hfo
  rw [hnk] at hfaces
  have hfsz : H.faces.size = H.env.table.nodes.length := (nodePass_steps hf.pass).1
  have hface : H.faces[cl.results.1 + ℓ - H.env.base.nodes]? =
      some ((placed H.o pf node.ty false).through
        (Arena.of H.t.ast rootCap tableBudget symbolTerms)) := by
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by omega),
      Option.getD_some] at hfaces
    rw [Array.getElem?_eq_getElem (by omega), hfaces]
  obtain ⟨rt, hrt, hdt⟩ := hport
  have hkind : rt.kind = .port := by
    have hsv := hserves rt hrt
    rw [hdt] at hsv
    revert hsv
    cases rt.kind <;> simp [serves]
  have hci2 : ci < H.env.table.calls.length := (List.getElem?_eq_some_iff.mp hci).1
  have hcx : H.env.cx.calls[H.env.base.calls + ci]? = some cl := by
    rw [hf.context, hf.baseOf]
    have := context_calls (g := H.env.cx.graph) hf.tableAt hci2
    rw [this, (List.getElem?_eq_some_iff.mp hci).2]
  have hon : ∀ s cc, rt.gate = .bit s → Check.control H.env H.o s = .ok cc →
      eval (H.view (H.blk * H.h.block + (it.row + record.row))) cc ≠ 0 := by
    intro s cc hs' hc'
    rw [(gate_on hf hrt (by rw [hkind]; decide) hs' (fun rows hrows =>
      needed_port hkind hdt hcx hrec hit (by rw [hgr]; exact hmk) hrows) hc').1]
    exact one_ne_zero
  have hnodep : H.env.table.nodes[pf.index - H.env.base.nodes]? = some node := by
    rw [hpidx, Nat.add_sub_cancel_left]
    exact hnode
  have hold := port_hold (rooted hf).2.1 hrt hkind hdt hcx hR hon hface (hf.count pf hpmem) hfit
    hword (by
      obtain ⟨val, hvs', hvf, hvh⟩ := hf.placedSome pf hpmem node hnodep _ hR
      exact ⟨val, by rw [hvs', hvs], hvf, hvh⟩)
  rw [← rowView_through (cap := rootCap) (budget := tableBudget) (least := symbolTerms),
    ← hfaces] at hold
  have := Held.keyed_whole hf hkr hcol hslk (by rw [hnk]; exact hvs) hfit hold
  rw [hnk] at this
  exact this

/-- G's step of a call to a table function that answers by `:pair`, on a held seat whose callee's
table runs at fuel `f`. -/
theorem Held.Seat.callOne_pair {g : Graph} {π : Program} {c : Certificate} {hs : Heights}
    {pub : List GF256} {T : ℕ → ℕ → ℕ → GF256} (hcheck : check g π c cutBound = .ok ())
    (hsat : Sat π hs pub T) {q i : ℕ} {H : Held} (hS : H.Seat g π c cutBound hs pub T q i)
    {pl : Graph.Placed} (hpl : g.placed[H.env.index]? = some pl)
    (tape : List (Option Graph.Value)) {f : ℕ}
    {sc : Option ℕ} {q0 : ℕ} {it : Iteration} (hit : H.env.frames.at sc q0 = some it)
    {cl : Graph.Call} (hcl : cl ∈ (H.sim g pl tape).callsOf sc) {callee : Graph.Table}
    (hcallee : g.tables[cl.table]? = some callee) (hn : callee.native = none)
    (hp : callee.protocol = .pair)
    (hruns : ∀ qu iu (Hu : Held), Hu.Seat g π c cutBound hs pub T qu iu → Hu.env.index = cl.table →
      Hu.env.index ≠ 0 → ∀ plu, g.placed[Hu.env.index]? = some plu → Hu.Runs g plu f) :
    (H.sim g pl tape).CallOne f sc q0 it cl := by
  have hf := hS.facts
  have wf := hS.wf hpl tape
  have hgr : H.env.cx.graph = g := wf.graph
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
    obtain ⟨record, framesC, resSl, -, -, -, hrlen, hret, -⟩ := requests_pair hreq hcal hn hp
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
    have hreadA := Held.call_reads_keyed hf wf hit hci hsc hmk hmin hcallee (.inl hp)
    have hci2 : ci < H.env.table.calls.length := (List.getElem?_eq_some_iff.mp hci).1
    have hclci : H.env.table.calls[ci] = cl := (List.getElem?_eq_some_iff.mp hci).2
    have hcr : ci < reqs.length := by rw [hrl]; simpa using hci2
    have hreq := hreqi ci (by simpa using hci2) (by rw [hrl]; simpa using hci2)
    simp only [List.getElem_zipIdx, Nat.zero_add, hclci] at hreq
    obtain ⟨record, framesC, resSl, hrec, hfr, htimes, hrlen, hret, hres, hcin, hcnt, htyA,
      hports, hrowR, hes⟩ := requests_pair hreq hcal hn hp
    have hstart : pl.node ≤ cl.results.1 := by rw [hpn]; exact (wf.callsIn cl hmem).1
    obtain ⟨it'', b', hit'', hmk', hinC⟩ := runsOn_spec hfr (by rw [hsc]; exact at_size hit)
    rw [hsc, hit, Option.some.injEq] at hit''
    subst hit''
    rw [hgr, hmk, Option.some.injEq] at hmk'
    subst hmk'
    have hq0C : q0 ∈ framesC := hinC rfl
    obtain ⟨jq, hjq, hjqe⟩ := List.getElem_of_mem hq0C
    have hrow0 : ((H.env.body.calls[ci]?).map (·.row)).getD 0 = record.row := by
      have hrec' : H.env.body.calls.find? (·.index ==
          (base g (seated g c q)[i].index).calls + ci) = some record := by
        rw [← hS.base_eq]
        exact hrec
      rw [hS.body_eq] at hrec' ⊢
      rw [call_record hS.recordsOk (by rw [← hS.table_eq]; exact hci2) hrec']
      rfl
    rw [hrow0] at hreadA
    rw [hgr] at hcin htyA
    obtain ⟨htypes⟩ : ∃ _ : types g = .ok (), True := ⟨by rw [← hgr]; exact hf.typesOk, trivial⟩
    have hcalleeMem : callee ∈ g.tables := List.mem_of_getElem? hcallee
    have hargword : ∀ ℓ (hℓ : ℓ < cl.args.length)
        (hℓi : ℓ < (calleeInputs g callee cl.table).length),
        ∃ v, Graph.argOf g.consts pl r (calleeInputs g callee cl.table)[ℓ] cl.args[ℓ] = some v ∧
          Fits v ∧ ∀ w, argWord H.env H.faces cl.args[ℓ] = .ok w →
            eval (H.view (H.blk * H.h.block + (H.env.frameRow sc q0 + record.row))) w =
              face v ∧ Proper w.terms := by
      intro ℓ hℓ hℓi
      have harith : arithmetic (calleeInputs g callee cl.table)[ℓ] = true := by
        obtain ⟨node, hnode, hty⟩ : ∃ node ∈ callee.nodes,
            node.ty = (calleeInputs g callee cl.table)[ℓ] := by
          have hm := List.getElem_mem hℓi
          unfold calleeInputs at hm
          obtain ⟨m, -, hm⟩ := List.mem_filterMap.mp hm
          cases hnm : callee.nodes[m - (base g cl.table).nodes]? with
          | none =>
            rw [hnm] at hm
            cases hm
          | some node =>
            rw [hnm, Option.map_some, Option.some.injEq] at hm
            exact ⟨node, List.mem_of_getElem? hnm, hm⟩
        rw [← hty]
        exact types_arith htypes hcalleeMem hnode
      have hz : (cl.args[ℓ], (calleeInputs g callee cl.table)[ℓ]) ∈
          cl.args.zip (calleeInputs g callee cl.table) := by
        apply List.mem_of_getElem? (i := ℓ)
        rw [List.getElem?_zip_eq_some]
        exact ⟨List.getElem?_eq_getElem hℓ, List.getElem?_eq_getElem hℓi⟩
      exact arg_worded hf wf ha harith (htyA _ hz) (hreadA _ (List.getElem_mem hℓ))
    have hops : ∀ a ∈ cl.args, ∃ o, Graph.operand g.consts pl r a = some o := by
      intro a ha
      obtain ⟨ℓ, hℓ, rfl⟩ := List.getElem_of_mem ha
      obtain ⟨v, hv, -, -⟩ := hargword ℓ hℓ (by omega)
      obtain ⟨o, ho, -⟩ := argOf_operand hv
      exact ⟨o, ho⟩
    obtain ⟨args, hargs⟩ := mapM_of_forall hops
    obtain ⟨hargslen, hargsi⟩ := mapM_option_getElem hargs
    have hcl_eq : (seated g c q)[i].table.calls[ci]'(by rw [← hS.table_eq]; exact hci2) = cl := by
      have key : ∀ (t : Graph.Table), t = H.env.table → ∀ (hc : ci < t.calls.length),
          t.calls[ci] = cl := by
        intro t ht hc
        subst ht
        exact hclci
      exact key _ hS.table_eq.symm _
    have hblk : H.blk < (seated g c q)[i].height.blocks := by rw [← hS.height]; exact hf.inside
    have hLlen : jq < (framesC.map fun q =>
        H.env.frameRow (cl.owner.map (· - H.env.base.loops)) q).length := by simpa using hjq
    have hrowsPos : 0 < (everyBlock H.h ((framesC.map fun q =>
        H.env.frameRow (cl.owner.map (· - H.env.base.loops)) q).flatMap
          fun r => [r + record.row, r + record.row + 1])).length := by
      rw [everyBlock_length, flatMap_two_length]
      have := hf.inside
      exact Nat.mul_pos (by omega) (by omega)
    rw [List.isEmpty_eq_false_iff.mpr (List.ne_nil_of_length_pos hrowsPos)] at hes
    simp only [Bool.false_eq_true, ↓reduceIte, List.get_eq_getElem] at hes
    obtain ⟨qu, iu, hiu, hqu, hq', lcsU, opensU, m₀, rest, slotsL, l, LL, exit, closing,
      G, hidxU, htabU, hscU, hpoU, hopsU, hl, hLL, hexit, hclose, hslU, hGlt, hkeq,
      hkeq'⟩ :=
      pair_link hcheck hsat hS.hi hS.classes hreqs0 hcr hcallee hp
        (L := framesC.map fun q => H.env.frameRow (cl.owner.map (· - H.env.base.loops)) q)
        (a := record.row) (by rw [← hS.height]; exact hes) hblk hLlen
    obtain ⟨Hu, hSu, hblkU⟩ := Held.seat_exists hcheck hsat hiu hGlt
    have hfU := hSu.facts
    have hclassesU : Hu.env.lcs = lcsU := hSu.classes.eq hscU
    have hidxH : Hu.env.index = cl.table := by rw [hSu.index_eq, hidxU]
    have htabH : Hu.env.table = callee := by rw [hSu.table_eq, htabU]
    have hbaseH : Hu.env.base = base g cl.table := by rw [hSu.base_eq, hidxU]
    have hclt : cl.table < g.tables.length := (List.getElem?_eq_some_iff.mp hcallee).1
    have hgt : g.tables[cl.table] = callee :=
      Option.some.inj ((List.getElem?_eq_getElem hclt).symm.trans hcallee)
    have hcin2 := calleeInputs_get (g := g) (callee := callee) (u := cl.table)
    obtain ⟨tapeU, hbind⟩ := bind_some (p := ⟨g.tables[cl.table], (base g cl.table).nodes,
      (base g cl.table).loops⟩) (args := args) (by
        show (inputsBySlot g.tables[cl.table] (base g cl.table).nodes).length = args.length
        rw [hgt, ← hcin2.1, hcin, hargslen])
    have htpos : 0 < reqs[ci].2 := by
      have := htimes
      simp only [List.get_eq_getElem] at this
      rw [this]
      have hin := hf.inside
      exact Nat.mul_pos (by omega) (by omega)
    have h0U : Hu.env.index ≠ 0 := by
      obtain ⟨_, _, _, hidx0, hne0, -, -⟩ := callee_placed hcheck hlen hS.hi hS.classes hreqs0
        (by rw [← hS.table_eq]; exact hci2) hcr htpos (by rw [hcl_eq]; exact hcallee) hn
      rw [hidxH, ← hcl_eq, ← hidx0]
      exact hne0
    have hpU : Hu.env.table.protocol = .pair := by rw [htabH]; exact hp
    have henvU : seatEnv (Context.of g) (seated g c qu)[iu] lcsU = Hu.env := by
      rw [← hclassesU]
      exact hSu.env.symm
    rw [henvU] at hpoU hl hLL hclose hslU hexit
    rw [← hSu.body_eq, ← hSu.offsets] at hslU
    have hplu : g.placed[Hu.env.index]? = some ⟨g.tables[cl.table], (base g cl.table).nodes,
        (base g cl.table).loops⟩ := by
      rw [hidxH]
      exact placed_getElem? g hclt
    have wfU := hSu.wf hplu tapeU
    rw [henvU] at hkeq
    rw [← hSu.table, ← hSu.trace, ← hS.table, ← hS.trace, ← hblkU, ← hSu.height,
      ← hS.height] at hkeq hkeq'
    have hLjq : (framesC.map fun q =>
        H.env.frameRow (cl.owner.map (· - H.env.base.loops)) q)[jq]'hLlen =
        H.env.frameRow sc q0 := by
      simp only [List.getElem_map, hjqe, hsc]
    rw [hLjq] at hkeq hkeq'
    obtain ⟨hrsl, hrsk⟩ := mapM_ok_getElem hres
    simp only [List.length_range'] at hrsl
    obtain ⟨hoi, hor, l₀, hspec⟩ := pairOpened_spec hpoU h0U hpU
    obtain ⟨hslUlen, hslUk⟩ := mapM_ok_getElem hslU
    have hoLen : opensU.length = cl.results.2 := by rw [hor, htabH, hrlen]
    have hres2 : ∀ j (hj : j < cl.results.2), ∃ node : Graph.Node,
        returnsInto H.env (cl.owner.map (· - H.env.base.loops))
          (toString "call " ++ toString (H.env.base.calls + ci)) (H.env.base.calls + ci)
          (cl.results.1 + j) = .ok node ∧
        (Hu.env.table.nodes[opensU[j]'(by omega) - Hu.env.base.nodes]?).map (·.ty) =
          some node.ty := by
      intro j hj
      have hjc : j < callee.results.length := by rw [hrlen]; exact hj
      have hz : (callee.results[j], cl.results.1 + j) ∈
          callee.results.zip (List.range' cl.results.1 cl.results.2) := by
        apply List.mem_of_getElem? (i := j)
        rw [List.getElem?_zip_eq_some]
        exact ⟨List.getElem?_eq_getElem hjc, by rw [List.getElem?_range' (by omega)]; simp⟩
      obtain ⟨node, hrn, hty⟩ := hret _ hz
      refine ⟨node, hrn, ?_⟩
      have hrj := (hspec j (by omega) (by rw [htabH]; exact hjc) (by omega)).1
      have hcr' : callee.results[j] = .node (opensU[j]'(by omega)) := by
        have key : ∀ (t : Graph.Table), t = Hu.env.table → ∀ (h : j < t.results.length),
            t.results[j] = .node (opensU[j]'(by omega)) := by
          intro t ht h
          subst ht
          exact hrj
        exact key _ htabH.symm _
      have := hty _ hcr'
      rw [hgr] at this
      rw [htabH, hbaseH]
      exact this
    have hRlt : ∀ x ∈ everyBlock H.h ((framesC.map fun q =>
        H.env.frameRow (cl.owner.map (· - H.env.base.loops)) q).flatMap
          fun r => [r + record.row, r + record.row + 1]), x < 2 ^ H.nv := by
      have hw := blockStart_getElem? (fun r : List Wanted × ℕ => r.1) reqs hcr (i := 0)
        (by simp [hes])
      simp only [hes, List.getElem_cons_zero, Nat.add_zero] at hw
      intro x hx
      have := request_rows_lt hcheck hsat hS.hi hS.classes hreqs0 hw hS.hq x hx
      rwa [← hS.vars] at this
    have hRcall : H.blk * H.h.block + (H.env.frameRow sc q0 + record.row) < 2 ^ H.nv := by
      have hj2 : 2 * jq < ((framesC.map fun q =>
          H.env.frameRow (cl.owner.map (· - H.env.base.loops)) q).flatMap
            fun r => [r + record.row, r + record.row + 1]).length := by
        rw [flatMap_two_length]
        omega
      have hev := everyBlock_getElem? H.h _ hf.inside hj2
      have h0' : ((framesC.map fun q =>
          H.env.frameRow (cl.owner.map (· - H.env.base.loops)) q).flatMap
            fun r => [r + record.row, r + record.row + 1])[2 * jq] =
          H.env.frameRow sc q0 + record.row := by
        have := (flatMap_two_getElem? _ (· + record.row) (· + record.row + 1) hLlen).1
        rw [List.getElem?_eq_getElem hj2, Option.some.injEq, hLjq] at this
        exact this
      rw [h0'] at hev
      exact hRlt _ (List.mem_of_getElem? hev)
    have hframe : H.env.frameRow sc q0 = it.row := by
      simp only [Env.frameRow, hit, Option.map_some, Option.getD_some]
    have hserves : ∀ r ∈ H.env.body.roots, serves r.kind r.demand = true := fun r hr =>
      records_serves hS.recordsOk (by rw [← hS.body_eq]; exact hr)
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
    have hslotsEq : ∀ j (hA : j < resSl.length) (hB : j < slotsL.length),
        resSl[j].length = slotsL[j].length := by
      intro j hA hB
      obtain ⟨nd, hnd, hlenR⟩ := ownSlots_length hf (hrsk j (by simp; omega) hA)
      obtain ⟨nd', hnd', hlenU⟩ := ownSlots_length hfU (hslUk j (by omega) hB)
      obtain ⟨node, hrn, hty⟩ := hres2 j (by omega)
      obtain ⟨hnode, -, -⟩ := returnsInto_ok hrn
      simp only [List.getElem_range', Nat.one_mul] at hnd
      rw [hnode, Option.some.injEq] at hnd
      subst hnd
      rw [hnd', Option.map_some, Option.some.injEq] at hty
      rw [hlenR, hlenU, hty]
    have hargsU : ∀ ℓ (h1 : ℓ < (inputsBySlot Hu.env.table Hu.env.base.nodes).length)
        (h2 : ℓ < args.length) (h3 : ℓ < slotsL.length) k (hk : k < Hu.env.table.nodes.length),
        (inputsBySlot Hu.env.table Hu.env.base.nodes)[ℓ] = Hu.env.base.nodes + k →
        ∃ v, args[ℓ].typed Hu.env.table.nodes[k].ty = some v ∧ Fits v ∧
          wholeOf Hu.env.table.nodes[k].ty (slotsL[ℓ].map (slotOn (Hu.t.virtualTrace Hu.P)
            (Hu.blk * Hu.h.block + Hu.env.frameRow (some l) (exit - LL.trip)))) = face v := by
      intro ℓ h1 h2 h3 k hk he
      have hℓa : ℓ < cl.args.length := by omega
      have hℓi : ℓ < (calleeInputs g callee cl.table).length := by omega
      have hℓr : ℓ < cl.results.2 := by omega
      obtain ⟨v, hv, hfit, hwordv⟩ := hargword ℓ hℓa hℓi
      have hty := hcinH ℓ h1 hℓi k hk he
      obtain ⟨o, ho, hot⟩ := argOf_operand hv
      rw [hargsi ℓ hℓa h2, Option.some.injEq] at ho
      subst ho
      refine ⟨v, by rw [← hty]; exact hot, hfit, ?_⟩
      obtain ⟨node, hrn, htyN⟩ := hres2 ℓ hℓr
      obtain ⟨hnode, hop, -⟩ := returnsInto_ok hrn
      obtain ⟨-, -, -, -, si, hsi, -, -, -, htySI, -⟩ := hspec ℓ (by omega) (by omega) h1
      rw [he, Nat.add_sub_cancel_left, List.getElem?_eq_getElem hk, Option.map_some, htyN,
        Option.some.injEq] at htySI
      have hvs : v.scalar = node.ty := by rw [← htySI, ← hty]; exact typed_scalar hot
      have hbr : H.env.base.nodes ≤ cl.results.1 + ℓ := by
        have := hstart
        rw [hpn] at this
        omega
      have hslℓ : ownSlots H.env H.env.body H.o (cl.results.1 + ℓ) =
          .ok (resSl[ℓ]'(by omega)) := by
        have := hrsk ℓ (by simp; omega) (by omega)
        simpa [List.getElem_range'] using this
      have hwc := Held.port_whole hf wf hserves hci hrec (by rw [hsc]; exact hit) hmk
        (by rw [← hframe]; exact hRcall) (hports ℓ hℓr) hnode ⟨_, hop⟩ hbr hslℓ hvs hfit
        (fun a w ha hw => by
          rw [List.getElem?_eq_getElem hℓa, Option.some.injEq] at ha
          subst ha
          rw [← hframe]
          exact hwordv w hw)
      rw [← hframe] at hwc
      have hgrp := groups_of_flatten hkeq (by omega) hslotsEq ℓ (by omega) h3
      rw [hgrp] at hwc
      rw [htySI]
      exact hwc
    have htapeU : Hu.TapeHeld tapeU := Held.tapeHeld_pair hfU wfU h0U hpU hbind hpoU hslU
      (m := m₀) (by rw [hopsU]; exact List.mem_cons_self) hl hLL hexit hargsU
    obtain ⟨cs, results, hrunT, hlenR, hresR⟩ := hruns qu iu Hu hSu hidxH h0U _ hplu tapeU htapeU r
    have hcount : results.length = cl.results.2 := by rw [hlenR, htabH, hrlen]
    have hready := Held.readyRow_pair hfU wfU h0U hpU hpoU hopsU hclose
    refine ⟨args, cs, results, hargs, fun rest => ?_, hcount, fun j hj => ?_⟩
    · unfold Graph.callWith
      rw [hidxH] at hplu
      have hnat : g.tables[cl.table].native = none := by rw [hgt]; exact hn
      simp only [hplu, Option.bind_eq_bind, Option.bind_some, hnat, hbind]
      exact hrunT rest
    · have hjr : j < cl.results.2 := by omega
      obtain ⟨node, hrn, htyN⟩ := hres2 j hjr
      obtain ⟨hnode, hop, hscj⟩ := returnsInto_ok hrn
      have hjo : j < opensU.length := by omega
      have hresj : Hu.env.table.results[j]'(by omega) = .node (opensU[j]'hjo) :=
        (hspec j hjo (by omega) (by omega)).1
      have harith := hf.arith node (List.mem_of_getElem? hnode)
      have hslj : argSlots Hu.env Hu.env.body Hu.o node.ty (Hu.env.table.results[j]'(by omega)) =
          .ok (slotsL[j]'(by omega)) := by
        rw [hresj]
        have := hslUk j hjo (by omega)
        unfold ownSlots at this
        rw [Env.nodes_getElem?] at this
        cases hnd : Hu.env.table.nodes[opensU[j] - Hu.env.base.nodes]? with
        | none =>
          rw [hnd] at this
          cases this
        | some nd =>
          rw [hnd] at this
          rw [hnd, Option.map_some, Option.some.injEq] at htyN
          rw [← htyN]
          exact this
      obtain ⟨v, htypedR, hfitR, hwholeU⟩ :=
        hresR j (by omega) hj node.ty (slotsL[j]'(by omega)) harith hslj
      rw [hready] at hwholeU
      have hgrp := groups_of_flatten hkeq' (by omega) hslotsEq j (by omega) (by omega)
      rw [← hgrp] at hwholeU
      have hslr : ownSlots H.env H.env.body H.o (cl.results.1 + j) =
          .ok (resSl[j]'(by omega)) := by
        have := hrsk j (by simp; omega) (by omega)
        simpa [List.getElem_range'] using this
      refine ⟨node, v, _, hnode, ⟨_, hop⟩, by rw [hscj, hsc], hslr, htypedR, hfitR, ?_⟩
      rw [hrowR (cl.results.1 + j) (List.mem_range'.mpr ⟨j, hjr, by omega⟩)]
      rw [Nat.add_assoc (H.env.frameRow sc q0) record.row 1] at hwholeU
      exact hwholeU

/-- G's step of a call to a native, on a held seat. The Keccak chiplet's block that the call meets
holds the call's arguments on its first row and Keccak-f[1600] of them on its last, which are the
results G's run gives the call. -/
theorem Held.Seat.callOne_native {g : Graph} {π : Program} {c : Certificate} {hs : Heights}
    {pub : List GF256} {T : ℕ → ℕ → ℕ → GF256} (hcheck : check g π c cutBound = .ok ())
    (hsat : Sat π hs pub T) {q i : ℕ} {H : Held} (hS : H.Seat g π c cutBound hs pub T q i)
    {pl : Graph.Placed} (hpl : g.placed[H.env.index]? = some pl)
    (tape : List (Option Graph.Value)) {f : ℕ}
    {sc : Option ℕ} {q0 : ℕ} {it : Iteration} (hit : H.env.frames.at sc q0 = some it)
    {cl : Graph.Call} (hcl : cl ∈ (H.sim g pl tape).callsOf sc) {callee : Graph.Table}
    (hcallee : g.tables[cl.table]? = some callee) {name : List Char}
    (hn : callee.native = some name) :
    (H.sim g pl tape).CallOne f sc q0 it cl := by
  have hf := hS.facts
  have wf := hS.wf hpl tape
  have hgr : H.env.cx.graph = g := wf.graph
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
    obtain ⟨nn, hm⟩ := requests_model hreq hcal hn
    obtain ⟨-, record, framesC, resSl, -, -, -, -, hret, -⟩ := requests_native hreq hcal hn hm
    obtain ⟨node, hrn, -⟩ := hret m (List.mem_range'.mpr ⟨m - cl.results.1, by omega, by omega⟩)
    exact ⟨_, node, hrn⟩
  · have hi := hS.hi
    have hreadA := Held.call_reads_keyed hf wf hit hci hsc hmk hmin hcallee (.inr ⟨name, hn⟩)
    have hci2 : ci < H.env.table.calls.length := (List.getElem?_eq_some_iff.mp hci).1
    have hclci : H.env.table.calls[ci] = cl := (List.getElem?_eq_some_iff.mp hci).2
    have hcr : ci < reqs.length := by rw [hrl]; simpa using hci2
    have hreq := hreqi ci (by simpa using hci2) (by rw [hrl]; simpa using hci2)
    simp only [List.getElem_zipIdx, Nat.zero_add, hclci] at hreq
    obtain ⟨nn, hm⟩ := requests_model hreq hcal hn
    have hname : name = "heka_std::keccak::F1600".toList ∧ nn = keccak := by
      unfold nativeOf at hm
      split at hm
      · rename_i hnm
        exact ⟨hnm, (Option.some.inj hm).symm⟩
      · cases hm
    obtain ⟨rfl, rfl⟩ := hname
    obtain ⟨-, record, framesC, resSl, hrec, hfr, htimes, hcnt, hret, hres, hwords, htyA, hports,
      hrowR, hes⟩ := requests_native hreq hcal hn hm
    have hstart : pl.node ≤ cl.results.1 := by rw [hpn]; exact (wf.callsIn cl hmem).1
    obtain ⟨it'', b', hit'', hmk', hinC⟩ := runsOn_spec hfr (by rw [hsc]; exact at_size hit)
    rw [hsc, hit, Option.some.injEq] at hit''
    subst hit''
    rw [hgr, hmk, Option.some.injEq] at hmk'
    subst hmk'
    have hq0C : q0 ∈ framesC := hinC rfl
    obtain ⟨jq, hjq, hjqe⟩ := List.getElem_of_mem hq0C
    have hrow0 : ((H.env.body.calls[ci]?).map (·.row)).getD 0 = record.row := by
      have hrec' : H.env.body.calls.find? (·.index ==
          (base g (seated g c q)[i].index).calls + ci) = some record := by
        rw [← hS.base_eq]
        exact hrec
      rw [hS.body_eq] at hrec' ⊢
      rw [call_record hS.recordsOk (by rw [← hS.table_eq]; exact hci2) hrec']
      rfl
    rw [hrow0] at hreadA
    have hargword : ∀ ℓ (hℓ : ℓ < cl.args.length),
        ∃ v, Graph.argOf g.consts pl r (.word 64) cl.args[ℓ] = some v ∧ Fits v ∧
          ∀ w, argWord H.env H.faces cl.args[ℓ] = .ok w →
            eval (H.view (H.blk * H.h.block + (H.env.frameRow sc q0 + record.row))) w =
              face v ∧ Proper w.terms := fun ℓ hℓ =>
      arg_worded hf wf ha (by decide) (htyA _ (List.getElem_mem hℓ))
        (hreadA _ (List.getElem_mem hℓ))
    have hops : ∀ a ∈ cl.args, ∃ o, Graph.operand g.consts pl r a = some o := by
      intro a ha
      obtain ⟨ℓ, hℓ, rfl⟩ := List.getElem_of_mem ha
      obtain ⟨v, hv, -, -⟩ := hargword ℓ hℓ
      obtain ⟨o, ho, -⟩ := argOf_operand hv
      exact ⟨o, ho⟩
    obtain ⟨args, hargs⟩ := mapM_of_forall hops
    obtain ⟨hargslen, hargsi⟩ := mapM_option_getElem hargs
    have hblk : H.blk < (seated g c q)[i].height.blocks := by rw [← hS.height]; exact hf.inside
    have hLlen : jq < (framesC.map fun q =>
        H.env.frameRow (cl.owner.map (· - H.env.base.loops)) q).length := by simpa using hjq
    have hrowsPos : 0 < (everyBlock H.h ((framesC.map fun q =>
        H.env.frameRow (cl.owner.map (· - H.env.base.loops)) q).flatMap
          fun r => [r + record.row, r + record.row + 1])).length := by
      rw [everyBlock_length, flatMap_two_length]
      have := hf.inside
      exact Nat.mul_pos (by omega) (by omega)
    rw [List.isEmpty_eq_false_iff.mpr (List.ne_nil_of_length_pos hrowsPos)] at hes
    simp only [Bool.false_eq_true, ↓reduceIte, List.get_eq_getElem] at hes
    obtain ⟨hq', jn, hjn, blocks, k, hsame, ⟨pubn, hhold⟩, hk, hfit, hkeq, hkeq'⟩ :=
      native_link hcheck hsat hS.hi hS.classes hreqs0 hcr
        (L := framesC.map fun q => H.env.frameRow (cl.owner.map (· - H.env.base.loops)) q)
        (a := record.row) (by rw [← hS.height]; exact hes) hblk hLlen
    rw [← hS.table, ← hS.trace, ← hS.height] at hkeq hkeq'
    have hLjq : (framesC.map fun q =>
        H.env.frameRow (cl.owner.map (· - H.env.base.loops)) q)[jq]'hLlen =
        H.env.frameRow sc q0 := by
      simp only [List.getElem_map, hjqe, hsc]
    rw [hLjq] at hkeq hkeq'
    obtain ⟨hrsl, hrsk⟩ := mapM_ok_getElem hres
    simp only [List.length_range'] at hrsl
    have h25 : cl.results.2 = 25 := hcnt
    have hargs25 : cl.args.length = 25 := hwords.symm
    have hB : HekateKeccak.blockRows = 25 := rfl
    have hRlt : ∀ x ∈ everyBlock H.h ((framesC.map fun q =>
        H.env.frameRow (cl.owner.map (· - H.env.base.loops)) q).flatMap
          fun r => [r + record.row, r + record.row + 1]), x < 2 ^ H.nv := by
      have hw := blockStart_getElem? (fun r : List Wanted × ℕ => r.1) reqs hcr (i := 0)
        (by simp [hes])
      simp only [hes, List.getElem_cons_zero, Nat.add_zero] at hw
      intro x hx
      have := request_rows_lt hcheck hsat hS.hi hS.classes hreqs0 hw hS.hq x hx
      rwa [← hS.vars] at this
    have hRcall : H.blk * H.h.block + (H.env.frameRow sc q0 + record.row) < 2 ^ H.nv := by
      have hj2 : 2 * jq < ((framesC.map fun q =>
          H.env.frameRow (cl.owner.map (· - H.env.base.loops)) q).flatMap
            fun r => [r + record.row, r + record.row + 1]).length := by
        rw [flatMap_two_length]
        omega
      have hev := everyBlock_getElem? H.h _ hf.inside hj2
      have h0' : ((framesC.map fun q =>
          H.env.frameRow (cl.owner.map (· - H.env.base.loops)) q).flatMap
            fun r => [r + record.row, r + record.row + 1])[2 * jq] =
          H.env.frameRow sc q0 + record.row := by
        have := (flatMap_two_getElem? _ (· + record.row) (· + record.row + 1) hLlen).1
        rw [List.getElem?_eq_getElem hj2, Option.some.injEq, hLjq] at this
        exact this
      rw [h0'] at hev
      exact hRlt _ (List.mem_of_getElem? hev)
    have hframe : H.env.frameRow sc q0 = it.row := by
      simp only [Env.frameRow, hit, Option.map_some, Option.getD_some]
    have hserves : ∀ r ∈ H.env.body.roots, serves r.kind r.demand = true := fun r hr =>
      records_serves hS.recordsOk (by rw [← hS.body_eq]; exact hr)
    have hnodeOf : ∀ j (hj : j < cl.results.2), ∃ node : Graph.Node,
        H.env.table.nodes[cl.results.1 + j - H.env.base.nodes]? = some node ∧
        (∃ i', node.op = .returned i') ∧
        (H.env.scopes[cl.results.1 + j - H.env.base.nodes]?).getD none = sc ∧
        node.ty = .word 64 := by
      intro j hj
      obtain ⟨node, hrn, hty⟩ := hret (cl.results.1 + j) (List.mem_range'.mpr ⟨j, hj, by omega⟩)
      obtain ⟨hnode, hop, hscj⟩ := returnsInto_ok hrn
      exact ⟨node, hnode, ⟨_, hop⟩, by rw [hscj, hsc], hty⟩
    have hslj : ∀ j (hj : j < cl.results.2), ownSlots H.env H.env.body H.o (cl.results.1 + j) =
        .ok (resSl[j]'(by omega)) := by
      intro j hj
      have := hrsk j (by simp; omega) (by omega)
      simpa [List.getElem_range'] using this
    have hone : ∀ j (hj : j < resSl.length), (resSl[j]).length = 1 := by
      intro j hj
      obtain ⟨nd, hnd, hlenj⟩ := ownSlots_length hf (hslj j (by omega))
      obtain ⟨node, hnode, -, -, hty⟩ := hnodeOf j (by omega)
      rw [hnode, Option.some.injEq] at hnd
      subst hnd
      rw [hlenj, hty]
      rfl
    rw [laneSlots_flatten] at hkeq hkeq'
    have hlenG : resSl.length = ((List.range 25).map fun lane =>
        [Slot.column (HekateKeccak.getLaneCol (lane % 5) (lane / 5))]).length := by
      simp only [List.length_map, List.length_range]
      omega
    have hlaneG : ∀ j (hA : j < resSl.length) (hB' : j < ((List.range 25).map fun lane =>
        [Slot.column (HekateKeccak.getLaneCol (lane % 5) (lane / 5))]).length),
        (resSl[j]).length = (((List.range 25).map fun lane =>
          [Slot.column (HekateKeccak.getLaneCol (lane % 5) (lane / 5))])[j]).length := by
      intro j hA hB'
      rw [hone j hA]
      simp
    have hgrp := groups_of_flatten hkeq hlenG hlaneG
    have hgrp' := groups_of_flatten hkeq' hlenG hlaneG
    have hrowK : ∀ x, x < 25 →
        k * HekateKeccak.blockRows + x < 2 ^ (π.placed hs)[jn].numVars := by
      intro x hx
      rw [hB] at hfit ⊢
      omega
    have hlane : ∀ ℓ (hℓ : ℓ < 25), ∃ v,
        Graph.argOf g.consts pl r (.word 64) (cl.args[ℓ]'(by omega)) = some v ∧
        v = .word 64 ((HekateKeccak.lanes ((π.placed hs)[jn].table.virtualTrace
          (T (π.placed hs)[jn].index)) (k * HekateKeccak.blockRows)).getD ℓ 0) := by
      intro ℓ hℓ
      obtain ⟨v, hv, hfitv, hword⟩ := hargword ℓ (by omega)
      obtain ⟨node, hnode, hop, -, hty⟩ := hnodeOf ℓ (by omega)
      have hvs : v.scalar = node.ty := by
        obtain ⟨o, -, hot⟩ := argOf_operand hv
        rw [typed_scalar hot, hty]
      have hbr : H.env.base.nodes ≤ cl.results.1 + ℓ := by
        have := hstart
        rw [hpn] at this
        omega
      have hw := Held.port_whole hf wf hserves hci hrec (by rw [hsc]; exact hit) hmk
        (by rw [← hframe]; exact hRcall) (hports ℓ (by omega)) hnode hop hbr
        (hslj ℓ (by omega)) hvs hfitv (fun a w ha hw => by
          rw [List.getElem?_eq_getElem (by omega), Option.some.injEq] at ha
          subst ha
          rw [← hframe]
          exact hword w hw)
      rw [← hframe, hgrp ℓ (by omega) (by simp; omega)] at hw
      simp only [List.getElem_map, List.getElem_range, List.map_cons, List.map_nil, wholeOf, hty,
        limbs, slotOn] at hw
      rw [keccak_lane_face hsame hhold (by simpa using hrowK 0 (by omega)) hℓ] at hw
      refine ⟨v, hv, face_inj ?_ hfitv ⟨BitVec.isLt _, by simp [Graph.Value.width]⟩ hw.symm⟩
      rw [hvs, hty]
      rfl
    have hlanesLen : (HekateKeccak.lanes ((π.placed hs)[jn].table.virtualTrace
        (T (π.placed hs)[jn].index)) (k * HekateKeccak.blockRows)).length = 25 := by
      simp [HekateKeccak.lanes]
    have hnative := native_keccak (args := args) hlanesLen (by omega) fun ℓ h1 h2 => by
      obtain ⟨v, hv, hveq⟩ := hlane ℓ (by omega)
      obtain ⟨o, ho, hot⟩ := argOf_operand hv
      rw [hargsi ℓ (by omega) h1, Option.some.injEq] at ho
      subst ho
      rw [hot, hveq]
      simp [List.getElem?_eq_getElem h2]
    have hclt : cl.table < g.tables.length := (List.getElem?_eq_some_iff.mp hcallee).1
    have hgt : g.tables[cl.table] = callee :=
      Option.some.inj ((List.getElem?_eq_getElem hclt).symm.trans hcallee)
    have hpermLen := permute_length (HekateKeccak.lanes ((π.placed hs)[jn].table.virtualTrace
      (T (π.placed hs)[jn].index)) (k * HekateKeccak.blockRows))
    refine ⟨args, [], ((Keccak.permute (HekateKeccak.lanes ((π.placed hs)[jn].table.virtualTrace
      (T (π.placed hs)[jn].index)) (k * HekateKeccak.blockRows))).map (.word 64)).map .value,
      hargs, fun rest => ?_, by simp [hpermLen]; omega, fun j hj => ?_⟩
    · unfold Graph.callWith
      have hplc := placed_getElem? g hclt
      have hnat : g.tables[cl.table].native = some "heka_std::keccak::F1600".toList := by
        rw [hgt]
        exact hn
      simp only [hplc, Option.bind_eq_bind, Option.bind_some, hnat, hnative, List.nil_append]
      rfl
    · have hj25 : j < 25 := by simpa [hpermLen] using hj
      obtain ⟨node, hnode, hop, hscj, hty⟩ := hnodeOf j (by omega)
      refine ⟨node, .word 64 ((Keccak.permute (HekateKeccak.lanes
        ((π.placed hs)[jn].table.virtualTrace (T (π.placed hs)[jn].index))
        (k * HekateKeccak.blockRows)))[j]'(by omega)),
        resSl[j]'(by omega), hnode, hop, hscj, hslj j (by omega), ?_,
        ⟨BitVec.isLt _, by simp [Graph.Value.width]⟩, ?_⟩
      · simp [Graph.Operand.typed, hty, Graph.Value.scalar]
      · rw [hrowR (cl.results.1 + j) (List.mem_range'.mpr ⟨j, by omega, by omega⟩),
          ← Nat.add_assoc (H.env.frameRow sc q0) record.row 1, hgrp' j (by omega) (by simp; omega)]
        simp only [List.getElem_map, List.getElem_range, List.map_cons, List.map_nil, wholeOf, hty,
          limbs, slotOn]
        rw [keccak_lane_face hsame hhold (hrowK 24 (by omega)) hj25,
          keccak_permutes hsame hhold hfit hk]
        simp [List.getElem?_eq_getElem (show j < (Keccak.permute (HekateKeccak.lanes
          ((π.placed hs)[jn].table.virtualTrace (T (π.placed hs)[jn].index))
          (k * HekateKeccak.blockRows))).length by omega)]

/-- G's step of every call of a held seat's block, split by callee into a native,
a table function that answers by `args`, and one that answers by `:pair`. It holds
where the seat's tape gives the callees what its calls pass by tape (`Held.PassedHeld`)
and each callee that is a table function runs at the call's fuel. -/
theorem Held.Seat.callStep {g : Graph} {π : Program} {c : Certificate} {hs : Heights}
    {pub : List GF256} {T : ℕ → ℕ → ℕ → GF256} (hcheck : check g π c cutBound = .ok ())
    (hsat : Sat π hs pub T) {q i : ℕ} {H : Held} (hS : H.Seat g π c cutBound hs pub T q i)
    {pl : Graph.Placed} (hpl : g.placed[H.env.index]? = some pl)
    (tape : List (Option Graph.Value))
    (hpassed : Held.PassedHeld g π c cutBound hs pub T H tape) {f : ℕ}
    (hruns : ∀ cl ∈ H.env.table.calls, ∀ qu iu (Hu : Held), Hu.Seat g π c cutBound hs pub T qu iu →
      Hu.env.index = cl.table → Hu.env.index ≠ 0 → ∀ plu, g.placed[Hu.env.index]? = some plu →
      Hu.Runs g plu f)
    {sc : Option ℕ} {q0 : ℕ} {it : Iteration} (hit : H.env.frames.at sc q0 = some it) :
    (H.sim g pl tape).CallStep f sc q0 it := by
  intro cl hcl
  have hmem : cl ∈ H.env.table.calls := by
    have hcl' := hcl
    have htab : pl.table = H.env.table := (hS.wf hpl tape).table
    simp only [Sim.callsOf, Held.sim, List.mem_filter] at hcl'
    rw [htab] at hcl'
    exact hcl'.1
  obtain ⟨callee, hcallee⟩ := hS.call_callee hcheck hsat hmem
  cases hn : callee.native with
  | some name => exact hS.callOne_native hcheck hsat hpl tape hit hcl hcallee hn
  | none =>
    cases hp : callee.protocol with
    | args =>
      exact hS.callOne_args hcheck hsat hpl tape hpassed hit hcl hcallee hn hp (hruns cl hmem)
    | pair => exact hS.callOne_pair hcheck hsat hpl tape hit hcl hcallee hn hp (hruns cl hmem)

end Heka.Sound
