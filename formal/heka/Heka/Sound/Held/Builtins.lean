-- SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
-- SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
-- SPDX-License-Identifier: MIT OR Apache-2.0

module

public import Heka.Sound.Held.Columns

/-!
# Builtins, selects and commits on a held seat

A builtin, a select and a commit each read their operands on their own row, and their
steps need the trace to hold every operand there. Each operand's faces hold its value
on that row (`args_hold`). Where the operand is committed, its copies carry it there.
Where it reads a fixed column of G on an earlier row, Π holds the column alike on both
rows, and its faces hold G's value on the later one (`fixed_hold`). From its operands
a builtin gets the value its entry computes (`computes_prim`). An `=` folded into its
assertion is true where its operands agree (`asserted_true`), and a `bit` of a node kept
in bits is that bit's column (`bit_held`). A select gets the arm its condition picks
(`computes_select`), and a commit its argument's value (`computes_commit`). Each of these
values is good for its node (`Held.good`), which is what the node step needs (`computes`).
-/

@[expose] public section

namespace Heka.Sound

open Statement Hekate Heka.Check

namespace Held

variable {H : Held}

/-- Folded `=`, on a run that agrees before it, its operands read as `os`: its operands'
words are proper, and the value G's `=` gives is true where they agree on its row. -/
theorem asserted_true (hf : H.Facts) {g : Graph} {pl : Graph.Placed}
    {tape : List (Option Graph.Value)} (wf : (H.sim g pl tape).WF) {k : ℕ}
    (hk : k < H.env.table.nodes.length) {name : List Char}
    (hop : H.env.table.nodes[k].op = .prim name) {q : ℕ} {r : Graph.Run}
    (ha : (H.sim g pl tape).Agrees r ((H.env.scopes[k]?).getD none) q k)
    (hl : H.cl.Live H.env k q) {os : List Graph.Operand}
    (hos : H.env.table.nodes[k].args.mapM (Graph.operand g.consts pl r) = some os)
    (hfits : ∀ v, Graph.Operand.value v ∈ os → Fits v) {out : Graph.Value}
    (hprim : Graph.prim "=".toList H.env.table.nodes[k].ty os = some out) {x y : Graph.Arg}
    (hxy : H.env.table.nodes[k].args = [x, y]) {wx wy : Poly}
    (hwx : argWord H.env H.faces x = .ok wx) (hwy : argWord H.env H.faces y = .ok wy) :
    Proper wx.terms ∧ Proper wy.terms ∧
      (eval (H.view (H.row k q)) wx = eval (H.view (H.row k q)) wy → out = .ofBool true) := by
  have hgr : H.env.cx.graph = g := wf.graph
  have hc : H.env.cx.consts = g.consts.toArray := by rw [consts_of hf, hgr]
  have hord := ordered_args hf.orderedOk hk
  have hargs := args_hold hf.trace hf.shapes hf.fit hf.pass hf.facesOk (copied hf) hf.rootsOk
    (closed hf) hf.inc hf.range hf.count hf.placedSome hf.inside (fixed_hold hf) hk
    (.inl ⟨name, hop⟩) hord (agrees_reads ha) hl
  have side : ∀ (a : Graph.Arg) (o : Graph.Operand) (w : Poly), a ∈ H.env.table.nodes[k].args →
      Graph.operand g.consts pl r a = some o → (∀ u, o = .value u → Fits u) →
      (∀ n, o = .int n → n < 2 ^ 256) → argWord H.env H.faces a = .ok w →
      Proper w.terms ∧ (∀ u, o = .value u → eval (H.view (H.row k q)) w = face u) ∧
      (∀ n, o = .int n → eval (H.view (H.row k q)) w = Coords.ofNat n) := by
    intro a o w ha' ho hof hoi hw
    cases o with
    | value u =>
      have hu := argWord_hold hw hc (pl := pl) (r := r) (ty := u.scalar)
        (by simp [Graph.argOf, ho, Graph.Operand.typed]) (hof u rfl) fun m hm => by
          subst hm
          obtain ⟨v, hv, -, hfv, hh⟩ := hargs m ha'
          exact ⟨v, hv, hfv, hh⟩
      refine ⟨hu.2, fun u' hu' => ?_, fun n hn => (by cases hn)⟩
      cases hu'
      exact hu.1
    | int n =>
      cases a with
      | node m => simp [Graph.operand] at ho
      | const c =>
        have hkc : g.consts[c]? = some (.int n) := by
          simp only [Graph.operand, bind, Option.bind_eq_some_iff] at ho
          obtain ⟨kc, hkc, ho⟩ := ho
          cases kc <;> simp_all [Graph.Value.ofConstant]
        simp only [argWord, hc, List.getElem?_toArray, hkc, pure, Except.pure,
          Except.ok.injEq] at hw
        subst hw
        have hce := const_eval (H.view (H.row k q)) (hoi n rfl)
        exact ⟨hce.2, fun u hu => (by cases hu), fun n' hn' => (by cases hn'; exact hce.1)⟩
  rw [hxy] at hos
  simp only [List.mapM_cons, List.mapM_nil, bind, Option.bind_eq_some_iff, pure,
    Option.some.injEq] at hos
  obtain ⟨ox, hox, _, ⟨oy, hoy, _, rfl, rfl⟩, rfl⟩ := hos
  have hfx : ∀ u, ox = .value u → Fits u := fun u hu => hfits u (by simp [hu])
  have hfy : ∀ u, oy = .value u → Fits u := fun u hu => hfits u (by simp [hu])
  obtain ⟨ix, iy, htrue⟩ := prim_equal_true hprim hfx hfy
  obtain ⟨px, hx, hx'⟩ := side x ox wx (by rw [hxy]; simp) hox hfx ix hwx
  obtain ⟨py, hy, hy'⟩ := side y oy wy (by rw [hxy]; simp) hoy hfy iy hwy
  exact ⟨px, py, htrue _ _ hx hx' hy hy'⟩

/-- `bit` of a node kept in bits, at a place inside them, from its operand held
on its own row: the operand's bit column at that place holds the bit there. -/
theorem bit_held (hf : H.Facts) {g : Graph} (hc : H.env.cx.consts = g.consts.toArray) {k : ℕ}
    {node : Graph.Node} {pl : Graph.Placed} {r : Graph.Run} {os : List Graph.Operand}
    (hos : node.args.mapM (Graph.operand g.consts pl r) = some os) {out : Graph.Value}
    (hprim : Graph.prim "bit".toList node.ty os = some out) {q : ℕ}
    (hargs : ∀ m, Graph.Arg.node m ∈ node.args → ∃ v, r.value pl m = some v ∧
      Hold (H.view (H.row k q)) (H.faces.getD (m - H.env.base.nodes) default) v)
    {s cc place : ℕ} {pf : Certificate.Place} (hargs2 : node.args = [.node s, .const cc])
    (hcc : H.env.cx.consts[cc]? = some (.int place))
    (hfo : faceOf H.env (s - H.env.base.nodes) = some pf) (hpc : place < pf.count) :
    ∃ b, out = .ofBool b ∧
      H.t.virtualTrace H.P (H.o.columns + (pf.first + place)) (H.row k q) = bit b := by
  obtain ⟨u, hu, hhold⟩ := hargs s (by rw [hargs2]; simp)
  have hcc' : g.consts[cc]? = some (.int place) := by
    rw [hc, List.getElem?_toArray] at hcc
    exact hcc
  have hos' : os = [.value u, .int place] := by
    rw [hargs2] at hos
    have : [Graph.Arg.node s, .const cc].mapM (Graph.operand g.consts pl r) =
        some [.value u, .int place] := by
      simp [Graph.operand, hu, hcc']
    exact Option.some.inj (hos.symm.trans this)
  subst hos'
  simp only [Graph.prim, ↓reduceIte, Graph.bitPrim] at hprim
  split at hprim
  · rw [Option.some.injEq] at hprim
    subst hprim
    rw [faceOf_eq] at hfo
    have hp : pf ∈ H.env.body.faces := List.mem_of_find?_eq_some hfo
    have hpidx : pf.index = H.env.base.nodes + (s - H.env.base.nodes) := by
      simpa using List.find?_some hfo
    obtain ⟨hlo, hhi⟩ := hf.range pf hp
    have hsk : s - H.env.base.nodes < H.env.table.nodes.length := by omega
    rw [faces_committed hf.pass hf.facesOk hsk hp hpidx hfo, view_through] at hhold
    rcases hhold.2.2 with h0 | ⟨-, hbits⟩
    · simp [placed] at h0
      omega
    · have hpl :
          place < (placed H.o pf H.env.table.nodes[s - H.env.base.nodes].ty false).bits.length := by
        simp [placed, hpc]
      have hb := hbits place hpl
      simp only [placed, List.getElem_map, List.getElem_range] at hb
      have hcol : eval (H.view (H.row k q)) (column H.o (pf.first + place) false) =
          H.t.virtualTrace H.P (H.o.columns + (pf.first + place)) (H.row k q) :=
        (eval_column (H.t.virtualTrace H.P) (2 ^ H.nv) (H.row k q) H.o (pf.first + place)).1
      rw [hcol] at hb
      exact ⟨_, rfl, hb⟩
  · cases hprim

/-- Live builtin, on a run that agrees before it: G's run
gives it a value of its type that fits it, good on its row. -/
theorem computes_prim (hf : H.Facts) {g : Graph} {pl : Graph.Placed}
    {tape : List (Option Graph.Value)} (wf : (H.sim g pl tape).WF) {k : ℕ} {node : Graph.Node}
    (hnode : H.env.table.nodes[k]? = some node) {name : List Char} (hop : node.op = .prim name)
    {q : ℕ} (inside : List (ℕ × ℕ)) {r : Graph.Run}
    (ha : (H.sim g pl tape).Agrees r ((H.env.scopes[k]?).getD none) q k)
    (ht : (H.sim g pl tape).Typed r) (hl : H.cl.Live H.env k q) :
    ∃ v, Graph.compute (H.sim g pl tape).scope inside r (H.env.base.nodes + k) node = .value v ∧
      v.scalar = node.ty ∧ Fits v ∧ H.good tape k q v := by
  have hk : k < H.env.table.nodes.length := (List.getElem?_eq_some_iff.mp hnode).1
  have hnk : H.env.table.nodes[k] = node := (List.getElem?_eq_some_iff.mp hnode).2
  have hop' : H.env.table.nodes[k].op = .prim name := by rw [hnk]; exact hop
  have hgr : H.env.cx.graph = g := wf.graph
  have hc : H.env.cx.consts = g.consts.toArray := by rw [consts_of hf, hgr]
  have hord := ordered_args hf.orderedOk hk
  have hargs := args_hold hf.trace hf.shapes hf.fit hf.pass hf.facesOk (copied hf) hf.rootsOk
    (closed hf) hf.inc hf.range hf.count hf.placedSome hf.inside (fixed_hold hf) hk
    (.inl ⟨name, hop'⟩) hord (agrees_reads ha) hl
  obtain ⟨inputs, hinputs, hentry⟩ := types_entry hf.typesOk hf.tableAt hk (.inl ⟨name, hop'⟩)
  rw [← hf.context] at hinputs
  have hvalid : ∀ (c : ℕ) (kc : Graph.Constant), g.consts[c]? = some kc →
      (∃ n, kc = .int n) ∨ (Graph.Value.ofConstant kc).isSome := by
    intro c kc hkc
    rw [← hgr] at hkc
    exact types_consts hf.typesOk hkc
  obtain ⟨os, hos⟩ := operands_some (pl := pl) (r := r) hc hvalid hinputs (fun m hm => by
    obtain ⟨v, hv, -⟩ := hargs m hm
    exact Option.isSome_iff_exists.mpr ⟨v, hv⟩)
  have hos' : node.args.mapM (Graph.operand (H.sim g pl tape).scope.graph.consts
      (H.sim g pl tape).scope.table r) = some os := by
    rw [← hnk]
    exact hos
  cases hna : asserted H.env (H.env.base.nodes + k) with
  | false =>
    obtain ⟨hvanish, hgroups, hdem⟩ := rooted hf
    obtain ⟨out, hprim, hsc, hfit, hhold⟩ := prim_hold hf.trace hf.expander hf.layout hf.pass
      hvanish hgroups hdem
      (fun m p hfind j hj => cells_layout hf.claimsOk (List.mem_of_find?_eq_some hfind) j hj)
      hf.count hc hk hop' hna hord (runs_somewhere hf hk hl) (row_lt hf hl)
      (gating_on hf hk hl) (define_on hf hl)
      (fun p hfind => by
        have hp := List.mem_of_find?_eq_some hfind
        have hidx : p.index = H.env.base.nodes + k := by
          have := List.find?_some hfind
          simpa using this
        have hpn : H.env.table.nodes[p.index - H.env.base.nodes]? =
            some H.env.table.nodes[k] := by
          rw [hidx, Nat.add_sub_cancel_left]
          exact List.getElem?_eq_getElem hk
        exact hf.placedSome p hp _ hpn _ (row_lt hf hl))
      (typed_context hf wf ht) hos
      (fun m hm => by
        obtain ⟨v, hv, -, hfv, hh⟩ := hargs m hm
        exact ⟨v, hv, hfv, hh⟩)
    rw [hnk] at hprim hsc
    refine ⟨out, compute_prim hop hos' hprim, hsc, hfit, hfit, hhold,
      fun c _ h => by simp [hnode, hop] at h, fun slot h => by simp [hnode, hop] at h,
      fun _ _ _ _ hna' => absurd (hna'.symm.trans hna) (by simp),
      fun s cc place pf hbit hargs2 hcc hfo hpc => ?_⟩
    simp only [hnode, Option.map_some, hop, Option.some.injEq, Graph.Op.prim.injEq] at hbit
    subst hbit
    exact bit_held hf hc hos' hprim (fun m hm => by
        obtain ⟨u, hu, -, -, hh⟩ := hargs m (by rw [hnk]; exact hm)
        exact ⟨u, hu, hh⟩)
      (by simpa [hnode] using hargs2) hcc hfo hpc
  | true =>
    have hname : name = "=".toList := asserted_name hna (by
      rw [Nat.add_sub_cancel_left, List.getElem?_eq_getElem hk]
      simp [hop'])
    subst hname
    obtain ⟨e, he⟩ := Option.isSome_iff_exists.mp hentry
    rw [hop'] at he
    obtain ⟨-, -, -, -, hall, -⟩ := entryOf_prim he
    have hfits := operands_fit hc hinputs hall (fun m _ v hv => Sim.run_fits wf ht hv) hos
    obtain ⟨out, hprim⟩ := prim_total he
      (matches_of_run hc (typed_context hf wf ht) hinputs hos) hfits hop' rfl (by
        unfold refuses
        rw [hop']
        generalize H.env.table.nodes[k].ty = ty
        cases ty <;> rfl)
    obtain ⟨hsc, hfit⟩ := prim_equal hprim
    have hty := entry_equal he
    rw [hnk] at hprim hty
    refine ⟨out, compute_prim hop hos' hprim, by rw [hsc, hty], hfit, hfit, ?_,
      fun c _ h => by simp [hnode, hop] at h, fun slot h => by simp [hnode, hop] at h,
      fun x y wx wy _ hxy hwx hwy => asserted_true hf wf hk hop' ha hl hos hfits
        (by rw [hnk]; exact hprim) (by simpa [List.getElem?_eq_getElem hk] using hxy) hwx hwy,
      fun _ _ _ _ h => by simp [hnode, hop] at h⟩
    show Hold _ (H.faces.getD k default) out
    rw [faces_asserted hf.pass hk hop' hna]
    exact hold_empty _ _

/-- Live select, on a run that agrees before it: G's run gives it the arm
its condition picks, a value of its type that fits it, good on its row. -/
theorem computes_select (hf : H.Facts) {g : Graph} {pl : Graph.Placed}
    {tape : List (Option Graph.Value)} (wf : (H.sim g pl tape).WF) {k : ℕ} {node : Graph.Node}
    (hnode : H.env.table.nodes[k]? = some node) (hop : node.op = .select)
    {q : ℕ} (inside : List (ℕ × ℕ)) {r : Graph.Run}
    (ha : (H.sim g pl tape).Agrees r ((H.env.scopes[k]?).getD none) q k)
    (ht : (H.sim g pl tape).Typed r) (hl : H.cl.Live H.env k q) :
    ∃ v, Graph.compute (H.sim g pl tape).scope inside r (H.env.base.nodes + k) node = .value v ∧
      v.scalar = node.ty ∧ Fits v ∧ H.good tape k q v := by
  have hk : k < H.env.table.nodes.length := (List.getElem?_eq_some_iff.mp hnode).1
  have hnk : H.env.table.nodes[k] = node := (List.getElem?_eq_some_iff.mp hnode).2
  have hop' : H.env.table.nodes[k].op = .select := by rw [hnk]; exact hop
  have hgr : H.env.cx.graph = g := wf.graph
  have hc : H.env.cx.consts = g.consts.toArray := by rw [consts_of hf, hgr]
  have hord := ordered_args hf.orderedOk hk
  have hargs := args_hold hf.trace hf.shapes hf.fit hf.pass hf.facesOk (copied hf) hf.rootsOk
    (closed hf) hf.inc hf.range hf.count hf.placedSome hf.inside (fixed_hold hf) hk
    (.inr (.inl hop')) hord (agrees_reads ha) hl
  obtain ⟨inputs, hinputs, hentry⟩ := types_entry hf.typesOk hf.tableAt hk (.inr hop')
  rw [← hf.context] at hinputs
  obtain ⟨e, he⟩ := Option.isSome_iff_exists.mp hentry
  rw [hop'] at he
  obtain ⟨x, y, rfl, hsx, hsy, -, hops, -, harith, hwidths⟩ := entryOf_select he
  have hlen := mapM_length hinputs
  obtain ⟨c, a, b, hargs3⟩ := List.length_eq_three.mp hlen.symm
  have hvalid : ∀ (c : ℕ) (kc : Graph.Constant), g.consts[c]? = some kc →
      (∃ n, kc = .int n) ∨ (Graph.Value.ofConstant kc).isSome := by
    intro c kc hkc
    rw [← hgr] at hkc
    exact types_consts hf.typesOk hkc
  obtain ⟨os, hos⟩ := operands_some (pl := pl) (r := r) hc hvalid hinputs (fun m hm => by
    obtain ⟨v, hv, -⟩ := hargs m hm
    exact Option.isSome_iff_exists.mpr ⟨v, hv⟩)
  have hmatch := matches_of_run hc (typed_context hf wf ht) hinputs hos
  obtain ⟨oc, oa, ob, rfl⟩ :=
    List.length_eq_three.mp ((mapM_length hos).trans (by rw [hargs3]; rfl))
  have hop3 : ∀ (j : ℕ) (arg : Graph.Arg) (o : Graph.Operand), [c, a, b][j]? = some arg →
      [oc, oa, ob][j]? = some o → Graph.operand g.consts pl r arg = some o := by
    intro j arg o harg ho
    obtain ⟨o', ho', hf'⟩ := mapM_getElem? hos j arg (by rw [hargs3]; exact harg)
    rw [ho, Option.some.injEq] at ho'
    rw [ho']
    exact hf'
  have hoc := hop3 0 c oc rfl rfl
  have hoa := hop3 1 a oa rfl rfl
  have hob := hop3 2 b ob rfl rfl
  simp only [List.forall₂_cons] at hmatch
  obtain ⟨hmc, hma, hmb, -⟩ := hmatch
  obtain ⟨cv, rfl, hcs⟩ := hmc
  obtain ⟨cb, rfl⟩ := scalar_word hcs
  have hcond : Graph.argOf g.consts pl r (.word 1) c = some (.word 1 cb) := by
    simp [Graph.argOf, hoc, Graph.Operand.typed, Graph.Value.scalar]
  have hint : ∀ (j : ℕ) (i : Input), j < 3 → [Input.term (.word 1), x, y][j]? = some i →
      ∀ n, i = .int n → (Graph.Value.ofNumber H.env.table.nodes[k].ty n).isSome := by
    intro j i hj hi n hn
    subst hn
    have hb := (entryOf_select_int he (by rw [hops]; exact hj) hi).2
    rw [hwidths] at hb
    obtain ⟨val, hval, -, -⟩ := ofNumber_fits harith (n := n) (by
      match j, hi with
      | 1, hi =>
        simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hi
        subst hi
        simpa [Input.scalar] using hb
      | 2, hi =>
        simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hi
        subst hi
        simpa [Input.scalar] using hb
      | 0, hi => simp at hi)
    simp [hval]
  obtain ⟨va, hva⟩ := argOf_some hoa hma hsx (hint 1 x (by omega) rfl)
  obtain ⟨vb, hvb⟩ := argOf_some hob hmb hsy (hint 2 y (by omega) rfl)
  obtain ⟨hvanish, hgroups, hdem⟩ := rooted hf
  obtain ⟨hfit, hhold⟩ := select_node_hold hf.pass hgroups hdem hf.count hc hk hop'
    (Bool.eq_false_iff.mpr fun hna => absurd (asserted_prim hnode hna) (by simp [hop])) hord
    (runs_somewhere hf hk hl) (row_lt hf hl) (define_on hf hl)
    (fun p hfind => by
      have hp := List.mem_of_find?_eq_some hfind
      have hidx : p.index = H.env.base.nodes + k := by
        have := List.find?_some hfind
        simpa using this
      have hpn : H.env.table.nodes[p.index - H.env.base.nodes]? =
          some H.env.table.nodes[k] := by
        rw [hidx, Nat.add_sub_cancel_left]
        exact List.getElem?_eq_getElem hk
      exact hf.placedSome p hp _ hpn _ (row_lt hf hl))
    hargs3 hcond hva hvb
    (fun m hm => by
      obtain ⟨v, hv, -, hfv, hh⟩ := hargs m hm
      exact ⟨v, hv, hfv, hh⟩)
  have harm : Graph.argOf g.consts pl r H.env.table.nodes[k].ty
      (if cb.getLsbD 0 then a else b) = some (if cb.getLsbD 0 then va else vb) := by
    split
    · exact hva
    · exact hvb
  rw [hnk] at harm hargs3
  refine ⟨_, compute_select hop hargs3 hcond harm, ?_, hfit, hfit, hhold,
    fun c _ h => by simp [hnode, hop] at h, fun slot h => by simp [hnode, hop] at h,
    fun _ _ _ _ hna => absurd (asserted_prim hnode hna) (by simp [hop]),
    fun _ _ _ _ h => by simp [hnode, hop] at h⟩
  obtain ⟨o, -, ho⟩ := argOf_operand harm
  exact typed_scalar ho

/-- Live commit, on a run that agrees before it: G's run gives it
its argument's value, of its type and fitting it, good on its row. -/
theorem computes_commit (hf : H.Facts) {g : Graph} {pl : Graph.Placed}
    {tape : List (Option Graph.Value)} (wf : (H.sim g pl tape).WF) {k : ℕ} {node : Graph.Node}
    (hnode : H.env.table.nodes[k]? = some node) (hop : node.op = .commit)
    {q : ℕ} (inside : List (ℕ × ℕ)) {r : Graph.Run}
    (ha : (H.sim g pl tape).Agrees r ((H.env.scopes[k]?).getD none) q k)
    (ht : (H.sim g pl tape).Typed r) (hl : H.cl.Live H.env k q) :
    ∃ v, Graph.compute (H.sim g pl tape).scope inside r (H.env.base.nodes + k) node = .value v ∧
      v.scalar = node.ty ∧ Fits v ∧ H.good tape k q v := by
  have hk : k < H.env.table.nodes.length := (List.getElem?_eq_some_iff.mp hnode).1
  have hnk : H.env.table.nodes[k] = node := (List.getElem?_eq_some_iff.mp hnode).2
  have hop' : H.env.table.nodes[k].op = .commit := by rw [hnk]; exact hop
  have hgr : H.env.cx.graph = g := wf.graph
  have hc : H.env.cx.consts = g.consts.toArray := by rw [consts_of hf, hgr]
  have hord := ordered_args hf.orderedOk hk
  have hargs := args_hold hf.trace hf.shapes hf.fit hf.pass hf.facesOk (copied hf) hf.rootsOk
    (closed hf) hf.inc hf.range hf.count hf.placedSome hf.inside (fixed_hold hf) hk
    (.inr (.inr (.inr hop'))) hord (agrees_reads ha) hl
  obtain ⟨a, hargs1, hreads⟩ := types_commit hf.typesOk hf.tableAt hk hop'
  rw [← hf.context] at hreads
  obtain ⟨v, hv⟩ := readsAs_argOf (pl := pl) (r := r) hc
    (fun m v _ hv => typed_context hf wf ht m v hv) hreads
    (fun m hm => by
      subst hm
      obtain ⟨v, hv, -⟩ := hargs m (by rw [hargs1]; exact List.mem_singleton_self _)
      exact Option.isSome_iff_exists.mpr ⟨v, hv⟩)
  have hfit : Fits v := argOf_fits (hf.arith _ (List.getElem_mem hk))
    (fun m u _ hu => Sim.run_fits wf ht hu) hv
  obtain ⟨hvanish, hgroups, hdem⟩ := rooted hf
  have hhold := commit_node_hold hf.pass hgroups hdem hf.count hc hk hop' hord
    (runs_somewhere hf hk hl) (row_lt hf hl) (define_on hf hl)
    (fun p hfind => by
      have hp := List.mem_of_find?_eq_some hfind
      have hidx : p.index = H.env.base.nodes + k := by
        have := List.find?_some hfind
        simpa using this
      have hpn : H.env.table.nodes[p.index - H.env.base.nodes]? =
          some H.env.table.nodes[k] := by
        rw [hidx, Nat.add_sub_cancel_left]
        exact List.getElem?_eq_getElem hk
      exact hf.placedSome p hp _ hpn _ (row_lt hf hl))
    (by rw [hargs1]; rfl) hv hfit
    (fun m hm => by
      obtain ⟨u, hu, -, hfu, hh⟩ := hargs m hm
      exact ⟨u, hu, hfu, hh⟩)
  rw [hnk] at hargs1 hv
  refine ⟨v, compute_commit hop hargs1 hv, ?_, hfit, hfit, hhold,
    fun c _ h => by simp [hnode, hop] at h, fun slot h => by simp [hnode, hop] at h,
    fun _ _ _ _ hna => absurd (asserted_prim hnode hna) (by simp [hop]),
    fun _ _ _ _ h => by simp [hnode, hop] at h⟩
  obtain ⟨o, -, ho⟩ := argOf_operand hv
  exact typed_scalar ho

end Held

end Heka.Sound
