-- SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
-- SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
-- SPDX-License-Identifier: MIT OR Apache-2.0

module

public import Heka.Sound.Unrolled
public import Heka.Sound.Seat

/-!
# Reads

A node's step reads its operands, and each read must find the value G's run reads. G's run agrees
with the trace at a point of its block (`Agrees`) when every node before it that a reader there
finds live, in the frame where G's run reads it (`Frames.locate`), holds in the run
a fitting value of its type, which its faces hold on its own row of that frame. Where
the node reads a fixed column of G, that value is the one G's `column` gives in that frame.

Where the run agrees, a read that a live node makes of a node before it holds on the row of
the read (`read_hold`). Liveness records the read with its row and finds the node live where
it is read (`ClassLiveness.Closed`). A committed node's placement, its faces in the node
pass (`faces_committed`), carries the value to that row by its copies (`copied_hold`).
An uncommitted node is read on its own row alone, unless it reads a fixed column
of G. Π holds such a column on the row read as on the node's own (`ColumnSteady`),
and the node's faces then hold G's value on that row. `read_hold` takes this last
fact as a hypothesis, `hfixed`, which `Held.fixed_hold` proves on a held seat from
the values check. Every node operand the step of a live builtin, select, gather
or commit reads then holds on the node's own row (`args_hold`). A select's
step reads its test and, where the test is a fixed column of G, the one
arm its bit picks, which is the arm G's run evaluates (`frameBit_value`).
-/

@[expose] public section

namespace Heka.Sound

open Statement Hekate Heka.Check

section Faces

/-- `facesHold` accepted, for a face record: a node of the table, reading no fixed column, its bit
faces none or one per bit of its value. -/
theorem facesHold_face {env : Env} {t : Table} {o : Certificate.Offsets}
    (h : facesHold env t o = .ok ()) {p : Certificate.Place} (hp : p ∈ env.body.faces) :
    ∃ node, env.table.nodes[p.index - env.base.nodes]? = some node ∧
      (∀ c, node.op ≠ .column c) ∧ (p.count = 0 ∨ p.count = scalarBits node.ty) := by
  unfold facesHold at h
  obtain ⟨⟨⟩, hloop, -⟩ := bind_ok.mp h
  have hx := forIn_each (by yields) hloop p hp
  simp only at hx
  split at hx
  · rename_i node hnode
    obtain ⟨⟨⟩, h1, hx⟩ := bind_ok.mp hx
    obtain ⟨⟨⟩, h2, -⟩ := bind_ok.mp hx
    rw [require_ok] at h1 h2
    rw [Env.nodes_getElem?] at hnode
    refine ⟨node, hnode, fun c hc => ?_, ?_⟩
    · rw [hc] at h1
      simp at h1
    · simp only [Bool.or_eq_true, beq_iff_eq] at h2
      exact h2
  · cases hx

/-- A node `nodeFaces` reads committed, reading no fixed column: its faces are its placement. -/
theorem nodeFaces_own {env : Env} {o : Certificate.Offsets} {cap : ℕ} {pre : Array Faces}
    {node : Graph.Node} {k : ℕ} {face : Faces} {entry : Option Lowered}
    (h : nodeFaces env o cap pre node k = .ok (face, entry)) (hcol : ∀ c, node.op ≠ .column c)
    {p : Certificate.Place}
    (hfind : env.body.faces.find? (·.index == env.base.nodes + k) = some p) :
    face = placed o p node.ty false := by
  have key : ∃ x, face = (ownFaces env o (env.base.nodes + k) node.ty).getD x := by
    by_cases hlow : (∃ name, node.op = .prim name) ∨ node.op = .select
    · cases hna : asserted env (env.base.nodes + k) with
      | false =>
        obtain ⟨_, _, _, -, -, -, -, -, -, -, -, -, hface, -⟩ := nodeFaces_lowered h hlow hna
        exact ⟨_, hface⟩
      | true =>
        unfold nodeFaces at h
        rcases hlow with ⟨name, hn⟩ | hn <;>
          simp only [hn, hna, Env.faceAt_eq, Bool.or_true, ↓reduceIte, pure, Except.pure,
            Except.ok.injEq, Prod.mk.injEq] at h <;>
          exact ⟨_, h.1.symm⟩
    · unfold nodeFaces at h
      cases hop : node.op with
      | column c => exact absurd hop (hcol c)
      | gather =>
        simp only [hop, Env.faceAt_eq] at h
        obtain ⟨_, -, h⟩ := bind_ok.mp h
        obtain ⟨out, -, h⟩ := bind_ok.mp h
        simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
        exact ⟨_, h.1.symm⟩
      | commit =>
        simp only [hop, Env.faceAt_eq] at h
        split at h
        · obtain ⟨w, -, h⟩ := bind_ok.mp h
          simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
          exact ⟨_, h.1.symm⟩
        · cases h
      | prim name => exact absurd (.inl ⟨name, hop⟩) hlow
      | select => exact absurd (.inr hop) hlow
      | _ =>
        simp only [hop, Env.faceAt_eq, Bool.false_or, Bool.not_false, Bool.true_or, ↓reduceIte,
          pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
        exact ⟨_, h.1.symm⟩
  obtain ⟨x, rfl⟩ := key
  simp [ownFaces, hfind]

/-- A committed node's faces in the node pass: its placement, read through the arena. -/
theorem faces_committed {env : Env} {t : Table} {o : Certificate.Offsets} {faces : Array Faces}
    {entries : Array (Option Lowered)} {ar : Arena}
    (hpass : nodePass env o ar = .ok (faces, entries))
    (hfh : facesHold env t o = .ok ()) {k : ℕ} (hk : k < env.table.nodes.length)
    {p : Certificate.Place} (hp : p ∈ env.body.faces) (hpk : p.index = env.base.nodes + k)
    (hfind : env.body.faces.find? (·.index == env.base.nodes + k) = some p) :
    faces.getD k default = (placed o p env.table.nodes[k].ty false).through ar := by
  obtain ⟨hfs, hes, hsteps⟩ := nodePass_steps hpass
  obtain ⟨node, hnode, hcol, -⟩ := facesHold_face hfh hp
  rw [hpk, Nat.add_sub_cancel_left, List.getElem?_eq_getElem hk, Option.some.injEq] at hnode
  subst hnode
  obtain ⟨face, hstep, hview⟩ := hsteps k (by omega) (by omega) hk
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by omega), Option.getD_some, hview,
    nodeFaces_own hstep hcol hfind]

end Faces

section Reads

/-- The node a read names, where `target` finds one: its index and the frame G's run reads it in,
where it runs. -/
theorem target_spec {env : Env} {rd : Read} {k p : ℕ}
    (h : env.target rd = .ok (some (k, p))) :
    ∃ m, rd.arg = .node m ∧ k = m - env.base.nodes ∧ env.base.nodes ≤ m ∧
      m < env.base.nodes + env.table.nodes.length ∧
      env.frames.locate env.table env.base rd.scope rd.frame ((env.scopes[k]?).getD none) =
        some p ∧ env.runs k p = true := by
  unfold Env.target at h
  split at h
  · cases h
  · rename_i m hm
    obtain ⟨⟨⟩, h1, h⟩ := bind_ok.mp h
    rw [require_ok] at h1
    simp only [inRange, Bool.and_eq_true, decide_eq_true_eq] at h1
    simp only at h
    split at h
    · rename_i q hq
      obtain ⟨⟨⟩, h2, h⟩ := bind_ok.mp h
      rw [require_ok] at h2
      simp only [pure, Except.pure, Except.ok.injEq, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨m, hm, rfl, h1.1, h1.2, hq, h2⟩
    · cases h

/-- A read of a node that `target` accepts names the node and a frame. -/
theorem target_some {env : Env} {rd : Read} {m : ℕ} (hm : rd.arg = .node m)
    {t : Option (ℕ × ℕ)} (h : env.target rd = .ok t) : ∃ k p, t = some (k, p) := by
  unfold Env.target at h
  rw [hm] at h
  simp only at h
  obtain ⟨⟨⟩, -, h⟩ := bind_ok.mp h
  split at h
  · obtain ⟨⟨⟩, -, h⟩ := bind_ok.mp h
    simp only [pure, Except.pure, Except.ok.injEq] at h
    exact ⟨_, _, h.symm⟩
  · cases h

/-- G's run agrees with the trace at frame `q` of scope `sc` of block `blk`, before node `n` of
the table: every node before `n` a reader there finds live, in the frame G's run reads it in,
holds in the run a value of its type that fits it, which its faces hold on its own row of that
frame, and which is the value of G's fixed column there where the node reads one. -/
def Agrees (env : Env) (cl : ClassLiveness) (faces : Array Faces) (ast : ConstraintAst GF256)
    (VT : ℕ → ℕ → GF256) (height B blk : ℕ) (pl : Graph.Placed) (r : Graph.Run) (sc : Option ℕ)
    (q n : ℕ) : Prop :=
  ∀ k, k < n → ∀ p,
    env.frames.locate env.table env.base sc q ((env.scopes[k]?).getD none) = some p →
    cl.Live env k p →
    ∃ v, r.value pl (env.base.nodes + k) = some v ∧
      v.scalar = ((env.table.nodes[k]?).map (·.ty)).getD (.int 0) ∧ Fits v ∧
      Hold (rowView ast VT height
        (blk * B + (env.frameRow ((env.scopes[k]?).getD none) p + env.row k)))
        (faces.getD k default) v ∧
      ∀ c it, (env.table.nodes[k]?).map (·.op) = some (.column c) →
        env.frames.at ((env.scopes[k]?).getD none) p = some it →
        Graph.column env.cx.graph it.inside c = some v

/-- Read a live node makes of a node before it, at a frame where G's run agrees with
the trace: G's run holds a value of the read node's type, fitting it, which its faces hold
on the row the read is on. Its copies carry it there where it is committed, and where it is
a fixed column of G read past its node's own row, `hfixed` gives that its faces hold it. -/
theorem read_hold {env : Env} {cl : ClassLiveness} {t : Table} {o : Certificate.Offsets}
    {h : Certificate.Height} {n : ℕ} {P : ℕ → ℕ → GF256} {nv : ℕ} {pub : List GF256}
    {faces : Array Faces} {entries : Array (Option Lowered)} (hP : t.Holds P nv pub)
    (hshapes : (t.fixed.all fun f => !(f.shape matches .lastRow | .custom _)) = true)
    (hfit : h.blocks * h.block ≤ 2 ^ nv) {cap budget least : ℕ}
    (hpass : nodePass env o (Arena.of t.ast cap budget least) = .ok (faces, entries))
    (hfh : facesHold env t o = .ok ())
    (hcopies : ∀ {k q row}, cl.Reads env k q row → CopiedRead env t o h n k q row)
    (hroots : roots env cl t o (Arena.of t.ast cap budget least) = .ok ())
    (hinc : increasing (env.body.faces.map (·.index)) = true)
    (hrange : ∀ p ∈ env.body.faces, env.base.nodes ≤ p.index ∧
      p.index < env.base.nodes + env.table.nodes.length)
    (hcount : ∀ p ∈ env.body.faces, p.count ≤ 256)
    (hsome : ∀ p ∈ env.body.faces, ∀ node,
      env.table.nodes[p.index - env.base.nodes]? = some node → ∀ R, R < 2 ^ nv →
        ∃ val : Graph.Value, val.scalar = node.ty ∧ Fits val ∧
          Hold (rowView t.ast (t.virtualTrace P) (2 ^ nv) R) (placed o p node.ty false) val)
    {blk : ℕ} (hblk : blk < h.blocks)
    (hfixed : ∀ {k p row c} {v : Graph.Value}, cl.Live env k p →
      (env.table.nodes[k]?).map (·.op) = some (.column c) → row < h.block →
      ColumnSteady env t o h n c (env.frameRow ((env.scopes[k]?).getD none) p + env.row k) row →
      v.scalar = ((env.table.nodes[k]?).map (·.ty)).getD (.int 0) → Fits v →
      (∀ it, env.frames.at ((env.scopes[k]?).getD none) p = some it →
        Graph.column env.cx.graph it.inside c = some v) →
      Hold (rowView t.ast (t.virtualTrace P) (2 ^ nv) (blk * h.block + row))
        (faces.getD k default) v)
    {pl : Graph.Placed} {r : Graph.Run} {sc : Option ℕ}
    {q m : ℕ} (hag : Agrees env cl faces t.ast (t.virtualTrace P) (2 ^ nv) h.block blk pl r sc q m)
    {rd : Read} (hsc : rd.scope = sc) (hq : rd.frame = q) {k p : ℕ}
    (ht : env.target rd = .ok (some (k, p))) (hkm : k < m)
    (hlive : cl.Live env k p) (hrec : cl.Reads env k p rd.row) :
    ∃ v, r.value pl (env.base.nodes + k) = some v ∧
      v.scalar = ((env.table.nodes[k]?).map (·.ty)).getD (.int 0) ∧ Fits v ∧
      Hold (rowView t.ast (t.virtualTrace P) (2 ^ nv) (blk * h.block + rd.row))
        (faces.getD k default) v := by
  obtain ⟨mm, -, hk, h1, h2, hloc, -⟩ := target_spec ht
  rw [hsc, hq] at hloc
  obtain ⟨v, hv, hvs, hvf, hold, hcolumn⟩ := hag k hkm p hloc hlive
  refine ⟨v, hv, hvs, hvf, ?_⟩
  have hklen : k < env.table.nodes.length := by omega
  have hcopy := hcopies hrec
  by_cases hc : ∃ p' ∈ env.body.faces, p'.index - env.base.nodes = k
  · obtain ⟨p', hp', hp'k⟩ := hc
    have hp'idx : p'.index = env.base.nodes + k := by
      have := (hrange p' hp').1
      omega
    have hfind : env.body.faces.find? (·.index == env.base.nodes + k) = some p' := by
      rw [← hp'idx]
      exact find_index hinc hp'
    have hfaces := faces_committed hpass hfh hklen hp' hp'idx hfind
    have hty : ((env.table.nodes[k]?).map (·.ty)).getD (.int 0) = env.table.nodes[k].ty := by
      simp [List.getElem?_eq_getElem hklen]
    rw [hfaces, ← hty, rowView_through] at hold ⊢
    refine copied_hold hP hshapes hfit hroots (fun p hp => (hrange p hp).1) hcopy hfind
      (hcount p' hp') hblk hvf (fun R hR => ?_) hold
    obtain ⟨val, hs, hf, hh⟩ := hsome p' hp' env.table.nodes[k]
      (by rw [hp'idx, Nat.add_sub_cancel_left, List.getElem?_eq_getElem hklen]) R hR
    refine ⟨val, ?_, hf, ?_⟩
    · rw [hs, hvs, hty]
    · rw [hty]
      exact hh
  · rcases hcopy.2 fun p hp hpk => hc ⟨p, hp, hpk⟩ with hrow | ⟨c, hop, hin, hsteady⟩
    · rw [hrow]
      exact hold
    · exact hfixed hlive hop hin hsteady hvs hvf fun it => hcolumn c it hop

/-- Reads a builtin, a gather or a commit makes live
in a frame, each operand on its own row there. -/
theorem stepReads_args {env : Env} {k p : ℕ} (hk : k < env.table.nodes.length)
    (hop : (∃ name, env.table.nodes[k].op = .prim name) ∨ env.table.nodes[k].op = .gather ∨
      env.table.nodes[k].op = .commit)
    {it : Iteration} (hit : env.frames.at ((env.scopes[k]?).getD none) p = some it) :
    env.stepReads k p = .ok (env.table.nodes[k].args.map fun a =>
      ⟨(env.scopes[k]?).getD none, p, it.row + env.row k, a⟩) := by
  unfold Env.stepReads
  simp only [List.getElem?_eq_getElem hk, hit]
  rcases hop with ⟨name, h⟩ | h | h <;> simp only [h] <;> rfl

/-- Reads a select makes live in a frame, each operand
`Env.selectReads` gives on its own row there. -/
theorem stepReads_select {env : Env} {k p : ℕ} (hk : k < env.table.nodes.length)
    (hop : env.table.nodes[k].op = .select)
    {it : Iteration} (hit : env.frames.at ((env.scopes[k]?).getD none) p = some it) :
    env.stepReads k p = .ok ((env.selectReads ((env.scopes[k]?).getD none) p
      env.table.nodes[k].args).map fun a =>
        ⟨(env.scopes[k]?).getD none, p, it.row + env.row k, a⟩) := by
  unfold Env.stepReads
  simp only [List.getElem?_eq_getElem hk, hit, hop]
  rfl

/-- Operands that `Env.selectReads` gives a select are among the select's own. -/
theorem selectReads_subset {env : Env} {here : Option ℕ} {p : ℕ} {args : List Graph.Arg}
    {a : Graph.Arg} (ha : a ∈ env.selectReads here p args) : a ∈ args := by
  unfold Env.selectReads at ha
  split at ha
  · split at ha
    · rename_i bit _
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl
      · exact List.mem_cons_self
      · cases bit <;> simp
    · exact ha
  · exact ha

/-- State `k` makes one read on its run's opening pass `p`, of its
start, in the frame of its loop's parent on the pass's first row. -/
theorem stepReads_start {env : Env} {k p : ℕ} (hk : k < env.table.nodes.length)
    (hop : env.table.nodes[k].op = .state) {e : ℕ} (hsc : (env.scopes[k]?).getD none = some e)
    {L : Graph.Loop} (hL : env.table.loops[e]? = some L) {si : ℕ} (hsi : si < L.states.length)
    (hfind : L.states.findIdx? (·.node == env.base.nodes + k) = some si)
    {it : Iteration} (hit : env.frames.at (some e) p = some it) (hc : it.counter L = 0) :
    env.stepReads k p =
      .ok [⟨parentOf env.table env.base e, it.parent.getD 0, it.row, L.states[si].start⟩] := by
  unfold Env.stepReads
  simp only [List.getElem?_eq_getElem hk, hsc, hit, hop, hL, hfind, hc, beq_self_eq_true,
    ↓reduceIte, List.getElem?_eq_getElem hsi]
  rfl

/-- Every node among the operands `as` that the step of a builtin, a select, a gather or a commit
reads live in a frame, where G's run agrees with the trace. G's run holds a value of the operand's
type, fitting it, which its faces hold on the reading node's own row of the frame. -/
theorem args_hold {env : Env} {cl : ClassLiveness} {t : Table} {o : Certificate.Offsets}
    {h : Certificate.Height} {n : ℕ} {P : ℕ → ℕ → GF256} {nv : ℕ} {pub : List GF256}
    {faces : Array Faces} {entries : Array (Option Lowered)} (hP : t.Holds P nv pub)
    (hshapes : (t.fixed.all fun f => !(f.shape matches .lastRow | .custom _)) = true)
    (hfit : h.blocks * h.block ≤ 2 ^ nv) {cap budget least : ℕ}
    (hpass : nodePass env o (Arena.of t.ast cap budget least) = .ok (faces, entries))
    (hfh : facesHold env t o = .ok ())
    (hcopies : ∀ {k q row}, cl.Reads env k q row → CopiedRead env t o h n k q row)
    (hroots : roots env cl t o (Arena.of t.ast cap budget least) = .ok ())
    (hcl : cl.Closed env)
    (hinc : increasing (env.body.faces.map (·.index)) = true)
    (hrange : ∀ p ∈ env.body.faces, env.base.nodes ≤ p.index ∧
      p.index < env.base.nodes + env.table.nodes.length)
    (hcount : ∀ p ∈ env.body.faces, p.count ≤ 256)
    (hsome : ∀ p ∈ env.body.faces, ∀ node,
      env.table.nodes[p.index - env.base.nodes]? = some node → ∀ R, R < 2 ^ nv →
        ∃ val : Graph.Value, val.scalar = node.ty ∧ Fits val ∧
          Hold (rowView t.ast (t.virtualTrace P) (2 ^ nv) R) (placed o p node.ty false) val)
    {blk : ℕ} (hblk : blk < h.blocks)
    (hfixed : ∀ {k p row c} {v : Graph.Value}, cl.Live env k p →
      (env.table.nodes[k]?).map (·.op) = some (.column c) → row < h.block →
      ColumnSteady env t o h n c (env.frameRow ((env.scopes[k]?).getD none) p + env.row k) row →
      v.scalar = ((env.table.nodes[k]?).map (·.ty)).getD (.int 0) → Fits v →
      (∀ it, env.frames.at ((env.scopes[k]?).getD none) p = some it →
        Graph.column env.cx.graph it.inside c = some v) →
      Hold (rowView t.ast (t.virtualTrace P) (2 ^ nv) (blk * h.block + row))
        (faces.getD k default) v)
    {pl : Graph.Placed} {r : Graph.Run} {k q : ℕ} {as : List Graph.Arg}
    (hrs : ∀ it, env.frames.at ((env.scopes[k]?).getD none) q = some it →
      env.stepReads k q = .ok (as.map fun a =>
        ⟨(env.scopes[k]?).getD none, q, it.row + env.row k, a⟩))
    (hord : ∀ m, Graph.Arg.node m ∈ as → env.base.nodes ≤ m ∧ m < env.base.nodes + k)
    (hag : Agrees env cl faces t.ast (t.virtualTrace P) (2 ^ nv) h.block blk pl r
      ((env.scopes[k]?).getD none) q k)
    (hlive : cl.Live env k q) :
    ∀ m, Graph.Arg.node m ∈ as → ∃ v, r.value pl m = some v ∧
      v.scalar = ((env.table.nodes[m - env.base.nodes]?).map (·.ty)).getD (.int 0) ∧ Fits v ∧
      Hold (rowView t.ast (t.virtualTrace P) (2 ^ nv)
        (blk * h.block + (env.frameRow ((env.scopes[k]?).getD none) q + env.row k)))
        (faces.getD (m - env.base.nodes) default) v := by
  intro m hm
  obtain ⟨_, -, hruns, -, hreads⟩ := hcl
  have hrk := hruns k q hlive
  obtain ⟨it, hit⟩ : ∃ it, env.frames.at ((env.scopes[k]?).getD none) q = some it := by
    unfold Env.runs at hrk
    split at hrk
    · rename_i it hit
      exact ⟨it, hit⟩
    · cases hrk
  obtain ⟨rs, hrs', hall⟩ := hreads k q hlive
  rw [hrs it hit, Except.ok.injEq] at hrs'
  subst hrs'
  obtain ⟨t', ht', hrec⟩ := hall _ (List.mem_map_of_mem hm)
  obtain ⟨h1, h2⟩ := hord m hm
  cases t' with
  | none =>
    unfold Env.target at ht'
    obtain ⟨⟨⟩, -, ht'⟩ := bind_ok.mp ht'
    simp only at ht'
    split at ht'
    · obtain ⟨⟨⟩, -, ht'⟩ := bind_ok.mp ht'
      cases ht'
    · cases ht'
  | some kq =>
    obtain ⟨k', q'⟩ := kq
    obtain ⟨hl', hr'⟩ := hrec k' q' rfl
    obtain ⟨mm, hmm, hk', -, -, -, -⟩ := target_spec ht'
    simp only [Graph.Arg.node.injEq] at hmm
    subst hmm
    subst hk'
    obtain ⟨v, hv, hvs, hvf, hhold⟩ := read_hold hP hshapes hfit hpass hfh hcopies hroots hinc
      hrange hcount hsome hblk hfixed hag rfl rfl ht' (by omega) hl' hr'
    rw [Nat.add_sub_cancel' h1] at hv
    refine ⟨v, hv, hvs, hvf, ?_⟩
    simp only [Env.frameRow, hit, Option.map_some, Option.getD_some]
    exact hhold

/-- Bit that `Env.frameBit` gives the test of a select live in a frame, where G's run agrees
with the trace. The test is a node, and the value G's run holds for it is that bit. -/
theorem frameBit_value {env : Env} {cl : ClassLiveness} {faces : Array Faces}
    {ast : ConstraintAst GF256} {VT : ℕ → ℕ → GF256} {height B blk : ℕ} (hcl : cl.Closed env)
    {pl : Graph.Placed} {r : Graph.Run} {k q : ℕ} {as : List Graph.Arg}
    (hrs : ∀ it, env.frames.at ((env.scopes[k]?).getD none) q = some it →
      env.stepReads k q = .ok (as.map fun a =>
        ⟨(env.scopes[k]?).getD none, q, it.row + env.row k, a⟩))
    (hord : ∀ m, Graph.Arg.node m ∈ as → env.base.nodes ≤ m ∧ m < env.base.nodes + k)
    (hag : Agrees env cl faces ast VT height B blk pl r ((env.scopes[k]?).getD none) q k)
    (hlive : cl.Live env k q) {test : Graph.Arg} (htest : test ∈ as) {bit : Bool}
    (hbit : env.frameBit ((env.scopes[k]?).getD none) q test = some bit) :
    ∃ t b, test = .node t ∧ r.value pl t = some (.word 1 b) ∧ b.getLsbD 0 = bit := by
  obtain ⟨_, -, hruns, -, hreads⟩ := hcl
  have hrk := hruns k q hlive
  obtain ⟨it, hit⟩ : ∃ it, env.frames.at ((env.scopes[k]?).getD none) q = some it := by
    unfold Env.runs at hrk
    split at hrk
    · rename_i it hit
      exact ⟨it, hit⟩
    · cases hrk
  obtain ⟨rs, hrs', hall⟩ := hreads k q hlive
  rw [hrs it hit, Except.ok.injEq] at hrs'
  subst hrs'
  obtain ⟨t', ht', hrec⟩ := hall _ (List.mem_map_of_mem htest)
  unfold Env.frameBit at hbit
  cases test with
  | const c => simp at hbit
  | node t =>
    obtain ⟨h1, h2⟩ := hord t htest
    cases t' with
    | none =>
      unfold Env.target at ht'
      obtain ⟨⟨⟩, -, ht'⟩ := bind_ok.mp ht'
      simp only at ht'
      split at ht'
      · obtain ⟨⟨⟩, -, ht'⟩ := bind_ok.mp ht'
        cases ht'
      · cases ht'
    | some kq =>
      obtain ⟨k', q'⟩ := kq
      obtain ⟨hl', -⟩ := hrec k' q' rfl
      obtain ⟨mm, hmm, hk', -, -, hloc, -⟩ := target_spec ht'
      simp only [Graph.Arg.node.injEq] at hmm
      subst hmm
      subst hk'
      obtain ⟨v, hv, -, -, -, hcolumn⟩ := hag (t - env.base.nodes) (by omega) q' hloc hl'
      rw [Nat.add_sub_cancel' h1] at hv
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hbit
      obtain ⟨_, -, op, hop, hbit⟩ := hbit
      rw [Env.nodes_getElem?] at hop
      cases op
      case column col =>
        simp only [Option.bind_eq_some_iff] at hbit
        obtain ⟨q0, hq0, it0, hit0, hm⟩ := hbit
        obtain rfl : q0 = q' := Option.some.inj (hq0.symm.trans hloc)
        rw [hcolumn col it0 hop hit0] at hm
        split at hm
        · rename_i b heq
          cases heq
          exact ⟨t, b, rfl, hv, Option.some.inj hm⟩
        · cases hm
      all_goals cases hbit

end Reads

end Heka.Sound
