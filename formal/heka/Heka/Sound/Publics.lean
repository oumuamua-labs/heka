-- SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
-- SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
-- SPDX-License-Identifier: MIT OR Apache-2.0

module

public import Heka.Sound.Held.Seat
public import Heka.Sound.Table
public import Statement.Theorems

/-!
# The public vector

The end theorems compare the trace's public vector with what G's run publishes. We read the vector
off the main table's cells, and show that each publish appends the limbs those cells hold.

The checker's `slots` lists the cells the boundaries bind the public vector to. The whole columns
of each public input come first, in slot order. The cells of each publish follow, in the order
`walk` lists G's run making them (`slots_split`). On a trace Π satisfies, the public vector is the
values of these cells (`boundaries_slots`, `Held.Seat.boundaries_pub`).

A publish appends values, while the public vector holds their limbs. A value that a committed
node's faces hold reads off the node's whole columns as its limbs (`Held.whole_limbs`, from
`limbs_of_whole`). A bit of a value kept in bits reads off that bit's column. Each publish
therefore appends the limbs of the cells `slots` reads it off (`Held.pubSpec`,
`Held.pubSpec_holds`). `slots` runs `walk` at a fixed fuel and G's run walks at its own, and `walk`
lists the same publishes at any larger fuel (`walk_mono`). The main table's run uses these facts
to publish the trace's public vector.
-/

@[expose] public section

namespace Heka.Sound

open Statement Hekate Heka.Check

/-- The values of cells `cells` of a held seat's table, rows counted from its block's first. -/
def Held.cellValues (H : Held) (cells : List (ℕ × ℕ)) : List GF256 :=
  cells.map fun x => H.t.virtualTrace H.P (H.o.columns + x.1) (H.blk * H.h.block + x.2)

/-- The cells from which `slots` reads argument `a` of a publish run in frame `q` of scope `owner`.
They are the node's whole columns, or the bit's column for a `bit` of a value kept in bits, on the
row where the node is ready. -/
def ArgCells (env : Env) (b : Certificate.Body) (owner : Option ℕ) (q : ℕ) (a : Graph.Arg)
    (cells : List (ℕ × ℕ)) : Prop :=
  ∃ m ready columns, a = .node m ∧ env.ready owner (m - env.base.nodes) = some ready ∧
    cells = columns.map (·, env.frameRow owner q + ready) ∧
    (wholeColumns env b (m - env.base.nodes) = some columns ∨
      (wholeColumns env b (m - env.base.nodes) = none ∧
        ∃ (node read : Graph.Node) (v cc place : ℕ) (p : Certificate.Place),
          env.table.nodes[m - env.base.nodes]? = some node ∧ node.op = .prim "bit".toList ∧
          node.args = [.node v, .const cc] ∧ env.cx.consts[cc]? = some (.int place) ∧
          faceOf env b (v - env.base.nodes) = some p ∧
          env.table.nodes[v - env.base.nodes]? = some read ∧
          place < scalarBits read.ty ∧ place < p.count ∧ faceOf env b (m - env.base.nodes) = none ∧
          columns = [p.first + place]))

/-- The cells a publish `x.1` run in frame `x.2.2` of scope `x.2.1` makes public. -/
def EffectCells (env : Env) (b : Certificate.Body) (x : Graph.Effect × Option ℕ × ℕ)
    (cells : List (ℕ × ℕ)) : Prop :=
  ∃ parts, List.Forall₂ (ArgCells env b x.2.1 x.2.2) x.1.args parts ∧ cells = parts.flatten

/-- The public inputs of the main table in slot order, each with its node. -/
def publicInputs (env : Env) : List (ℕ × ℕ) :=
  (env.table.nodes.zipIdx.filterMap fun (node, k) =>
    match node.op, node.seed.kind with
    | .input slot, .«public» => some (slot, k)
    | _, _ => none).mergeSort fun a c => a.1 ≤ c.1

/-- The cells from which `slots` reads public input `k`. They are its whole columns on its row, or,
where a stream alone carries the input, the stream's whole columns on its row in the input's
iteration. -/
def InputCells (env : Env) (b : Certificate.Body) (k : ℕ) (cells : List (ℕ × ℕ)) : Prop :=
  (∃ columns, wholeColumns env b k = some columns ∧
    cells = columns.map (·, env.frameRow none 0 + env.row k)) ∨
  (wholeColumns env b k = none ∧ faceOf env b k = none ∧ ∃ s j l it columns,
    env.table.nodes.zipIdx.findSome? (fun (node, s) =>
      if node.op matches .stream && !env.table.tapes.any (·.1 == env.base.nodes + s) then
        (node.args.findIdx? (isNode (env.base.nodes + k))).map (s, ·)
      else none) = some (s, j) ∧
    (env.scopes[s]?).getD none = some l ∧ env.frames.at (some l) j = some it ∧
    wholeColumns env b s = some columns ∧ cells = columns.map (·, it.row + env.row s))

/-- What a held seat's publish, run in frame `q` of scope `owner`, may append: values whose limbs
are the values of the cells `slots` reads the publish from. -/
def Held.pubSpec (H : Held) : PublishSpec := fun owner q e X =>
  ∀ cells, EffectCells H.env H.env.body (e, owner, q) cells →
    X.toList.flatMap publicLimbs = H.cellValues cells

/-- A loop whose body appends to its list a part its element allows, accepted: its result is
its start, then one part per element, each allowed. -/
theorem forIn_parts {α β ε : Type} {f : α → List β → Except ε (ForInStep (List β))}
    {P : α → List β → Prop}
    (hf : ∀ a s r, f a s = .ok r → ∃ part, r = .yield (s ++ part) ∧ P a part) :
    ∀ (l : List α) (init res : List β), forIn l init f = .ok res →
      ∃ parts, List.Forall₂ P l parts ∧ res = init ++ parts.flatten
  | [], init, res, h => by
    simp only [List.forIn_nil, pure, Except.pure, Except.ok.injEq] at h
    subst h
    exact ⟨[], .nil, by simp⟩
  | a :: l, init, res, h => by
    rw [List.forIn_cons] at h
    obtain ⟨r, hr, h⟩ := bind_ok.mp h
    obtain ⟨part, rfl, hp⟩ := hf a init r hr
    simp only at h
    obtain ⟨parts, hparts, rfl⟩ := forIn_parts hf l _ res h
    exact ⟨part :: parts, .cons hp hparts, by simp⟩

/-- `slots` accepted: the public inputs' cells in slot order, then each publish's cells in the
order `walk` lists G's run making them. -/
theorem slots_split {env : Env} {b : Certificate.Body} {cells : List (ℕ × ℕ)}
    (h : slots env b = .ok cells) :
    ∃ (inParts : List (List (ℕ × ℕ))) (entries : List (Graph.Effect × Option ℕ × ℕ))
      (pubParts : List (List (ℕ × ℕ))),
      cells = inParts.flatten ++ pubParts.flatten ∧
      List.Forall₂ (fun x part => InputCells env b x.2 part) (publicInputs env) inParts ∧
      walk env (env.table.loops.length + 1) none 0 env.base.nodes
        (env.base.nodes + env.table.nodes.length) = .ok entries ∧
      List.Forall₂ (EffectCells env b) entries pubParts := by
  unfold slots at h
  simp only at h
  obtain ⟨r1, h1, h⟩ := bind_ok.mp h
  obtain ⟨published, hw, h⟩ := bind_ok.mp h
  obtain ⟨r2, h2, h⟩ := bind_ok.mp h
  simp only [pure, Except.pure, Except.ok.injEq] at h
  subst h
  obtain ⟨inParts, hin, hr1⟩ := forIn_parts (P := fun x part => InputCells env b x.2 part)
    (fun a s r hr => by
      split at hr
      · rename_i cs hcs
        simp only [pure, Except.pure, Except.ok.injEq] at hr
        exact ⟨_, hr.symm, .inl ⟨cs, hcs, rfl⟩⟩
      · rename_i hnone
        obtain ⟨⟨⟩, hfree, hr⟩ := bind_ok.mp hr
        rw [require_ok, Option.isNone_iff_eq_none] at hfree
        split at hr
        · rename_i s' j hfind
          split at hr
          · rename_i l hl
            split at hr
            · rename_i it hit
              split at hr
              · rename_i cs hcs
                simp only [pure, Except.pure, Except.ok.injEq] at hr
                exact ⟨_, hr.symm, .inr ⟨hnone, hfree, s', j, l, it, cs, hfind, hl, hit, hcs, rfl⟩⟩
              · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hr
            · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hr
          · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hr
        · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hr)
    (publicInputs env) [] r1 h1
  rw [List.nil_append] at hr1
  subst hr1
  have hthrow : ∀ {γ δ : Type} (e : Refusal) (k : γ → Except Refusal δ) (y : δ),
      ((throw e : Except Refusal γ) >>= k) ≠ .ok y := by
    intro γ δ e k y h
    cases h
  obtain ⟨pubParts, hpub, hr2⟩ := forIn_parts (P := EffectCells env b)
    (fun a s r hr => by
      obtain ⟨s', hs', hr⟩ := bind_ok.mp hr
      simp only [pure, Except.pure, Except.ok.injEq] at hr
      obtain ⟨parts, hparts, rfl⟩ := forIn_parts (P := ArgCells env b a.2.1 a.2.2)
        (fun x t r hr => by
          split at hr
          · rename_i m
            split at hr
            · rename_i ready hready
              split at hr
              · rename_i cs hcs
                simp only [pure, Except.pure, bind, Except.bind, Except.ok.injEq] at hr
                exact ⟨_, hr.symm, m, ready, cs, rfl, hready, rfl, .inl hcs⟩
              · rename_i hnone
                split at hr
                · rename_i node hnode
                  split at hr
                  · rename_i name v c hop hargs
                    split at hr
                    · rename_i place pf read hc hpf hread
                      split at hr
                      · rename_i hcond
                        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
                          Option.isNone_iff_eq_none] at hcond
                        obtain ⟨⟨⟨rfl, hpl⟩, hpc⟩, hface⟩ := hcond
                        simp only [pure, Except.pure, bind, Except.bind, Except.ok.injEq] at hr
                        exact ⟨_, hr.symm, m, ready, _, rfl, hready, rfl, .inr ⟨hnone, node, read,
                          v, c, place, pf, hnode, hop, hargs, hc, hpf, hread, hpl, hpc, hface, rfl⟩⟩
                      · exact absurd hr (hthrow _ _ _)
                    · exact absurd hr (hthrow _ _ _)
                  · exact absurd hr (hthrow _ _ _)
                · exact absurd hr (hthrow _ _ _)
            · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hr
          · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hr)
        a.1.args s s' hs'
      exact ⟨parts.flatten, hr.symm, parts, hparts, rfl⟩)
    published inParts.flatten r2 h2
  exact ⟨inParts, published, pubParts, hr2, hin, hw, hpub⟩

/-- `boundaries` accepted on the main table: `slots` is accepted, the program's count of public
inputs is the count of slots, and each public slot `i` is a boundary of the table on that slot's
cell. -/
theorem boundaries_slots {env : Env} {lv : Liveness} {t : Table} {o next : Certificate.Offsets}
    {declared : ℕ} {b : Certificate.Body} {opens : List ℕ}
    (h : boundaries env lv t o next declared b opens = .ok ()) (h0 : env.index = 0) :
    ∃ cells, slots env b = .ok cells ∧ declared = cells.length ∧
      ∀ i (hi : i < cells.length), ∃ bc ∈ t.boundaries, bc.target = .publicInput i ∧
        bc.col = o.columns + cells[i].1 ∧ bc.row = cells[i].2 := by
  unfold boundaries at h
  simp only at h
  obtain ⟨⟨⟩, -, h⟩ := bind_ok.mp h
  obtain ⟨⟨⟩, -, h⟩ := bind_ok.mp h
  simp only [h0, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true] at h
  obtain ⟨lits, hlits, h⟩ := bind_ok.mp h
  obtain ⟨cells, hcells, h⟩ := bind_ok.mp h
  obtain ⟨slot, hslot, h⟩ := bind_ok.mp h
  simp only [pure, Except.pure, Except.ok.injEq] at hslot
  subst hslot
  obtain ⟨⟨⟩, -, h⟩ := bind_ok.mp h
  obtain ⟨⟨⟩, -, h⟩ := bind_ok.mp h
  obtain ⟨⟨⟩, hpubs, h⟩ := bind_ok.mp h
  rw [require_ok, beq_iff_eq] at h hpubs
  refine ⟨cells, hcells, by simpa using h, fun i hi => ?_⟩
  have hmem : (i, o.columns + cells[i].1, cells[i].2) ∈ List.map (fun x => (x.2, x.1.1, x.1.2))
      (List.map (fun x => (o.columns + x.1, x.2)) cells).zipIdx :=
    List.mem_map.mpr ⟨((o.columns + cells[i].1, cells[i].2), i),
      List.mem_zipIdx_iff_getElem?.mpr (by simp [hi]), rfl⟩
  rw [← hpubs, List.mem_mergeSort, List.mem_filterMap] at hmem
  obtain ⟨bc, hbc, hbct⟩ := hmem
  split at hbct
  · rename_i j htarget
    simp only [Option.some.injEq, Prod.mk.injEq] at hbct
    obtain ⟨rfl, hcol, hrow⟩ := hbct
    exact ⟨bc, List.mem_of_mem_drop (List.mem_of_mem_take hbc), htarget, hcol, hrow⟩
  · cases hbct

/-- On traces Π satisfies under public inputs `pub`, the main table's seat on Π's main table reads
`pub` off the cells `slots` gives, in order, each on a row of the trace. -/
theorem Held.Seat.boundaries_pub {g : Graph} {π : Program} {c : Certificate} {hs : Heights}
    {pub : List GF256} {T : ℕ → ℕ → ℕ → GF256} (hsat : Sat π hs pub T) {i : ℕ} {H : Held}
    (hS : H.Seat g π c hs pub T 0 i) (h0 : H.env.index = 0) :
    ∃ cells, slots H.env H.env.body = .ok cells ∧ pub = H.cellValues cells ∧
      ∀ x ∈ cells, H.blk * H.h.block + x.2 < 2 ^ H.nv := by
  obtain ⟨next, opens, -, hbd⟩ := hS.declared
  obtain ⟨cells, hslots, hlen, hbc⟩ := boundaries_slots hbd h0
  have hf := hS.facts
  have hblk : H.blk = 0 := by
    have := hf.inside
    rw [hf.main h0] at this
    omega
  obtain ⟨hhold, -, -⟩ := table_holds hsat hS.hq
  rw [← hS.table, ← hS.trace, ← hS.vars] at hhold
  simp only [↓reduceIte] at hhold
  refine ⟨cells, hslots, ?_, fun x hx => ?_⟩
  · have hplen : pub.length = cells.length := hsat.1.2.1.trans hlen
    refine List.ext_getElem (by simp [Held.cellValues, hplen]) fun j hj1 hj2 => ?_
    obtain ⟨bc, hbcm, htgt, hcol, hrow⟩ := hbc j (by omega)
    have hb := (List.forall_iff_forall_mem.mp hhold.2.2.1 bc hbcm).2.2
    rw [htgt, hcol, hrow] at hb
    simp only [BoundaryTarget.resolve, List.getElem?_eq_getElem hj1, Option.some.injEq] at hb
    simp only [Held.cellValues, List.getElem_map, hblk, Nat.zero_mul, Nat.zero_add]
    exact hb
  · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
    obtain ⟨bc, hbcm, -, -, hrow⟩ := hbc j hj
    have hb := (List.forall_iff_forall_mem.mp hhold.2.2.1 bc hbcm).2.1
    rw [hblk, Nat.zero_mul, Nat.zero_add, ← hrow]
    exact hb

/-- A bit's face is the bit. -/
theorem face_ofBool (b : Bool) : face (Graph.Value.ofBool b) = bit b := by
  have hw : Coords.width GF256 = 256 := rfl
  have h0 : (Coords.ofNat 0 : GF256) = 0 :=
    Heka.toNat_injective (by rw [Coords.toNat_ofNat _ (by rw [hw]; norm_num), Coords.toNat_zero])
  have h1 : (Coords.ofNat 1 : GF256) = 1 :=
    Heka.toNat_injective (by rw [Coords.toNat_ofNat _ (by rw [hw]; norm_num), Heka.toNat_one])
  cases b <;> simp [face, Graph.Value.ofBool, Graph.Value.number, bit, h0, h1]

/-- A value's public limbs are its limbs as its type splits it. -/
theorem publicLimbs_eq {v : Graph.Value} {ty : Graph.Scalar} (hs : v.scalar = ty) :
    publicLimbs v = (List.range (limbs ty)).map fun j => Coords.ofNat (limbOf ty v.number j) := by
  subst hs
  cases v with
  | word w x => simp [publicLimbs, limbs, limbOf, Graph.Value.scalar, Graph.Value.number]
  | field t c =>
    cases t <;> simp [publicLimbs, limbs, limbOf, Graph.Value.scalar, Graph.Value.number,
      List.range_succ]

/-- Cells read whole as a value's face, each half of a two-limb type in a `B128`, are the value's
limbs. -/
theorem limbs_of_whole {ty : Graph.Scalar} {v : Graph.Value} (hs : v.scalar = ty) (hfit : Fits v)
    {xs : List GF256} (hlen : xs.length = limbs ty)
    (hb : limbs ty = 2 → ∀ x ∈ xs, ColumnType.b128.Contains x) (hw : wholeOf ty xs = face v) :
    xs = (List.range (limbs ty)).map fun j => Coords.ofNat (limbOf ty v.number j) := by
  have hwd : Coords.width GF256 = 256 := rfl
  have hv : v.number < 2 ^ scalarBits ty := width_of_scalar hs ▸ hfit.1
  unfold wholeOf at hw
  cases h2 : limbs ty == 2 with
  | true =>
    have hg := limbs_two h2
    have hl2 : limbs ty = 2 := by simpa using h2
    rw [hl2] at hlen
    match xs, hlen with
    | [lo, hi], _ =>
      have hlo := hb hl2 lo (by simp)
      have hhi := hb hl2 hi (by simp)
      have hl : Coords.toNat lo < 2 ^ 128 := hlo
      have hh : Coords.toNat hi < 2 ^ 128 := hhi
      simp only [h2, ↓reduceIte, List.getD_cons_zero, List.getD_cons_succ] at hw
      rw [whole_gf256 hlo hhi, face] at hw
      rw [hg] at hv
      have hv' : v.number < 2 ^ 256 := hv
      have hn := congrArg Coords.toNat hw
      rw [Coords.toNat_ofNat _ (by rw [hwd]; omega), Coords.toNat_ofNat _ (by rw [hwd]; omega)]
        at hn
      rw [hl2]
      simp only [List.range_succ, List.range_zero, List.nil_append, List.cons_append,
        List.map_cons, List.map_nil, limbOf, h2, ↓reduceIte, Nat.one_ne_zero, beq_iff_eq,
        List.cons.injEq, and_true]
      refine ⟨Heka.toNat_injective ?_, Heka.toNat_injective ?_⟩
      · rw [Coords.toNat_ofNat _ (by rw [hwd]; omega)]
        omega
      · rw [Coords.toNat_ofNat _ (by rw [hwd]; omega)]
        omega
  | false =>
    have hl1 : limbs ty = 1 := by
      unfold limbs at h2 ⊢
      split <;> simp_all
    rw [hl1] at hlen ⊢
    match xs, hlen with
    | [x], _ =>
      simp only [h2, Bool.false_eq_true, ↓reduceIte, List.getD_cons_zero] at hw
      simp [hw, face, limbOf, h2]

/-- A row a live node is read on lies on the trace, in the held block. -/
theorem Held.read_lt {H : Held} (hf : H.Facts) {k p row : ℕ} (hl : isLive H.lv.live k p = true)
    (hrec : (k, p, row) ∈ H.lv.reads.toList) (hk : k < H.env.table.nodes.length) :
    H.blk * H.h.block + row < 2 ^ H.nv := by
  have hown := H.row_lt hf hl
  have hmul := Nat.mul_le_mul_right H.h.block (show H.blk + 1 ≤ H.h.blocks from hf.inside)
  rw [Nat.add_mul, Nat.one_mul] at hmul
  have := hf.fit
  unfold Held.row at hown
  obtain ⟨hface, hnone⟩ := copies_read hf.copiesOk hrec
  by_cases hfc : ∃ p ∈ H.env.body.faces, p.index - H.env.base.nodes = k
  · obtain ⟨hle, hcar⟩ := hface hfc hk
    rcases Nat.lt_or_eq_of_le hle with hlt | heq
    · obtain ⟨last, gate, hlast, hc, -⟩ := hcar hlt
      have := (carried_rows hc).1
      omega
    · omega
  · have := hnone fun p hp h => hfc ⟨p, hp, h⟩
    omega

/-- A value that a committed node's faces hold on a row reads off the node's whole columns there as
its limbs, as the public vector binds them. -/
theorem Held.whole_limbs {H : Held} (hf : H.Facts) {k : ℕ} {columns : List ℕ}
    (hw : wholeColumns H.env H.env.body k = some columns) {R : ℕ} (hR : R < 2 ^ H.nv)
    {v : Graph.Value} (hold : Hold (H.view R) (H.faces.getD k default) v) (hfit : Fits v)
    (hs : v.scalar = ((H.env.table.nodes[k]?).map (·.ty)).getD (.int 0)) :
    publicLimbs v = columns.map fun c => H.t.virtualTrace H.P (H.o.columns + c) R := by
  unfold wholeColumns at hw
  cases hfo : faceOf H.env H.env.body k with
  | none => simp [hfo] at hw
  | some p =>
    cases hnode : H.env.table.nodes[k]? with
    | none => simp [hfo, hnode] at hw
    | some node =>
      obtain ⟨hk, rfl⟩ := List.getElem?_eq_some_iff.mp hnode
      have hp : p ∈ H.env.body.faces := List.mem_of_find?_eq_some hfo
      have hpidx : p.index = H.env.base.nodes + k := by simpa using List.find?_some hfo
      rw [hnode, Option.map_some, Option.getD_some] at hs
      rw [faces_committed hf.pass hf.facesOk hk hp hpidx hfo, Held.view_through] at hold
      have hcx : H.env.cx.nodes[p.index]? = some H.env.table.nodes[k] := by
        have := context_nodes hf.tableAt hk
        rw [← hf.context, ← hf.baseOf] at this
        rw [hpidx]
        exact this
      obtain ⟨-, hword⟩ := face_layout hf.claimsOk hp
      rw [hcx, Option.map_some, Option.getD_some] at hword
      obtain ⟨nf, hnf, -, hcount⟩ := facesHold_face hf.facesOk hp
      rw [hpidx, Nat.add_sub_cancel_left, hnode, Option.some.injEq] at hnf
      subst hnf
      simp only [hfo, hnode, Option.bind_eq_bind, Option.bind_some] at hw
      have hcs : (∃ w, p.word = some w ∧
            columns = (List.range (limbs H.env.table.nodes[k].ty)).map (w + ·)) ∨
          (p.word = none ∧ p.count = 1 ∧ columns = [p.first]) := by
        cases hpw : p.word with
        | some w =>
          simp only [hpw] at hw
          exact .inl ⟨w, rfl, (Option.some.inj hw).symm⟩
        | none =>
          simp only [hpw] at hw
          by_cases h1 : p.count = 1
          · simp only [h1, beq_self_eq_true, ↓reduceIte] at hw
            exact .inr ⟨rfl, h1, (Option.some.inj hw).symm⟩
          · simp [h1] at hw
      have hwhole := hold_keyed hold hs hfit hcs
      have hone : p.word = none → limbs H.env.table.nodes[k].ty ≠ 2 := by
        intro hpw h2
        rcases hcs with ⟨w, hw', -⟩ | ⟨-, h1, -⟩
        · rw [hpw] at hw'
          cases hw'
        · have hg := limbs_two (by simpa using h2)
          rw [h1, hg] at hcount
          simp [scalarBits, towerBits] at hcount
      rw [publicLimbs_eq hs]
      refine (limbs_of_whole hs hfit ?_ ?_ hwhole).symm
      · rcases hcs with ⟨w, -, rfl⟩ | ⟨hpw, -, rfl⟩
        · simp
        · have h1 : limbs H.env.table.nodes[k].ty = 1 := by
            have := hone hpw
            unfold limbs at this ⊢
            split <;> simp_all
          simp [h1]
      · intro h2 x hx
        rcases hcs with ⟨w, hpw, rfl⟩ | ⟨hpw, -, -⟩
        · simp only [List.map_map, List.mem_map, List.mem_range, Function.comp] at hx
          obtain ⟨j, hj, rfl⟩ := hx
          obtain ⟨cty, hcty, hacc⟩ := hword w hpw j hj
          have hg := limbs_two (by simpa using h2)
          rw [hg] at hacc
          simp only [wordFit, Fit.accepts, level, beq_iff_eq] at hacc
          subst hacc
          exact cell_contains hf.trace hf.expander hf.layout hcty hR
        · exact absurd h2 (hone hpw)

/-- A publish whose values are each good where their node is read live, and held on the row where
the publish reads them, appends limbs that are the values of the cells `slots` reads it from. -/
theorem Held.pubSpec_holds {H : Held} (hf : H.Facts) {tape : List (Option Graph.Value)}
    {sc : Option ℕ} {q : ℕ} {e : Graph.Effect} {vs : List Graph.Value}
    (hrel : List.Forall₂ (fun a v => ∃ m rd p, a = .node m ∧
        H.env.ready sc (m - H.env.base.nodes) = some rd ∧
        isLive H.lv.live (m - H.env.base.nodes) p = true ∧
        (m - H.env.base.nodes, p, H.env.frameRow sc q + rd) ∈ H.lv.reads.toList ∧
        H.good tape (m - H.env.base.nodes) p v ∧
        Hold (H.view (H.blk * H.h.block + (H.env.frameRow sc q + rd)))
          (H.faces.getD (m - H.env.base.nodes) default) v ∧
        v.scalar = ((H.env.table.nodes[m - H.env.base.nodes]?).map (·.ty)).getD (.int 0))
      e.args vs) :
    H.pubSpec sc q e vs.toArray := by
  intro cells hcells
  obtain ⟨parts, hparts, rfl⟩ := hcells
  show List.flatMap publicLimbs vs = _
  have harg : ∀ a v part, (∃ m rd p, a = .node m ∧
      H.env.ready sc (m - H.env.base.nodes) = some rd ∧
      isLive H.lv.live (m - H.env.base.nodes) p = true ∧
      (m - H.env.base.nodes, p, H.env.frameRow sc q + rd) ∈ H.lv.reads.toList ∧
      H.good tape (m - H.env.base.nodes) p v ∧
      Hold (H.view (H.blk * H.h.block + (H.env.frameRow sc q + rd)))
        (H.faces.getD (m - H.env.base.nodes) default) v ∧
      v.scalar = ((H.env.table.nodes[m - H.env.base.nodes]?).map (·.ty)).getD (.int 0)) →
      ArgCells H.env H.env.body sc q a part → publicLimbs v = H.cellValues part := by
    intro a v part ⟨m, rd, p, ha, hrd, hlive, hrec, hgood, hhold, hs⟩
      ⟨m', ready, columns, ha', hready, hpart, hcase⟩
    subst ha
    injection ha' with hmm
    subst hmm
    rw [hrd, Option.some.injEq] at hready
    subst hready hpart
    simp only [Held.cellValues, List.map_map]
    rcases hcase with hw | ⟨-, node, read, s, cc, place, pf, hnode, hop, hargs, hcc, hfo, -, -,
      hpc, hnoface, rfl⟩
    · have hk : m - H.env.base.nodes < H.env.table.nodes.length := by
        unfold wholeColumns at hw
        cases hnode : H.env.table.nodes[m - H.env.base.nodes]? with
        | none => simp [hnode] at hw
        | some _ => exact (List.getElem?_eq_some_iff.mp hnode).1
      exact Held.whole_limbs hf hw (Held.read_lt hf hlive hrec hk) hhold hgood.1 hs
    · obtain ⟨bv, rfl, hcell⟩ := hgood.2.2.2.2.2 s cc place pf (by rw [hnode]; simp [hop])
        (by rw [hnode]; simp [hargs]) hcc hfo hpc
      have hnone : ∀ p ∈ H.env.body.faces, p.index - H.env.base.nodes ≠ m - H.env.base.nodes := by
        intro p' hp' heq
        have hlo := (hf.range p' hp').1
        have hfind := List.find?_eq_none.mp hnoface p' hp'
        simp only [beq_iff_eq] at hfind
        exact hfind (by omega)
      have hrow := (copies_read hf.copiesOk hrec).2 hnone
      have hR : H.blk * H.h.block + (H.env.frameRow sc q + rd) =
          H.row (m - H.env.base.nodes) p := by
        unfold Held.row
        rw [hrow]
      simp only [List.map_cons, List.map_nil, Function.comp, hR, hcell]
      show [face (Graph.Value.ofBool bv)] = [bit bv]
      rw [face_ofBool]
  generalize e.args = as at hrel hparts
  induction hrel generalizing parts with
  | nil =>
    cases hparts
    rfl
  | cons hav _ ih =>
    cases hparts with
    | cons hac t =>
      rw [List.flatMap_cons, List.flatten_cons, ih _ t, harg _ _ _ hav hac]
      simp [Held.cellValues]

theorem foldlM_mono {α σ ε : Type} {f g : σ → α → Except ε σ}
    (h : ∀ s a s', f s a = .ok s' → g s a = .ok s') :
    ∀ (l : List α) (init res : σ), l.foldlM f init = .ok res → l.foldlM g init = .ok res
  | [], init, res, hl => hl
  | a :: l, init, res, hl => by
    rw [List.foldlM_cons] at hl ⊢
    obtain ⟨s, hs, hl⟩ := bind_ok.mp hl
    rw [h init a s hs]
    exact foldlM_mono h l s res hl

/-- Where `walk` lists at some fuel, it lists the same at every larger fuel. -/
theorem walk_mono (env : Env) :
    ∀ (F F' : ℕ) (owner : Option ℕ) (q lo hi : ℕ) (ws : List Walk), F ≤ F' →
      walk env F owner q lo hi = .ok ws → walk env F' owner q lo hi = .ok ws
  | 0, _, _, _, _, _, _, _, h => by simp [walk, throw, throwThe, MonadExceptOf.throw] at h
  | F + 1, F' + 1, owner, q, lo, hi, ws, hle, h => by
    have ih := walk_mono env F F'
    have hloop : ∀ (l n : ℕ) (L : Graph.Loop) (out : List Walk),
        loopWalk env F q l L n = .ok out → loopWalk env F' q l L n = .ok out := by
      intro l n L out hl
      unfold loopWalk at hl ⊢
      split at hl
      · refine foldlM_mono (fun s p s' hs => ?_) _ _ _ hl
        cases hw : walk env F (some l) p n (n + L.nodes.2) with
        | error e => rw [hw] at hs; cases hs
        | ok w =>
          rw [hw] at hs
          rw [ih _ _ _ _ _ (by omega) hw]
          exact hs
      · exact hl
    have hstep : ∀ x n x', walkStep env F owner q x n = .ok x' →
        walkStep env F' owner q x n = .ok x' := by
      intro x n x' hx
      unfold walkStep at hx ⊢
      obtain ⟨out, hd, hx⟩ := bind_ok.mp hx
      rw [hd]
      simp only [bind, Except.bind] at hx ⊢
      split at hx
      · rename_i hlt
        simp only [hlt, ↓reduceIte]
        exact hx
      · rename_i hlt
        simp only [hlt, ↓reduceIte]
        obtain ⟨out', hh, hx⟩ := bind_ok.mp hx
        rw [foldlM_mono (fun s y s' hs => ?_) _ _ _ hh]
        · exact hx
        · cases hw : loopWalk env F q y.2 y.1 n with
          | error e => rw [hw] at hs; cases hs
          | ok w =>
            rw [hw] at hs
            rw [hloop _ _ _ _ hw]
            exact hs
    rw [walk_eq] at h ⊢
    obtain ⟨x, hx, hd⟩ := bind_ok.mp h
    rw [foldlM_mono (fun s n s' hs => hstep s n s' hs) _ _ _ hx]
    exact hd
  | F + 1, 0, _, _, _, _, _, hle, _ => absurd hle (by omega)

end Heka.Sound
