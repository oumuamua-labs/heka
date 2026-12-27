-- SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
-- SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
-- SPDX-License-Identifier: MIT OR Apache-2.0

module

public import Heka.Sound.Held.Columns

/-!
# Streams and inputs on a held seat

An input and a stream take their values from outside the table's own nodes, and their steps
need those values to be the ones the trace holds. G's run reads an input off the tape. It
reads a stream either off the tape at its iteration's slot, or as the element its iteration's
index names. The tape is one the trace holds (`TapeHeld`). C ties a stream of elements it
commits to its element by the tie roots `demandedClasses` requires, gated on at the stream's
row (`control_tie`, `tied_hold`). The one exception is an element that is an input C commits
nowhere, and there the stream's faces hold the input's value on the tape. These facts give
a stream its step (`computes_stream`), and an input its tape slot's value (`computes_input`).
-/

@[expose] public section

namespace Heka.Sound

open Statement Hekate Heka.Check

variable {cutBound : ℕ}

variable {ast : ConstraintAst GF256}

/-- A stream's reads accepted live in a frame: the frame stands in a loop, and a tape stream's
slot there lies on its tape, an element stream's element there exists and is read on the stream's
own row. -/
theorem stepReads_stream {env : Env} {k p : ℕ} (hk : k < env.table.nodes.length)
    (hop : env.table.nodes[k].op = .stream) {it : Iteration}
    (hit : env.frames.at ((env.scopes[k]?).getD none) p = some it) {rs : List Read}
    (h : env.stepReads k p = .ok rs) :
    ∃ l, it.inside.head? = some (l, it.index) ∧
      ((∃ m tp, env.table.tapes.find? (·.1 == env.base.nodes + k) = some (m, tp) ∧
          tp.first ≤ it.index ∧ it.index < tp.first + tp.count ∧
          0 ≤ (tp.base : ℤ) + tp.stride * ((it.index : ℤ) - tp.first)) ∨
        (env.table.tapes.find? (·.1 == env.base.nodes + k) = none ∧ ∃ a,
          env.table.nodes[k].args[it.index]? = some a ∧
          rs = [⟨(env.scopes[k]?).getD none, p, it.row + env.row k, a⟩])) := by
  unfold Env.stepReads at h
  simp only [List.getElem?_eq_getElem hk, hit, hop] at h
  obtain ⟨⟨⟩, hin, h⟩ := bind_ok.mp h
  rw [require_ok] at hin
  obtain ⟨⟨l, c⟩, hhead⟩ := Option.isSome_iff_exists.mp hin
  have hidx : it.index = c := by simp [Iteration.index, hhead]
  refine ⟨l, by rw [hhead, hidx], ?_⟩
  split at h
  · rename_i m tp htp
    obtain ⟨⟨⟩, hreq, -⟩ := bind_ok.mp h
    rw [require_ok] at hreq
    simp only [decide_eq_true_eq] at hreq
    exact .inl ⟨m, tp, htp, hreq⟩
  · rename_i htp
    split at h
    · rename_i a ha
      simp only [pure, Except.pure, Except.ok.injEq] at h
      exact .inr ⟨htp, a, ha, h.symm⟩
    · cases h

/-- Where `demandedClasses` accepts, for a committed stream of elements live by classes in
a frame where it runs, its element there is an input C commits nowhere, or a tie holds it. -/
theorem demandedClasses_stream {env : Env} {fixed : List FixedRead}
    (hcx : env.cx = Context.of env.cx.graph)
    (hp : passClasses env.cx env.index env.table env.base env.body fixed cutBound = .ok env.lcs)
    (hlen : env.body.loops.length = env.table.loops.length)
    (henv : env = Env.of env.cx env.index env.table env.base env.body env.lcs)
    {cl : ClassLiveness} {entries : Array (Option Lowered)}
    (h : demandedClasses env cl entries = .ok ()) {s : ℕ} (hs : s < env.table.nodes.length)
    (hop : env.table.nodes[s].op = .stream)
    (hnt : env.table.tapes.find? (·.1 == env.base.nodes + s) = none)
    (hcom : (env.body.faces.find? (·.index == env.base.nodes + s)).isSome = true)
    {l : ℕ} (hsc : (env.scopes[s]?).getD none = some l) {q : ℕ} {it : Iteration}
    (hit : env.frames.at (some l) q = some it) (hrun : env.runs s q = true)
    (hlive : cl.Live env s q) :
    (∃ a slot, env.table.nodes[s].args[it.index]? = some (.node a) ∧
      (env.table.nodes[a - env.base.nodes]?).map (·.op) = some (.input slot) ∧
      env.body.faces.find? (·.index == a) = none) ∨
    env.body.roots.any (fun r => r.kind == .tie &&
      r.demand == .element (env.base.nodes + s) it.index) = true := by
  have hsize := (passClasses_at hp hlen).1
  obtain ⟨c, D, y, hD, hy, hyD, hkc⟩ := hlive
  rw [hsc] at hD hy
  have hl : l < env.lcs.size := by
    by_contra hge
    simp [frameBoxes, Array.getElem?_eq_none_iff.mpr (show env.lcs.size ≤ l by omega)] at hD
  have hsc' : scope env.table (env.base.nodes + s) = some l := by
    have := scopes_of (cx := env.cx) (index := env.index) (b := env.body) (lcs := env.lcs)
      (base := env.base) hs
    rw [← henv] at this
    rw [← this]
    exact hsc
  have hrun' := hrun
  unfold Env.runs at hrun'
  rw [hsc, hit] at hrun'
  rw [at_eq, hy, Option.map_some, Option.some.injEq] at hit
  subst hit
  obtain ⟨C, hC, hm, rfl⟩ := frameBoxes_mem hl _ (List.mem_of_getElem? hD)
  have hra := runsAt_class hcx hp hlen hs hsc' hl hC hm hyD
    (first_mem (classes_cut hp hlen hl C hC))
  rw [← henv] at hra
  dsimp only at hrun'
  rw [hra] at hrun'
  unfold demandedClasses at h
  simp only at h
  obtain ⟨⟨⟩, -, h⟩ := bind_ok.mp h
  obtain ⟨⟨⟩, -, h⟩ := bind_ok.mp h
  obtain ⟨⟨⟩, -, h⟩ := bind_ok.mp h
  obtain ⟨⟨⟩, -, h⟩ := bind_ok.mp h
  obtain ⟨⟨⟩, h, -⟩ := bind_ok.mp h
  have hx := forIn_each (fun a st st' heq => by
      generalize a.1.op = op at heq
      cases op
      case stream =>
        rcases ite_eq_iff.mp heq with ⟨-, heq⟩ | ⟨-, heq⟩
        · generalize (env.scopes[a.2]?).getD none = sc at heq
          cases sc with
          | some l =>
            obtain ⟨⟨⟩, -, heq⟩ := bind_ok.mp heq
            simp [pure, Except.pure] at heq
          | none => simp [throw, throwThe, MonadExceptOf.throw] at heq
        · simp [pure, Except.pure] at heq
      all_goals simp [pure, Except.pure] at heq) h (env.table.nodes[s], s)
    (List.mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem hs))
  have hany : env.table.tapes.any (fun x => x.1 == env.base.nodes + s) = false := by
    rw [List.any_eq_false]
    intro x hx' hxe
    have := List.find?_eq_none.mp hnt x hx'
    exact this hxe
  simp only [Env.faceAt_eq, hop, hany, hcom, hsc, Bool.not_false, Bool.and_true, ↓reduceIte] at hx
  obtain ⟨⟨⟩, hx, -⟩ := bind_ok.mp hx
  have hw := forIn_each (by yields) hx (C.box, c) (List.mem_zipIdx_iff_getElem?.mpr hD)
  simp only [hrun', hkc, Bool.and_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hw
  obtain ⟨⟨⟩, hw, -⟩ := bind_ok.mp hw
  have hy' := forIn_each (by yields) hw y hyD
  simp only [env.args_at hs, List.getElem?_toArray] at hy'
  by_cases ht : env.body.roots.any (fun r => r.kind == .tie &&
      r.demand == .element (env.base.nodes + s)
        (passFrame env.lcs env.table.loops.length (some l) y).index) = true
  · exact .inr ht
  · left
    rcases ite_eq_iff.mp hy' with ⟨-, hy'⟩ | ⟨hal, -⟩
    · obtain ⟨⟨⟩, hreq, -⟩ := bind_ok.mp hy'
      rw [require_ok, rootsSet_any] at hreq
      exact absurd hreq ht
    · simp only [Bool.not_eq_true', Bool.not_eq_false] at hal
      cases ha : env.table.nodes[s].args[(passFrame env.lcs env.table.loops.length
          (some l) y).index]? with
      | none => simp [ha] at hal
      | some arg =>
        cases arg with
        | const c => simp [ha] at hal
        | node a =>
          simp only [ha, Bool.and_eq_true, Env.nodes_getElem?] at hal
          obtain ⟨hinput, hfree⟩ := hal
          cases hn : env.table.nodes[a - env.base.nodes]? with
          | none => simp [hn] at hinput
          | some nd =>
            rw [hn] at hinput
            simp only [Option.map_some, Option.getD_some] at hinput
            generalize hnop : nd.op = op at hinput
            cases op with
            | input slot => exact ⟨a, slot, rfl, by simp [hn, hnop], by simpa using hfree⟩
            | _ => simp at hinput

/-- The template of a group of tie roots: the stream's placed word against its element's word,
under the group's gate. -/
theorem tie_template {env : Env} {o : Certificate.Offsets} {faces : Array Faces}
    {entries : Array (Option Lowered)} {r : Certificate.Roots} {m k : ℕ}
    (hk : r.kind = .tie) (hd : r.demand = .element m k) {wants : List (List Poly)}
    (h : groupTemplates env o faces entries r = .ok wants) :
    ∃ a p w ws, (env.table.nodes[m - env.base.nodes]?).bind (·.args[k]?) = some a ∧
      env.body.faces.find? (·.index == m) = some p ∧ argWord env faces a = .ok w ∧
      wants = [ws] ∧
      gatedBy env o r.gate
        [(placed o p (((env.table.nodes[m - env.base.nodes]?).map (·.ty)).getD (.int 0))
            false).wordOf + w] = .ok ws := by
  unfold groupTemplates at h
  simp only [hk, hd, Env.faceAt_eq, Env.nodes_getElem?, Env.args_getElem?, Option.bind_map,
    Function.comp_def, List.getElem?_toArray] at h
  split at h
  · rename_i a ha
    cases hfind : List.find? (fun x => x.index == m) env.body.faces with
    | none =>
      rw [hfind] at h
      cases h
    | some p =>
      rw [hfind] at h
      simp only [pure, Except.pure, bind, Except.bind] at h
      split at h
      · cases h
      · rename_i w hw
        split at h
        · cases h
        · rename_i ws hws
          simp only [Except.ok.injEq] at h
          exact ⟨a, p, w, ws, ha, rfl, hw, h.symm, hws⟩
  · cases h

/-- A tie group is needed on its stream's row in every frame of the element's iteration the
stream runs in. -/
theorem needed_tie {env : Env} {r : Certificate.Roots} (hkind : r.kind = .tie) {s k : ℕ}
    (hd : r.demand = .element (env.base.nodes + s) k) {rows : List ℕ}
    (hn : needed env env.body r = .ok rows) {l : ℕ} (hsc : (env.scopes[s]?).getD none = some l)
    {q : ℕ} {it : Iteration} (hit : env.frames.at (some l) q = some it) (hidx : it.index = k)
    (hrun : env.runs s q = true) :
    env.frameRow (some l) q + env.row s ∈ rows := by
  obtain ⟨scope, at_, hin, hall⟩ := needed_mem hn
  have hin' : some l = scope ∧ (fun it =>
      (pure (if it.index == k && env.runsAt s it then some (env.row s) else none) :
        Except Refusal (Option ℕ))) = at_ := by
    unfold neededIn at hin
    simpa [hkind, hd, hsc, pure, Except.pure, Env.row] using hin
  obtain ⟨rfl, rfl⟩ := hin'
  unfold Env.runs at hrun
  rw [hsc, hit] at hrun
  obtain ⟨o, ho, hmem⟩ := hall it (List.mem_of_getElem? (list_of_at hit))
  simp only [hidx, beq_self_eq_true, hrun, Bool.and_self, ↓reduceIte, pure, Except.pure,
    Except.ok.injEq] at ho
  have := hmem _ ho.symm
  simpa [Env.frameRow, hit] using this

/-- A committed stream on a row its tie roots' gate sets: its placement holds the value its
element's word holds there, where the placement holds some value of the value's type there. -/
theorem tied_hold {env : Env} {o : Certificate.Offsets} {faces : Array Faces}
    {entries : Array (Option Lowered)} {VT : ℕ → ℕ → GF256} {height : ℕ}
    (hgroups : ∀ r ∈ env.body.roots, (∀ m, r.kind = .entry → r.demand = .node m → False) →
      ∃ wants, groupTemplates env o faces entries r = .ok wants ∧ ∃ w ∈ wants,
        (∀ p ∈ w, Proper p.terms) ∧
          ∀ row, row < height → ∀ p ∈ w, eval (rowView ast VT height row) p = 0)
    {r : Certificate.Roots} (hr : r ∈ env.body.roots) (hkind : r.kind = .tie) {m k : ℕ}
    (hd : r.demand = .element m k) {R : ℕ} (hR : R < height)
    (hon : ∀ s c, r.gate = .bit s → Check.control env o s = .ok c →
      eval (rowView ast VT height R) c ≠ 0)
    {p : Certificate.Place} (hfind : env.body.faces.find? (·.index == m) = some p)
    (hcount : p.count ≤ 256) {out : Graph.Value} (hout : Fits out)
    (hword : ∀ a w, (env.table.nodes[m - env.base.nodes]?).bind (·.args[k]?) = some a →
      argWord env faces a = .ok w → eval (rowView ast VT height R) w = face out ∧ Proper w.terms)
    (hsome : ∃ val : Graph.Value, val.scalar = out.scalar ∧ Fits val ∧
      Hold (rowView ast VT height R)
        (placed o p (((env.table.nodes[m - env.base.nodes]?).map (·.ty)).getD (.int 0)) false)
        val) :
    Hold (rowView ast VT height R)
      (placed o p (((env.table.nodes[m - env.base.nodes]?).map (·.ty)).getD (.int 0)) false)
      out := by
  obtain ⟨wants, hwants, w', hw', -, hvan⟩ :=
    hgroups r hr (fun m' hk' _ => by rw [hkind] at hk'; cases hk')
  obtain ⟨a, p', w, ws, ha, hfind', hw, rfl, hgated⟩ := tie_template hkind hd hwants
  rw [hfind, Option.some.injEq] at hfind'
  subst hfind'
  rw [List.mem_singleton] at hw'
  subst hw'
  obtain ⟨ew, pw⟩ := hword a w ha hw
  obtain ⟨ea, pa⟩ := add_eval (rowView ast VT height R) (placed_proper o p _ false hcount) pw
  have hx := gated_vanish hgated pa (hvan R hR) hon
  rw [ea] at hx
  obtain ⟨val, hs, hfit, hhold⟩ := hsome
  refine committed_hold _ hhold hfit hout hs fun _ => ?_
  rw [← ew]
  exact CharTwo.add_eq_zero.mp hx

/-- `types` accepted, for a stream of elements: each element reads as the stream's type. -/
theorem types_stream {g : Graph} (h : types g = .ok ()) {i : ℕ} {t : Graph.Table}
    (ht : g.tables[i]? = some t) {k : ℕ} (hk : k < t.nodes.length)
    (hop : t.nodes[k].op = .stream)
    (hnt : t.tapes.find? (·.1 == (base g i).nodes + k) = none) :
    ∀ a ∈ t.nodes[k].args, readsAs (Context.of g) t.nodes[k].ty a = true := by
  unfold types at h
  simp only at h
  obtain ⟨⟨⟩, -, h⟩ := bind_ok.mp h
  obtain ⟨⟨⟩, -, h⟩ := bind_ok.mp h
  obtain ⟨⟨⟩, hloop, -⟩ := bind_ok.mp h
  have hx := forIn_each (by yields) hloop (t, i) (List.mem_zipIdx_iff_getElem?.mpr ht)
  simp only at hx
  obtain ⟨⟨⟩, -, hx⟩ := bind_ok.mp hx
  obtain ⟨⟨⟩, -, hx⟩ := bind_ok.mp hx
  obtain ⟨⟨⟩, hnodes, -⟩ := bind_ok.mp hx
  have hy := forIn_each (by yields) hnodes (t.nodes[k], k)
    (List.mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem hk))
  simp only at hy
  obtain ⟨⟨⟩, -, hy⟩ := bind_ok.mp hy
  obtain ⟨⟨⟩, -, hy⟩ := bind_ok.mp hy
  obtain ⟨⟨⟩, -, hy⟩ := bind_ok.mp hy
  obtain ⟨⟨⟩, -, hy⟩ := bind_ok.mp hy
  rw [hop] at hy
  have hany : t.tapes.any (·.1 == (base g i).nodes + k) = false := by
    rw [List.any_eq_false]
    intro x hx' hxe
    exact List.find?_eq_none.mp hnt x hx' hxe
  simp only [hany, Bool.not_false, ↓reduceIte] at hy
  obtain ⟨⟨⟩, hreq, -⟩ := bind_ok.mp hy
  rw [require_ok] at hreq
  exact fun a ha => List.all_eq_true.mp hreq a ha

namespace Held

variable {H : Held}

/-- On a stream's row in a frame of the element's iteration it runs in, the control bit of each
tie group of the element is set. -/
theorem control_tie (hf : H.Facts) {r : Certificate.Roots} (hr : r ∈ H.env.body.roots)
    (hkind : r.kind = .tie) {s k : ℕ} (hd : r.demand = .element (H.env.base.nodes + s) k)
    {l : ℕ} (hsc : (H.env.scopes[s]?).getD none = some l) {q : ℕ} {it : Iteration}
    (hit : H.env.frames.at (some l) q = some it) (hidx : it.index = k)
    (hrun : H.env.runs s q = true) (hR : H.row s q < 2 ^ H.nv) {sel : ℕ} {c : Poly}
    (hs : r.gate = .bit sel) (hc : Check.control H.env H.o sel = .ok c) :
    eval (H.view (H.row s q)) c = 1 := by
  obtain ⟨s', control, shape, rows, hfind, hpin, hrows, hall⟩ :=
    hf.gatedOk.groups r hr (by rw [hkind]; decide) _ hs
  have hmem := needed_tie hkind hd hrows hsc hit hidx hrun
  have hne := (hall _ hmem).2 H.blk hf.inside
  obtain ⟨s'', col, hfind', rfl⟩ := control_column hc
  rw [hfind, Option.some.injEq, Prod.mk.injEq] at hfind'
  obtain ⟨-, rfl⟩ := hfind'
  obtain ⟨e, -⟩ := eval_column (ast := H.t.ast) (H.t.virtualTrace H.P) (2 ^ H.nv) (H.row s q)
    H.o control
  show eval (rowView _ _ _ _) _ = 1
  rw [e]
  have hpinned := pinned_value hf.trace.2.2.2 hf.shapes hpin hR H.n
  have hbit := cell_contains hf.trace hf.expander hf.layout
    (gate_layout hf.claimsOk (List.mem_of_find?_eq_some hfind)) hR
  rw [Nat.add_zero] at hbit
  rcases bit_of_contains hbit with h0 | h1
  · exfalso
    apply hne
    have hrow : H.row s q = H.blk * H.h.block + (H.env.frameRow (some l) q + H.env.row s) := by
      simp [row, hsc]
    show FixedShape.valueAtRow _ H.n shape = 0
    rw [← hrow, ← hpinned, h0]
  · exact h1

/-- The tape a run of the seat's table reads, held by the trace. Every value on the tape fits, and
each slot holds what its readers need:

- a slot a live input reads holds a value of the input's type that the input's faces hold on its
  row;
- where C commits that input nowhere, each live stream row that reads the input as an element
  holds the slot's value too;
- a slot a live stream reads off its tape holds a value of the stream's type that the stream's
  faces hold on its row;
- the slot of an input at which a state of the `:pair` answer starts holds a value that the
  state's faces hold on its run's opening row, where the state is live. -/
def TapeHeld (tape : List (Option Graph.Value)) : Prop :=
  (∀ k node q slot, H.env.table.nodes[k]? = some node → node.op = .input slot →
    H.cl.Live H.env k q → ∃ v, (tape[slot]?).join = some v ∧ v.scalar = node.ty ∧
      Fits v ∧ Hold (H.view (H.row k q)) (H.faces.getD k default) v) ∧
  (∀ s q it a slot v, (H.env.table.nodes[s]?).map (·.op) = some .stream →
    H.env.table.tapes.find? (·.1 == H.env.base.nodes + s) = none →
    H.env.frames.at ((H.env.scopes[s]?).getD none) q = some it →
    H.cl.Live H.env s q →
    (H.env.table.nodes[s]?).bind (·.args[it.index]?) = some (.node a) →
    (H.env.table.nodes[a - H.env.base.nodes]?).map (·.op) = some (.input slot) →
    H.env.body.faces.find? (·.index == a) = none →
    (tape[slot]?).join = some v → Hold (H.view (H.row s q)) (H.faces.getD s default) v) ∧
  (∀ s node q it m tp, H.env.table.nodes[s]? = some node → node.op = .stream →
    H.env.table.tapes.find? (·.1 == H.env.base.nodes + s) = some (m, tp) →
    H.env.frames.at ((H.env.scopes[s]?).getD none) q = some it →
    H.cl.Live H.env s q → tp.first ≤ it.index → it.index < tp.first + tp.count →
    0 ≤ (tp.base : ℤ) + tp.stride * ((it.index : ℤ) - tp.first) →
    ∃ v, (tape[((tp.base : ℤ) + tp.stride * ((it.index : ℤ) - tp.first)).toNat]?).join =
        some v ∧ v.scalar = node.ty ∧ Fits v ∧
      Hold (H.view (H.row s q)) (H.faces.getD s default) v) ∧
  (∀ opens, pairOpened H.env = .ok opens → ∀ k a slot v, H.env.base.nodes + k ∈ opens →
    (∃ L ∈ H.env.table.loops, ∃ st ∈ L.states,
      st.node = H.env.base.nodes + k ∧ st.start = .node a) →
    (H.env.table.nodes[a - H.env.base.nodes]?).map (·.op) = some (.input slot) →
    (tape[slot]?).join = some v → H.cl.Live H.env k 0 →
    Hold (H.view (H.row k 0)) (H.faces.getD k default) v) ∧
  ∀ (slot : ℕ) (v : Graph.Value), (tape[slot]?).join = some v → Fits v

/-- A live input: G's run gives it its tape slot's value, of its type and fitting it, good on its
row. -/
theorem computes_input {g : Graph} {pl : Graph.Placed} {tape : List (Option Graph.Value)}
    (htape : H.TapeHeld tape) {k : ℕ} {node : Graph.Node}
    (hnode : H.env.table.nodes[k]? = some node) {slot : ℕ} (hop : node.op = .input slot)
    {q : ℕ} (inside : List (ℕ × ℕ)) (r : Graph.Run) (hl : H.cl.Live H.env k q) :
    ∃ v, Graph.compute (H.sim g pl tape).scope inside r (H.env.base.nodes + k) node =
        .value v ∧ v.scalar = node.ty ∧ Fits v ∧ H.good tape k q v := by
  obtain ⟨v, hv, hs, hfit, hhold⟩ := htape.1 k node q slot hnode hop hl
  refine ⟨v, compute_input hop hv, hs, hfit, hfit, hhold, fun c _ h => by simp [hnode, hop] at h,
    fun slot' h => ?_, fun _ _ _ h => by simp [hnode, hop] at h,
    fun _ _ _ _ hna => absurd (asserted_prim hnode hna) (by simp [hop]),
    fun _ _ _ _ h => by simp [hnode, hop] at h⟩
  rw [hnode, Option.map_some, hop, Option.some.injEq, Graph.Op.input.injEq] at h
  subst h
  exact hv

/-- A live stream, on a run that agrees before it: G's run gives it its tape's slot or its element
of the iteration, of its type and fitting it, good on its row. -/
theorem computes_stream (hf : H.Facts) {g : Graph} {pl : Graph.Placed}
    {tape : List (Option Graph.Value)} (wf : (H.sim g pl tape).WF) (htape : H.TapeHeld tape)
    {k : ℕ} {node : Graph.Node} (hnode : H.env.table.nodes[k]? = some node)
    (hop : node.op = .stream) {q : ℕ} {it : Iteration}
    (hit : H.env.frames.at ((H.env.scopes[k]?).getD none) q = some it) {r : Graph.Run}
    (ha : (H.sim g pl tape).Agrees r ((H.env.scopes[k]?).getD none) q k)
    (ht : (H.sim g pl tape).Typed r) (hl : H.cl.Live H.env k q) :
    ∃ v, Graph.compute (H.sim g pl tape).scope it.inside r (H.env.base.nodes + k) node =
        .value v ∧ v.scalar = node.ty ∧ Fits v ∧ H.good tape k q v := by
  have hk : k < H.env.table.nodes.length := (List.getElem?_eq_some_iff.mp hnode).1
  have hnk : H.env.table.nodes[k] = node := (List.getElem?_eq_some_iff.mp hnode).2
  have hop' : H.env.table.nodes[k].op = .stream := by rw [hnk]; exact hop
  have hgr : H.env.cx.graph = g := wf.graph
  have hc : H.env.cx.consts = g.consts.toArray := by rw [consts_of hf, hgr]
  have htab : (H.sim g pl tape).scope.table.table = H.env.table := wf.table
  have hR := row_lt hf hl
  have hgood : ∀ v, Fits v → Hold (H.view (H.row k q)) (H.faces.getD k default) v →
      (∀ m tp it', H.env.table.tapes.find? (·.1 == H.env.base.nodes + k) = some (m, tp) →
        H.env.frames.at ((H.env.scopes[k]?).getD none) q = some it' →
        (tape[((tp.base : ℤ) + tp.stride * ((it'.index : ℤ) - tp.first)).toNat]?).join =
          some v) →
      H.good tape k q v := fun v hfv hh hts =>
    ⟨hfv, hh, fun c _ h => by simp [hnode, hop] at h, fun slot h => by simp [hnode, hop] at h,
      fun m tp it' _ => hts m tp it',
      fun _ _ _ _ hna => absurd (asserted_prim hnode hna) (by simp [hop]),
      fun _ _ _ _ h => by simp [hnode, hop] at h⟩
  have hfindG : ∀ x, H.env.table.tapes.find? (·.1 == H.env.base.nodes + k) = x →
      (H.sim g pl tape).scope.table.table.tapes.find? (·.1 = H.env.base.nodes + k) = x := by
    intro x hx
    rw [htab, ← hx]
    congr 1
  obtain ⟨_, -, hruns, -, hreadsOf⟩ := closed hf
  obtain ⟨rs, hrs, hall⟩ := hreadsOf k q hl
  obtain ⟨l, hhead, hcase⟩ := stepReads_stream hk hop' hit hrs
  rcases hcase with ⟨m, tp, htp, h1, h2, h3⟩ | ⟨hnt, a, ha', rfl⟩
  · obtain ⟨v, hv, hs, hfit, hhold⟩ := htape.2.2.1 k node q it m tp hnode hop htp hit hl h1 h2 h3
    refine ⟨v, compute_stream_tape hop hhead (hfindG _ htp) ⟨h1, h2, h3⟩ hv, hs, hfit,
      hgood v hfit hhold fun m' tp' it' htp' hit' => ?_⟩
    rw [htp, Option.some.injEq, Prod.mk.injEq] at htp'
    obtain ⟨-, rfl⟩ := htp'
    obtain rfl : it = it' := Option.some.inj (hit.symm.trans hit')
    exact hv
  · have hord := ordered_args hf.orderedOk hk
    have hmem : a ∈ H.env.table.nodes[k].args := List.mem_of_getElem? ha'
    obtain ⟨tg, htg, htarget⟩ := hall _ (List.mem_singleton_self _)
    have hrowk : H.row k q = H.blk * H.h.block + (it.row + H.env.row k) := by
      simp only [row, Env.frameRow, hit, Option.map_some, Option.getD_some]
    have helem : ∀ m, a = .node m → ∃ qa, H.cl.Live H.env (m - H.env.base.nodes) qa ∧
        ∃ u, r.value pl m = some u ∧ Fits u ∧ H.good tape (m - H.env.base.nodes) qa u ∧
          Hold (H.view (H.row k q)) (H.faces.getD (m - H.env.base.nodes) default) u := by
      intro m hm
      subst hm
      obtain ⟨ka, qa, rfl⟩ := target_some rfl htg
      obtain ⟨hla, hreca⟩ := htarget ka qa rfl
      obtain ⟨mi, hmi, rfl, hbase, -, hloc, -⟩ := target_spec htg
      cases hmi
      have hlt := (hord m hmem).2
      obtain ⟨u, hu, -, hgu⟩ := ha (m - H.env.base.nodes) (by omega) qa hloc hla
      obtain ⟨u', hu', -, -, hh⟩ := read_hold hf.trace hf.shapes hf.fit hf.pass hf.facesOk
        (copied hf) hf.rootsOk hf.inc hf.range hf.count hf.placedSome hf.inside (fixed_hold hf)
        (agrees_reads ha) rfl rfl htg (by omega) hla hreca
      have hu2 : r.value pl (H.env.base.nodes + (m - H.env.base.nodes)) = some u := hu
      rw [hu2, Option.some.injEq] at hu'
      subst hu'
      have hiu : H.env.base.nodes + (m - H.env.base.nodes) = m := by omega
      refine ⟨qa, hla, u, ?_, hgu.1, hgu, ?_⟩
      · have := hu
        simp only [Held.sim] at this
        rwa [hiu] at this
      · rw [hrowk]
        exact hh
    have hreads := types_stream hf.typesOk hf.tableAt hk hop' (by rw [← hf.baseOf]; exact hnt)
    rw [← hf.context] at hreads
    obtain ⟨v, hv⟩ := readsAs_argOf (pl := pl) (r := r) hc
      (fun m v _ hv => typed_context hf wf ht m v hv) (hreads a hmem) (fun m hm => by
        obtain ⟨qa, -, u, hu, -⟩ := helem m hm
        exact Option.isSome_iff_exists.mpr ⟨u, hu⟩)
    have hfit : Fits v := argOf_fits (hf.arith _ (List.getElem_mem hk))
      (fun m u _ hu => Sim.run_fits wf ht hu) hv
    have hsc : v.scalar = H.env.table.nodes[k].ty := by
      obtain ⟨o', -, ht'⟩ := argOf_operand hv
      exact typed_scalar ht'
    have ha'' : node.args[it.index]? = some a := by rw [← hnk]; exact ha'
    refine ⟨v, compute_stream_args hop hhead (hfindG none hnt) ha'' (by rw [← hnk]; exact hv),
      by rw [hsc, hnk], hfit,
      hgood v hfit ?_ fun _ _ _ htp' _ => by rw [hnt] at htp'; cases htp'⟩
    rw [faces_kept hf.pass hk (.inr (.inr (.inl hop')))]
    cases hown : ownFaces H.env H.o (H.env.base.nodes + k) H.env.table.nodes[k].ty with
    | none => exact hold_empty _ _
    | some f =>
      simp only [Option.getD_some]
      obtain ⟨p, hfind, rfl⟩ : ∃ p, H.env.body.faces.find? (·.index == H.env.base.nodes + k) =
          some p ∧ f = placed H.o p H.env.table.nodes[k].ty false := by
        simp only [ownFaces, Option.map_eq_some_iff] at hown
        obtain ⟨p, hp, hf'⟩ := hown
        exact ⟨p, hp, hf'.symm⟩
      obtain ⟨l', hsc'⟩ : ∃ l', (H.env.scopes[k]?).getD none = some l' := by
        cases hs : (H.env.scopes[k]?).getD none with
        | some l' => exact ⟨l', rfl⟩
        | none =>
          rw [hs] at hit
          obtain ⟨-, rfl⟩ := at_top hit
          simp [Iteration.top] at hhead
      have hit' : H.env.frames.at (some l') q = some it := by rw [← hsc']; exact hit
      obtain ⟨-, hgroups, hdem⟩ := rooted hf
      have hrun := hruns k q hl
      rcases demandedClasses_stream hf.context hf.classesOk hf.loopsLen hf.envOf hdem hk hop' hnt
          (by rw [hfind]; rfl) hsc' hit' hrun hl with
        ⟨a', slot, ha2, hinp, hfree⟩ | htie
      · rw [ha', Option.some.injEq] at ha2
        subst ha2
        obtain ⟨qa, -, u, hu, -, hgu, -⟩ := helem a' rfl
        have hslot := hgu.2.2.2.1 slot hinp
        have hvu : u = v := by
          obtain ⟨o', ho', ht'⟩ := argOf_operand hv
          simp only [Graph.operand, hu, Option.map_some, Option.some.injEq] at ho'
          subst ho'
          exact typed_value (.inl rfl) ht'
        subst hvu
        have hh := htape.2.1 k q it a' slot u (by simp [hnode, hop]) hnt hit hl
          (by simp [List.getElem?_eq_getElem hk, ha']) hinp hfree hslot
        rw [faces_kept hf.pass hk (.inr (.inr (.inl hop'))), hown] at hh
        exact hh
      · obtain ⟨rt, hrt, hrk⟩ := List.any_eq_true.mp htie
        simp only [Bool.and_eq_true, beq_iff_eq] at hrk
        obtain ⟨hkind, hd⟩ := hrk
        have hp := List.mem_of_find?_eq_some hfind
        have hidx : p.index = H.env.base.nodes + k := by simpa using List.find?_some hfind
        have hty : ((H.env.table.nodes[H.env.base.nodes + k - H.env.base.nodes]?).map
            (·.ty)).getD (.int 0) = H.env.table.nodes[k].ty := by
          simp [List.getElem?_eq_getElem hk]
        have hres := tied_hold hgroups hrt hkind hd hR
          (fun sel c hs hc => by
            show eval (H.view (H.row k q)) c ≠ 0
            rw [control_tie hf hrt hkind hd hsc' hit' rfl hrun hR hs hc]
            exact one_ne_zero)
          hfind (hf.count p hp) hfit
          (fun a2 w ha2 hw => by
            rw [Nat.add_sub_cancel_left, List.getElem?_eq_getElem hk, Option.bind_some, ha',
              Option.some.injEq] at ha2
            subst ha2
            exact argWord_hold hw hc hv hfit fun m hm => by
              obtain ⟨qa, -, u, hu, hfu, -, hh⟩ := helem m hm
              exact ⟨u, hu, hfu, hh⟩)
          (by
            obtain ⟨val, hvs, hvf, hvh⟩ := hf.placedSome p hp H.env.table.nodes[k]
              (by rw [hidx, Nat.add_sub_cancel_left]; exact List.getElem?_eq_getElem hk) _ hR
            refine ⟨val, by rw [hvs, hsc], hvf, ?_⟩
            rw [hty]
            exact hvh)
        rw [hty] at hres
        exact view_through.mpr hres

end Held

end Heka.Sound
