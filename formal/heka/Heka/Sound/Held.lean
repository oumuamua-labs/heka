-- SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
-- SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
-- SPDX-License-Identifier: MIT OR Apache-2.0

module

public import Heka.Sound.Loop
public import Heka.Sound.NodeStep
public import Heka.Sound.Total
public import Heka.Sound.Passes.Copies
public import Heka.Sound.Passes.Live

/-!
# A seat held by a trace

The steps of G's run hold on a seat because the trace holds the seat's table, and this is where
the two meet. A seat of G the checker accepts, on a trace Π satisfies (`Held.Facts`), gets a run
simulation in each of its blocks (`Held.sim`). A value is good for a node in a frame
(`Held.good`) where it fits its type and the node's faces hold it on the node's row there. Where
the node reads a fixed column or the tape, the value must also be the one G's run reads there.

The node step rests on one fact: every node `compute` evaluates, live where the run agrees before
it, gets a good value of its type. It is proved here for a builtin, a select and a commit
(`computes_prim`, `computes_select`, `computes_commit`). `Held/Columns`, `Held/Gathers` and
`Held/Streams` prove it for a fixed column, a gather, a stream and an input. Each hint has a good
value to take (`hints`).
-/

@[expose] public section

namespace Heka.Sound

open Statement Hekate Heka.Check

/-- Where `inBlockClasses` accepts, a node live by classes has
its own row inside the block in each frame it is live in. -/
theorem inBlockClasses_live {env : Env} {cl : ClassLiveness}
    (hix : env.classIndex = env.lcs.map ClassIndex.of) {h : Certificate.Height}
    (hb : inBlockClasses env cl h = .ok ()) {k q : ℕ} (hl : cl.Live env k q) :
    env.frameRow ((env.scopes[k]?).getD none) q + env.row k < h.block := by
  obtain ⟨c, D, y, hD, hy, hyD, hkc⟩ := hl
  unfold inBlockClasses at hb
  simp only at hb
  obtain ⟨⟨⟩, h1, -⟩ := bind_ok.mp hb
  obtain ⟨n, hn, hc⟩ := LiveBits.has_iff.mp (isLive_has hkc)
  have hk := (Array.getElem?_eq_some_iff.mp hn).1
  have hx := forIn_each (fun a s s' => then_yield _ _ _) h1 k (List.mem_range.mpr hk)
  obtain ⟨⟨⟩, hin, -⟩ := bind_ok.mp hx
  have hy' := forIn_each (by yields) hin c (List.mem_range.mpr (by
    rw [Array.getD_eq_getD_getElem?, hn, Option.getD_some]
    exact hc))
  simp only [hkc, ↓reduceIte, classBox_eq hix, hD, Option.map_some, Option.getD_some] at hy'
  obtain ⟨⟨⟩, hreq, -⟩ := bind_ok.mp hy'
  rw [require_ok, decide_eq_true_eq] at hreq
  have hrow : env.frameRow ((env.scopes[k]?).getD none) q =
      passRow env.lcs y env.table.loops.length ((env.scopes[k]?).getD none) := by
    unfold Env.frameRow
    rw [at_eq, hy]
    rfl
  have := passRow_le_last env.lcs env.table.loops.length ((env.scopes[k]?).getD none) hyD
  omega

/-- Where `inBlockClasses` accepts, every row a node
is read live on by classes lies inside its block. -/
theorem inBlockClasses_read {env : Env} {cl : ClassLiveness} {h : Certificate.Height}
    (hb : inBlockClasses env cl h = .ok ()) {k q row : ℕ} (hr : cl.Reads env k q row) :
    row < h.block := by
  obtain ⟨rd, ⟨r', hr', q', x, -, hx, rfl⟩, -, rfl⟩ := hr
  unfold inBlockClasses at hb
  simp only at hb
  obtain ⟨⟨⟩, -, hb⟩ := bind_ok.mp hb
  rw [← Array.forIn_toList] at hb
  obtain ⟨⟨⟩, hb, -⟩ := bind_ok.mp hb
  have hx' := forIn_each (by yields) hb _ hr'
  obtain ⟨⟨⟩, hreq, -⟩ := bind_ok.mp hx'
  rw [require_ok, decide_eq_true_eq] at hreq
  have := passRow_le_last env.lcs env.table.loops.length r'.scope hx
  simp only [passFrame]
  omega

theorem hold_empty (V : ℕ → GF256) (v : Graph.Value) : Hold V ⟨none, []⟩ v :=
  ⟨(fun p hp => by cases hp), (fun p hp => by cases hp), .inl rfl⟩

/-- A node the node pass neither lowers nor builds faces for: its faces are its placement where
C commits it, and none otherwise. -/
theorem faces_kept {env : Env} {o : Certificate.Offsets} {faces : Array Faces}
    {entries : Array (Option Lowered)} {ar : Arena}
    (hpass : nodePass env o ar = .ok (faces, entries)) {k : ℕ}
    (hk : k < env.table.nodes.length)
    (hop : (∃ s, env.table.nodes[k].op = .input s) ∨
      env.table.nodes[k].op = .hint ∨ env.table.nodes[k].op = .stream ∨
      env.table.nodes[k].op = .state ∨ (∃ i, env.table.nodes[k].op = .returned i) ∨
      env.table.nodes[k].op = .placeholder ∨ env.table.nodes[k].op = .recurred) :
    faces.getD k default =
      ((ownFaces env o (env.base.nodes + k) env.table.nodes[k].ty).getD ⟨none, []⟩).through ar := by
  obtain ⟨hfs, hes, hsteps⟩ := nodePass_steps hpass
  obtain ⟨face, h, hview⟩ := hsteps k (by omega) (by omega) hk
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by omega), Option.getD_some, hview]
  unfold nodeFaces at h
  rcases hop with ⟨s, hop⟩ | hop | hop | hop | ⟨i, hop⟩ | hop | hop <;>
    simp only [hop, Env.faceAt_eq, Bool.false_or, Bool.not_false, Bool.true_or, ↓reduceIte,
      pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h <;>
    exact (congrArg (Faces.through ar) h.1).symm

/-- A gate's control column, as `fits` holds it: a `Bit` column. -/
theorem gate_layout {cx : Context} {b : Certificate.Body} {table : ℕ} {layout : List ColumnType}
    {first width : ℕ} (hfits : ∀ cs ∈ claims cx b, fits table layout first width cs = .ok ())
    {g : ℕ × ℕ} (hg : g ∈ b.gates) : layout[first + (g.2 + 0)]? = some .bit := by
  have hcs : bitClaims s!"gate {g.1}" g.2 1 ∈ claims cx b := by
    unfold claims
    simp only [List.mem_append, List.mem_map]
    left; left; right
    exact ⟨g, hg, rfl⟩
  obtain ⟨-, ty, hty, hacc⟩ := fits_claim (hfits _ hcs) (by
    unfold bitClaims
    exact List.mem_map.mpr ⟨0, List.mem_range.mpr Nat.one_pos, rfl⟩)
  simp only [Fit.accepts, beq_iff_eq] at hacc
  subst hacc
  exact hty

theorem bit_of_contains {x : GF256} (h : ColumnType.bit.Contains x) : x = 0 ∨ x = 1 := by
  have h2 : Coords.toNat x < 2 := by simpa [ColumnType.Contains, ColumnType.width] using h
  rcases (by omega : Coords.toNat x = 0 ∨ Coords.toNat x = 1) with h0 | h1
  · exact .inl (zero_of_toNat h0)
  · exact .inr (Heka.toNat_injective (h1.trans ColumnType.toNat_one.symm))

/-- A node's entry or define group is needed on the node's own row in every frame it runs in. -/
theorem needed_node {env : Env} {r : Certificate.Roots}
    (hkind : r.kind = .entry ∨ r.kind = .define) {k : ℕ}
    (hd : r.demand = .node (env.base.nodes + k)) {rows : List ℕ}
    (hn : needed env env.body r = .ok rows) {q : ℕ} (hrun : env.runs k q = true) :
    env.frameRow ((env.scopes[k]?).getD none) q + env.row k ∈ rows := by
  obtain ⟨scope, at_, hin, hall⟩ := needed_mem hn
  have hin' : (env.scopes[k]?).getD none = scope ∧ (fun it =>
      (pure (if env.runsAt k it then some (env.row k) else none) :
        Except Refusal (Option ℕ))) = at_ := by
    unfold neededIn at hin
    rcases hkind with hk | hk <;>
      simpa [hk, hd, pure, Except.pure, Env.row] using hin
  obtain ⟨rfl, rfl⟩ := hin'
  unfold Env.runs at hrun
  cases hat : env.frames.at ((env.scopes[k]?).getD none) q with
  | none => rw [hat] at hrun; cases hrun
  | some it =>
    rw [hat] at hrun
    obtain ⟨o, ho, hmem⟩ := hall it (List.mem_of_getElem? (list_of_at hat))
    simp only [hrun, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at ho
    have := hmem _ ho.symm
    simpa [Env.frameRow, hat] using this

/-- Node a closed liveness finds live in a frame runs somewhere. -/
theorem runsNowhere_live {env : Env} {cl : ClassLiveness} (hcl : cl.Closed env) {k q : ℕ}
    (hl : cl.Live env k q) : runsNowhere env k = false := by
  obtain ⟨_, -, hruns, -, -⟩ := hcl
  have hr := hruns k q hl
  unfold runsNowhere
  rw [List.all_eq_false]
  cases hsc : (env.scopes[k]?).getD none with
  | none =>
    refine ⟨0, by simp [Frames.size], ?_⟩
    unfold Env.runs at hr ⊢
    rw [hsc] at hr ⊢
    cases hat : env.frames.at none q with
    | none => rw [hat] at hr; cases hr
    | some it =>
      obtain ⟨rfl, rfl⟩ := at_top hat
      simpa using hr
  | some l =>
    refine ⟨q, ?_, by simpa using hr⟩
    unfold Env.runs at hr
    rw [hsc] at hr
    cases hat : env.frames.at (some l) q with
    | none => rw [hat] at hr; cases hr
    | some it =>
      simp only [Frames.at, Option.bind_eq_some_iff] at hat
      obtain ⟨arr, harr, hq⟩ := hat
      rw [List.mem_range]
      simp only [Frames.size, harr, Option.map_some, Option.getD_some]
      exact (Array.getElem?_eq_some_iff.mp hq).1

/-- `types` accepted: every constant of G is a static integer or a value of its type. -/
theorem types_consts {g : Graph} (h : types g = .ok ()) {c : ℕ} {k : Graph.Constant}
    (hk : g.consts[c]? = some k) : (∃ n, k = .int n) ∨ (Graph.Value.ofConstant k).isSome := by
  unfold types at h
  simp only at h
  obtain ⟨⟨⟩, hloop, -⟩ := bind_ok.mp h
  have hx := forIn_each (by yields) hloop (k, c) (List.mem_zipIdx_iff_getElem?.mpr hk)
  simp only at hx
  cases k with
  | int n => exact .inl ⟨n, rfl⟩
  | _ =>
    right
    obtain ⟨⟨⟩, hreq, -⟩ := bind_ok.mp hx
    exact (Bool.and_eq_true _ _).mp (require_ok.mp hreq) |>.2

/-- `types` accepted, for a builtin or a select: its arguments are inputs G holds, and it has a
lowering on their types. -/
theorem types_entry {g : Graph} (h : types g = .ok ()) {i : ℕ} {t : Graph.Table}
    (ht : g.tables[i]? = some t) {k : ℕ} (hk : k < t.nodes.length)
    (hop : (∃ name, t.nodes[k].op = .prim name) ∨ t.nodes[k].op = .select) :
    ∃ inputs, t.nodes[k].args.mapM (inputOf (Context.of g)) = some inputs ∧
      (entryOf t.nodes[k].op t.nodes[k].ty inputs).isSome := by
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
  rcases hop with ⟨name, hop⟩ | hop <;> rw [hop] at hy <;> simp only at hy <;>
  · split at hy
    · rename_i inputs hinputs
      obtain ⟨⟨⟩, hreq, -⟩ := bind_ok.mp hy
      exact ⟨inputs, hinputs, by rw [hop]; exact require_ok.mp hreq⟩
    · cases hy

/-- A cell record's bit columns, as `fits` holds them: each a `Bit` column. -/
theorem cells_layout {cx : Context} {b : Certificate.Body} {table : ℕ} {layout : List ColumnType}
    {first width : ℕ} (hfits : ∀ cs ∈ claims cx b, fits table layout first width cs = .ok ())
    {p : Certificate.Place} (hp : p ∈ b.cells) :
    ∀ j, j < p.count → layout[first + (p.first + j)]? = some .bit := by
  intro j hj
  have hcs : placeClaims "cells" p (limbs (.field (cx.cellLevel p.index)))
      (.exactly (level (cx.cellLevel p.index))) ∈ claims cx b := by
    unfold claims
    simp only [List.mem_append, List.mem_map]
    left; left; left; left; left; left; right
    exact ⟨p, hp, rfl⟩
  obtain ⟨-, ty, hty, hacc⟩ := fits_claim (hfits _ hcs) (by
    unfold placeClaims
    exact List.mem_append_right _ (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩))
  simp only [Fit.accepts, beq_iff_eq] at hacc
  subst hacc
  exact hty

/-- `ordered` accepted: every node reads nodes of its table evaluated before it. -/
theorem ordered_args {index : ℕ} {table : Graph.Table} {base : Base}
    (h : ordered index table base = .ok ()) {k : ℕ} (hk : k < table.nodes.length) :
    ∀ m, Graph.Arg.node m ∈ table.nodes[k].args → base.nodes ≤ m ∧ m < base.nodes + k := by
  intro m hm
  unfold ordered at h
  simp only at h
  obtain ⟨⟨⟩, h1, -⟩ := bind_ok.mp h
  have hx := forIn_each (by yields) h1 (table.nodes[k], k)
    (List.mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem hk))
  obtain ⟨⟨⟩, hreq, -⟩ := bind_ok.mp hx
  rw [require_ok, List.all_eq_true] at hreq
  simpa using hreq _ hm

/-- The operands G's run reads a node's arguments as, where each node argument has a value and
each constant is G's. -/
theorem operands_some {consts : List Graph.Constant} {pl : Graph.Placed} {r : Graph.Run}
    {cx : Context} (hc : cx.consts = consts.toArray)
    (hvalid : ∀ (c : ℕ) (k : Graph.Constant), consts[c]? = some k →
      (∃ n, k = .int n) ∨ (Graph.Value.ofConstant k).isSome) :
    ∀ {args : List Graph.Arg} {inputs : List Input}, args.mapM (inputOf cx) = some inputs →
      (∀ m, Graph.Arg.node m ∈ args → (r.value pl m).isSome) →
      ∃ os, args.mapM (Graph.operand consts pl r) = some os
  | [], _, _, _ => ⟨[], rfl⟩
  | a :: args, inputs, hi, hn => by
    simp only [List.mapM_cons, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at hi
    obtain ⟨i, hia, is, his, rfl⟩ := hi
    obtain ⟨os, hos⟩ := operands_some hc hvalid his
      (fun m hm => hn m (List.mem_cons_of_mem _ hm))
    have hoa : ∃ o, Graph.operand consts pl r a = some o := by
      cases a with
      | node m =>
        obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (hn m List.mem_cons_self)
        exact ⟨.value v, by simp [Graph.operand, hv]⟩
      | const c =>
        simp only [inputOf, Option.map_eq_some_iff, hc, List.getElem?_toArray] at hia
        obtain ⟨k, hk, -⟩ := hia
        rcases hvalid c k hk with ⟨n, rfl⟩ | hsome
        · exact ⟨.int n, by simp [Graph.operand, hk]⟩
        · obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hsome
          cases k with
          | int n => simp [Graph.Value.ofConstant] at hv
          | bool b => exact ⟨.value v, by simp [Graph.operand, hk, hv]⟩
          | word w x => exact ⟨.value v, by simp [Graph.operand, hk, hv]⟩
          | field t x => exact ⟨.value v, by simp [Graph.operand, hk, hv]⟩
    obtain ⟨o, ho⟩ := hoa
    exact ⟨o :: os, by simp [List.mapM_cons, ho, hos]⟩

/-- `=` gives a bit. -/
theorem prim_equal {ty : Graph.Scalar} {os : List Graph.Operand} {out : Graph.Value}
    (h : Graph.prim "=".toList ty os = some out) : out.scalar = .word 1 ∧ Fits out := by
  have key : ∃ b, out = .ofBool b := by
    simp only [Graph.prim] at h
    split at h
    · rename_i heq
      simp at heq
    · split at h
      · rename_i heq
        simp at heq
      · split at h
        · rename_i heq
          simp at heq
        · split at h
          · simp (config := { decide := true }) only [Graph.fieldPrim, ↓reduceIte] at h
            unfold Graph.elements2 at h
            split at h
            · simp only [bind, Option.bind_eq_some_iff] at h
              obtain ⟨t, -, x, -, y, -, h⟩ := h
              exact ⟨_, (Option.some.inj h).symm⟩
            · cases h
          · simp (config := { decide := true }) only [Graph.wordPrim, ↓reduceIte] at h
            unfold Graph.words2 at h
            split at h
            · simp only [bind, Option.bind_eq_some_iff] at h
              obtain ⟨w, -, x, -, y, -, h⟩ := h
              exact ⟨_, (Option.some.inj h).symm⟩
            · cases h
  obtain ⟨b, rfl⟩ := key
  exact ⟨rfl, fits_bool b⟩

/-- G's `=` on two operands, its value operands fitting:
each static integer it reads fits 256 bits, and it is true where
the faces of the numbers it reads the operands as agree. -/
theorem prim_equal_true {ty : Graph.Scalar} {ox oy : Graph.Operand} {out : Graph.Value}
    (h : Graph.prim "=".toList ty [ox, oy] = some out)
    (hfx : ∀ u, ox = .value u → Fits u) (hfy : ∀ u, oy = .value u → Fits u) :
    (∀ n, ox = .int n → n < 2 ^ 256) ∧ (∀ n, oy = .int n → n < 2 ^ 256) ∧
    ∀ ex ey : GF256, (∀ u, ox = .value u → ex = face u) →
      (∀ n, ox = .int n → ex = Coords.ofNat n) → (∀ u, oy = .value u → ey = face u) →
      (∀ n, oy = .int n → ey = Coords.ofNat n) → ex = ey → out = .ofBool true := by
  have hw256 : ∀ w, Graph.wordWidth [ox, oy] = some w → w ≤ 256 := by
    intro w hw
    have second : Graph.wordWidth [oy] = some w → w ≤ 256 := by
      intro hw1
      cases oy with
      | value u =>
        cases u with
        | word w1 b1 =>
          simp only [Graph.wordWidth, Option.some.injEq] at hw1
          subst hw1
          exact (hfy _ rfl).2
        | field t1 c1 => simp [Graph.wordWidth] at hw1
      | int n1 => simp [Graph.wordWidth] at hw1
    cases ox with
    | value u =>
      cases u with
      | word w0 b0 =>
        simp only [Graph.wordWidth, Option.some.injEq] at hw
        subst hw
        exact (hfx _ rfl).2
      | field t0 c0 => exact second (by simpa [Graph.wordWidth] using hw)
    | int n0 => exact second (by simpa [Graph.wordWidth] using hw)
  have word_read : ∀ (o : Graph.Operand) (w : ℕ) (b : BitVec w), w ≤ 256 → o.word w = some b →
      (∀ n, o = .int n → n < 2 ^ 256) ∧ ∀ e : GF256, (∀ u, o = .value u → e = face u) →
        (∀ n, o = .int n → e = Coords.ofNat n) → e = Coords.ofNat b.toNat := by
    intro o w b hw hb
    cases o with
    | value u =>
      refine ⟨fun n hn => (by cases hn), fun e hv _ => ?_⟩
      cases u with
      | word w' v =>
        simp only [Graph.Operand.word] at hb
        split at hb
        · rename_i hww
          subst hww
          cases hb
          rw [hv _ rfl]
          rfl
        · cases hb
      | field t c => simp [Graph.Operand.word] at hb
    | int n =>
      simp only [Graph.Operand.word] at hb
      split at hb
      · rename_i hn
        cases hb
        have hlt := lt_of_lt_of_le hn (Nat.pow_le_pow_right (by norm_num) hw)
        refine ⟨fun n' hn' => (by cases hn'; exact hlt), fun e _ hi => ?_⟩
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]
        exact hi n rfl
      · cases hb
  have element_read : ∀ (o : Graph.Operand) (t : Graph.Tower) (c : ℕ),
      (∀ u, o = .value u → Fits u) → o.element t = some c →
      c < 2 ^ 256 ∧ (∀ n, o = .int n → n < 2 ^ 256) ∧ ∀ e : GF256,
        (∀ u, o = .value u → e = face u) → (∀ n, o = .int n → e = Coords.ofNat n) →
        e = Coords.ofNat c := by
    intro o t c hf hc
    cases o with
    | value u =>
      cases u with
      | word w v => simp [Graph.Operand.element] at hc
      | field t' c' =>
        simp only [Graph.Operand.element] at hc
        split at hc
        · rename_i htt
          subst htt
          cases hc
          have hfit := hf _ rfl
          exact ⟨lt_of_lt_of_le hfit.1 (Nat.pow_le_pow_right (by norm_num) hfit.2),
            fun n hn => (by cases hn), fun e hv _ => hv _ rfl⟩
        · cases hc
    | int n =>
      simp only [Graph.Operand.element] at hc
      split at hc
      · rename_i hn
        have hnc : n = c := Option.some.inj hc
        subst hnc
        have hlt := lt_of_lt_of_le hn (Nat.pow_le_pow_right (by norm_num) (bits_le t))
        exact ⟨hlt, fun n' hn' => (by cases hn'; exact hlt), fun e _ hi => hi n rfl⟩
      · cases hc
  have hinj : ∀ a b : ℕ, a < 2 ^ 256 → b < 2 ^ 256 → (Coords.ofNat a : GF256) = Coords.ofNat b →
      a = b := by
    intro a b ha hb he
    have := congrArg (Coords.toNat (K := GF256)) he
    rwa [Coords.toNat_ofNat _ ha, Coords.toNat_ofNat _ hb] at this
  simp only [Graph.prim] at h
  rcases hl : Graph.level [ox, oy] with _ | t <;> simp only [hl] at h
  · simp only [Graph.wordPrim, Graph.named, Graph.words2] at h
    simp at h
    rcases hw : Graph.wordWidth [ox, oy] with _ | w <;> simp only [hw] at h
    · cases h
    rcases hbx : Graph.Operand.word w ox with _ | bx <;> simp only [hbx, Option.bind] at h
    · cases h
    rcases hby : Graph.Operand.word w oy with _ | by_ <;> simp only [hby] at h
    · cases h
    cases h
    have h256 := hw256 w hw
    obtain ⟨ix, ex'⟩ := word_read ox w bx h256 hbx
    obtain ⟨iy, ey'⟩ := word_read oy w by_ h256 hby
    refine ⟨ix, iy, fun ex ey hx hx' hy hy' heq => ?_⟩
    have hlt : ∀ b : BitVec w, b.toNat < 2 ^ 256 := fun b =>
      lt_of_lt_of_le b.isLt (Nat.pow_le_pow_right (by norm_num) h256)
    have := hinj _ _ (hlt bx) (hlt by_) (ex' ex hx hx' ▸ ey' ey hy hy' ▸ heq)
    rw [BitVec.eq_of_toNat_eq this]
    simp
  · simp only [Graph.fieldPrim, Graph.named, Graph.elements2, hl] at h
    simp at h
    rcases hcx : Graph.Operand.element t ox with _ | cx <;> simp only [hcx, Option.bind] at h
    · cases h
    rcases hcy : Graph.Operand.element t oy with _ | cy <;> simp only [hcy] at h
    · cases h
    cases h
    obtain ⟨lx, ix, ex'⟩ := element_read ox t cx hfx hcx
    obtain ⟨ly, iy, ey'⟩ := element_read oy t cy hfy hcy
    refine ⟨ix, iy, fun ex ey hx hx' hy hy' heq => ?_⟩
    rw [hinj cx cy lx ly (ex' ex hx hx' ▸ ey' ey hy hy' ▸ heq)]
    simp

/-- An `=` builtin's entry: its node is a bit. -/
theorem entry_equal {ty : Graph.Scalar} {inputs : List Input} {e : Entry}
    (h : entryOf (.prim "=".toList) ty inputs = some e) : ty = .word 1 := by
  obtain ⟨operand, -, hlow, -, -, hrule, -⟩ := entryOf_prim h
  have hs : String.ofList "=".toList = "=" := String.ofList_toList
  rw [hs] at hlow
  rcases loweringOf_cases hlow with ⟨h1, -⟩ | ⟨-, -, hc⟩
  · exact absurd h1 (by decide)
  · rcases hc with ⟨w, -, -, hc⟩ | ⟨w, -, -, hc⟩ | ⟨t, -, -, hc⟩ | ⟨t, -, -, hc⟩
    · rcases hc with ⟨hq, -⟩ | ⟨hb, -⟩ | ⟨move, a, hmove, -⟩ | ⟨hpair, -⟩
      · simp at hq
      · simp at hb
      · simp [wordMoves] at hmove
      · simp only [wordPairs, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false]
          at hpair
        simp at hpair
        rw [hpair] at hrule
        exact hrule
    · rcases hc with ⟨ha, -⟩ | ⟨hmem, -⟩
      · simp at ha
      · simp [wordSingles] at hmem
    · rcases hc with ⟨hb, -⟩ | ⟨hpair, -⟩
      · simp at hb
      · simp only [fieldPairs, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false]
          at hpair
        simp at hpair
        rw [hpair] at hrule
        exact hrule
    · rcases hc with ⟨ha, -⟩ | ⟨hmem, -⟩
      · simp at ha
      · simp [fieldSingles] at hmem

/-- An `=` its assertion alone reads and nothing commits: no faces of its own. -/
theorem faces_asserted {env : Env} {o : Certificate.Offsets} {faces : Array Faces}
    {entries : Array (Option Lowered)} {ar : Arena}
    (hpass : nodePass env o ar = .ok (faces, entries)) {k : ℕ}
    (hk : k < env.table.nodes.length) {name : List Char}
    (hop : env.table.nodes[k].op = .prim name) (hna : asserted env (env.base.nodes + k) = true) :
    faces.getD k default = ⟨none, []⟩ := by
  obtain ⟨hfs, hes, hsteps⟩ := nodePass_steps hpass
  obtain ⟨face, h, hview⟩ := hsteps k (by omega) (by omega) hk
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by omega), Option.getD_some, hview]
  have hnone : (env.body.faces.find? (·.index == env.base.nodes + k)) = none := by
    unfold asserted at hna
    simp only [Env.faceAt_eq, Bool.and_eq_true, Option.isNone_iff_eq_none] at hna
    exact hna.2
  unfold nodeFaces at h
  simp only [hop, hna, Env.faceAt_eq, Bool.true_or, Bool.or_true, ↓reduceIte, hnone,
    Option.map_none, Option.getD_none, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
  rw [← h.1]
  rfl

/-- An `=` its assertion alone reads is `=`. -/
theorem asserted_name {env : Env} {m : ℕ} (hna : asserted env m = true) {name : List Char}
    (hop : ((env.table.nodes[m - env.base.nodes]?).map (·.op)) = some (.prim name)) :
    name = "=".toList := by
  unfold asserted at hna
  rw [Env.nodes_getElem?, hop] at hna
  simp only [Bool.and_eq_true, beq_iff_eq] at hna
  exact hna.1.1.1

/-- A select's entry accepted: each static integer among its operands fits the width the entry
reads it at. -/
theorem entryOf_select_int {ty : Graph.Scalar} {inputs : List Input} {e : Entry}
    (h : entryOf .select ty inputs = some e) {j n : ℕ} (hj : j < e.operands)
    (hn : inputs[j]? = some (.int n)) :
    (∀ a b t, e.lowering ≠ .index (.slice a b t)) ∧ n < 2 ^ e.widths.getD j 0 := by
  unfold entryOf at h
  simp only [bind, Option.bind_eq_some_iff, guard] at h
  obtain ⟨_, -, operand, -, ⟨lw, k⟩, -, _, -, _, h3, he⟩ := h
  have g3 := guard_some h3
  have he' := Option.some.inj he
  subst he'
  simp only at hj ⊢
  rw [List.getElem?_eq_some_iff] at hn
  obtain ⟨hjl, hjv⟩ := hn
  have hmem : (inputs[j], j) ∈ (inputs.take k).zipIdx := by
    rw [List.mem_iff_getElem]
    refine ⟨j, by rw [List.length_zipIdx, List.length_take]; omega, ?_⟩
    rw [List.getElem_zipIdx, List.getElem_take, zero_add]
  have hall := List.all_eq_true.mp g3 _ hmem
  rw [hjv] at hall
  dsimp only at hall
  split at hall
  · cases hall
  · rename_i w hw hns
    cases hw
    exact ⟨fun a b t hs => hns a b t hs, by simpa using hall⟩
  · rename_i hno _
    exact (hno n rfl).elim

/-- An argument matched to an input of type `ty`, or a static integer that fits it, read as
`ty`. -/
theorem argOf_some {consts : List Graph.Constant} {pl : Graph.Placed} {r : Graph.Run}
    {a : Graph.Arg} {i : Input} {o : Graph.Operand} {ty : Graph.Scalar}
    (ho : Graph.operand consts pl r a = some o) (hm : Matches i o)
    (hs : (i.scalar.map (· == ty)).getD true = true)
    (hint : ∀ n, i = .int n → (Graph.Value.ofNumber ty n).isSome) :
    ∃ v, Graph.argOf consts pl r ty a = some v := by
  unfold Graph.argOf
  rw [ho]
  simp only [bind, Option.bind_some]
  cases i with
  | term sc =>
    obtain ⟨val, rfl, hvs⟩ := hm
    have : sc = ty := by simpa [Input.scalar] using hs
    subst this
    exact ⟨val, by simp [Graph.Operand.typed, hvs]⟩
  | constant sc c =>
    obtain ⟨val, rfl, hvs, -⟩ := hm
    have : sc = ty := by simpa [Input.scalar] using hs
    subst this
    exact ⟨val, by simp [Graph.Operand.typed, hvs]⟩
  | int n =>
    simp only [Matches] at hm
    subst hm
    exact Option.isSome_iff_exists.mp (hint n rfl)

/-- `types` accepted, for a commit: it commits one argument read as its type. -/
theorem types_commit {g : Graph} (h : types g = .ok ()) {i : ℕ} {t : Graph.Table}
    (ht : g.tables[i]? = some t) {k : ℕ} (hk : k < t.nodes.length)
    (hop : t.nodes[k].op = .commit) :
    ∃ a, t.nodes[k].args = [a] ∧ readsAs (Context.of g) t.nodes[k].ty a = true := by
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
  simp only at hy
  obtain ⟨⟨⟩, hreq, -⟩ := bind_ok.mp hy
  rw [require_ok] at hreq
  split at hreq
  · rename_i a ha
    exact ⟨a, ha, hreq⟩
  · cases hreq

/-- An argument `types` reads as type `ty`: G's run reads it as a value of `ty`, where the node
it names has a value of its type. -/
theorem readsAs_argOf {cx : Context} {consts : List Graph.Constant} {pl : Graph.Placed}
    {r : Graph.Run} (hc : cx.consts = consts.toArray) {ty : Graph.Scalar} {a : Graph.Arg}
    (hty : ∀ m v, a = .node m → r.value pl m = some v →
      ∃ node, cx.nodes[m]? = some node ∧ v.scalar = node.ty)
    (h : readsAs cx ty a = true) (hval : ∀ m, a = .node m → (r.value pl m).isSome) :
    ∃ v, Graph.argOf consts pl r ty a = some v := by
  unfold Graph.argOf
  cases a with
  | node m =>
    simp only [readsAs] at h
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (hval m rfl)
    obtain ⟨node, hnode, hs⟩ := hty m v rfl hv
    rw [hnode] at h
    simp only [Option.map_some, Option.getD_some, beq_iff_eq] at h
    exact ⟨v, by simp [Graph.operand, hv, Graph.Operand.typed, hs, h]⟩
  | const c =>
    simp only [readsAs, hc, List.getElem?_toArray] at h
    cases hk : consts[c]? with
    | none => rw [hk] at h; cases h
    | some k =>
      rw [hk] at h
      cases k with
      | int n =>
        obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp h
        exact ⟨v, by simp [Graph.operand, hk, Graph.Operand.typed, hv]⟩
      | bool b =>
        simp only [Graph.Value.ofConstant, Option.map_some, Option.getD_some, beq_iff_eq] at h
        exact ⟨Graph.Value.ofBool b, by
          simp [Graph.operand, hk, Graph.Value.ofConstant, Graph.Operand.typed, h]⟩
      | word w x =>
        simp only at h
        cases hu : Graph.Value.ofConstant (.word w x) with
        | none => rw [hu] at h; cases h
        | some u =>
          rw [hu] at h
          simp only [Option.map_some, Option.getD_some, beq_iff_eq] at h
          exact ⟨u, by simp [Graph.operand, hk, hu, Graph.Operand.typed, h]⟩
      | field t x =>
        simp only at h
        cases hu : Graph.Value.ofConstant (.field t x) with
        | none => rw [hu] at h; cases h
        | some u =>
          rw [hu] at h
          simp only [Option.map_some, Option.getD_some, beq_iff_eq] at h
          exact ⟨u, by simp [Graph.operand, hk, hu, Graph.Operand.typed, h]⟩

/-- Data of a seat of G on a trace Π satisfies, in the block a run is
simulated in, with the checker's environment of the seat, its liveness,
offsets and height, the bound its cuts were made within, the faces and
lowerings its node pass gives, and the trace's columns at `2 ^ nv` rows. -/
structure Held where
  env : Env
  cl : ClassLiveness
  t : Table
  o : Certificate.Offsets
  h : Certificate.Height
  n : ℕ
  cutBound : ℕ
  P : ℕ → ℕ → GF256
  nv : ℕ
  pub : List GF256
  faces : Array Faces
  entries : Array (Option Lowered)
  width : ℕ
  blk : ℕ

namespace Held

variable (H : Held)

/-- Row `R` of the trace, as the checker's variables read it. -/
noncomputable def view (R : ℕ) : ℕ → GF256 := rowView H.t.ast (H.t.virtualTrace H.P) (2 ^ H.nv) R

/-- Node `k`'s row in frame `p` of its scope, in the held block. -/
def row (k p : ℕ) : ℕ :=
  H.blk * H.h.block + (H.env.frameRow ((H.env.scopes[k]?).getD none) p + H.env.row k)

/-- A value good for node `k` in frame `p` of a run on `tape`:
it fits its type, the node's faces hold it on its row there, where the node
reads a fixed column or the tape it is the value G's run reads there,
where the node is an `=` folded into its assertion its operands' words are
proper and it is true wherever they agree on its row, and where the node is
a `bit` of a node kept in bits, it is a bit and that bit's column holds it on its row. -/
def good (tape : List (Option Graph.Value)) (k p : ℕ) (v : Graph.Value) : Prop :=
  Fits v ∧ Hold (H.view (H.row k p)) (H.faces.getD k default) v ∧
    (∀ c it, (H.env.table.nodes[k]?).map (·.op) = some (.column c) →
      H.env.frames.at ((H.env.scopes[k]?).getD none) p = some it →
      Graph.column H.env.cx.graph it.inside c = some v) ∧
    (∀ slot, (H.env.table.nodes[k]?).map (·.op) = some (.input slot) →
      (tape[slot]?).join = some v) ∧
    (∀ x y wx wy, asserted H.env (H.env.base.nodes + k) = true →
      (H.env.table.nodes[k]?).map (·.args) = some [x, y] →
      argWord H.env H.faces x = .ok wx → argWord H.env H.faces y = .ok wy →
      Proper wx.terms ∧ Proper wy.terms ∧
        (eval (H.view (H.row k p)) wx = eval (H.view (H.row k p)) wy → v = .ofBool true)) ∧
    ∀ (s cc place : ℕ) (pf : Certificate.Place),
      (H.env.table.nodes[k]?).map (·.op) = some (.prim "bit".toList) →
      (H.env.table.nodes[k]?).map (·.args) = some [.node s, .const cc] →
      H.env.cx.consts[cc]? = some (.int place) →
      faceOf H.env (s - H.env.base.nodes) = some pf → place < pf.count →
      ∃ b, v = .ofBool b ∧
        H.t.virtualTrace H.P (H.o.columns + (pf.first + place)) (H.row k p) = bit b

/-- The run simulation of the seat's table in the held block, G's run on `tape`. -/
def sim (g : Graph) (pl : Graph.Placed) (tape : List (Option Graph.Value)) : Sim :=
  ⟨g, H.env, H.cl, pl, tape, H.good tape⟩

/-- Fixed columns the seat pins in its table of Π. -/
def pins : List FixedColumn :=
  seatFixed H.t H.o (fixedColumns H.env.cx H.t H.o.columns H.env.body).length

/-- What the checker's acceptance and the trace give the seat. -/
structure Facts : Prop where
  trace : H.t.Holds H.P H.nv H.pub
  expander : H.t.ExpanderFits
  layout : H.t.virtualLayout = expandedLayout H.t
  shapes : (H.t.fixed.all fun f => !(f.shape matches .lastRow | .custom _)) = true
  fit : H.h.blocks * H.h.block ≤ 2 ^ H.nv
  inside : H.blk < H.h.blocks
  pass : nodePass H.env H.o (Arena.of H.t.ast rootCap tableBudget symbolTerms) =
    .ok (H.faces, H.entries)
  facesOk : facesHold H.env H.t H.o = .ok ()
  pinsOk : SeatPins H.t H.pins
  copiesOk : copiesClasses H.env H.cl H.o H.h H.n H.env.body (fixedRows H.pins H.h H.n)
    H.cutBound = .ok ()
  valuesOk : valuesClasses H.env H.cl H.t H.o H.h H.n H.env.body (fixedRows H.pins H.h H.n)
    H.cutBound = .ok ()
  rootsOk : roots H.env H.cl H.t H.o (Arena.of H.t.ast rootCap tableBudget symbolTerms) = .ok ()
  liveOk : classLiveness H.env = .ok H.cl
  classesOk : passClasses H.env.cx H.env.index H.env.table H.env.base H.env.body
    (fixedRows H.pins H.h H.n) H.cutBound = .ok H.env.lcs
  guardedOk : Guards H.env
  blockOk : inBlockClasses H.env H.cl H.h = .ok ()
  gatedOk : Gated H.env H.t H.o H.h H.n H.env.body
  claimsOk : ∀ cs ∈ claims H.env.cx H.env.body,
    fits H.env.index H.t.virtualLayout H.o.columns H.width cs = .ok ()
  inc : increasing (H.env.body.faces.map (·.index)) = true
  range : ∀ p ∈ H.env.body.faces, H.env.base.nodes ≤ p.index ∧
    p.index < H.env.base.nodes + H.env.table.nodes.length
  count : ∀ p ∈ H.env.body.faces, p.count ≤ 256
  placedSome : ∀ p ∈ H.env.body.faces, ∀ node,
    H.env.table.nodes[p.index - H.env.base.nodes]? = some node → ∀ R, R < 2 ^ H.nv →
      ∃ val : Graph.Value, val.scalar = node.ty ∧ Fits val ∧
        Hold (H.view R) (placed H.o p node.ty false) val
  arith : ∀ node ∈ H.env.table.nodes, arithmetic node.ty = true
  context : H.env.cx = Context.of H.env.cx.graph
  tableAt : H.env.cx.graph.tables[H.env.index]? = some H.env.table
  baseOf : H.env.base = base H.env.cx.graph H.env.index
  typesOk : types H.env.cx.graph = .ok ()
  orderedOk : ordered H.env.index H.env.table H.env.base = .ok ()
  blocks : ∀ l ∈ H.env.body.loops, 0 < l.block
  boundariesOk : ∃ next declared opens, pairOpened H.env = .ok opens ∧
    boundaries H.env H.cl H.t H.o next declared H.env.body opens = .ok ()
  main : H.env.index = 0 → H.h.blocks = 1
  loopsLen : H.env.body.loops.length = H.env.table.loops.length
  envOf : H.env = Env.of H.env.cx H.env.index H.env.table H.env.base H.env.body H.env.lcs

variable {H}

/-- Faces hold a value on a row of the trace read
through the table's arena exactly where they hold it. -/
theorem view_through {R : ℕ} {f : Faces} {v : Graph.Value} :
    Hold (H.view R) (f.through (Arena.of H.t.ast rootCap tableBudget symbolTerms)) v ↔
      Hold (H.view R) f v :=
  rowView_through

/-- The run simulation's agreement gives the trace's: each value it holds fits, and its faces hold
it. -/
theorem agrees_reads {g : Graph} {pl : Graph.Placed} {tape : List (Option Graph.Value)}
    {r : Graph.Run} {sc : Option ℕ} {q n : ℕ} (ha : (H.sim g pl tape).Agrees r sc q n) :
    Agrees H.env H.cl H.faces H.t.ast (H.t.virtualTrace H.P) (2 ^ H.nv) H.h.block H.blk pl r sc q
      n := by
  intro k hk p hp hl
  obtain ⟨v, hv, hs, hfit, hhold, -⟩ := ha k hk p hp hl
  exact ⟨v, hv, hs, hfit, hhold⟩

/-- Class liveness of a held seat is closed under the reads of its table. -/
theorem closed (hf : H.Facts) : H.cl.Closed H.env := by
  have hp := hf.classesOk
  have hord := hf.orderedOk
  rw [hf.baseOf] at hp hord
  exact classLiveness_closed hf.context hp hf.loopsLen hord hf.blocks
    (by rw [← hf.baseOf]; exact hf.envOf) hf.liveOk

/-- Environment of a held seat holds each node's scope in its table. -/
theorem scopes (hf : H.Facts) {k : ℕ} (hk : k < H.env.table.nodes.length) :
    (H.env.scopes[k]?).getD none = Check.scope H.env.table (H.env.base.nodes + k) := by
  rw [hf.envOf]
  exact scopes_of hk

/-- Every live read the class liveness of a held seat records is one its copies serve. -/
theorem copied (hf : H.Facts) {k q row : ℕ} (hread : H.cl.Reads H.env k q row) :
    CopiedRead H.env H.t H.o H.h H.n k q row :=
  copiesClasses_read hf.pinsOk hf.classesOk hf.loopsLen (fun _ hk => scopes hf hk)
    (congrArg Env.classIndex hf.envOf) hf.copiesOk hread

/-- Node of a held seat live in a frame runs on the first pass of some class of its scope. -/
theorem runs_somewhere (hf : H.Facts) {k q : ℕ} (hk : k < H.env.table.nodes.length)
    (hl : H.cl.Live H.env k q) : runsNowhereClasses H.env k = false := by
  have hp := hf.classesOk
  rw [hf.baseOf] at hp
  have henv : H.env = Env.of H.env.cx H.env.index H.env.table (base H.env.cx.graph H.env.index)
      H.env.body H.env.lcs := by
    rw [← hf.baseOf]
    exact hf.envOf
  rw [henv, runsNowhere_classes hf.context hp hf.loopsLen hk, ← henv]
  exact runsNowhere_live (closed hf) hl

/-- A live node's row lies on the trace. -/
theorem row_lt (hf : H.Facts) {k q : ℕ} (hl : H.cl.Live H.env k q) :
    H.row k q < 2 ^ H.nv := by
  have hown := inBlockClasses_live (congrArg Env.classIndex hf.envOf) hf.blockOk hl
  have hmul := Nat.mul_le_mul_right H.h.block (show H.blk + 1 ≤ H.h.blocks from hf.inside)
  rw [Nat.add_mul, Nat.one_mul] at hmul
  have := hf.fit
  unfold row
  omega

/-- On a row its group's `needed` lists, the control bit of the group's gate is set, in the held
block. -/
theorem gate_on (hf : H.Facts) {r : Certificate.Roots} (hr : r ∈ H.env.body.roots)
    (hk : r.kind ≠ .pin) {s : ℕ} (hs : r.gate = .bit s) {row : ℕ}
    (hrow : ∀ rows, needed H.env H.env.body r = .ok rows → row ∈ rows) {c : Poly}
    (hc : Check.control H.env H.o s = .ok c) :
    eval (H.view (H.blk * H.h.block + row)) c = 1 ∧ Proper c.terms := by
  obtain ⟨s', control, shape, rows, hfind, hpin, hrows, hall⟩ := hf.gatedOk.groups r hr hk s hs
  obtain ⟨hlt, hne⟩ := hall _ (hrow rows hrows)
  have hne := hne H.blk hf.inside
  obtain ⟨s'', col, hfind', rfl⟩ := control_column hc
  rw [hfind, Option.some.injEq, Prod.mk.injEq] at hfind'
  obtain ⟨-, rfl⟩ := hfind'
  have hR : H.blk * H.h.block + row < 2 ^ H.nv := by
    have hmul := Nat.mul_le_mul_right H.h.block (show H.blk + 1 ≤ H.h.blocks from hf.inside)
    rw [Nat.add_mul, Nat.one_mul] at hmul
    have := hf.fit
    omega
  obtain ⟨e, p⟩ := eval_column (ast := H.t.ast) (H.t.virtualTrace H.P) (2 ^ H.nv)
    (H.blk * H.h.block + row) H.o control
  refine ⟨?_, p⟩
  show eval (rowView _ _ _ _) _ = 1
  rw [e]
  have hpinned := pinned_value hf.trace.2.2.2 hf.shapes hpin hR H.n
  have hbit := cell_contains hf.trace hf.expander hf.layout
    (gate_layout hf.claimsOk (List.mem_of_find?_eq_some hfind)) hR
  rw [Nat.add_zero] at hbit
  rcases bit_of_contains hbit with h0 | h1
  · exfalso
    apply hne
    show FixedShape.valueAtRow (H.blk * H.h.block + row) H.n shape = 0
    rw [← hpinned, h0]
  · exact h1

/-- On a live node's row, the control bit of each gated entry or define group of the node is set. -/
theorem control_on (hf : H.Facts) {k q : ℕ} (hl : H.cl.Live H.env k q)
    {r : Certificate.Roots} (hr : r ∈ H.env.body.roots) (hkind : r.kind = .entry ∨ r.kind = .define)
    (hd : r.demand = .node (H.env.base.nodes + k)) {s : ℕ} (hs : r.gate = .bit s) {c : Poly}
    (hc : Check.control H.env H.o s = .ok c) :
    eval (H.view (H.row k q)) c = 1 ∧ Proper c.terms := by
  obtain ⟨_, -, hruns, -, -⟩ := closed hf
  exact gate_on hf hr (by rcases hkind with h | h <;> rw [h] <;> decide) hs
    (fun rows hrows => needed_node hkind hd hrows (hruns k q hl)) hc

/-- On a live node's row, every define group of the node is gated on. -/
theorem define_on (hf : H.Facts) {k q : ℕ} (hl : H.cl.Live H.env k q) :
    ∀ r ∈ H.env.body.roots, r.kind = .define → r.demand = .node (H.env.base.nodes + k) →
      ∀ s c, r.gate = .bit s → Check.control H.env H.o s = .ok c →
        eval (H.view (H.row k q)) c ≠ 0 := by
  intro r hr hk hd s c hs hc
  rw [(control_on hf hl hr (.inr hk) hd hs hc).1]
  exact one_ne_zero

/-- On a live node's row, the gating its entry's checks hold under is on. -/
theorem gating_on (hf : H.Facts) {k q : ℕ} (hk : k < H.env.table.nodes.length)
    (hl : H.cl.Live H.env k q) :
    ∀ (e : Entry) (lw : Lowered) (s : Site), gatingFor H.env H.o k e lw = .ok s.gating →
      writesChecks e.lowering = true → GateOn (H.view (H.row k q)) s := by
  intro e lw s hg hw
  unfold gatingFor at hg
  simp only [hw, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hg
  split at hg
  · rename_i sel hsome
    obtain ⟨c, hc, hg⟩ := bind_ok.mp hg
    simp only [pure, Except.pure, Except.ok.injEq] at hg
    unfold GateOn
    rw [← hg]
    obtain ⟨r, hr, hrs⟩ := List.exists_of_findSome?_eq_some hsome
    rw [List.mem_filter] at hr
    obtain ⟨hr, hrk⟩ := hr
    simp only [Bool.and_eq_true, beq_iff_eq] at hrk
    split at hrs
    · rename_i sel' hgate
      cases hrs
      exact control_on hf hl hr (.inl hrk.1) hrk.2 hgate hc
    · cases hrs
  · split at hg
    · simp only [pure, Except.pure, Except.ok.injEq] at hg
      unfold GateOn
      rw [← hg]
      trivial
    · obtain ⟨⟨⟩, hreq, -⟩ := bind_ok.mp hg
      rw [require_ok, runs_somewhere hf hk hl] at hreq
      cases hreq

/-- The roots `roots` accepts, on the trace: every entry's holds and checks and one template of
every other group vanish on every row, and the groups G's run needs are demanded. -/
theorem rooted (hf : H.Facts) :
    (∀ (k : ℕ) (low : Lowered), H.entries[k]? = some (some low) → ∀ row, row < 2 ^ H.nv →
      (∀ p ∈ low.holds, eval (H.view row) p = 0) ∧ ∀ p ∈ low.checks, eval (H.view row) p = 0) ∧
    (∀ r ∈ H.env.body.roots, (∀ m, r.kind = .entry → r.demand = .node m → False) →
      ∃ wants, groupTemplates H.env H.o H.faces H.entries r = .ok wants ∧ ∃ w ∈ wants,
        (∀ p ∈ w, Proper p.terms) ∧
          ∀ row, row < 2 ^ H.nv → ∀ p ∈ w, eval (H.view row) p = 0) ∧
    demandedClasses H.env H.cl H.entries = .ok () := by
  obtain ⟨faces, entries, hpass, hv, hg, hd, -⟩ := roots_hold hf.rootsOk hf.trace.2.1
  rw [hf.pass, Except.ok.injEq, Prod.mk.injEq] at hpass
  obtain ⟨rfl, rfl⟩ := hpass
  exact ⟨hv, hg, hd⟩

/-- G's constants are the context's. -/
theorem consts_of (hf : H.Facts) : H.env.cx.consts = H.env.cx.graph.consts.toArray := by
  rw [hf.context]
  rfl

/-- Every value the run holds is of its node's type in G's context. -/
theorem typed_context (hf : H.Facts) {g : Graph} {pl : Graph.Placed}
    {tape : List (Option Graph.Value)} (wf : (H.sim g pl tape).WF) {r : Graph.Run}
    (ht : (H.sim g pl tape).Typed r) :
    ∀ m v, r.value pl m = some v → ∃ node, H.env.cx.nodes[m]? = some node ∧ v.scalar = node.ty := by
  intro m v hv
  have hm : pl.node ≤ m := by
    unfold Graph.Run.value at hv
    split at hv
    · assumption
    · cases hv
  have hnode : pl.node = H.env.base.nodes := wf.node
  rw [hnode] at hm
  obtain ⟨hs, -⟩ := ht (m - H.env.base.nodes) v (by
    show r.value pl (H.env.base.nodes + (m - H.env.base.nodes)) = some v
    rw [Nat.add_sub_cancel' hm]
    exact hv)
  by_cases hk : m - H.env.base.nodes < H.env.table.nodes.length
  · refine ⟨H.env.table.nodes[m - H.env.base.nodes], ?_, ?_⟩
    · have := context_nodes hf.tableAt hk
      rw [← hf.context, ← hf.baseOf, Nat.add_sub_cancel' hm] at this
      exact this
    · rw [hs]
      simp [Sim.ty, sim, List.getElem?_eq_getElem hk]
  · exfalso
    have hint : (H.sim g pl tape).ty (m - H.env.base.nodes) = .int 0 := by
      simp [Sim.ty, sim, List.getElem?_eq_none (Nat.le_of_not_lt hk)]
    rw [hint] at hs
    cases v <;> simp [Graph.Value.scalar] at hs

/-- A folded `=`, on a run that agrees before it, its operands
read as `os`: its operands' words are proper, and the value G's
`=` gives is true where they agree on its row. -/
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
    (closed hf) hf.inc hf.range hf.count hf.placedSome hf.inside hk (.inl ⟨name, hop⟩) hord
    (agrees_reads ha) hl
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

/-- A `bit` of a node kept in bits, at a place inside them, from its operand held on its own
row: the operand's bit column at that place holds the bit there. -/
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

/-- A live builtin, on a run that agrees before it: G's run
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
    (closed hf) hf.inc hf.range hf.count hf.placedSome hf.inside hk (.inl ⟨name, hop'⟩) hord
    (agrees_reads ha) hl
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

/-- Only a builtin is folded into its assertion. -/
theorem asserted_prim {env : Env} {k : ℕ} {node : Graph.Node}
    (hnode : env.table.nodes[k]? = some node) (hna : asserted env (env.base.nodes + k) = true) :
    ∃ name, node.op = .prim name := by
  unfold asserted at hna
  rw [Env.nodes_getElem?, Nat.add_sub_cancel_left, hnode] at hna
  simp only [Option.map_some, Bool.and_eq_true] at hna
  obtain ⟨⟨⟨h, -⟩, -⟩, -⟩ := hna
  revert h
  cases node.op <;> simp

/-- A live select, on a run that agrees before it: G's run gives it the arm its condition picks, a
value of its type that fits it, good on its row. -/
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
    (closed hf) hf.inc hf.range hf.count hf.placedSome hf.inside hk (.inr (.inl hop')) hord
    (agrees_reads ha) hl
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

/-- A live commit, on a run that agrees before it: G's run gives it its argument's value, of its
type and fitting it, good on its row. -/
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
    (closed hf) hf.inc hf.range hf.count hf.placedSome hf.inside hk (.inr (.inr (.inr hop')))
    hord (agrees_reads ha) hl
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

/-- Each hint has a value of its type that fits it, good where the hint is live. -/
theorem hints (hf : H.Facts) (g : Graph) (pl : Graph.Placed) (tape : List (Option Graph.Value)) :
    (H.sim g pl tape).Hints := by
  intro k node q hnode hop
  have hnode' : H.env.table.nodes[k]? = some node := hnode
  have hk : k < H.env.table.nodes.length := (List.getElem?_eq_some_iff.mp hnode).1
  have hnk : H.env.table.nodes[k] = node := (List.getElem?_eq_some_iff.mp hnode).2
  obtain ⟨v0, hv0, hf0, -, -⟩ :=
    ofNumber_fits (hf.arith node (List.mem_of_getElem? hnode)) (n := 0) (Nat.two_pow_pos _)
  have hs0 : v0.scalar = node.ty := ofNumber_scalar hv0
  by_cases hl : H.cl.Live H.env k q
  · have hR := row_lt hf hl
    have hfaces := faces_kept hf.pass hk (by rw [hnk, hop]; simp)
    rw [hnk] at hfaces
    cases hown : ownFaces H.env H.o (H.env.base.nodes + k) node.ty with
    | none =>
      exact ⟨v0, hs0, hf0, fun _ => ⟨hf0, by
        show Hold _ (H.faces.getD k default) v0
        rw [hfaces, hown]
        exact hold_empty _ _, fun c _ h => by simp [hnode', hop] at h,
          fun slot h => by simp [hnode', hop] at h,
          fun _ _ _ _ hna => absurd (asserted_prim hnode' hna) (by simp [hop]),
          fun _ _ _ _ h => by simp [hnode', hop] at h⟩⟩
    | some f =>
      simp only [ownFaces, Option.map_eq_some_iff] at hown
      obtain ⟨p, hfind, rfl⟩ := hown
      have hp : p ∈ H.env.body.faces := List.mem_of_find?_eq_some hfind
      have hidx : p.index = H.env.base.nodes + k := by
        have := List.find?_some hfind
        simpa using this
      obtain ⟨val, hvs, hvf, hvh⟩ := hf.placedSome p hp node
        (by rw [hidx, Nat.add_sub_cancel_left]; exact hnode) _ hR
      refine ⟨val, hvs, hvf, fun _ => ⟨hvf, ?_, fun c _ h => by simp [hnode', hop] at h,
        fun slot h => by simp [hnode', hop] at h,
        fun _ _ _ _ hna => absurd (asserted_prim hnode' hna) (by simp [hop]),
        fun _ _ _ _ h => by simp [hnode', hop] at h⟩⟩
      show Hold _ (H.faces.getD k default) val
      rw [hfaces]
      simp only [ownFaces, hfind, Option.map_some, Option.getD_some]
      exact view_through.mpr hvh
  · exact ⟨v0, hs0, hf0, fun h => absurd h hl⟩

end Held

end Heka.Sound
