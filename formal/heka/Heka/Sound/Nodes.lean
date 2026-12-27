-- SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
-- SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
-- SPDX-License-Identifier: MIT OR Apache-2.0

module

public import Heka.Sound.Copies
public import Heka.Sound.Fits
public import Heka.Sound.Formed

/-!
# A node's faces hold its value

A node G's run evaluates on a row of the trace must give its readers faces that hold the value the
run gives it, wherever its operands' faces hold the values the run reads. For a builtin this is
`prim_hold`. The run's operands match the inputs the checker reads the node's arguments as
(`matches_of_run`), and each operand's faces hold on the row the value the lowering reads
(`op_holds`). The lowering's bridge (`dispatch_prim`) then gives the run's value on the lowering's
faces, a value that fits its type (`prim_fits`). A committed builtin's placement holds it through
its define roots (`defined_hold`), or through the result cell it shares with the placement
(`shared_cells`).

The other kinds follow the same pattern. A select's faces hold the arm its condition picks
(`select_node_hold`), and a committed select's placement holds it through its define roots
(`own_hold`). A commit's faces hold the value of its argument, whose word its faces are
(`commit_node_hold`, `argWord_hold`). The bit an entry reads off an argument is the value's bit
(`argBit_hold`). `Held` builds the node step's core from these.
-/

@[expose] public section

namespace Heka.Sound

open Statement Hekate Heka.Check

variable {ast : ConstraintAst GF256}

section Operands

theorem mapM_length {α β : Type} {f : α → Option β} :
    ∀ {l : List α} {ys : List β}, l.mapM f = some ys → ys.length = l.length
  | [], ys, h => by simp at h; subst h; rfl
  | a :: l, ys, h => by
    simp only [List.mapM_cons, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
    obtain ⟨b, -, bs, hbs, rfl⟩ := h
    simp [mapM_length hbs]

/-- A list each of whose elements `f` maps to a value maps to a list of them. -/
theorem mapM_of_forall {α β : Type} {f : α → Option β} :
    ∀ {l : List α}, (∀ a ∈ l, ∃ b, f a = some b) → ∃ bs, l.mapM f = some bs
  | [], _ => ⟨[], rfl⟩
  | a :: l, h => by
    obtain ⟨b, hb⟩ := h a List.mem_cons_self
    obtain ⟨bs, hbs⟩ := mapM_of_forall (fun x hx => h x (List.mem_cons_of_mem _ hx))
    exact ⟨b :: bs, by simp [List.mapM_cons, hb, hbs]⟩

/-- The operands G's run reads its arguments as match the inputs the checker reads them as. -/
theorem matches_of_run {cx : Context} {consts : List Graph.Constant} {pl : Graph.Placed}
    {r : Graph.Run} (hc : cx.consts = consts.toArray)
    (hty : ∀ m v, r.value pl m = some v → ∃ node, cx.nodes[m]? = some node ∧
      v.scalar = node.ty) :
    ∀ {args : List Graph.Arg} {inputs : List Input} {os : List Graph.Operand},
      args.mapM (inputOf cx) = some inputs →
      args.mapM (Graph.operand consts pl r) = some os → List.Forall₂ Matches inputs os
  | [], inputs, os, hi, ho => by
    simp at hi ho
    subst hi ho
    exact .nil
  | a :: args, inputs, os, hi, ho => by
    simp only [List.mapM_cons, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at hi ho
    obtain ⟨i, hia, is, his, rfl⟩ := hi
    obtain ⟨o, hoa, os', hos, rfl⟩ := ho
    refine .cons ?_ (matches_of_run hc hty his hos)
    cases a with
    | node m =>
      simp only [inputOf, Option.map_eq_some_iff] at hia
      obtain ⟨node, hnode, rfl⟩ := hia
      simp only [Graph.operand, Option.map_eq_some_iff] at hoa
      obtain ⟨v, hv, rfl⟩ := hoa
      obtain ⟨node', hnode', hs⟩ := hty m v hv
      rw [hnode] at hnode'
      cases hnode'
      exact ⟨v, rfl, hs⟩
    | const c =>
      simp only [inputOf, Option.map_eq_some_iff, hc, List.getElem?_toArray] at hia
      obtain ⟨k, hk, rfl⟩ := hia
      simp only [Graph.operand, hk, bind, Option.bind_some] at hoa
      cases k with
      | int n =>
        simp only [Option.some.injEq] at hoa
        subst hoa
        rfl
      | bool b =>
        simp only [Graph.Value.ofConstant, Option.map_some, Option.some.injEq] at hoa
        subst hoa
        refine ⟨_, rfl, rfl, ?_⟩
        cases b <;> rfl
      | word w v =>
        simp only [Graph.Value.ofConstant, Graph.Value.ofNumber] at hoa
        split at hoa
        · rename_i hlt
          simp only [Option.map_some, Option.some.injEq] at hoa
          subst hoa
          exact ⟨_, rfl, rfl, by simp [Graph.Value.number, Nat.mod_eq_of_lt hlt]⟩
        · simp at hoa
      | field t v =>
        simp only [Graph.Value.ofConstant, Graph.Value.ofNumber] at hoa
        split at hoa
        · simp only [Option.map_some, Option.some.injEq] at hoa
          subst hoa
          exact ⟨_, rfl, rfl, rfl⟩
        · simp at hoa

/-- The values G's run reads a node's arguments as fit their types: a node's where the run holds
fitting values, a constant's where its type is arithmetic. -/
theorem operands_fit {cx : Context} {consts : List Graph.Constant} {pl : Graph.Placed}
    {r : Graph.Run} (hc : cx.consts = consts.toArray) :
    ∀ {args : List Graph.Arg} {inputs : List Input} {os : List Graph.Operand},
      args.mapM (inputOf cx) = some inputs →
      (inputs.all fun i => (i.scalar.map arithmetic).getD true) = true →
      (∀ m, Graph.Arg.node m ∈ args → ∀ v, r.value pl m = some v → Fits v) →
      args.mapM (Graph.operand consts pl r) = some os →
      ∀ v, Graph.Operand.value v ∈ os → Fits v
  | [], inputs, os, _, _, _, ho => by
    simp at ho
    subst ho
    intro v hv
    cases hv
  | a :: args, inputs, os, hi, harith, hnodes, ho => by
    simp only [List.mapM_cons, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at hi ho
    obtain ⟨i, hia, is, his, rfl⟩ := hi
    obtain ⟨o, hoa, os', hos, rfl⟩ := ho
    simp only [List.all_cons, Bool.and_eq_true] at harith
    intro v hv
    rcases List.mem_cons.mp hv with rfl | hv
    · cases a with
      | node m =>
        simp only [Graph.operand, Option.map_eq_some_iff, Graph.Operand.value.injEq] at hoa
        obtain ⟨v', hv', rfl⟩ := hoa
        exact hnodes m List.mem_cons_self _ hv'
      | const c =>
        simp only [inputOf, Option.map_eq_some_iff, hc, List.getElem?_toArray] at hia
        obtain ⟨k, hk, rfl⟩ := hia
        simp only [Graph.operand, hk, bind, Option.bind_some] at hoa
        cases k with
        | int n => cases hoa
        | bool b =>
          simp only [Graph.Value.ofConstant, Option.map_some, Option.some.injEq,
            Graph.Operand.value.injEq] at hoa
          subst hoa
          exact fits_bool b
        | word w x =>
          simp only [Graph.Value.ofConstant, Graph.Value.ofNumber] at hoa
          split at hoa
          · simp only [Option.map_some, Option.some.injEq, Graph.Operand.value.injEq] at hoa
            subst hoa
            simp only [Input.scalar, Option.map_some, Option.getD_some, arithmetic,
              Bool.and_eq_true, decide_eq_true_eq] at harith
            exact fits_word (by omega) _
          · simp at hoa
        | field t x =>
          simp only [Graph.Value.ofConstant, Graph.Value.ofNumber] at hoa
          split at hoa
          · rename_i hlt
            simp only [Option.map_some, Option.some.injEq, Graph.Operand.value.injEq] at hoa
            subst hoa
            exact fits_field hlt
          · simp at hoa
    · exact operands_fit hc his harith.2 (fun m hm => hnodes m (List.mem_cons_of_mem _ hm)) hos
        v hv

/-- An entry's operand as its site reads it, against G's run's: a node's value its faces hold on
the row, a constant's value its constant faces, a static integer the value of its number at the
width the entry reads it. -/
theorem op_holds {env : Env} {pre : Array Faces} {e : Entry} {args : List Graph.Arg}
    {consts : List Graph.Constant} (hc : env.cx.consts = consts.toArray)
    {inputs : List Input} (hinputs : args.mapM (inputOf env.cx) = some inputs)
    (harith : (inputs.all fun i => (i.scalar.map arithmetic).getD true) = true)
    {pl : Graph.Placed} {r : Graph.Run} {V : ℕ → GF256}
    {j : ℕ} (hj : j < e.operands) {a : Graph.Arg} (hja : args[j]? = some a)
    (hval : ∀ m, a = .node m → ∃ v, r.value pl m = some v ∧ Fits v ∧
      Hold V (pre.getD (m - env.base.nodes) default) v)
    {o : Graph.Operand} (hop : Graph.operand consts pl r a = some o) {sc : Graph.Scalar}
    (hint : ∀ n, o = .int n → ∃ val, Graph.Value.ofNumber sc n = some val ∧ Fits val ∧
      val.number = n ∧ val.width = e.widths.getD j 0) :
    ∃ val, ValueOf sc o val ∧ Fits val ∧
      Hold V ((operandFaces env pre e args).getD j default) val := by
  obtain ⟨i, hi, hia⟩ := mapM_getElem? hinputs j a hja
  rcases a with m | c
  · have hf : (operandFaces env pre e args).getD j default =
        pre.getD (m - env.base.nodes) default := by
      simp [operandFaces, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_zipIdx,
        hj, hja]
    rw [hf]
    simp only [Graph.operand, Option.map_eq_some_iff] at hop
    obtain ⟨v, hv, rfl⟩ := hop
    obtain ⟨v', hv', hfit, hhold⟩ := hval m rfl
    rw [hv] at hv'
    cases hv'
    exact ⟨v, .inl rfl, hfit, hhold⟩
  · cases hk : consts[c]? with
    | none =>
      simp [Graph.operand, hk] at hop
    | some k =>
      have hk' : env.cx.consts[c]? = some k := by rw [hc]; simpa using hk
      simp only [Graph.operand, hk, bind, Option.bind_some] at hop
      simp only [inputOf, hk', Option.map_some, Option.some.injEq] at hia
      have hai : (i.scalar.map arithmetic).getD true = true :=
        List.all_eq_true.mp harith i (List.mem_of_getElem? hi)
      cases k with
      | int n =>
        simp only [Option.some.injEq] at hop
        subst hop
        have hf : (operandFaces env pre e args).getD j default =
            Faces.ofConst n (e.widths.getD j 0) := by
          simp [operandFaces, List.getD_eq_getElem?_getD, List.getElem?_map,
            List.getElem?_zipIdx, hj, hja, hk']
        rw [hf]
        obtain ⟨val, hval, hfit, hnum, hwid⟩ := hint n rfl
        refine ⟨val, .inr ⟨n, rfl, hval⟩, hfit, ?_⟩
        rw [← hnum, ← hwid]
        exact ofConst_hold V hfit
      | bool b =>
        simp only [Graph.Value.ofConstant, Option.map_some, Option.some.injEq] at hop
        subst hop
        have hf : (operandFaces env pre e args).getD j default =
            Faces.ofConst (if b then 1 else 0) 1 := by
          simp [operandFaces, List.getD_eq_getElem?_getD, List.getElem?_map,
            List.getElem?_zipIdx, hj, hja, hk']
        rw [hf]
        refine ⟨_, .inl rfl, fits_bool b, ?_⟩
        have := ofConst_hold V (fits_bool b)
        cases b <;> exact this
      | word w v =>
        simp only [Graph.Value.ofConstant, Graph.Value.ofNumber] at hop
        split at hop
        · rename_i hlt
          simp only [Option.map_some, Option.some.injEq] at hop
          subst hop
          have hf : (operandFaces env pre e args).getD j default = Faces.ofConst v w := by
            simp [operandFaces, List.getD_eq_getElem?_getD, List.getElem?_map,
              List.getElem?_zipIdx, hj, hja, hk']
          rw [hf]
          subst hia
          simp only [Input.scalar, Option.map_some, Option.getD_some, arithmetic,
            Bool.and_eq_true, decide_eq_true_eq] at hai
          have hfit := fits_word (n := w) (by omega) (BitVec.ofNat w v)
          refine ⟨_, .inl rfl, hfit, ?_⟩
          have := ofConst_hold V hfit
          simpa [Graph.Value.number, Graph.Value.width, Nat.mod_eq_of_lt hlt] using this
        · simp at hop
      | field t v =>
        simp only [Graph.Value.ofConstant, Graph.Value.ofNumber] at hop
        split at hop
        · rename_i hlt
          simp only [Option.map_some, Option.some.injEq] at hop
          subst hop
          have hf : (operandFaces env pre e args).getD j default =
              Faces.ofConst v (towerBits t) := by
            simp [operandFaces, List.getD_eq_getElem?_getD, List.getElem?_map,
              List.getElem?_zipIdx, hj, hja, hk']
          rw [hf]
          have hfit := fits_field hlt
          refine ⟨_, .inl rfl, hfit, ?_⟩
          have := ofConst_hold V hfit
          simpa [Graph.Value.number, Graph.Value.width, towerBits_eq] using this
        · simp at hop

/-- A static integer among an entry's operands is one of a builtin's first two arguments: a slice
takes none among its operands. -/
theorem int_operand_lt {name : List Char} {ty : Graph.Scalar} {inputs : List Input} {e : Entry}
    (h : entryOf (.prim name) ty inputs = some e) {j n : ℕ} (hj : j < e.operands)
    (hn : inputs[j]? = some (.int n)) : j < 2 := by
  obtain ⟨operand, -, hlow, -, -, -, -, -, -, hints⟩ := entryOf_prim h
  obtain ⟨hns, -⟩ := hints j n hj hn
  have hle := loweringOf_operands hlow
  rcases loweringOf_cases hlow with ⟨-, hs⟩ | ⟨-, -, hc⟩
  · obtain ⟨a, b, t, hlw⟩ := sliceOf_lowering hs
    exact absurd hlw (hns a b t)
  · rcases hc with ⟨_, -, hlen, -⟩ | ⟨_, -, hlen, -⟩ | ⟨_, -, hlen, -⟩ | ⟨_, -, hlen, -⟩ <;> omega

/-- A number below `2 ^ w` is a value of a word or element type of `w` bits, fitting it. -/
theorem ofNumber_fits {sc : Graph.Scalar} (hsc : arithmetic sc = true) {n : ℕ}
    (hn : n < 2 ^ scalarBits sc) :
    ∃ val, Graph.Value.ofNumber sc n = some val ∧ Fits val ∧ val.number = n ∧
      val.width = scalarBits sc := by
  cases sc with
  | word w =>
    simp only [arithmetic, Bool.and_eq_true, decide_eq_true_eq] at hsc
    simp only [scalarBits] at hn
    refine ⟨.word w (BitVec.ofNat w n), by simp [Graph.Value.ofNumber, hn],
      fits_word (by omega) _, ?_, rfl⟩
    simp [Graph.Value.number, Nat.mod_eq_of_lt hn]
  | field t =>
    simp only [scalarBits] at hn
    rw [towerBits_eq] at hn
    refine ⟨.field t n, by simp [Graph.Value.ofNumber, hn], fits_field hn, rfl, ?_⟩
    simp [Graph.Value.width, scalarBits, towerBits_eq]
  | int i => simp [arithmetic] at hsc

end Operands

section Lowerings

/-- Every lowering gives a word where its readers need one. -/
theorem lower_word (e : Entry) (s : Site) (h : s.needWord = true) :
    ((lower e s).out.word).isSome := by
  unfold lower
  dsimp only
  split <;> simp_all [Site.give, Site.giveBit]
  split <;> simp

/-- A lowering's holds and checks are the same whatever word its readers need. -/
theorem lower_needWord (e : Entry) (s : Site) (b : Bool) :
    (lower e { s with needWord := b }).holds = (lower e s).holds ∧
      (lower e { s with needWord := b }).checks = (lower e s).checks := by
  have hc : ({ s with needWord := b } : Site).check = s.check := rfl
  unfold lower
  dsimp only
  split <;> simp [Site.op, Site.cell, Site.check, Site.zeroOff, hc]

/-- A lowering whose result is its one committed cell reads its operands the same whatever word
its readers need. -/
theorem validates_resultCell {e : Entry} (h : resultCell e.lowering = true) (ops : List Faces)
    (nw nw' nb : Bool) : validates e ops nw nb = validates e ops nw' nb := by
  unfold validates
  unfold resultCell at h
  split at h <;> simp_all [readsOf]

/-- A lowering whose result is its one committed cell gives that cell as its word. -/
theorem resultCell_word {e : Entry} (h : resultCell e.lowering = true) (s : Site) :
    (lower e { s with needWord := true }).out.word = some (s.cell 0) := by
  unfold resultCell at h
  unfold lower
  split at h <;> simp_all [Site.cell]

/-- The cells of a lowering whose result is its one committed cell, written into the node's
committed word: that word alone. -/
theorem shared_cells {env : Env} {o : Certificate.Offsets} {m : ℕ} {e : Entry} {w : Poly}
    {cells : List Poly} (hres : resultCell e.lowering = true)
    (h : cellsFor env o m e (some w) true = .ok cells) : cells = [w] := by
  unfold cellsFor at h
  simp only at h
  obtain ⟨⟨⟩, -, h⟩ := bind_ok.mp h
  obtain ⟨⟨⟩, -, h⟩ := bind_ok.mp h
  obtain ⟨res, hfold, h⟩ := bind_ok.mp h
  simp only [pure, Except.pure, Except.ok.injEq] at h
  unfold resultCell at hres
  split at hres <;> simp_all [cellsOf, List.foldlM_cons, List.foldlM_nil, pure, Except.pure,
    bind, Except.bind]

end Lowerings

section Defines

/-- Where `demandedClasses` accepts, a committed node whose entry
gives a word, run on some class, has a group of define roots. -/
theorem demandedClasses_define {env : Env} {cl : ClassLiveness}
    {entries : Array (Option Lowered)} (h : demandedClasses env cl entries = .ok ()) {k : ℕ}
    {low : Lowered} (hlow : entries[k]? = some (some low)) (hw : low.out.word.isSome = true)
    (hc : (env.body.faces.find? (·.index == env.base.nodes + k)).isSome = true)
    (hruns : runsNowhereClasses env k = false) :
    ∃ r ∈ env.body.roots, r.kind = .define ∧ r.demand = .node (env.base.nodes + k) := by
  unfold demandedClasses at h
  simp only at h
  obtain ⟨⟨⟩, -, h⟩ := bind_ok.mp h
  obtain ⟨⟨⟩, hloop, -⟩ := bind_ok.mp h
  rw [← Array.forIn_toList, Array.toList_zipIdx] at hloop
  have hx := forIn_each (by yields) hloop _ (mem_zipIdx_of_getElem? hlow)
  simp only [Env.faceAt_eq, hc, hw, hruns, Bool.not_false, Bool.and_self, ↓reduceIte] at hx
  obtain ⟨⟨⟩, hreq, -⟩ := bind_ok.mp hx
  rw [require_ok, rootsSet_contains] at hreq
  exact hreq

/-- The template of a group of define roots: the node's placed word against its entry's word,
under the group's gate. -/
theorem define_template {env : Env} {o : Certificate.Offsets} {faces : Array Faces}
    {entries : Array (Option Lowered)} {r : Certificate.Roots} {m : ℕ}
    (hk : r.kind = .define) (hd : r.demand = .node m) {wants : List (List Poly)}
    (h : groupTemplates env o faces entries r = .ok wants) :
    ∃ low w p, entries[m - env.base.nodes]? = some (some low) ∧ low.out.word = some w ∧
      env.body.faces.find? (·.index == m) = some p ∧ ∃ ws, wants = [ws] ∧
      gatedBy env o r.gate
        [(placed o p (((env.table.nodes[m - env.base.nodes]?).map (·.ty)).getD (.int 0))
            false).wordOf + w] = .ok ws := by
  unfold groupTemplates at h
  simp only [hk, hd, Env.faceAt_eq, Env.nodes_getElem?] at h
  split at h
  · rename_i low hlow
    split at h
    · rename_i w hw
      cases hfind : List.find? (fun x => x.index == m) env.body.faces with
      | none =>
        rw [hfind] at h
        cases h
      | some p =>
        rw [hfind] at h
        simp only [pure, Except.pure, bind, Except.bind] at h
        split at h
        · cases h
        · rename_i ws hws
          simp only [Except.ok.injEq] at h
          exact ⟨low, w, p, hlow, hw, rfl, ws, h.symm, hws⟩
    · cases h
  · cases h

/-- A committed node whose entry gives a word: on a row its define roots' gate sets, its
placement holds the value its entry's word holds, where the placement holds some value of the
value's type there. -/
theorem defined_hold {env : Env} {cl : ClassLiveness} {o : Certificate.Offsets}
    {faces : Array Faces} {entries : Array (Option Lowered)} {VT : ℕ → ℕ → GF256} {height : ℕ}
    (hgroups : ∀ r ∈ env.body.roots, (∀ m, r.kind = .entry → r.demand = .node m → False) →
      ∃ wants, groupTemplates env o faces entries r = .ok wants ∧ ∃ w ∈ wants,
        (∀ p ∈ w, Proper p.terms) ∧
          ∀ row, row < height → ∀ p ∈ w, eval (rowView ast VT height row) p = 0)
    (hdem : demandedClasses env cl entries = .ok ())
    {k : ℕ} (hk : k < env.table.nodes.length) {low : Lowered}
    (hlow : entries[k]? = some (some low)) {w : Poly} (hw : low.out.word = some w)
    (hwp : Proper w.terms) {p : Certificate.Place}
    (hfind : env.body.faces.find? (·.index == env.base.nodes + k) = some p)
    (hcount : p.count ≤ 256) (hruns : runsNowhereClasses env k = false) {R : ℕ} (hR : R < height)
    (hon : ∀ r ∈ env.body.roots, r.kind = .define → r.demand = .node (env.base.nodes + k) →
      ∀ s c, r.gate = .bit s → Check.control env o s = .ok c →
        eval (rowView ast VT height R) c ≠ 0)
    {out : Graph.Value} (hout : Fits out) (hval : eval (rowView ast VT height R) w = face out)
    (hsome : ∃ val : Graph.Value, val.scalar = out.scalar ∧ Fits val ∧
      Hold (rowView ast VT height R) (placed o p env.table.nodes[k].ty false) val) :
    Hold (rowView ast VT height R) (placed o p env.table.nodes[k].ty false) out := by
  obtain ⟨r, hr, hkind, hdem'⟩ := demandedClasses_define hdem hlow (by rw [hw]; rfl)
    (by rw [hfind]; rfl) hruns
  obtain ⟨wants, hwants, w', hw', -, hvan⟩ :=
    hgroups r hr (fun m hk' _ => by rw [hkind] at hk'; cases hk')
  obtain ⟨low', w'', p', hlow', hw'', hfind', ws, rfl, hgated⟩ :=
    define_template hkind hdem' hwants
  rw [Nat.add_sub_cancel_left] at hlow' hgated
  rw [hlow, Option.some.injEq, Option.some.injEq] at hlow'
  subst hlow'
  rw [hw, Option.some.injEq] at hw''
  subst hw''
  rw [hfind, Option.some.injEq] at hfind'
  subst hfind'
  rw [List.mem_singleton] at hw'
  subst hw'
  have hk' : ((env.table.nodes[k]?).map (·.ty)).getD (.int 0) = env.table.nodes[k].ty := by
    simp [List.getElem?_eq_getElem hk]
  rw [hk'] at hgated
  obtain ⟨ea, pa⟩ := add_eval (rowView ast VT height R) (placed_proper o p _ false hcount) hwp
  have hx := gated_vanish hgated pa (hvan R hR) (fun s c hs hc => hon r hr hkind hdem' s c hs hc)
  rw [ea] at hx
  obtain ⟨val, hs, hfit, hhold⟩ := hsome
  refine committed_hold _ hhold hfit hout hs fun _ => ?_
  rw [← hval]
  exact CharTwo.add_eq_zero.mp hx

/-- A lowered node's faces, its placement where it is committed and its result shares no cell,
the lowering's otherwise: on a row its define roots' gate sets, they hold the value the lowering's
faces hold, where the placement holds some value of its type there. -/
theorem own_hold {env : Env} {cl : ClassLiveness} {o : Certificate.Offsets} {faces : Array Faces}
    {entries : Array (Option Lowered)} {VT : ℕ → ℕ → GF256} {height : ℕ}
    (hgroups : ∀ r ∈ env.body.roots, (∀ m, r.kind = .entry → r.demand = .node m → False) →
      ∃ wants, groupTemplates env o faces entries r = .ok wants ∧ ∃ w ∈ wants,
        (∀ p ∈ w, Proper p.terms) ∧
          ∀ row, row < height → ∀ p ∈ w, eval (rowView ast VT height row) p = 0)
    (hdem : demandedClasses env cl entries = .ok ()) (hcount : ∀ p ∈ env.body.faces, p.count ≤ 256)
    {k : ℕ} (hk : k < env.table.nodes.length) {e : Entry} {s : Site}
    (hnw : s.needWord = (entryNeeds env o (env.base.nodes + k) env.table.nodes[k].ty e).1)
    (hsh : sharesWord env o (env.base.nodes + k) env.table.nodes[k].ty e = false)
    (hkeep : entries[k]? = some (some (lower e s)))
    (hruns : runsNowhereClasses env k = false) {R : ℕ} (hR : R < height)
    (hon : ∀ r ∈ env.body.roots, r.kind = .define → r.demand = .node (env.base.nodes + k) →
      ∀ s c, r.gate = .bit s → Check.control env o s = .ok c →
        eval (rowView ast VT height R) c ≠ 0)
    (hsome : ∀ p, env.body.faces.find? (·.index == env.base.nodes + k) = some p →
      ∃ val : Graph.Value, val.scalar = env.table.nodes[k].ty ∧ Fits val ∧
        Hold (rowView ast VT height R) (placed o p env.table.nodes[k].ty false) val)
    {out : Graph.Value} (hfits : Fits out) (hsc : out.scalar = env.table.nodes[k].ty)
    (hhold : Hold (rowView ast VT height R) (lower e s).out out) :
    Hold (rowView ast VT height R)
      ((ownFaces env o (env.base.nodes + k) env.table.nodes[k].ty).getD (lower e s).out) out := by
  cases hown : ownFaces env o (env.base.nodes + k) env.table.nodes[k].ty with
  | none => exact hhold
  | some f =>
    simp only [Option.getD_some]
    obtain ⟨p, hfind, rfl⟩ : ∃ p, env.body.faces.find? (·.index == env.base.nodes + k) = some p ∧
        f = placed o p env.table.nodes[k].ty false := by
      simp only [ownFaces, Option.map_eq_some_iff] at hown
      obtain ⟨p, hp, hf⟩ := hown
      exact ⟨p, hp, hf.symm⟩
    obtain ⟨val, hvs, hvf, hvh⟩ := hsome p hfind
    have hnw' : s.needWord = true := by
      rw [hnw]
      simp [entryNeeds, hown, hsh]
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp (lower_word e s hnw')
    obtain ⟨hwv, -, -⟩ := hhold
    obtain ⟨ew, pw⟩ := hwv w (by rw [hw]; rfl)
    exact defined_hold hgroups hdem hk hkeep hw pw hfind
      (hcount p (List.mem_of_find?_eq_some hfind)) hruns hR hon hfits ew
      ⟨val, hvs.trans hsc.symm, hvf, hvh⟩

end Defines

section Builtins

/-- A builtin node G's run evaluates on a row where its checks' gate is on: where its operands'
faces hold on the row the values G's run reads, its lowering's faces hold the value G's run
gives, which G's run does give and which fits its type. -/
theorem prim_lowered {env : Env} {t : Table} {o : Certificate.Offsets} {P : ℕ → ℕ → GF256}
    {nv : ℕ} {pub : List GF256} (hP : t.Holds P nv pub) (hx : t.ExpanderFits)
    (hl : t.virtualLayout = expandedLayout t) {faces : Array Faces}
    {entries : Array (Option Lowered)} {cap budget least : ℕ}
    (hpass : nodePass env o (Arena.of t.ast cap budget least) = .ok (faces, entries))
    (hvanish : ∀ (k : ℕ) (low : Lowered), entries[k]? = some (some low) → ∀ row, row < 2 ^ nv →
      (∀ p ∈ low.holds, eval (rowView t.ast (t.virtualTrace P) (2 ^ nv) row) p = 0) ∧
        ∀ p ∈ low.checks, eval (rowView t.ast (t.virtualTrace P) (2 ^ nv) row) p = 0)
    (hcells : ∀ m p, env.body.cells.find? (·.index == m) = some p → ∀ j, j < p.count →
      t.virtualLayout[o.columns + (p.first + j)]? = some .bit)
    (hcount : ∀ p ∈ env.body.faces, p.count ≤ 256)
    {consts : List Graph.Constant} (hc : env.cx.consts = consts.toArray)
    {k : ℕ} (hk : k < env.table.nodes.length) {name : List Char}
    (hop : env.table.nodes[k].op = .prim name)
    (hna : asserted env (env.base.nodes + k) = false)
    (hord : ∀ m, Graph.Arg.node m ∈ env.table.nodes[k].args →
      env.base.nodes ≤ m ∧ m < env.base.nodes + k)
    {R : ℕ} (hR : R < 2 ^ nv)
    (hgate : ∀ (e : Entry) (lw : Lowered) (s : Site), gatingFor env o k e lw = .ok s.gating →
      writesChecks e.lowering = true → GateOn (rowView t.ast (t.virtualTrace P) (2 ^ nv) R) s)
    {pl : Graph.Placed} {r : Graph.Run}
    (hty : ∀ m v, r.value pl m = some v → ∃ node, env.cx.nodes[m]? = some node ∧
      v.scalar = node.ty)
    {os : List Graph.Operand}
    (hos : env.table.nodes[k].args.mapM (Graph.operand consts pl r) = some os)
    (hvals : ∀ m, Graph.Arg.node m ∈ env.table.nodes[k].args → ∃ v, r.value pl m = some v ∧
      Fits v ∧ Hold (rowView t.ast (t.virtualTrace P) (2 ^ nv) R) (faces.getD (m - env.base.nodes)
        default) v) :
    ∃ e s out,
      s.needWord = (entryNeeds env o (env.base.nodes + k) env.table.nodes[k].ty e).1 ∧
      cellsFor env o (env.base.nodes + k) e
        ((ownFaces env o (env.base.nodes + k) env.table.nodes[k].ty).map (·.wordOf))
        (sharesWord env o (env.base.nodes + k) env.table.nodes[k].ty e) = .ok s.cells ∧
      (resultCell e.lowering = true →
        Hold (rowView t.ast (t.virtualTrace P) (2 ^ nv) R) (lower e { s with needWord := true }).out
          out) ∧
      faces[k]? = some (((ownFaces env o (env.base.nodes + k) env.table.nodes[k].ty).getD
        (lower e s).out).through (Arena.of t.ast cap budget least)) ∧
      entries[k]? = some (some (if sharesWord env o (env.base.nodes + k) env.table.nodes[k].ty e
        then { lower e s with out := ⟨none, []⟩ } else lower e s)) ∧
      Graph.prim name env.table.nodes[k].ty os = some out ∧
      out.scalar = env.table.nodes[k].ty ∧ Fits out ∧
      Hold (rowView t.ast (t.virtualTrace P) (2 ^ nv) R) (lower e s).out out := by
  set V := rowView t.ast (t.virtualTrace P) (2 ^ nv) R
  obtain ⟨hfs, hes, hsteps⟩ := nodePass_steps hpass
  obtain ⟨face, hstep, hview⟩ := hsteps k (by omega) (by omega) hk
  obtain ⟨inputs, e, s, hinputs, hentry, hops, hnw, -, hlen, hvalid, hcellsFor, hgating, hface,
    hentry'⟩ := nodeFaces_lowered hstep (.inl ⟨name, hop⟩) hna
  rw [hop] at hentry
  obtain ⟨operand, hoperand, hlow, harith_ty, harith, -, -, -, hwidths, hints⟩ :=
    entryOf_prim hentry
  have hmatch := matches_of_run hc hty hinputs hos
  have hpre : ∀ m, Graph.Arg.node m ∈ env.table.nodes[k].args →
      ∃ v, r.value pl m = some v ∧ Fits v ∧
        Hold V ((faces.extract 0 k).getD (m - env.base.nodes) default) v := by
    intro m hm
    obtain ⟨v, hv, hf, hh⟩ := hvals m hm
    obtain ⟨h1, h2⟩ := hord m hm
    refine ⟨v, hv, hf, ?_⟩
    have hlt : m - env.base.nodes < k := by omega
    have hsz : m - env.base.nodes < faces.size := by omega
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_extract] at *
    simpa [hlt, hsz, Array.getD_eq_getD_getElem?] using hh
  have hvals' : ∀ sc, operandOf inputs = some sc → ∀ j o, j < e.operands → os[j]? = some o →
      ∃ val, ValueOf sc o val ∧ Fits val ∧ Hold V (s.op j) val := by
    intro sc hsc j o hj ho
    rw [hoperand, Option.some.injEq] at hsc
    subst hsc
    simp only [Site.op, hops]
    have hja : j < env.table.nodes[k].args.length := by
      have := (List.getElem?_eq_some_iff.mp ho).1
      have := mapM_length hos
      omega
    obtain ⟨o', ho', hop'⟩ := mapM_getElem? hos j _ (List.getElem?_eq_getElem hja)
    rw [ho, Option.some.injEq] at ho'
    subst ho'
    refine op_holds hc hinputs harith hj (List.getElem?_eq_getElem hja)
      (fun m hm => hpre m (hm ▸ List.getElem_mem hja)) hop' fun n hn => ?_
    subst hn
    have hji : j < inputs.length := by
      have := (List.getElem?_eq_some_iff.mp ho).1
      have := List.Forall₂.length_eq hmatch
      omega
    obtain ⟨i, hi⟩ : ∃ i, inputs[j]? = some i := ⟨_, List.getElem?_eq_getElem hji⟩
    obtain ⟨o', ho', hmi⟩ := forall₂_getElem? hmatch hi
    rw [ho, Option.some.injEq] at ho'
    subst ho'
    have hin : i = .int n := by
      cases i with
      | term sc => obtain ⟨_, h, -⟩ := hmi; cases h
      | constant sc c => obtain ⟨_, h, -⟩ := hmi; cases h
      | int n' => cases hmi; rfl
    subst hin
    obtain ⟨-, hlt⟩ := hints j n hj hi
    have hj2 := int_operand_lt hentry hj hi
    have hw : e.widths.getD j 0 = scalarBits operand := by
      rw [hwidths]
      have hij : inputs[j] = .int n := by simpa [List.getElem?_eq_getElem hji] using hi
      exact widths_at hji (by omega) (by simp [hij, Input.scalar])
    rw [hw] at hlt ⊢
    exact ofNumber_fits (operandOf_arith hoperand harith) hlt
  have hown : ∀ w ∈ (ownFaces env o (env.base.nodes + k) env.table.nodes[k].ty).map (·.wordOf),
      Proper w.terms := by
    intro w hw
    simp only [ownFaces, Option.map_map, Option.mem_def, Option.map_eq_some_iff,
      Function.comp_apply] at hw
    obtain ⟨p, hp, rfl⟩ := hw
    exact placed_proper o p _ false (hcount p (List.mem_of_find?_eq_some hp))
  obtain ⟨lc, pcs, hbits⟩ := entry_cells hP hx hl hcellsFor hown (hcells _) hR
  have hkeep : entries[k]? = some (some
      (if sharesWord env o (env.base.nodes + k) env.table.nodes[k].ty e then
        { lower e s with out := ⟨none, []⟩ } else lower e s)) := by
    rw [Array.getElem?_eq_getElem (by omega), hentry']
  obtain ⟨hh, hcks⟩ := hvanish k _ hkeep R hR
  have hholds : ∀ p ∈ (lower e s).holds, eval V p = 0 := by
    intro p hp
    apply hh
    split <;> exact hp
  have hchecks : ∀ p ∈ (lower e s).checks, eval V p = 0 := by
    intro p hp
    apply hcks
    split <;> exact hp
  obtain ⟨out, hprim, hsc, hhold⟩ := dispatch_prim (v := V) hentry hmatch hvals' hvalid hlen lc
    pcs hbits hholds (fun hw => ⟨hgate e _ s hgating hw, hchecks⟩)
  have hres : resultCell e.lowering = true →
      Hold V (lower e { s with needWord := true }).out out := by
    intro hrc
    have hvalid' : validates e s.operands true s.needBits = true := by
      rw [validates_resultCell hrc s.operands true s.needWord s.needBits]
      exact hvalid
    obtain ⟨hh', hc'⟩ := lower_needWord e s true
    obtain ⟨out', hprim', -, hhold'⟩ := dispatch_prim (v := V) (s := { s with needWord := true })
      hentry hmatch hvals' hvalid' hlen lc pcs hbits (by rw [hh']; exact hholds)
      (fun hw => ⟨hgate e _ s hgating hw, by rw [hc']; exact hchecks⟩)
    rw [hprim, Option.some.injEq] at hprim'
    subst hprim'
    exact hhold'
  have hfits := prim_fits harith_ty (operands_fit hc hinputs harith
    (fun m hm v hv => by
      obtain ⟨v', hv', hf, -⟩ := hvals m hm
      rw [hv] at hv'
      cases hv'
      exact hf) hos) hprim
  refine ⟨e, s, out, hnw, hcellsFor, hres, ?_, hkeep, hprim, hsc, hfits, hhold⟩
  rw [Array.getElem?_eq_getElem (by omega), hview, hface]

/-- A builtin node G's run evaluates on a row where its checks' and its define roots' gates are
on: where its operands' faces hold on the row the values G's run reads, its faces hold the value
G's run gives, which fits its type; a committed one's placement through its define roots, or
through the result cell it shares, where the placement holds some value of its type there. -/
theorem prim_hold {env : Env} {cl : ClassLiveness} {t : Table} {o : Certificate.Offsets}
    {P : ℕ → ℕ → GF256} {nv : ℕ} {pub : List GF256} (hP : t.Holds P nv pub)
    (hx : t.ExpanderFits) (hl : t.virtualLayout = expandedLayout t) {faces : Array Faces}
    {entries : Array (Option Lowered)} {cap budget least : ℕ}
    (hpass : nodePass env o (Arena.of t.ast cap budget least) = .ok (faces, entries))
    (hvanish : ∀ (k : ℕ) (low : Lowered), entries[k]? = some (some low) → ∀ row,
      row < 2 ^ nv →
      (∀ p ∈ low.holds, eval (rowView t.ast (t.virtualTrace P) (2 ^ nv) row) p = 0) ∧
        ∀ p ∈ low.checks, eval (rowView t.ast (t.virtualTrace P) (2 ^ nv) row) p = 0)
    (hgroups : ∀ r ∈ env.body.roots, (∀ m, r.kind = .entry → r.demand = .node m → False) →
      ∃ wants, groupTemplates env o faces entries r = .ok wants ∧ ∃ w ∈ wants,
        (∀ p ∈ w, Proper p.terms) ∧
          ∀ row, row < 2 ^ nv → ∀ p ∈ w, eval (rowView t.ast (t.virtualTrace P) (2 ^ nv) row) p = 0)
    (hdem : demandedClasses env cl entries = .ok ())
    (hcells : ∀ m p, env.body.cells.find? (·.index == m) = some p → ∀ j, j < p.count →
      t.virtualLayout[o.columns + (p.first + j)]? = some .bit)
    (hcount : ∀ p ∈ env.body.faces, p.count ≤ 256)
    {consts : List Graph.Constant} (hc : env.cx.consts = consts.toArray)
    {k : ℕ} (hk : k < env.table.nodes.length) {name : List Char}
    (hop : env.table.nodes[k].op = .prim name)
    (hna : asserted env (env.base.nodes + k) = false)
    (hord : ∀ m, Graph.Arg.node m ∈ env.table.nodes[k].args →
      env.base.nodes ≤ m ∧ m < env.base.nodes + k)
    (hruns : runsNowhereClasses env k = false) {R : ℕ} (hR : R < 2 ^ nv)
    (hgate : ∀ (e : Entry) (lw : Lowered) (s : Site), gatingFor env o k e lw = .ok s.gating →
      writesChecks e.lowering = true → GateOn (rowView t.ast (t.virtualTrace P) (2 ^ nv) R) s)
    (hon : ∀ r ∈ env.body.roots, r.kind = .define → r.demand = .node (env.base.nodes + k) →
      ∀ s c, r.gate = .bit s → Check.control env o s = .ok c →
        eval (rowView t.ast (t.virtualTrace P) (2 ^ nv) R) c ≠ 0)
    (hsome : ∀ p, env.body.faces.find? (·.index == env.base.nodes + k) = some p →
      ∃ val : Graph.Value, val.scalar = env.table.nodes[k].ty ∧ Fits val ∧
        Hold (rowView t.ast (t.virtualTrace P) (2 ^ nv) R) (placed o p env.table.nodes[k].ty false)
          val)
    {pl : Graph.Placed} {r : Graph.Run}
    (hty : ∀ m v, r.value pl m = some v → ∃ node, env.cx.nodes[m]? = some node ∧
      v.scalar = node.ty)
    {os : List Graph.Operand}
    (hos : env.table.nodes[k].args.mapM (Graph.operand consts pl r) = some os)
    (hvals : ∀ m, Graph.Arg.node m ∈ env.table.nodes[k].args → ∃ v, r.value pl m = some v ∧
      Fits v ∧ Hold (rowView t.ast (t.virtualTrace P) (2 ^ nv) R) (faces.getD (m - env.base.nodes)
        default) v) :
    ∃ out, Graph.prim name env.table.nodes[k].ty os = some out ∧
      out.scalar = env.table.nodes[k].ty ∧ Fits out ∧
      Hold (rowView t.ast (t.virtualTrace P) (2 ^ nv) R) (faces.getD k default) out := by
  set V := rowView t.ast (t.virtualTrace P) (2 ^ nv) R
  obtain ⟨e, s, out, hnw, hcellsFor, hres, hface, hkeep, hprim, hsc, hfits, hhold⟩ :=
    prim_lowered hP hx hl hpass hvanish hcells hcount hc hk hop hna hord hR hgate hty hos hvals
  refine ⟨out, hprim, hsc, hfits, ?_⟩
  rw [Array.getD_eq_getD_getElem?, hface, Option.getD_some]
  refine rowView_through.mpr ?_
  cases hsh : sharesWord env o (env.base.nodes + k) env.table.nodes[k].ty e with
  | false =>
    rw [hsh] at hkeep
    simp only [Bool.false_eq_true, ↓reduceIte] at hkeep
    exact own_hold hgroups hdem hcount hk hnw hsh hkeep hruns hR hon hsome hfits hsc hhold
  | true =>
    have hsh' := hsh
    simp only [sharesWord, Bool.and_eq_true] at hsh'
    obtain ⟨⟨hsome', hrc⟩, -⟩ := hsh'
    obtain ⟨f, hown⟩ := Option.isSome_iff_exists.mp hsome'
    rw [hown, Option.getD_some]
    obtain ⟨p, hfind, rfl⟩ : ∃ p, env.body.faces.find? (·.index == env.base.nodes + k) = some p ∧
        f = placed o p env.table.nodes[k].ty false := by
      simp only [ownFaces, Option.map_eq_some_iff] at hown
      obtain ⟨p, hp, hf⟩ := hown
      exact ⟨p, hp, hf.symm⟩
    obtain ⟨val, hvs, hvf, hvh⟩ := hsome p hfind
    have hcells' := shared_cells hrc (by rw [hown, hsh] at hcellsFor; exact hcellsFor)
    obtain ⟨hwv, -, -⟩ := hres hrc
    rw [resultCell_word hrc s] at hwv
    have he := hwv _ rfl
    simp only [Site.cell, hcells', List.getD_cons_zero] at he
    exact committed_hold V hvh hvf hfits (hvs.trans hsc.symm) fun _ => he.1

end Builtins

section Selects

/-- The value an operand is read as at a type, against the site's reading of it: one value. -/
theorem typed_value {sc : Graph.Scalar} {o : Graph.Operand} {val v : Graph.Value}
    (hv : ValueOf sc o val) (ht : o.typed sc = some v) : val = v := by
  rcases hv with rfl | ⟨n, rfl, hn⟩
  · simp only [Graph.Operand.typed] at ht
    split at ht
    · cases ht
      rfl
    · cases ht
  · simp only [Graph.Operand.typed, hn, Option.some.injEq] at ht
    exact ht

theorem typed_scalar {sc : Graph.Scalar} {o : Graph.Operand} {v : Graph.Value}
    (h : o.typed sc = some v) : v.scalar = sc := by
  cases o with
  | value u =>
    simp only [Graph.Operand.typed] at h
    split at h
    · rename_i hu
      cases h
      exact hu
    · cases h
  | int n =>
    simp only [Graph.Operand.typed] at h
    cases sc with
    | word w =>
      simp only [Graph.Value.ofNumber] at h
      split at h
      · cases h
        rfl
      · cases h
    | field t =>
      simp only [Graph.Value.ofNumber] at h
      split at h
      · cases h
        rfl
      · cases h
    | int i => simp [Graph.Value.ofNumber] at h

theorem ofNumber_scalar {sc : Graph.Scalar} {n : ℕ} {v : Graph.Value}
    (h : Graph.Value.ofNumber sc n = some v) : v.scalar = sc := by
  cases sc with
  | word w =>
    simp only [Graph.Value.ofNumber] at h
    split at h
    · cases h
      rfl
    · cases h
  | field t =>
    simp only [Graph.Value.ofNumber] at h
    split at h
    · cases h
      rfl
    · cases h
  | int i => simp [Graph.Value.ofNumber] at h

theorem ofNumber_fit {sc : Graph.Scalar} {n : ℕ} {v : Graph.Value}
    (h : Graph.Value.ofNumber sc n = some v) (hsc : arithmetic sc = true) : Fits v := by
  cases sc with
  | word w =>
    simp only [arithmetic, Bool.and_eq_true, decide_eq_true_eq] at hsc
    simp only [Graph.Value.ofNumber] at h
    split at h
    · cases h
      exact fits_word (by omega) _
    · cases h
  | field t =>
    simp only [Graph.Value.ofNumber] at h
    split at h
    · rename_i hlt
      cases h
      exact fits_field hlt
    · cases h
  | int i => simp [Graph.Value.ofNumber] at h

/-- An argument G's run reads as an arithmetic type fits it, where the value of the node it
names fits. -/
theorem argOf_fits {consts : List Graph.Constant} {pl : Graph.Placed} {r : Graph.Run}
    {sc : Graph.Scalar} (hsc : arithmetic sc = true) {a : Graph.Arg}
    (hrun : ∀ m u, a = .node m → r.value pl m = some u → Fits u) {v : Graph.Value}
    (h : Graph.argOf consts pl r sc a = some v) : Fits v := by
  unfold Graph.argOf at h
  simp only [bind, Option.bind_eq_some_iff] at h
  obtain ⟨o, ho, ht⟩ := h
  cases o with
  | int n =>
    simp only [Graph.Operand.typed] at ht
    exact ofNumber_fit ht hsc
  | value u =>
    have hs := typed_scalar ht
    simp only [Graph.Operand.typed] at ht
    split at ht
    · cases ht
      cases a with
      | node m =>
        simp only [Graph.operand, Option.map_eq_some_iff, Graph.Operand.value.injEq] at ho
        obtain ⟨u', hu', rfl⟩ := ho
        exact hrun m _ rfl hu'
      | const c =>
        simp only [Graph.operand, bind, Option.bind_eq_some_iff] at ho
        obtain ⟨k, -, hk⟩ := ho
        cases k with
        | int n => cases hk
        | bool b =>
          simp only [Graph.Value.ofConstant, Option.map_some, Option.some.injEq,
            Graph.Operand.value.injEq] at hk
          subst hk
          exact fits_bool b
        | word w x =>
          simp only [Graph.Value.ofConstant, Option.map_eq_some_iff,
            Graph.Operand.value.injEq] at hk
          obtain ⟨u', hu', rfl⟩ := hk
          rw [← hs] at hsc
          exact ofNumber_fit hu' (by rwa [ofNumber_scalar hu'] at hsc)
        | field t x =>
          simp only [Graph.Value.ofConstant, Option.map_eq_some_iff,
            Graph.Operand.value.injEq] at hk
          obtain ⟨u', hu', rfl⟩ := hk
          rw [← hs] at hsc
          exact ofNumber_fit hu' (by rwa [ofNumber_scalar hu'] at hsc)
    · cases ht

theorem argOf_operand {consts : List Graph.Constant} {pl : Graph.Placed} {r : Graph.Run}
    {sc : Graph.Scalar} {a : Graph.Arg} {v : Graph.Value}
    (h : Graph.argOf consts pl r sc a = some v) :
    ∃ o, Graph.operand consts pl r a = some o ∧ o.typed sc = some v := by
  unfold Graph.argOf at h
  simp only [bind, Option.bind_eq_some_iff] at h
  exact h

/-- Select that G's run evaluates on a row where its define roots' gate is on. Where
the faces of its condition and of the arm the bit picks hold on the row the values G's run
reads, its faces hold that arm's value, which fits its type. The other arm's faces are read
in normal form alone (`nodePass_formed`), whatever G's run gives that arm on the row. -/
theorem select_node_hold {env : Env} (hs : Shaped env) {cl : ClassLiveness} {t : Table}
    {o : Certificate.Offsets}
    {P : ℕ → ℕ → GF256} {nv : ℕ} {faces : Array Faces} {entries : Array (Option Lowered)}
    {cap budget least : ℕ}
    (hpass : nodePass env o (Arena.of t.ast cap budget least) = .ok (faces, entries))
    (hgroups : ∀ r ∈ env.body.roots, (∀ m, r.kind = .entry → r.demand = .node m → False) →
      ∃ wants, groupTemplates env o faces entries r = .ok wants ∧ ∃ w ∈ wants,
        (∀ p ∈ w, Proper p.terms) ∧
          ∀ row, row < 2 ^ nv → ∀ p ∈ w, eval (rowView t.ast (t.virtualTrace P) (2 ^ nv) row) p = 0)
    (hdem : demandedClasses env cl entries = .ok ())
    {consts : List Graph.Constant} (hc : env.cx.consts = consts.toArray)
    {k : ℕ} (hk : k < env.table.nodes.length) (hop : env.table.nodes[k].op = .select)
    (hna : asserted env (env.base.nodes + k) = false)
    (hord : ∀ m, Graph.Arg.node m ∈ env.table.nodes[k].args →
      env.base.nodes ≤ m ∧ m < env.base.nodes + k)
    (hruns : runsNowhereClasses env k = false) {R : ℕ} (hR : R < 2 ^ nv)
    (hon : ∀ r ∈ env.body.roots, r.kind = .define → r.demand = .node (env.base.nodes + k) →
      ∀ s c, r.gate = .bit s → Check.control env o s = .ok c →
        eval (rowView t.ast (t.virtualTrace P) (2 ^ nv) R) c ≠ 0)
    (hsome : ∀ p, env.body.faces.find? (·.index == env.base.nodes + k) = some p →
      ∃ val : Graph.Value, val.scalar = env.table.nodes[k].ty ∧ Fits val ∧
        Hold (rowView t.ast (t.virtualTrace P) (2 ^ nv) R) (placed o p env.table.nodes[k].ty false)
          val)
    {pl : Graph.Placed} {r : Graph.Run} {c a b : Graph.Arg}
    (hargs : env.table.nodes[k].args = [c, a, b]) {cb : BitVec 1}
    (hcond : Graph.argOf consts pl r (.word 1) c = some (.word 1 cb)) {val : Graph.Value}
    (hpick : Graph.argOf consts pl r env.table.nodes[k].ty (if cb.getLsbD 0 then a else b) =
      some val)
    (hvals : ∀ m, Graph.Arg.node m ∈ [c, if cb.getLsbD 0 then a else b] →
      ∃ v, r.value pl m = some v ∧ Fits v ∧
        Hold (rowView t.ast (t.virtualTrace P) (2 ^ nv) R) (faces.getD (m - env.base.nodes)
          default) v) :
    Fits val ∧ Hold (rowView t.ast (t.virtualTrace P) (2 ^ nv) R) (faces.getD k default) val := by
  set V := rowView t.ast (t.virtualTrace P) (2 ^ nv) R
  obtain ⟨hfs, hes, hsteps⟩ := nodePass_steps hpass
  obtain ⟨face, hstep, hview⟩ := hsteps k (by omega) (by omega) hk
  obtain ⟨inputs, e, s, hinputs, hentry, hops, hnw, -, hlen, hvalid, -, -, hface, hentry'⟩ :=
    nodeFaces_lowered hstep (.inr hop) hna
  rw [hop] at hentry
  obtain ⟨x, y, hin, hx, hy, hlw, hops3, hres, harith_ty, hwidths⟩ := entryOf_select hentry
  have harith : (inputs.all fun i => (i.scalar.map arithmetic).getD true) = true := by
    unfold entryOf at hentry
    simp only [bind, Option.bind_eq_some_iff, guard] at hentry
    obtain ⟨_, h1, -⟩ := hentry
    have g1 := guard_some h1
    simp only [Bool.and_eq_true] at g1
    exact g1.1
  obtain ⟨oc, hoc, htc⟩ := argOf_operand hcond
  obtain ⟨op, hpo, htp⟩ := argOf_operand hpick
  have hext : ∀ m v, Graph.Arg.node m ∈ env.table.nodes[k].args →
      Hold V (faces.getD (m - env.base.nodes) default) v →
      Hold V ((faces.extract 0 k).getD (m - env.base.nodes) default) v := by
    intro m v hm hh
    obtain ⟨h1, h2⟩ := hord m hm
    have hlt : m - env.base.nodes < k := by omega
    have hsz : m - env.base.nodes < faces.size := by omega
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_extract] at *
    simpa [hlt, hsz, Array.getD_eq_getD_getElem?] using hh
  have hat : ∀ (j : ℕ) (arg : Graph.Arg), [c, a, b][j]? = some arg →
      env.table.nodes[k].args[j]? = some arg := fun j arg h => by rw [hargs]; exact h
  have arm : ∀ (j : ℕ) (arg : Graph.Arg) (oj : Graph.Operand) (vj : Graph.Value), 0 < j →
      j < 3 → [c, a, b][j]? = some arg →
      (∀ m, arg = .node m → ∃ v, r.value pl m = some v ∧ Fits v ∧
        Hold V (faces.getD (m - env.base.nodes) default) v) →
      Graph.operand consts pl r arg = some oj → oj.typed env.table.nodes[k].ty = some vj →
      Fits vj ∧ Hold V (s.op j) vj := by
    intro j arg oj vj h0 h3 harg hv hoj htj
    obtain ⟨val, hval, hfit, hhold⟩ := op_holds (e := e) (pre := faces.extract 0 k) hc hinputs
      harith (by rw [hops3]; exact h3) (hat j arg harg)
      (fun m hm => by
        obtain ⟨v, hv', hf, hh⟩ := hv m hm
        refine ⟨v, hv', hf, hext m v ?_ hh⟩
        rw [hargs, ← hm]
        exact List.mem_of_getElem? harg)
      hoj (sc := env.table.nodes[k].ty) fun n hn => by
        subst hn
        simp only [Graph.Operand.typed] at htj
        obtain ⟨val, hv, hf, hnum, hwid⟩ := ofNumber_fits harith_ty
          (show n < 2 ^ scalarBits env.table.nodes[k].ty by
            cases hty : env.table.nodes[k].ty with
            | word w =>
              rw [hty] at htj
              simp only [Graph.Value.ofNumber] at htj
              split at htj
              · assumption
              · cases htj
            | field t =>
              rw [hty] at htj
              simp only [Graph.Value.ofNumber] at htj
              split at htj
              · rename_i hlt
                rw [scalarBits, towerBits_eq]
                exact hlt
              · cases htj
            | int i => rw [hty] at htj; simp [Graph.Value.ofNumber] at htj)
        refine ⟨val, hv, hf, hnum, ?_⟩
        rw [hwid, hwidths]
        rcases (show j = 1 ∨ j = 2 by omega) with rfl | rfl
        · exact (arm_width hx).symm
        · exact (arm_width hy).symm
    rw [typed_value hval htj] at hfit hhold
    simp only [Site.op, hops]
    exact ⟨hfit, hhold⟩
  have hpk : Fits val ∧ Hold V (s.op (if cb.getLsbD 0 then 1 else 2)) val := by
    rcases Bool.eq_false_or_eq_true (cb.getLsbD 0) with hbit | hbit
    · rw [hbit] at hpo hvals ⊢
      exact arm 1 a op val (by omega) (by omega) rfl
        (fun m hm => hvals m (by subst hm; simp)) hpo htp
    · rw [hbit] at hpo hvals ⊢
      exact arm 2 b op val (by omega) (by omega) rfl
        (fun m hm => hvals m (by subst hm; simp)) hpo htp
  have hcf : Hold V (s.op 0) (.word 1 cb) := by
    obtain ⟨val, hval, -, hhold⟩ := op_holds (e := e) (pre := faces.extract 0 k) hc hinputs
      harith (by rw [hops3]; omega) (j := 0) (hat 0 c rfl)
      (fun m hm => by
        obtain ⟨v, hv', hf, hh⟩ := hvals m (by subst hm; simp)
        refine ⟨v, hv', hf, hext m v ?_ hh⟩
        rw [hargs, hm]
        simp)
      hoc (sc := .word 1) fun n hn => by
        subst hn
        exfalso
        obtain ⟨i0, hi0, hc0⟩ := mapM_getElem? hinputs 0 c (by rw [hargs]; rfl)
        rw [hin] at hi0
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hi0
        subst hi0
        cases c with
        | node m =>
          simp only [Graph.operand, Option.map_eq_some_iff] at hoc
          obtain ⟨_, -, h⟩ := hoc
          cases h
        | const c' =>
          simp only [inputOf, Option.map_eq_some_iff] at hc0
          obtain ⟨k', -, hk'⟩ := hc0
          cases k' <;> cases hk'
    rw [typed_value hval htc] at hhold
    simp only [Site.op, hops]
    exact hhold
  have hformed : ∀ f ∈ s.operands, Formed f := by
    rw [hops]
    refine operandFaces_formed hentry hinputs (fun f hf => ?_) hs.consts
    obtain ⟨j, hj⟩ := Array.mem_iff_getElem?.mp hf
    rw [Array.getElem?_extract] at hj
    split at hj
    · exact nodePass_formed hs hpass f (Array.mem_of_getElem? hj)
    · cases hj
  have hsc : val.scalar = env.table.nodes[k].ty := typed_scalar htp
  have hhold := select_hold V hentry hlen hvalid hcf hpk.2 hpk.1 hsc (formed_op hformed _)
  have hsh : sharesWord env o (env.base.nodes + k) env.table.nodes[k].ty e = false := by
    simp [sharesWord, hlw, resultCell]
  have hkeep : entries[k]? = some (some (lower e s)) := by
    rw [Array.getElem?_eq_getElem (by omega), hentry', hsh]
    rfl
  refine ⟨hpk.1, ?_⟩
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by omega), hview, Option.getD_some]
  refine rowView_through.mpr ?_
  rw [hface]
  exact own_hold hgroups hdem hs.faces hk hnw hsh hkeep hruns hR hon hsome hpk.1 hsc hhold

end Selects

section Commits

/-- A commit `nodeFaces` reads: its argument's word, its faces its placement where committed, and
an entry giving that word. -/
theorem nodeFaces_commit {env : Env} {o : Certificate.Offsets} {cap : ℕ} {pre : Array Faces}
    {node : Graph.Node} {k : ℕ} {face : Faces} {entry : Option Lowered}
    (h : nodeFaces env o cap pre node k = .ok (face, entry)) (hop : node.op = .commit) :
    ∃ a w, node.args.head? = some a ∧ argWord env pre a = .ok w ∧
      face = (ownFaces env o (env.base.nodes + k) node.ty).getD ⟨some w, []⟩ ∧
      entry = some ⟨[], [], ⟨some w, []⟩⟩ := by
  unfold nodeFaces at h
  simp only [hop, Env.faceAt_eq] at h
  split at h
  · rename_i a ha
    obtain ⟨w, hw, h⟩ := bind_ok.mp h
    simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    exact ⟨a, w, ha, hw, h.1.symm, h.2.symm⟩
  · cases h

theorem ofNumber_number {sc : Graph.Scalar} {n : ℕ} {v : Graph.Value}
    (h : Graph.Value.ofNumber sc n = some v) : v.number = n := by
  cases sc with
  | word w =>
    simp only [Graph.Value.ofNumber] at h
    split at h
    · rename_i hn
      cases h
      simp [Graph.Value.number, Nat.mod_eq_of_lt hn]
    · cases h
  | field t =>
    simp only [Graph.Value.ofNumber] at h
    split at h
    · cases h
      rfl
    · cases h
  | int i => simp [Graph.Value.ofNumber] at h

/-- A constant argument G's run reads as a value of some type: the value's bits are the constant's
coordinates. -/
theorem argOf_const_number {consts : List Graph.Constant} {pl : Graph.Placed} {r : Graph.Run}
    {ty : Graph.Scalar} {c : ℕ} {k : Graph.Constant} (hk : consts[c]? = some k)
    {v : Graph.Value} (hv : Graph.argOf consts pl r ty (.const c) = some v) :
    v.number = coordinates k := by
  obtain ⟨o, ho, ht⟩ := argOf_operand hv
  simp only [Graph.operand, hk, bind, Option.bind_some] at ho
  cases k with
  | int n =>
    simp only [Option.some.injEq] at ho
    subst ho
    simp only [Graph.Operand.typed] at ht
    exact ofNumber_number ht
  | bool b =>
    simp only [Graph.Value.ofConstant, Option.map_some, Option.some.injEq] at ho
    subst ho
    rw [← typed_value (.inl rfl) ht]
    cases b <;> rfl
  | word w x =>
    simp only [Graph.Value.ofConstant, Option.map_eq_some_iff] at ho
    obtain ⟨u, hu, rfl⟩ := ho
    rw [← typed_value (.inl rfl) ht]
    exact ofNumber_number hu
  | field t x =>
    simp only [Graph.Value.ofConstant, Option.map_eq_some_iff] at ho
    obtain ⟨u, hu, rfl⟩ := ho
    rw [← typed_value (.inl rfl) ht]
    exact ofNumber_number hu

/-- The word `argWord` reads an argument by, on a row: the face of the value G's run reads the
argument as, where a node's faces hold its value there and a constant fits its type. -/
theorem argWord_hold {env : Env} {pre : Array Faces} {a : Graph.Arg} {w : Poly}
    (h : argWord env pre a = .ok w) {consts : List Graph.Constant}
    (hc : env.cx.consts = consts.toArray) {pl : Graph.Placed} {r : Graph.Run}
    {V : ℕ → GF256} {ty : Graph.Scalar} {v : Graph.Value}
    (hv : Graph.argOf consts pl r ty a = some v) (hfit : Fits v)
    (hnode : ∀ m, a = .node m → ∃ u, r.value pl m = some u ∧ Fits u ∧
      Hold V (pre.getD (m - env.base.nodes) default) u) :
    eval V w = face v ∧ Proper w.terms := by
  obtain ⟨o, ho, ht⟩ := argOf_operand hv
  cases a with
  | node m =>
    simp only [argWord] at h
    split at h
    · rename_i f hf
      split at h
      · rename_i hne
        simp only [pure, Except.pure, Except.ok.injEq] at h
        subst h
        obtain ⟨u, hu, hfu, hhold⟩ := hnode m rfl
        simp only [Graph.operand, hu, Option.map_some, Option.some.injEq] at ho
        subst ho
        rw [← typed_value (.inl rfl) ht]
        rw [Array.getD_eq_getD_getElem?, hf, Option.getD_some] at hhold
        refine eval_wordOf V hhold hfu ?_
        simp only [Bool.or_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff] at hne
        exact hne
      · cases h
    · cases h
  | const c =>
    simp only [argWord] at h
    split at h
    · rename_i k hk
      simp only [pure, Except.pure, Except.ok.injEq] at h
      subst h
      have hk' : consts[c]? = some k := by rw [hc] at hk; simpa using hk
      have hnum := argOf_const_number hk' hv
      have hlt : coordinates k < 2 ^ Coords.width GF256 := by
        rw [← hnum]
        exact lt_of_lt_of_le hfit.1 (Nat.pow_le_pow_right (by norm_num) hfit.2)
      obtain ⟨e, p⟩ := const_eval V hlt
      exact ⟨by rw [e, face, hnum]; rfl, p⟩
    · cases h

/-- The bit `argBit` reads off an argument, on a row: the bit of the value G's run reads the
argument as, where a node's faces hold its value there. -/
theorem argBit_hold {env : Env} {pre : Array Faces} {a : Graph.Arg} {j : ℕ} {b : Poly}
    (h : argBit env pre a j = .ok b) {consts : List Graph.Constant}
    (hc : env.cx.consts = consts.toArray) {pl : Graph.Placed} {r : Graph.Run}
    {V : ℕ → GF256} {ty : Graph.Scalar} {v : Graph.Value}
    (hv : Graph.argOf consts pl r ty a = some v)
    (hnode : ∀ m, a = .node m → ∃ u, r.value pl m = some u ∧
      Hold V (pre.getD (m - env.base.nodes) default) u) :
    eval V b = bit (v.number.testBit j) ∧ Proper b.terms := by
  obtain ⟨o, ho, ht⟩ := argOf_operand hv
  cases a with
  | node m =>
    simp only [argBit] at h
    split at h
    · rename_i b' hb
      simp only [pure, Except.pure, Except.ok.injEq] at h
      subst h
      obtain ⟨u, hu, hhold⟩ := hnode m rfl
      simp only [Graph.operand, hu, Option.map_some, Option.some.injEq] at ho
      subst ho
      rw [← typed_value (.inl rfl) ht]
      obtain ⟨f, hf, hbj⟩ := Option.bind_eq_some_iff.mp hb
      rw [Array.getD_eq_getD_getElem?, hf, Option.getD_some] at hhold
      obtain ⟨-, hprop, hbits⟩ := hhold
      have hj : j < f.bits.length := (List.getElem?_eq_some_iff.mp hbj).1
      have hbj' : f.bits[j] = b' := (List.getElem?_eq_some_iff.mp hbj).2
      rcases hbits with hnil | ⟨-, heval⟩
      · simp [hnil] at hj
      · exact ⟨hbj' ▸ heval j hj, hprop _ (hbj' ▸ List.getElem_mem hj)⟩
    · cases h
  | const c =>
    simp only [argBit] at h
    split at h
    · rename_i k hk
      simp only [pure, Except.pure, Except.ok.injEq] at h
      subst h
      have hk' : consts[c]? = some k := by rw [hc] at hk; simpa using hk
      have hnum := argOf_const_number hk' hv
      obtain ⟨e, p⟩ := const_eval V (c := if (coordinates k).testBit j then 1 else 0)
        (by split <;> norm_num)
      refine ⟨?_, p⟩
      rw [e, hnum]
      cases (coordinates k).testBit j <;> simp [coef_zero, coef_one, bit]
    · cases h

/-- Faces of a word alone hold every value whose face the word reads. -/
theorem word_hold {V : ℕ → GF256} {w : Poly} {v : Graph.Value} (he : eval V w = face v)
    (hp : Proper w.terms) : Hold V ⟨some w, []⟩ v :=
  ⟨fun p hp' => by
    simp only [Option.mem_def, Option.some.injEq] at hp'
    subst hp'
    exact ⟨he, hp⟩, (fun p hp' => by cases hp'), .inl rfl⟩

/-- A commit G's run evaluates on a row where its define roots' gate is on: where its argument's
faces hold on the row the value G's run reads, its faces hold that value. -/
theorem commit_node_hold {env : Env} {cl : ClassLiveness} {t : Table} {o : Certificate.Offsets}
    {P : ℕ → ℕ → GF256} {nv : ℕ} {faces : Array Faces} {entries : Array (Option Lowered)}
    {cap budget least : ℕ}
    (hpass : nodePass env o (Arena.of t.ast cap budget least) = .ok (faces, entries))
    (hgroups : ∀ r ∈ env.body.roots, (∀ m, r.kind = .entry → r.demand = .node m → False) →
      ∃ wants, groupTemplates env o faces entries r = .ok wants ∧ ∃ w ∈ wants,
        (∀ p ∈ w, Proper p.terms) ∧
          ∀ row, row < 2 ^ nv → ∀ p ∈ w, eval (rowView t.ast (t.virtualTrace P) (2 ^ nv) row) p = 0)
    (hdem : demandedClasses env cl entries = .ok ()) (hcount : ∀ p ∈ env.body.faces, p.count ≤ 256)
    {consts : List Graph.Constant} (hc : env.cx.consts = consts.toArray)
    {k : ℕ} (hk : k < env.table.nodes.length) (hop : env.table.nodes[k].op = .commit)
    (hord : ∀ m, Graph.Arg.node m ∈ env.table.nodes[k].args →
      env.base.nodes ≤ m ∧ m < env.base.nodes + k)
    (hruns : runsNowhereClasses env k = false) {R : ℕ} (hR : R < 2 ^ nv)
    (hon : ∀ r ∈ env.body.roots, r.kind = .define → r.demand = .node (env.base.nodes + k) →
      ∀ s c, r.gate = .bit s → Check.control env o s = .ok c →
        eval (rowView t.ast (t.virtualTrace P) (2 ^ nv) R) c ≠ 0)
    (hsome : ∀ p, env.body.faces.find? (·.index == env.base.nodes + k) = some p →
      ∃ val : Graph.Value, val.scalar = env.table.nodes[k].ty ∧ Fits val ∧
        Hold (rowView t.ast (t.virtualTrace P) (2 ^ nv) R) (placed o p env.table.nodes[k].ty false)
          val)
    {pl : Graph.Placed} {r : Graph.Run} {a : Graph.Arg}
    (hhead : env.table.nodes[k].args.head? = some a) {v : Graph.Value}
    (hv : Graph.argOf consts pl r env.table.nodes[k].ty a = some v) (hfit : Fits v)
    (hvals : ∀ m, Graph.Arg.node m ∈ env.table.nodes[k].args → ∃ u, r.value pl m = some u ∧
      Fits u ∧ Hold (rowView t.ast (t.virtualTrace P) (2 ^ nv) R) (faces.getD (m - env.base.nodes)
        default) u) :
    Hold (rowView t.ast (t.virtualTrace P) (2 ^ nv) R) (faces.getD k default) v := by
  set V := rowView t.ast (t.virtualTrace P) (2 ^ nv) R
  obtain ⟨hfs, hes, hsteps⟩ := nodePass_steps hpass
  obtain ⟨face, hstep, hview⟩ := hsteps k (by omega) (by omega) hk
  obtain ⟨a', w, hhead', hw, hface, hentry⟩ := nodeFaces_commit hstep hop
  rw [hhead, Option.some.injEq] at hhead'
  subst hhead'
  have hmem : a ∈ env.table.nodes[k].args := List.mem_of_mem_head? hhead
  obtain ⟨ew, pw⟩ := argWord_hold hw hc hv hfit fun m hm => by
    subst hm
    obtain ⟨u, hu, hf, hh⟩ := hvals m hmem
    obtain ⟨h1, h2⟩ := hord m hmem
    refine ⟨u, hu, hf, ?_⟩
    have hlt : m - env.base.nodes < k := by omega
    have hsz : m - env.base.nodes < faces.size := by omega
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_extract] at *
    simpa [hlt, hsz, Array.getD_eq_getD_getElem?] using hh
  have hsc : v.scalar = env.table.nodes[k].ty := by
    obtain ⟨o', -, ht⟩ := argOf_operand hv
    exact typed_scalar ht
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by omega), hview, Option.getD_some]
  refine rowView_through.mpr ?_
  rw [hface]
  cases hown : ownFaces env o (env.base.nodes + k) env.table.nodes[k].ty with
  | none => exact word_hold ew pw
  | some f =>
    simp only [Option.getD_some]
    obtain ⟨p, hfind, rfl⟩ : ∃ p, env.body.faces.find? (·.index == env.base.nodes + k) = some p ∧
        f = placed o p env.table.nodes[k].ty false := by
      simp only [ownFaces, Option.map_eq_some_iff] at hown
      obtain ⟨p, hp, hf⟩ := hown
      exact ⟨p, hp, hf.symm⟩
    obtain ⟨val, hvs, hvf, hvh⟩ := hsome p hfind
    have hkeep : entries[k]? = some (some ⟨[], [], ⟨some w, []⟩⟩) := by
      rw [Array.getElem?_eq_getElem (by omega), hentry]
    exact defined_hold hgroups hdem hk hkeep rfl pw hfind
      (hcount p (List.mem_of_find?_eq_some hfind)) hruns hR hon hfit ew
      ⟨val, hvs.trans hsc.symm, hvf, hvh⟩

end Commits

end Heka.Sound
