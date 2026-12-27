-- SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
-- SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
-- SPDX-License-Identifier: MIT OR Apache-2.0

module

public import Heka.Sound.TapeWants

/-!
# The main table's tape

The end theorems must name the inputs G runs on, and the trace is where they come from.
We build a tape that the main table's trace holds, laid out from a list of inputs the way
G's run lays inputs out, whose public inputs read as the trace's public vector, and which
gives each callee what the main table's calls pass it by tape (`Held.Seat.main_tape`).

Each slot of the tape has one value that all its readers hold on the trace, or no reader at all
(`Held.Seat.slot_value`). `build` lays each such value at its slot (`build_get`), a `gf256` over two
slots, the second of which no reader reads as the first slot of an element. The result is a padded
tape, and `layout` lays out exactly the padded tapes from lists of inputs (`padded_layout`).

The trace holds this tape (`Held.TapeHeld`). Its inputs and its stream elements
take the values their cells hold, and a value good for a stream that a call passes
by tape (`Held.good`) is one the callee's input holds in the block that answers
the call's run (`Held.PassedHeld`). The limbs of its public inputs are the values
of the cells `slots` reads them off. These are the inputs the end theorems run G on.
-/

@[expose] public section

namespace Heka.Sound

open Statement Hekate Heka.Check

variable {cutBound : ℕ}

/-- The tapes `layout` lays: each value at its first slot, a `gf256`'s second slot empty. -/
inductive Padded : List (Option Graph.Value) → Prop
  | nil : Padded []
  | cons (v : Graph.Value) {rest : List (Option Graph.Value)} :
      Padded rest → Padded (some v :: List.replicate (v.slots - 1) none ++ rest)

/-- The tape `want` asks for from slot `s` on, `fuel` values long: each wanted value at its
slot, a `gf256` with its second slot empty, and `fill` where nothing is wanted. -/
def build (want : ℕ → Option Graph.Value) (fill : Graph.Value) :
    ℕ → ℕ → List (Option Graph.Value)
  | 0, _ => []
  | fuel + 1, s =>
    match want s with
    | some v => some v :: List.replicate (v.slots - 1) none ++ build want fill fuel (s + v.slots)
    | none =>
      some fill :: List.replicate (fill.slots - 1) none ++ build want fill fuel (s + fill.slots)

theorem padded_layout : ∀ {t : List (Option Graph.Value)}, Padded t →
    ∃ vs, Graph.layout vs = t ∧ ∀ v ∈ vs, some v ∈ t
  | _, .nil => ⟨[], rfl, fun _ h => absurd h List.not_mem_nil⟩
  | _, .cons v h => by
    obtain ⟨vs, hvs, hmem⟩ := padded_layout h
    refine ⟨v :: vs, ?_, fun u hu => ?_⟩
    · simp only [Graph.layout, List.flatMap_cons] at hvs ⊢
      rw [hvs]
    · rcases List.mem_cons.mp hu with rfl | hu
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_append_right _ (hmem u hu))

theorem build_padded (want : ℕ → Option Graph.Value) (fill : Graph.Value) :
    ∀ fuel s, Padded (build want fill fuel s)
  | 0, _ => .nil
  | fuel + 1, s => by
    unfold build
    split
    · exact .cons _ (build_padded want fill fuel _)
    · exact .cons _ (build_padded want fill fuel _)

theorem slots_cases (v : Graph.Value) : v.slots = 1 ∨ v.slots = 2 := by
  unfold Graph.Value.slots
  split <;> simp

theorem build_mem {want : ℕ → Option Graph.Value} {fill : Graph.Value} :
    ∀ fuel s u, some u ∈ build want fill fuel s → u = fill ∨ ∃ p, want p = some u
  | 0, _, _, h => absurd h List.not_mem_nil
  | fuel + 1, s, u, h => by
    unfold build at h
    split at h
    · rename_i v hv
      rcases List.mem_cons.mp h with h | h
      · cases h
        exact .inr ⟨s, hv⟩
      · rcases List.mem_append.mp h with h | h
        · simp [List.mem_replicate] at h
        · exact build_mem fuel _ u h
    · rcases List.mem_cons.mp h with h | h
      · cases h
        exact .inl rfl
      · rcases List.mem_append.mp h with h | h
        · simp [List.mem_replicate] at h
        · exact build_mem fuel _ u h

/-- Where no wanted `gf256` covers the next slot's wanted value, the tape `build` lays holds each
wanted value at its slot. -/
theorem build_get {want : ℕ → Option Graph.Value} {fill : Graph.Value} (hfill : fill.slots = 1)
    (hnext : ∀ s v, want s = some v → v.slots = 2 → want (s + 1) = none) :
    ∀ fuel s p v, s ≤ p → p < s + fuel → want p = some v →
      (build want fill fuel s)[p - s]? = some (some v)
  | 0, s, p, v, h1, h2, _ => absurd h2 (by omega)
  | fuel + 1, s, p, v, h1, h2, hp => by
    unfold build
    rcases Nat.lt_or_eq_of_le h1 with hlt | rfl
    · split
      · rename_i v' hv'
        rcases slots_cases v' with h1' | h2'
        · rw [h1', Nat.sub_self, List.replicate_zero, List.cons_append, List.nil_append]
          rw [show p - s = (p - (s + 1)) + 1 by omega, List.getElem?_cons_succ]
          exact build_get hfill hnext fuel (s + 1) p v (by omega) (by omega) hp
        · have hne : p ≠ s + 1 := by
            rintro rfl
            rw [hnext s v' hv' h2'] at hp
            cases hp
          rw [h2', show 2 - 1 = 1 from rfl, List.replicate_one, List.cons_append,
            List.singleton_append, show p - s = (p - (s + 2)) + 1 + 1 by omega,
            List.getElem?_cons_succ, List.getElem?_cons_succ]
          exact build_get hfill hnext fuel (s + 2) p v (by omega) (by omega) hp
      · rw [hfill, Nat.sub_self, List.replicate_zero, List.cons_append, List.nil_append]
        rw [show p - s = (p - (s + 1)) + 1 by omega, List.getElem?_cons_succ]
        exact build_get hfill hnext fuel (s + 1) p v (by omega) (by omega) hp
    · rw [hp, Nat.sub_self]
      rfl

/-- The main table's response opens no state. -/
theorem pairOpened_main {env : Env} (h0 : env.index = 0) {opens : List ℕ}
    (h : pairOpened env = .ok opens) : opens = [] := by
  unfold pairOpened at h
  simp only [h0, beq_self_eq_true, Bool.true_or, ↓reduceIte, pure, Except.pure,
    Except.ok.injEq] at h
  exact h.symm

/-- The stream `slots` finds reading node `m` reads it off its arguments in that iteration. -/
theorem findSome_stream {env : Env} {m s j : ℕ}
    (h : env.table.nodes.zipIdx.findSome? (fun (node, s) =>
      if node.op matches .stream && !env.table.tapes.any (·.1 == env.base.nodes + s) then
        (node.args.findIdx? (isNode m)).map (s, ·)
      else none) = some (s, j)) :
    streamReads env s j m := by
  obtain ⟨l₁, ⟨node, s'⟩, l₂, hl, hf, -⟩ := List.findSome?_eq_some_iff.mp h
  have hns : env.table.nodes[s']? = some node := by
    have hmem : (node, s') ∈ env.table.nodes.zipIdx := by rw [hl]; simp
    simpa using List.mem_zipIdx_iff_getElem?.mp hmem
  simp only at hf
  obtain ⟨hc, hf⟩ := Option.ite_none_right_eq_some.mp hf
  obtain ⟨j', hj', heq⟩ := Option.map_eq_some_iff.mp hf
  simp only [Prod.mk.injEq] at heq
  obtain ⟨rfl, rfl⟩ := heq
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
  obtain ⟨hst, hany⟩ := hc
  obtain ⟨hjl, hp, -⟩ := List.findIdx?_eq_some_iff_getElem.mp hj'
  refine ⟨?_, List.find?_eq_none.mpr fun x hx => ?_, ?_⟩
  · rw [hns, Option.map_some]
    cases hop : node.op <;> simp_all
  · have := List.any_eq_false.mp hany x hx
    simpa using this
  · rw [hns, Option.bind_some, List.getElem?_eq_getElem hjl]
    generalize node.args[j'] = a at hp
    cases a with
    | node i => simp_all [isNode]
    | const c => simp [isNode] at hp

theorem wholeColumns_ne_nil {env : Env} {k : ℕ} {columns : List ℕ}
    (h : wholeColumns env k = some columns) : columns ≠ [] := by
  unfold wholeColumns at h
  cases hfo : faceOf env k with
  | none => simp [hfo] at h
  | some p =>
    cases hn : env.table.nodes[k]? with
    | none => simp [hfo, hn] at h
    | some node =>
      simp only [hfo, Env.nodes_getElem?, hn, Option.bind_eq_bind, Option.bind_some] at h
      cases hw : p.word with
      | some w =>
        simp only [hw] at h
        rw [← Option.some.inj h]
        simpa using (limbs_pos node.ty).ne'
      | none =>
        simp only [hw] at h
        split at h
        · rw [← Option.some.inj h]
          simp
        · cases h

theorem publicInputs_mem {env : Env} {x : ℕ × ℕ} (hx : x ∈ publicInputs env) :
    ∃ hk : x.2 < env.table.nodes.length, env.table.nodes[x.2].op = .input x.1 := by
  unfold publicInputs at hx
  rw [List.mem_mergeSort, List.mem_filterMap] at hx
  obtain ⟨⟨node, k⟩, hmem, hf⟩ := hx
  have hn : env.table.nodes[k]? = some node := by
    simpa using List.mem_zipIdx_iff_getElem?.mp hmem
  obtain ⟨hk, rfl⟩ := List.getElem?_eq_some_iff.mp hn
  simp only at hf
  split at hf
  · rename_i slot hop _
    cases hf
    exact ⟨hk, hop⟩
  · cases hf

theorem flatMap_forall₂ {α β γ δ : Type} {R : α → β → Prop} {S : α → γ → Prop}
    {f : β → List δ} {g : γ → List δ} :
    ∀ {l : List α} {bs : List β} {cs : List γ}, List.Forall₂ R l bs → List.Forall₂ S l cs →
      (∀ a ∈ l, ∀ b, ∀ c ∈ cs, R a b → S a c → f b = g c) → bs.flatMap f = cs.flatMap g
  | [], [], [], .nil, .nil, _ => rfl
  | a :: _, b :: _, c :: _, .cons hb hbs, .cons hc hcs, h => by
    rw [List.flatMap_cons, List.flatMap_cons,
      h a List.mem_cons_self b c List.mem_cons_self hb hc,
      flatMap_forall₂ hbs hcs fun a' ha' b' c' hc' =>
        h a' (List.mem_cons_of_mem _ ha') b' c' (List.mem_cons_of_mem _ hc')]

/-- On a program `check` accepts and traces Π satisfies, the main table's seat holds the tape
`layout` makes of some list of inputs, each fitting its level. The tape holds a value of each
reader's type at that reader's slot, and gives the callees what the seat's calls pass by tape
(`Held.PassedHeld`). The public inputs G's run reads off that tape, split into limbs, are
the values of the cells `slots` reads them from, wherever on the trace those cells may lie. -/
theorem Held.Seat.main_tape {g : Graph} {π : Program} {c : Certificate} {hs : Heights}
    {pub : List GF256} {T : ℕ → ℕ → ℕ → GF256} {q i : ℕ} {H : Held}
    (hcheck : check g π c cutBound = .ok ()) (hsat : Sat π hs pub T)
    (hS : H.Seat g π c cutBound hs pub T q i) (h0 : H.env.index = 0) :
    ∃ inputs : List Graph.Value, H.TapeHeld (Graph.layout inputs) ∧
      Held.PassedHeld g π c cutBound hs pub T H (Graph.layout inputs) ∧
      inputs.all Graph.Value.fits = true ∧
      (∀ pl : Graph.Placed, pl.table = H.env.table → pl.node = H.env.base.nodes →
        Graph.tapeTyped pl (Graph.layout inputs) = true) ∧
      ∃ vals : List Graph.Value,
        (((publicInputs H.env).map fun x =>
          (x.1, ((H.env.table.nodes[x.2]?).map (·.ty)).getD (.int 0))).mapM fun x =>
            ((Graph.layout inputs)[x.1]?).join.filter (·.scalar == x.2)) = some vals ∧
        ∀ inParts, List.Forall₂ (fun x part => InputCells H.env x.2 part)
          (publicInputs H.env) inParts →
          (∀ x ∈ inParts.flatten, H.blk * H.h.block + x.2 < 2 ^ H.nv) →
          vals.flatMap publicLimbs = H.cellValues inParts.flatten := by
  have hf := hS.facts
  obtain ⟨_, _, opens, -, hbd⟩ := hf.boundariesOk
  have htape := boundaries_tape hbd
  have htop := tape_top htape
  have hscIn : ∀ k slot (hk : k < H.env.table.nodes.length),
      H.env.table.nodes[k].op = .input slot → (H.env.scopes[k]?).getD none = none := by
    intro k slot hk hop
    obtain ⟨ℓ, hℓ, he⟩ := input_mem (first := H.env.base.nodes) hk hop
    have := htop (H.env.base.nodes + k) (by rw [← he]; exact List.getElem_mem hℓ)
    rwa [Nat.add_sub_cancel_left] at this
  obtain ⟨W⟩ := check_walk hcheck
  obtain ⟨X⟩ := seat_blocks hcheck hsat
  obtain ⟨-, hbase, hmain, hblk, -⟩ := hS.of_main h0 W
  have hbn : H.env.base.nodes = 0 := by rw [hbase]
  obtain ⟨main, hmain', R, hap⟩ := W.readers
  obtain rfl : main = H.env.table := Option.some.inj (hmain'.symm.trans hmain)
  obtain ⟨_, -, hran, -, -⟩ := Held.closed hf
  choose want hwant using fun p => hS.slot_value hcheck hsat h0 W X R hap p
  have hinW : ∀ p k, inputAt H.env p k → ∃ v, want p = some v ∧ H.InputWant k v := by
    intro p k hk
    cases hw : want p with
    | none => exact absurd hk (((hwant p).1 hw).1 k)
    | some v => exact ⟨v, rfl, (((hwant p).2 v hw).2.1 k).1 hk⟩
  have helW : ∀ p x j, elementAt H.env p x j → ∃ v, want p = some v ∧ H.ElementWant x j v := by
    intro p x j hxj
    cases hw : want p with
    | none => exact absurd hxj (((hwant p).1 hw).2 x j)
    | some v => exact ⟨v, rfl, (((hwant p).2 v hw).2.1 x.1).2.1 x j hxj rfl⟩
  have hnext : ∀ s v, want s = some v → v.slots = 2 → want (s + 1) = none := by
    intro s v hw h2
    obtain ⟨-, -, A, hA, hlA, hsA, hxA⟩ := (hwant s).2 v hw
    have hhigh := R.high_next hA hlA (by rw [← hsA]; exact slots_two h2)
    cases hw' : want (s + 1) with
    | none => rfl
    | some v' =>
      obtain ⟨-, -, B, hB, hlB, -, -⟩ := (hwant (s + 1)).2 v' hw'
      exact (R.uncrossed hap hA hB (fun _ => hxA (s + 1)) hhigh hlB).elim
  obtain ⟨N, hN⟩ := R.low_bound
  have hbound : ∀ p v, want p = some v → p < N := by
    intro p v hw
    obtain ⟨-, -, A, hA, hlA, -, -⟩ := (hwant p).2 v hw
    exact hN A hA p hlA
  obtain ⟨inputs, hlay, hmemIn⟩ := padded_layout (build_padded want (.ofBool false) N 0)
  have hget : ∀ p v, want p = some v → ((Graph.layout inputs)[p]?).join = some v := by
    intro p v hw
    have := build_get (fill := .ofBool false) rfl hnext N 0 p v (Nat.zero_le _)
      (by have := hbound p v hw; omega) hw
    rw [Nat.sub_zero] at this
    rw [hlay, this]
    rfl
  have hfits : ∀ (slot : ℕ) (v : Graph.Value), ((Graph.layout inputs)[slot]?).join = some v →
      Fits v := by
    intro slot v hv
    rw [hlay] at hv
    cases hb : (build want (.ofBool false) N 0)[slot]? with
    | none =>
      rw [hb] at hv
      cases hv
    | some o =>
      rw [hb] at hv
      cases o with
      | none => cases hv
      | some u =>
        have huv : u = v := Option.some.inj hv
        subst huv
        rcases build_mem N 0 u (List.mem_of_getElem? hb) with rfl | ⟨p, hp⟩
        · exact fits_ofBool false
        · exact ((hwant p).2 _ hp).1
  have hfitAll : inputs.all Graph.Value.fits = true := by
    refine List.all_eq_true.mpr fun u hu => ?_
    rcases build_mem N 0 u (hmemIn u hu) with rfl | ⟨p, hp⟩
    · exact (fits_ofBool false).fits
    · exact ((hwant p).2 _ hp).1.fits
  have htyped : ∀ pl : Graph.Placed, pl.table = H.env.table → pl.node = H.env.base.nodes →
      Graph.tapeTyped pl (Graph.layout inputs) = true := by
    intro pl hpt hpn
    unfold Graph.tapeTyped
    rw [hpt, hpn]
    simp only [Bool.and_eq_true, List.all_eq_true]
    refine ⟨fun node hnode => ?_, fun ⟨n, tp⟩ hx => ?_⟩
    · obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hnode
      split
      · rename_i slot hop
        obtain ⟨v, hw, hv⟩ := hinW slot k ⟨hk, hop⟩
        have hty : v.scalar = H.env.table.nodes[k].ty := by
          have := hv.1
          rwa [List.getElem?_eq_getElem hk, Option.map_some, Option.getD_some] at this
        simp [hget slot v hw, hty]
      · rfl
    · split
      · rename_i node hnode
        refine List.all_eq_true.mpr fun j hj => ?_
        rw [List.mem_range] at hj
        by_cases h0' : 0 ≤ (tp.base : ℤ) + tp.stride * j
        · obtain ⟨v, hw, hv⟩ := helW _ (n, tp) j
            ⟨hx, (List.getElem?_eq_some_iff.mp hnode).1, hj, Int.toNat_of_nonneg h0'⟩
          simp [h0', hget _ v hw, (hv.2 node hnode).1]
        · simp [h0']
      · rfl
  have hsome : ∀ x ∈ publicInputs H.env, ∃ v, want x.1 = some v ∧ H.InputWant x.2 v ∧
      ∃ hk : x.2 < H.env.table.nodes.length, H.env.table.nodes[x.2].op = .input x.1 := by
    intro x hx
    obtain ⟨hk, hop⟩ := publicInputs_mem hx
    obtain ⟨v, hw, hv⟩ := hinW x.1 x.2 ⟨hk, hop⟩
    exact ⟨v, hw, hv, hk, hop⟩
  obtain ⟨vals, hvals⟩ := mapM_of_forall (f := fun x : ℕ × Graph.Scalar =>
      ((Graph.layout inputs)[x.1]?).join.filter (·.scalar == x.2))
    (l := (publicInputs H.env).map fun x =>
      (x.1, ((H.env.table.nodes[x.2]?).map (·.ty)).getD (.int 0))) (by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
    obtain ⟨v, hw, hv, -⟩ := hsome x hx
    refine ⟨v, ?_⟩
    simp only [hget x.1 v hw, Option.filter_some, hv.1, beq_self_eq_true, ↓reduceIte])
  refine ⟨inputs, ⟨fun k node q slot hnode hop hlive => ?_,
    fun s q it a slot v hsop hst hit hlive harg hinput hnoface hv => ?_,
    fun s node q it m tp hnode hop htp hit hlive h1 h2 h3 => ?_,
    fun opens' hpo' k a slot v hmem => ?_, hfits⟩,
    fun ci cl record what frames jq qu iu hjq hiu hcl hrec hruns hidx hblkU => ?_,
    hfitAll, htyped, vals, hvals, fun inParts hparts hrow => ?_⟩
  · obtain ⟨hk, rfl⟩ := List.getElem?_eq_some_iff.mp hnode
    obtain ⟨v, hw, hv⟩ := hinW slot k ⟨hk, hop⟩
    have hq : q = 0 := by
      have hsc := hscIn k slot hk hop
      have hr := hran k q hlive
      unfold Env.runs at hr
      rw [hsc] at hr
      cases hat0 : H.env.frames.at none q with
      | none =>
        rw [hat0] at hr
        cases hr
      | some it => exact (at_top hat0).1
    subst hq
    refine ⟨v, hget slot v hw, ?_, hv.2.1, ?_⟩
    · have := hv.1
      rwa [List.getElem?_eq_getElem hk, Option.map_some, Option.getD_some] at this
    · cases hfo : faceOf H.env k with
      | some pf => exact hv.2.2.1 (by rw [hfo]; simp) (Held.row_lt hf hlive)
      | none => exact Held.faces_free hf hk (.inl ⟨slot, hop⟩) hfo _ _
  · have hs : s < H.env.table.nodes.length := by
      cases hn : H.env.table.nodes[s]? with
      | none =>
        rw [hn] at hsop
        cases hsop
      | some _ => exact (List.getElem?_eq_some_iff.mp hn).1
    have hop : H.env.table.nodes[s].op = .stream := by
      simpa [List.getElem?_eq_getElem hs] using hsop
    have hidx := Held.stream_index hf hs hop hit hlive
    have hamem : Graph.Arg.node a ∈ H.env.table.nodes[s].args := by
      rw [List.getElem?_eq_getElem hs, Option.bind_some] at harg
      exact List.mem_of_getElem? harg
    have hab := (ordered_args hf.orderedOk hs a hamem).1
    have hk : a - H.env.base.nodes < H.env.table.nodes.length := by
      cases hn : H.env.table.nodes[a - H.env.base.nodes]? with
      | none =>
        rw [hn] at hinput
        cases hinput
      | some _ => exact (List.getElem?_eq_some_iff.mp hn).1
    have hopk : H.env.table.nodes[a - H.env.base.nodes].op = .input slot := by
      simpa [List.getElem?_eq_getElem hk] using hinput
    obtain ⟨v', hw, hv'⟩ := hinW slot (a - H.env.base.nodes) ⟨hk, hopk⟩
    have hvv : v = v' := by
      have := hget slot v' hw
      rw [hv, Option.some.injEq] at this
      exact this
    subst hvv
    have hfo : faceOf H.env (a - H.env.base.nodes) = none := by
      rw [faceOf_eq]
      rw [Nat.add_sub_cancel' hab]
      exact hnoface
    have hra : streamReads H.env s q (H.env.base.nodes + (a - H.env.base.nodes)) := by
      rw [Nat.add_sub_cancel' hab, ← hidx]
      exact ⟨hsop, hst, harg⟩
    exact hv'.2.2.2 hfo s q hra (Held.row_lt hf hlive)
  · obtain ⟨hs, rfl⟩ := List.getElem?_eq_some_iff.mp hnode
    have hidx := Held.stream_index hf hs hop hit hlive
    obtain rfl : m = H.env.base.nodes + s := by simpa using List.find?_some htp
    have hcast : (it.index : ℤ) - tp.first = ((it.index - tp.first : ℕ) : ℤ) := by omega
    have hel : elementAt H.env ((tp.base : ℤ) + tp.stride * ((it.index : ℤ) - tp.first)).toNat
        (H.env.base.nodes + s, tp) (it.index - tp.first) :=
      ⟨List.mem_of_find?_eq_some htp,
        show H.env.base.nodes + s - H.env.base.nodes < _ by
          rw [Nat.add_sub_cancel_left]
          exact hs,
        show it.index - tp.first < tp.count by omega,
        by rw [Int.toNat_of_nonneg h3, hcast]⟩
    obtain ⟨v, hw, hv⟩ := helW _ _ _ hel
    have hnode' : H.env.table.nodes[(H.env.base.nodes + s, tp).1 - H.env.base.nodes]? =
        some H.env.table.nodes[s] := by
      show H.env.table.nodes[H.env.base.nodes + s - H.env.base.nodes]? = _
      rw [Nat.add_sub_cancel_left, List.getElem?_eq_getElem hs]
    obtain ⟨hty, hhold⟩ := hv.2 _ hnode'
    refine ⟨v, hget _ v hw, hty, hv.1, ?_⟩
    have hq : tp.first + (it.index - tp.first) = q := by omega
    have hhold' := hhold hop htp
    simp only [Nat.add_sub_cancel_left, hq] at hhold'
    exact hhold' (by rw [hit]; rfl) (Held.row_lt hf hlive)
  · rw [pairOpened_main h0 hpo'] at hmem
    exact absurd hmem List.not_mem_nil
  · obtain ⟨Hu, hHu⟩ : ∃ Hu, Hu = X.held qu iu hiu _ hblkU := ⟨_, rfl⟩
    have hSu : Hu.Seat g π c cutBound hs pub T qu iu := by
      rw [hHu]
      exact X.seat qu iu hiu _ hblkU
    refine ⟨Hu, hSu, by rw [hHu]; exact X.blk qu iu hiu _ hblkU, fun ℓ hpass => ?_⟩
    obtain ⟨H', hH', l, callee, harg, hcal, hown, hsc, htab, hin, hfirst, hrank⟩ :=
      hS.passed_call h0 W hcl hpass
    refine ⟨H'.stream, harg, fun k p v hk hloc hlive hgood => ?_⟩
    rw [hown] at hruns hloc
    rw [hbn, Nat.sub_zero, hsc, locate_self, Option.some.injEq] at hloc
    subst hloc
    rw [hbn, Nat.sub_zero] at hlive hgood
    have hrk := hrank what frames hruns jq hjq
    obtain ⟨hn, x, _, _, _, _, hop, -, hx, htp, -⟩ := hS.passed_spec hcheck hsat h0 W hH'
    obtain ⟨hw1, hw2, hw3⟩ := W.passed_window hH' (runRank_mem hrk)
    rw [htp] at hw1 hw2
    obtain ⟨it, hit⟩ : ∃ it, H.env.frames.at (some l) frames[jq] = some it := by
      have hr := hran _ _ hlive
      unfold Env.runs at hr
      rw [hsc] at hr
      cases hat : H.env.frames.at (some l) frames[jq] with
      | none =>
        rw [hat] at hr
        cases hr
      | some it => exact ⟨it, rfl⟩
    have hit' : H.env.frames.at ((H.env.scopes[H'.stream]?).getD none) frames[jq] = some it := by
      rw [hsc]
      exact hit
    have hidxq := Held.stream_index hf hn hop hit' hlive
    have hval := hgood.2.2.2.2.1 x.1 x.2 it
      (by rw [List.getElem?_eq_getElem hn, Option.map_some, hop])
      (by rw [hbn, Nat.zero_add]; exact hx) hit'
    rw [hidxq] at hval
    have h3 : (0 : ℤ) ≤ (x.2.base : ℤ) + x.2.stride * ((frames[jq] : ℤ) - x.2.first) := by
      have := hw3
      rw [htp] at this
      exact this
    have hslot : ((((x.2.base : ℤ) + x.2.stride * ((frames[jq] : ℤ) - x.2.first)).toNat : ℕ) :
        ℤ) = tapeSlot H'.tape frames[jq] := by
      rw [Int.toNat_of_nonneg h3, htp]
      rfl
    have hx1 : x.1 = H'.stream := by simpa using List.find?_some hx
    have hcast : ((frames[jq] - x.2.first : ℕ) : ℤ) = (frames[jq] : ℤ) - x.2.first := by omega
    have hel : elementAt H.env
        ((x.2.base : ℤ) + x.2.stride * ((frames[jq] : ℤ) - x.2.first)).toNat x
        (frames[jq] - x.2.first) :=
      ⟨List.mem_of_find?_eq_some hx, by rw [hx1, hbn, Nat.sub_zero]; exact hn, by omega,
        by rw [Int.toNat_of_nonneg h3, hcast]⟩
    obtain ⟨v', hw, -⟩ := helW _ _ _ hel
    obtain rfl : v' = v := Option.some.inj ((hget _ v' hw).symm.trans hval)
    have hfu := hSu.facts
    have htu : Hu.env.table = callee := by
      have := hfu.tableAt
      rw [hSu.cx_eq, hSu.index_eq, hidx] at this
      exact Option.some.inj (this.symm.trans htab)
    have hbnU : Hu.env.base.nodes = (base g cl.table).nodes := by rw [hSu.base_eq, hidx]
    rw [htu, hbnU, hin, Option.some.injEq] at hk
    have hwantU := (((hwant _).2 v' hw).2.1 H'.stream).2.2 H' frames[jq] jq qu iu _ k hiu
      hblkU hH' rfl hrk hslot (hidx.trans hcal.symm)
      (by rw [hblk, hfirst record hrec, Nat.zero_mul, Nat.zero_add])
      (by rw [hcal]; exact hk)
    rw [hHu]
    exact hwantU
  · have hfv := mapM_some hvals
    rw [List.forall₂_map_left_iff] at hfv
    have hcells : H.cellValues inParts.flatten = inParts.flatMap H.cellValues := by
      simp only [Held.cellValues, List.flatMap, List.map_flatten]
      rfl
    rw [hcells]
    refine flatMap_forall₂ hfv hparts fun x hx v part hpmem hv hpart => ?_
    obtain ⟨w, hw, hwant', hk, hop⟩ := hsome x hx
    have hvw : w = v := by
      simp only [hget x.1 w hw, Option.filter_some, hwant'.1, beq_self_eq_true, ↓reduceIte,
        Option.some.injEq] at hv
      exact hv
    subst hvw
    have hrow' : ∀ y ∈ part, H.blk * H.h.block + y.2 < 2 ^ H.nv :=
      fun y hy => hrow y (List.mem_flatten.mpr ⟨part, hpmem, hy⟩)
    rcases hpart with ⟨columns, hwc, rfl⟩ |
      ⟨-, hfo, s, j, l, it, columns, hfind, hl, hit, hws, rfl⟩
    · obtain ⟨c0, hc0⟩ := List.exists_mem_of_ne_nil columns (wholeColumns_ne_nil hwc)
      have hR0 := hrow' _ (List.mem_map.mpr ⟨c0, hc0, rfl⟩)
      have hrowk : H.row x.2 0 = H.blk * H.h.block + (H.env.frameRow none 0 + H.env.row x.2) := by
        unfold Held.row
        rw [hscIn x.2 x.1 hk hop]
      have hfo' : faceOf H.env x.2 ≠ none := by
        intro h
        simp [wholeColumns, h] at hwc
      have hhold := hwant'.2.2.1 hfo' (by rw [hrowk]; exact hR0)
      rw [hrowk] at hhold
      rw [Held.whole_limbs hf hwc hR0 hhold hwant'.2.1 hwant'.1]
      simp only [Held.cellValues, List.map_map, Function.comp_def]
    · have hr := findSome_stream hfind
      obtain ⟨hs, -, hty⟩ := Held.stream_ty hf hk hr
      obtain ⟨c0, hc0⟩ := List.exists_mem_of_ne_nil columns (wholeColumns_ne_nil hws)
      have hR0 := hrow' _ (List.mem_map.mpr ⟨c0, hc0, rfl⟩)
      have hrows : H.row s j = H.blk * H.h.block + (it.row + H.env.row s) := by
        simp only [Held.row, Env.frameRow, hl, hit, Option.map_some, Option.getD_some]
      have hhold := hwant'.2.2.2 hfo s j hr (by rw [hrows]; exact hR0)
      rw [hrows] at hhold
      have hscal : w.scalar = ((H.env.table.nodes[s]?).map (·.ty)).getD (.int 0) := by
        rw [hwant'.1, List.getElem?_eq_getElem hk, List.getElem?_eq_getElem hs, Option.map_some,
          Option.map_some, Option.getD_some, Option.getD_some, hty]
      rw [Held.whole_limbs hf hws hR0 hhold hwant'.2.1 hscal]
      simp only [Held.cellValues, List.map_map, Function.comp_def]

end Heka.Sound
