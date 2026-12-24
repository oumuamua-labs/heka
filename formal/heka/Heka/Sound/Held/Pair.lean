-- SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
-- SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
-- SPDX-License-Identifier: MIT OR Apache-2.0

module

public import Heka.Sound.Held.States
public import Heka.Sound.Keys
public import Heka.Sound.Sweep

/-!
# The `:pair` callee's tape

The callee of a `:pair` call runs only on a tape its trace holds. We prove that its trace holds
the tape G binds the call's arguments to (`Held.tapeHeld_pair`). The bus delivers each argument
into the cells of a state that the callee's answer opens, on the opening row of a loop at the
table's top. G's run instead reads the argument off an input of the callee, the input at which
that state starts. The proof carries the value from the state to the input.

`pairOpened` fixes the shape this argument relies on (`pairOpened_spec`). It opens one state per
result and per input, in order, all in one loop at the table's top. Each state starts at the input
of its place, nothing else reads that input, and the two have one type. C either commits the input
nowhere, or a seed root ties it to the state.

An opened state that is live on the opening row holds its argument there (`Held.opened_hold`).
An input that C commits nowhere has no faces, and it holds any value. An input that a seed root
ties is read on the opening row alone (`classLiveness_pair_input`). There the seed equates its word
with the state's, and the copies carry the input's value from its own row, which makes the input
hold the argument (`Held.pair_input_hold`). No stream reads an input, since the state's start is its
only reader, and a table function keeps no tape of its own. These facts give `Held.tapeHeld_pair`.

The callee's results are its opened states. They are all ready on one row at the table's top
(`Held.readyRow_pair`), and the callee's run returns them to the caller from that row.
-/

@[expose] public section

namespace Heka.Sound

open Statement Hekate Heka.Check

/-- A loop whose every step appends one value and sets a loop index, keeping any index set before.
It appends one value per element, and each value meets its condition with the final index. -/
theorem forIn_opened {α ε : Type}
    {f : α → Option ℕ × List ℕ → Except ε (ForInStep (Option ℕ × List ℕ))}
    {P : α → ℕ → ℕ → Prop}
    (hf : ∀ x s r, f x s = .ok r → ∃ m l, r = .yield (some l, s.2 ++ [m]) ∧
      (s.1 = none ∨ s.1 = some l) ∧ P x m l) :
    ∀ (xs : List α) (s res : Option ℕ × List ℕ), forIn xs s f = .ok res →
      ∃ ms, res.2 = s.2 ++ ms ∧ ms.length = xs.length ∧ (∀ l, s.1 = some l → res.1 = some l) ∧
        ∀ ℓ (h : ℓ < xs.length) (h' : ℓ < ms.length), ∃ l, res.1 = some l ∧ P xs[ℓ] ms[ℓ] l
  | [], s, res, h => by
    simp only [List.forIn_nil, pure, Except.pure, Except.ok.injEq] at h
    subst h
    exact ⟨[], by simp, rfl, fun l hl => hl, fun ℓ h => absurd h (Nat.not_lt_zero _)⟩
  | x :: xs, s, res, h => by
    rw [List.forIn_cons] at h
    obtain ⟨r, hr, h⟩ := bind_ok.mp h
    obtain ⟨m, l, rfl, hl, hP⟩ := hf x s r hr
    simp only at h
    obtain ⟨ms, hms, hlen, hres, hall⟩ := forIn_opened hf xs _ res h
    have hresl : res.1 = some l := hres l rfl
    refine ⟨m :: ms, by rw [hms]; simp, by simp [hlen], fun l' hl' => ?_, fun ℓ h h' => ?_⟩
    · rcases hl with hl | hl
      · rw [hl] at hl'
        cases hl'
      · rw [hl] at hl'
        rw [← Option.some.inj hl']
        exact hresl
    · cases ℓ with
      | zero => exact ⟨l, hresl, hP⟩
      | succ ℓ =>
        obtain ⟨l', hl', hP'⟩ := hall ℓ (by simpa using h) (by simpa using h')
        exact ⟨l', hl', by simpa using hP'⟩

/-- `pairOpened` accepted on a table function that answers by `:pair`. It opens one state per
result and per input, in order, and each result is its state's node. All the states belong to one
loop at the table's top. Each state starts at the input of its place by slot, nothing else reads
that input, and the input has the state's type. C either commits the input nowhere, or a seed root
ties it to the state. -/
theorem pairOpened_spec {env : Env} {opens : List ℕ} (h : pairOpened env = .ok opens)
    (h0 : env.index ≠ 0) (hp : env.table.protocol = .pair) :
    opens.length = (inputsBySlot env.table env.base.nodes).length ∧
      opens.length = env.table.results.length ∧
      ∃ l : ℕ, ∀ ℓ (h1 : ℓ < opens.length) (h2 : ℓ < env.table.results.length)
        (h3 : ℓ < (inputsBySlot env.table env.base.nodes).length),
        env.table.results[ℓ] = .node opens[ℓ] ∧
        ∃ L : Graph.Loop, env.table.loops[l]? = some L ∧ L.parent = none ∧
          ∃ si, ∃ hsi : si < L.states.length, L.states[si].node = opens[ℓ] ∧
            L.states[si].start = .node (inputsBySlot env.table env.base.nodes)[ℓ] ∧
            readers env.table (inputsBySlot env.table env.base.nodes)[ℓ] = 1 ∧
            (env.table.nodes[(inputsBySlot env.table env.base.nodes)[ℓ] -
                env.base.nodes]?).map (·.ty) =
              (env.table.nodes[opens[ℓ] - env.base.nodes]?).map (·.ty) ∧
            (faceOf env ((inputsBySlot env.table env.base.nodes)[ℓ] -
                env.base.nodes) = none ∨
              env.body.roots.any (fun r => r.kind == .seed && r.demand == .start opens[ℓ]) =
                true) := by
  unfold pairOpened at h
  simp only [hp, h0, beq_iff_eq, Bool.not_true, Bool.or_false, ↓reduceIte] at h
  obtain ⟨⟨⟩, hlen, h⟩ := bind_ok.mp h
  obtain ⟨res, hfor, h⟩ := bind_ok.mp h
  simp only [pure, Except.pure, Except.ok.injEq] at h
  subst h
  rw [require_ok, beq_iff_eq] at hlen
  let P : Graph.Arg × ℕ → ℕ → ℕ → Prop := fun x m l => x.1 = .node m ∧
    ∃ L : Graph.Loop, env.table.loops[l]? = some L ∧ L.parent = none ∧
      ∃ si, ∃ hsi : si < L.states.length, L.states[si].node = m ∧
        L.states[si].start = .node x.2 ∧ readers env.table x.2 = 1 ∧
        (env.table.nodes[x.2 - env.base.nodes]?).map (·.ty) =
          (env.table.nodes[m - env.base.nodes]?).map (·.ty) ∧
        (faceOf env (x.2 - env.base.nodes) = none ∨
          env.body.roots.any (fun r => r.kind == .seed && r.demand == .start m) = true)
  obtain ⟨ms, hms, hmslen, -, hall⟩ := forIn_opened (P := P) (fun x s r hr => by
      split at hr
      · rename_i m hm
        split at hr
        · rename_i L l hfind
          obtain ⟨⟨⟩, h1, hr⟩ := bind_ok.mp hr
          obtain ⟨⟨⟩, h2, hr⟩ := bind_ok.mp hr
          obtain ⟨⟨⟩, h3, hr⟩ := bind_ok.mp hr
          simp only [pure, Except.pure, Except.ok.injEq] at hr
          rw [require_ok, Bool.and_eq_true, Option.isNone_iff_eq_none, Bool.or_eq_true,
            Option.isNone_iff_eq_none, beq_iff_eq] at h1
          rw [require_ok, List.any_eq_true] at h2
          rw [require_ok, Bool.or_eq_true, Option.isNone_iff_eq_none] at h3
          obtain ⟨st, hst, hall⟩ := h2
          simp only [Bool.and_eq_true, beq_iff_eq, Env.nodes_getElem?] at hall
          obtain ⟨⟨⟨hnode, hin⟩, hread⟩, hty⟩ := hall
          obtain ⟨si, hsi, rfl⟩ := List.getElem_of_mem hst
          have hLl : env.table.loops[l]? = some L := by
            simpa using List.mem_zipIdx_iff_getElem?.mp (List.mem_of_find?_eq_some hfind)
          refine ⟨m, l, hr.symm, h1.2, hm, L, hLl, h1.1, si, hsi, hnode, ?_, hread, hty, h3⟩
          cases hs : L.states[si].start with
          | node i =>
            rw [hs] at hin
            simp only [isNode, beq_iff_eq] at hin
            rw [hin]
          | const c =>
            rw [hs] at hin
            cases hin
        · obtain ⟨⟨⟩, hr, -⟩ := bind_ok.mp hr
          cases hr
      · obtain ⟨⟨⟩, hr, -⟩ := bind_ok.mp hr
        cases hr) _ _ res hfor
  simp only [List.nil_append] at hms
  subst hms
  have hzl : (env.table.results.zip (inputsBySlot env.table env.base.nodes)).length =
      env.table.results.length := by
    rw [List.length_zip, hlen, Nat.min_self]
  rw [hzl] at hmslen
  refine ⟨by rw [hmslen, hlen], hmslen, ?_⟩
  cases hres1 : res.1 with
  | none =>
    refine ⟨0, fun ℓ h1 h2 h3 => ?_⟩
    obtain ⟨l, hl, -⟩ := hall ℓ (by rw [hzl]; exact h2) h1
    rw [hres1] at hl
    cases hl
  | some l₀ =>
    refine ⟨l₀, fun ℓ h1 h2 h3 => ?_⟩
    obtain ⟨l, hl, hm, L, hL, hpar, rest⟩ := hall ℓ (by rw [hzl]; exact h2) h1
    rw [hres1, Option.some.injEq] at hl
    subst hl
    simp only [List.getElem_zip] at hm rest
    exact ⟨hm, L, hL, hpar, rest⟩

/-- A state of loop `l` that is live in frame 0 sits on the row of the loop's first iteration.
Where its key slots hold a fitting value of its type whole on that row, its faces hold the value
there. -/
theorem Held.opened_hold {H : Held} (hf : H.Facts) {g : Graph} {pl : Graph.Placed}
    {tape : List (Option Graph.Value)} (wf : (H.sim g pl tape).WF)
    {l : ℕ} {L : Graph.Loop} (hL : H.env.table.loops[l]? = some L) {st : Graph.State}
    (hst : st ∈ L.states) {k : ℕ} (hk : k < H.env.table.nodes.length)
    (hstk : st.node = H.env.base.nodes + k) {sl : List Slot}
    (hsl : ownSlots H.env H.env.body H.o (H.env.base.nodes + k) = .ok sl)
    {v : Graph.Value} (hvs : v.scalar = H.env.table.nodes[k].ty) (hfit : Fits v)
    (hwhole : wholeOf H.env.table.nodes[k].ty (sl.map (slotOn (H.t.virtualTrace H.P)
      (H.blk * H.h.block + H.env.frameRow (some l) 0))) = face v)
    (hlive : H.cl.Live H.env k 0) :
    H.row k 0 = H.blk * H.h.block + H.env.frameRow (some l) 0 ∧
      Hold (H.view (H.row k 0)) (H.faces.getD k default) v := by
  have hop : H.env.table.nodes[k].op = .state :=
    types_state hf.typesOk hf.tableAt hL hst hk (by rw [← hf.baseOf]; exact hstk)
  have hsc : (H.env.scopes[k]?).getD none = some l := by
    have h1 : (H.env.scopes[k]?).getD none = Check.scope H.env.table (H.env.base.nodes + k) :=
      wf.scopes k hk
    rw [h1, ← hstk]
    exact ordered_states hf.orderedOk hL st hst
  obtain ⟨next, declared, opens, hpo, hbd⟩ := hf.boundariesOk
  have hrow0 : H.env.row k = 0 := by
    have h0 := openedClasses_row (boundaries_opened hbd) hL hst
    rwa [hstk, Nat.add_sub_cancel_left] at h0
  have hrowk : H.row k 0 = H.blk * H.h.block + H.env.frameRow (some l) 0 := by
    simp only [Held.row, hsc, hrow0, Nat.add_zero]
  have hR := Held.row_lt hf hlive
  rw [hrowk] at hR ⊢
  exact ⟨rfl, own_keyed_hold hf hk (fun c hc => by rw [hop] at hc; cases hc) hsl hR hvs hfit
    hwhole⟩

/-- Take an input of a `:pair` table function that only the start of a state of the loop at the
table's top reads. Where the input is live, it holds on its row the value the state's key slots
hold whole on the loop's opening row. An input that C commits nowhere has empty faces. For an
input that a seed root ties to the state, the copies carry the input's value to the opening row,
where the seed equates its word with the state's. -/
theorem Held.pair_input_hold {H : Held} (hf : H.Facts) {g : Graph} {pl : Graph.Placed}
    {tape : List (Option Graph.Value)} (wf : (H.sim g pl tape).WF)
    (hp : H.env.table.protocol = .pair)
    {l : ℕ} {L : Graph.Loop} (hL : H.env.table.loops[l]? = some L) (hpar : L.parent = none)
    {si : ℕ} (hsi : si < L.states.length) {kst : ℕ} (hkst : kst < H.env.table.nodes.length)
    (hstk : L.states[si].node = H.env.base.nodes + kst) {sl : List Slot}
    (hsl : ownSlots H.env H.env.body H.o (H.env.base.nodes + kst) = .ok sl)
    {ka : ℕ} (hka : ka < H.env.table.nodes.length)
    (hstart : L.states[si].start = .node (H.env.base.nodes + ka))
    (h1 : readers H.env.table (H.env.base.nodes + ka) = 1) {slot : ℕ}
    (hop : H.env.table.nodes[ka].op = .input slot)
    (hsc : (H.env.scopes[ka]?).getD none = none)
    (hty : H.env.table.nodes[ka].ty = H.env.table.nodes[kst].ty)
    (hcov : faceOf H.env ka = none ∨
      H.env.body.roots.any (fun r => r.kind == .seed && r.demand == .start L.states[si].node) =
        true)
    {v : Graph.Value} (hvs : v.scalar = H.env.table.nodes[ka].ty) (hfit : Fits v)
    (hwhole : wholeOf H.env.table.nodes[kst].ty (sl.map (slotOn (H.t.virtualTrace H.P)
      (H.blk * H.h.block + H.env.frameRow (some l) 0))) = face v)
    {q : ℕ} (hlive : H.cl.Live H.env ka q) :
    Hold (H.view (H.row ka q)) (H.faces.getD ka default) v := by
  have hfacesA : H.faces.getD ka default =
      ((ownFaces H.env H.o (H.env.base.nodes + ka) H.env.table.nodes[ka].ty).getD
        ⟨none, []⟩).through (Arena.of H.t.ast rootCap tableBudget symbolTerms) :=
    faces_kept hf.pass hka (.inl ⟨slot, hop⟩)
  rcases hcov with hfree | hseed
  · rw [faceOf_eq] at hfree
    rw [hfacesA]
    simp only [ownFaces, hfree, Option.map_none, Option.getD_none, Faces.through, List.map_nil]
    unfold Hold
    exact ⟨fun p hp => absurd hp (by simp), fun p hp => absurd hp (by simp), .inl rfl⟩
  have hcls := hf.classesOk
  have hord := hf.orderedOk
  rw [hf.baseOf] at hcls hord
  obtain ⟨rfl, it, hit, hc0, hread, hlst⟩ := classLiveness_pair_input hf.context hcls
    hf.loopsLen hord hf.blocks (by rw [← hf.baseOf]; exact hf.envOf) hf.liveOk hp hL hpar hsi
    hstart h1 hka hop hsc hlive
  rw [hstk, Nat.add_sub_cancel_left] at hlst
  have hstmem : L.states[si] ∈ L.states := List.getElem_mem hsi
  obtain ⟨hrowst, hstate⟩ := Held.opened_hold hf wf hL hstmem hkst hstk hsl
    (by rw [← hty]; exact hvs) hfit hwhole hlst
  have hframe : H.env.frameRow (some l) 0 = it.row := by
    simp only [Env.frameRow, hit, Option.map_some, Option.getD_some]
  have hR0 : H.blk * H.h.block + it.row < 2 ^ H.nv := by
    have := Held.row_lt hf hlst
    rwa [hrowst, hframe] at this
  rw [hrowst, hframe] at hstate
  obtain ⟨grp, hgrp, hgk, hgd⟩ : ∃ grp ∈ H.env.body.roots, grp.kind = .seed ∧
      grp.demand = .start L.states[si].node := by
    rw [List.any_eq_true] at hseed
    obtain ⟨grp, hgrp, hg⟩ := hseed
    simp only [Bool.and_eq_true, beq_iff_eq] at hg
    exact ⟨grp, hgrp, hg.1, hg.2⟩
  obtain ⟨-, hgroups, -⟩ := rooted hf
  obtain ⟨wants, htpl, w, hw, -, hvan⟩ := hgroups grp hgrp fun m hke _ => by
    rw [hgk] at hke
    cases hke
  obtain ⟨start, p0, hstartf, hfind, ws, hws, hgw⟩ := seed_template hgk hgd htpl hw
  have hsta : start = L.states[si].start := by
    have := started_state hf.orderedOk hL (wf.statesNodup l L hL) hsi
    rw [hstartf] at this
    exact Option.some.inj this
  subst hsta
  rw [hstart] at hws
  have hcol : ∀ c, H.env.table.nodes[kst].op ≠ .column c := by
    intro c hc
    rw [types_state hf.typesOk hf.tableAt hL hstmem hkst (by rw [← hf.baseOf]; exact hstk)] at hc
    cases hc
  obtain ⟨pst, hfst, hne⟩ : ∃ pst, H.env.body.faces.find? (·.index == L.states[si].node) =
      some pst ∧ (pst.word.isSome ∨ pst.count = 1) := by
    unfold ownSlots at hsl
    simp only [Nat.add_sub_cancel_left, Env.nodes_getElem?, List.getElem?_eq_getElem hkst] at hsl
    obtain ⟨-, cs, hkc, -⟩ := argSlots_node hsl
    rw [Nat.add_sub_cancel_left] at hkc
    obtain ⟨pst, hfo, hcs⟩ := keyColumns_face hkst hcol hkc
    rw [faceOf_eq] at hfo
    refine ⟨pst, by rw [hstk]; exact hfo, ?_⟩
    rcases hcs with ⟨w', hw', -⟩ | ⟨-, hc1, -⟩
    · exact .inl (by rw [hw']; rfl)
    · exact .inr hc1
  rw [hfind, Option.some.injEq] at hfst
  subst hfst
  have hp0 : p0 ∈ H.env.body.faces := List.mem_of_find?_eq_some hfind
  have htyst : ((H.env.table.nodes[L.states[si].node - H.env.base.nodes]?).map (·.ty)).getD
      (.int 0) = H.env.table.nodes[kst].ty := by
    simp [hstk, List.getElem?_eq_getElem hkst]
  rw [htyst] at hgw
  have hfacesS : H.faces.getD kst default = (placed H.o p0 H.env.table.nodes[kst].ty false).through
      (Arena.of H.t.ast rootCap tableBudget symbolTerms) := by
    rw [faces_kept hf.pass hkst (.inr (.inr (.inr (.inl
      (types_state hf.typesOk hf.tableAt hL hstmem hkst (by rw [← hf.baseOf]; exact hstk))))))]
    simp [ownFaces, ← hstk, hfind]
  rw [hfacesS, Held.view_through] at hstate
  obtain ⟨evs, pvs⟩ := eval_wordOf _ hstate hfit (by
    rcases hne with hne | hne
    · exact .inl (by simpa [placed] using hne)
    · refine .inr ?_
      simp [placed, hne])
  obtain ⟨fa, hfa, hnea, rfl⟩ : ∃ fa, H.faces[ka]? = some fa ∧
      (fa.word.isSome ∨ fa.bits ≠ []) ∧ ws = fa.wordOf := by
    simp only [argWord, Nat.add_sub_cancel_left] at hws
    split at hws
    · rename_i fa hfa
      split at hws
      · rename_i hne'
        simp only [pure, Except.pure, Except.ok.injEq] at hws
        refine ⟨fa, hfa, ?_, hws.symm⟩
        simp only [Bool.or_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff] at hne'
        exact hne'
      · cases hws
    · cases hws
  have hfaGet : H.faces.getD ka default = fa := by
    rw [Array.getD_eq_getD_getElem?, hfa, Option.getD_some]
  obtain ⟨pa, hfoa, rfl⟩ : ∃ pa, H.env.body.faces.find? (·.index == H.env.base.nodes + ka) =
      some pa ∧ fa = (placed H.o pa H.env.table.nodes[ka].ty false).through
        (Arena.of H.t.ast rootCap tableBudget symbolTerms) := by
    rw [hfaGet] at hfacesA
    cases hfo : H.env.body.faces.find? (·.index == H.env.base.nodes + ka) with
    | none =>
      simp only [ownFaces, hfo, Option.map_none, Option.getD_none] at hfacesA
      subst hfacesA
      simp [Faces.through] at hnea
    | some pa =>
      simp only [ownFaces, hfo, Option.map_some, Option.getD_some] at hfacesA
      exact ⟨pa, rfl, hfacesA⟩
  have hpa : pa ∈ H.env.body.faces := List.mem_of_find?_eq_some hfoa
  have hpidx : pa.index = H.env.base.nodes + ka := by simpa using List.find?_some hfoa
  have hnodep : H.env.table.nodes[pa.index - H.env.base.nodes]? = some H.env.table.nodes[ka] := by
    rw [hpidx, Nat.add_sub_cancel_left, List.getElem?_eq_getElem hka]
  obtain ⟨u, hus, hfu, hhu⟩ := hf.placedSome pa hpa _ hnodep _ (Held.row_lt hf hlive)
  have hty' : ((H.env.table.nodes[ka]?).map (·.ty)).getD (.int 0) = H.env.table.nodes[ka].ty := by
    simp [List.getElem?_eq_getElem hka]
  have hkeyed := copied_hold hf.trace hf.shapes hf.fit hf.rootsOk
    (fun p hp => (hf.range p hp).1) (Held.copied hf hread) hfoa (hf.count pa hpa) hf.inside hfu
    (fun R hR => by
      obtain ⟨val, hvs', hvf, hvh⟩ := hf.placedSome pa hpa _ hnodep R hR
      exact ⟨val, by rw [hvs', hus], hvf, by rw [hty']; exact hvh⟩)
    (by rw [hty']; exact hhu)
  rw [hty'] at hkeyed
  obtain ⟨eus, pus⟩ := eval_wordOf _ (Held.view_through.mpr hkeyed) hfu hnea
  have eus' : eval (H.view (H.blk * H.h.block + it.row))
      ((placed H.o pa H.env.table.nodes[ka].ty false).through
        (Arena.of H.t.ast rootCap tableBudget symbolTerms)).wordOf = face u := eus
  have hon : ∀ s c, grp.gate = .bit s → Check.control H.env H.o s = .ok c →
      eval (H.view (H.blk * H.h.block + it.row)) c ≠ 0 := by
    intro s c hs' hc'
    rw [(gate_on hf hgrp (by rw [hgk]; decide) hs' (fun rows' hrows' =>
      needed_seed hgk hgd (loopOf_state hf.orderedOk hL hstmem) hit hc0 hrows') hc').1]
    exact one_ne_zero
  have pw := placed_proper H.o p0 H.env.table.nodes[kst].ty false (hf.count p0 hp0)
  obtain ⟨ea, pa'⟩ := add_eval (H.view (H.blk * H.h.block + it.row)) pw pus
  have hz := gated_vanish hgw pa' (hvan _ hR0) hon
  rw [ea, evs, eus'] at hz
  have huv := face_inj (hus.trans hvs.symm) hfu hfit (CharTwo.add_eq_zero.mp hz).symm
  subst huv
  rw [hfaGet]
  exact Held.view_through.mpr hhu

/-- The trace holds the tape G binds a `:pair` table function's arguments to, given that each
opened state's key slots hold its argument whole on the opening row of the loop at the table's
top. -/
theorem Held.tapeHeld_pair {H : Held} (hf : H.Facts) {g : Graph} {pl : Graph.Placed}
    {tape : List (Option Graph.Value)} (wf : (H.sim g pl tape).WF)
    (h0 : H.env.index ≠ 0) (hp : H.env.table.protocol = .pair)
    {args : List Graph.Operand} (hbind : pl.bind args = some tape)
    {opens : List ℕ} (hpo : pairOpened H.env = .ok opens)
    {slotsL : List (List Slot)} (hsl : opens.mapM (ownSlots H.env H.env.body H.o) = .ok slotsL)
    {m : ℕ} (hm : m ∈ opens) {l : ℕ}
    (hl : (H.env.scopes[m - H.env.base.nodes]?).getD none = some l) {LL : Graph.Loop}
    (hLL : H.env.table.loops[l]? = some LL) {exit : ℕ}
    (hexit : H.env.frames.exitAt l 0 = some exit)
    (hargs : ∀ ℓ (h1 : ℓ < (inputsBySlot H.env.table H.env.base.nodes).length)
      (h2 : ℓ < args.length) (h3 : ℓ < slotsL.length) k (hk : k < H.env.table.nodes.length),
      (inputsBySlot H.env.table H.env.base.nodes)[ℓ] = H.env.base.nodes + k →
      ∃ v, args[ℓ].typed H.env.table.nodes[k].ty = some v ∧ Fits v ∧
        wholeOf H.env.table.nodes[k].ty (slotsL[ℓ].map (slotOn (H.t.virtualTrace H.P)
          (H.blk * H.h.block + H.env.frameRow (some l) (exit - LL.trip)))) = face v) :
    H.TapeHeld tape := by
  have hpl : pl.table = H.env.table := wf.table
  have hpn : pl.node = H.env.base.nodes := wf.node
  obtain ⟨_, _, opens', hpo', hbd⟩ := hf.boundariesOk
  have hscope := tape_top (boundaries_tape hbd)
  have hnd := tape_slots (boundaries_tape hbd) H.env.base.nodes 0
  rw [← hpl, ← hpn] at hnd
  obtain ⟨hilen, hat, hany⟩ := bind_tape hbind hnd
  rw [hpl, hpn] at hilen hat hany
  obtain ⟨hslen, hslk⟩ := mapM_ok_getElem hsl
  obtain ⟨hoi, hor, l₀, hspec⟩ := pairOpened_spec hpo h0 hp
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hm
  obtain ⟨-, L₀, hL₀, hpar₀, sj, hsj, hnj, -⟩ := hspec j hj (by omega) (by omega)
  have hbase : ∀ st ∈ L₀.states, H.env.base.nodes ≤ st.node ∧
      st.node < H.env.base.nodes + H.env.table.nodes.length := by
    intro st hst
    have hrng : L₀.nodes.1 ≤ st.node ∧ st.node < L₀.nodes.1 + L₀.nodes.2 :=
      wf.statesRange l₀ L₀ hL₀ st hst
    have hin : H.env.base.nodes ≤ L₀.nodes.1 ∧
        L₀.nodes.1 + L₀.nodes.2 ≤ H.env.base.nodes + H.env.table.nodes.length :=
      wf.loopsIn l₀ L₀ hL₀
    omega
  have hscopeOf : ∀ st ∈ L₀.states, ∀ k, st.node = H.env.base.nodes + k →
      (H.env.scopes[k]?).getD none = some l₀ := by
    intro st hst k hk
    have hk' : k < H.env.table.nodes.length := by
      have := hbase st hst
      omega
    have h1 : (H.env.scopes[k]?).getD none = Check.scope H.env.table (H.env.base.nodes + k) :=
      wf.scopes k hk'
    rw [h1, ← hk]
    exact ordered_states hf.orderedOk hL₀ st hst
  have hscj := hscopeOf _ (List.getElem_mem hsj) (opens[j] - H.env.base.nodes)
    (by have := hbase _ (List.getElem_mem hsj); omega)
  rw [hscj, Option.some.injEq] at hl
  subst hl
  rw [hL₀, Option.some.injEq] at hLL
  subst hLL
  obtain ⟨hex, -⟩ := top_loop_exit wf.iters wf.loopsLen hL₀ hpar₀ hexit
  rw [hex, Nat.sub_self] at hargs
  have hspec' : ∀ ℓ (h1 : ℓ < opens.length) (h2 : ℓ < H.env.table.results.length)
      (h3 : ℓ < (inputsBySlot H.env.table H.env.base.nodes).length),
      ∃ si, ∃ hsi : si < L₀.states.length, L₀.states[si].node = opens[ℓ] ∧
        L₀.states[si].start = .node (inputsBySlot H.env.table H.env.base.nodes)[ℓ] ∧
        readers H.env.table (inputsBySlot H.env.table H.env.base.nodes)[ℓ] = 1 ∧
        (H.env.table.nodes[(inputsBySlot H.env.table H.env.base.nodes)[ℓ] -
            H.env.base.nodes]?).map (·.ty) =
          (H.env.table.nodes[opens[ℓ] - H.env.base.nodes]?).map (·.ty) ∧
        (faceOf H.env ((inputsBySlot H.env.table H.env.base.nodes)[ℓ] -
            H.env.base.nodes) = none ∨
          H.env.body.roots.any (fun r => r.kind == .seed && r.demand == .start opens[ℓ]) =
            true) := by
    intro ℓ h1 h2 h3
    obtain ⟨-, L, hL, -, rest⟩ := hspec ℓ h1 h2 h3
    rw [hL₀, Option.some.injEq] at hL
    subst hL
    exact rest
  refine ⟨fun k node q slot hnode hop hlive => ?_,
    fun s q it a slot v _ _ _ _ harg hinput _ _ => ?_,
    fun s node q it m tp _ _ htp => ?_, fun opens'' hpo'' k a slot v hmem hst hopa hsv hlive => ?_,
    fun slot v hsv => ?_⟩
  · obtain ⟨hk, rfl⟩ := List.getElem?_eq_some_iff.mp hnode
    obtain ⟨ℓ, hℓ, he⟩ := input_mem (first := H.env.base.nodes) hk hop
    obtain ⟨k', slot', hk', he', hop', hts⟩ := hat ℓ hℓ (by omega)
    have hkk : k' = k := by omega
    subst hkk
    rw [hop] at hop'
    cases hop'
    obtain ⟨v, htyped, hfit, hwhole⟩ := hargs ℓ hℓ (by omega) (by omega) k' hk' he
    refine ⟨v, by rw [hts, htyped]; rfl, typed_scalar htyped, hfit, ?_⟩
    obtain ⟨si, hsi, hnode', hstart, h1, hty, hcov⟩ := hspec' ℓ (by omega) (by omega) hℓ
    have hstmem := List.getElem_mem hsi
    have hb := hbase _ hstmem
    obtain ⟨kst, hkst⟩ : ∃ kst, opens[ℓ] = H.env.base.nodes + kst :=
      ⟨opens[ℓ] - H.env.base.nodes, by omega⟩
    have hkstl : kst < H.env.table.nodes.length := by omega
    rw [he] at hstart h1 hty hcov
    rw [hkst, Nat.add_sub_cancel_left, Nat.add_sub_cancel_left, List.getElem?_eq_getElem hk',
      List.getElem?_eq_getElem hkstl, Option.map_some, Option.map_some, Option.some.injEq] at hty
    rw [Nat.add_sub_cancel_left, ← hnode'] at hcov
    have hsc : (H.env.scopes[k']?).getD none = none := by
      have := hscope (H.env.base.nodes + k') (by rw [← he]; exact List.getElem_mem hℓ)
      rwa [Nat.add_sub_cancel_left] at this
    have hslℓ : ownSlots H.env H.env.body H.o (H.env.base.nodes + kst) = .ok slotsL[ℓ] := by
      rw [← hkst]
      exact hslk ℓ (by omega) (by omega)
    exact Held.pair_input_hold hf wf hp hL₀ hpar₀ hsi hkstl (hnode'.trans hkst) hslℓ hk' hstart
      h1 hop hsc hty hcov (typed_scalar htyped) hfit (by rw [← hty]; exact hwhole) hlive
  · exfalso
    obtain ⟨hs, hsa⟩ : ∃ hs : s < H.env.table.nodes.length,
        Graph.Arg.node a ∈ H.env.table.nodes[s].args := by
      cases hns : H.env.table.nodes[s]? with
      | none =>
        rw [hns] at harg
        cases harg
      | some ns =>
        obtain ⟨hs, rfl⟩ := List.getElem?_eq_some_iff.mp hns
        rw [hns] at harg
        simp only [Option.bind_some] at harg
        exact ⟨hs, List.mem_of_getElem? harg⟩
    obtain ⟨hba, -⟩ := ordered_args hf.orderedOk hs a hsa
    cases hna : H.env.table.nodes[a - H.env.base.nodes]? with
    | none =>
      rw [hna] at hinput
      cases hinput
    | some na =>
      obtain ⟨hka, rfl⟩ := List.getElem?_eq_some_iff.mp hna
      rw [hna] at hinput
      simp only [Option.map_some, Option.some.injEq] at hinput
      obtain ⟨ℓ, hℓ, he⟩ := input_mem (first := H.env.base.nodes) hka hinput
      obtain ⟨si, hsi, -, hstart, h1, -⟩ := hspec' ℓ (by omega) (by omega) hℓ
      obtain ⟨hR1, -⟩ := readers_one h1 hL₀ hsi hstart
      rw [he, Nat.add_sub_cancel' hba] at hR1
      exact hR1 _ (List.getElem_mem hs) hsa
  · rw [types_tapes (hf.context ▸ hf.typesOk) (by rw [← hf.context]; exact hf.tableAt) h0] at htp
    cases htp
  · rw [hpo, Except.ok.injEq] at hpo''
    subst hpo''
    obtain ⟨ℓ, hℓ, hℓe⟩ := List.getElem_of_mem hmem
    obtain ⟨si, hsi, hnode', hstart, -, hty, -⟩ := hspec' ℓ hℓ (by omega) (by omega)
    obtain ⟨L', hL'm, st, hst', hstn, hsta⟩ := hst
    obtain ⟨e', hLe'⟩ := List.mem_iff_getElem?.mp hL'm
    have hstmem := List.getElem_mem hsi
    have hee : l₀ = e' := by
      have h1 := ordered_states hf.orderedOk hLe' st hst'
      rw [hstn, ← hℓe, ← hnode', ordered_states hf.orderedOk hL₀ _ hstmem,
        Option.some.injEq] at h1
      exact h1
    subst hee
    rw [hL₀, Option.some.injEq] at hLe'
    subst hLe'
    have hsti : st = L₀.states[si] := by
      obtain ⟨j', hj', rfl⟩ := List.getElem_of_mem hst'
      have heq : (L₀.states.map (·.node))[j']'(by simpa using hj') =
          (L₀.states.map (·.node))[si]'(by simpa using hsi) := by
        simp only [List.getElem_map]
        rw [hstn, ← hℓe, ← hnode']
      obtain rfl := (List.Nodup.getElem_inj_iff (wf.statesNodup l₀ L₀ hL₀)).mp heq
      rfl
    subst hsti
    rw [hstart, Graph.Arg.node.injEq] at hsta
    obtain ⟨k', slot', hk', he', hop', hts⟩ := hat ℓ (by omega) (by omega)
    rw [← hsta, he', Nat.add_sub_cancel_left, List.getElem?_eq_getElem hk', Option.map_some,
      hop', Option.some.injEq, Graph.Op.input.injEq] at hopa
    subst hopa
    rw [hts, Option.join_some] at hsv
    obtain ⟨v', htyped', hfit', hwhole'⟩ := hargs ℓ (by omega) (by omega) (by omega) k' hk' he'
    rw [hsv, Option.some.injEq] at htyped'
    subst htyped'
    have hb := hbase _ hstmem
    have hk : k < H.env.table.nodes.length := by omega
    rw [he', hℓe, Nat.add_sub_cancel_left, Nat.add_sub_cancel_left,
      List.getElem?_eq_getElem hk', List.getElem?_eq_getElem hk, Option.map_some, Option.map_some,
      Option.some.injEq] at hty
    have hslℓ : ownSlots H.env H.env.body H.o (H.env.base.nodes + k) = .ok slotsL[ℓ] := by
      rw [← hℓe]
      exact hslk ℓ hℓ (by omega)
    exact (Held.opened_hold hf wf hL₀ hstmem hk (hnode'.trans hℓe) hslℓ
      (by rw [← hty]; exact typed_scalar hsv) hfit' (by rw [← hty]; exact hwhole') hlive).2
  · obtain ⟨ℓ, h1, h2, k, hk, he, -, htyped⟩ := hany slot v hsv
    obtain ⟨v', htyped', hfit', -⟩ := hargs ℓ h1 h2 (by omega) k hk he
    rw [htyped] at htyped'
    cases htyped'
    exact hfit'

theorem foldl_max_eq {c : ℕ} : ∀ {xs : List ℕ} {a : ℕ}, a ≤ c → (∀ x ∈ xs, x = c) →
    xs ≠ [] → xs.foldl max a = c
  | [], _, _, _, hne => absurd rfl hne
  | x :: xs, a, ha, hall, _ => by
    rw [List.foldl_cons, hall x List.mem_cons_self, Nat.max_eq_right ha]
    cases xs with
    | nil => rfl
    | cons y ys =>
      exact foldl_max_eq le_rfl (fun z hz => hall z (List.mem_cons_of_mem _ hz)) (by simp)

/-- The results of a `:pair` table function are its opened states, all in one loop at the table's
top. They are ready on the row where its first opened state is ready. -/
theorem Held.readyRow_pair {H : Held} (hf : H.Facts) {g : Graph} {pl : Graph.Placed}
    {tape : List (Option Graph.Value)} (wf : (H.sim g pl tape).WF)
    (h0 : H.env.index ≠ 0) (hp : H.env.table.protocol = .pair) {opens : List ℕ}
    (hpo : pairOpened H.env = .ok opens) {m : ℕ} {rest : List ℕ} (hops : opens = m :: rest)
    {closing : ℕ} (hclose : H.env.ready none (m - H.env.base.nodes) = some closing) :
    readyRow H.env = closing := by
  obtain ⟨hoi, hor, l₀, hspec⟩ := pairOpened_spec hpo h0 hp
  have hsc : ∀ ℓ (h1 : ℓ < opens.length),
      (H.env.scopes[opens[ℓ] - H.env.base.nodes]?).getD none = some l₀ := by
    intro ℓ h1
    obtain ⟨-, L, hL, -, si, hsi, hnode, -⟩ := hspec ℓ h1 (by omega) (by omega)
    have hrng : L.nodes.1 ≤ L.states[si].node ∧ L.states[si].node < L.nodes.1 + L.nodes.2 :=
      wf.statesRange l₀ L hL _ (List.getElem_mem hsi)
    have hin : H.env.base.nodes ≤ L.nodes.1 ∧
        L.nodes.1 + L.nodes.2 ≤ H.env.base.nodes + H.env.table.nodes.length :=
      wf.loopsIn l₀ L hL
    have hk : opens[ℓ] - H.env.base.nodes < H.env.table.nodes.length := by omega
    have h1' : (H.env.scopes[opens[ℓ] - H.env.base.nodes]?).getD none =
        Check.scope H.env.table (H.env.base.nodes + (opens[ℓ] - H.env.base.nodes)) :=
      wf.scopes _ hk
    rw [h1', Nat.add_sub_cancel' (by omega), ← hnode]
    exact ordered_states hf.orderedOk hL _ (List.getElem_mem hsi)
  have hm0 : opens[0]'(by simp [hops]) = m := by simp [hops]
  have hready : ∀ ℓ (h1 : ℓ < opens.length),
      H.env.ready none (opens[ℓ] - H.env.base.nodes) = some closing := by
    intro ℓ h1
    rw [← hclose, ← hm0]
    unfold Env.ready
    rw [hsc ℓ h1, hsc 0 (by simp [hops])]
    simp
  unfold readyRow
  refine foldl_max_eq (Nat.zero_le _) (fun x hx => ?_) ?_
  · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
    obtain ⟨ℓ, hℓ, rfl⟩ := List.getElem_of_mem ha
    rw [(hspec ℓ (by omega) hℓ (by omega)).1]
    simp only
    rw [hready ℓ (by omega)]
    rfl
  · have hpos : 0 < H.env.table.results.length := by
      rw [← hor, hops]
      simp
    simpa using List.ne_nil_of_length_pos hpos

end Heka.Sound
