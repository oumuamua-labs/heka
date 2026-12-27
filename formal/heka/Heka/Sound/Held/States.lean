-- SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
-- SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
-- SPDX-License-Identifier: MIT OR Apache-2.0

module

public import Heka.Sound.Held
public import Heka.Sound.Held.Streams

/-!
# The state steps of a held seat

A loop's states carry values from one iteration to the next, and each must hold the value G's run
writes into it. G's run writes a loop's states at each run's opening, each its start, and at the
end of each iteration before the run's exit, each the value its path passes. Each state that is
live where it is written takes that value, good on its row there (`startStep`, `passStep`).

At the opening, a live state reads its start in the frame of the loop's parent, on the opening
row (`stepReads_start`), where the run agrees on it. `openedClasses` names what holds
the state there (`openedClasses_open`), in one of three ways. Its seed root's template can tie
the state's word to its start's on that row (`seed_template`, `needed_seed`, `started_state`).
A literal start of the main table is held by the boundaries, which bind the table's one
block (`literals_held`, `literals_state`). In a `:pair` table, the response carries the input
the state starts at into its cells (`pairOpened_start`), given that the trace holds the tape.

Past the opening, a live state reads the value its path passes in the iteration before, on
that iteration's last row (`stepReads_state`), where the run agrees on it. Every state sits in
the loop that scopes it (`ordered_states`), which makes the loop `needed` finds and the value
the template finds the state's own (`loopOf_state`, `passed_state`). `demandedClasses` holds
the state by a group of transition roots (`demandedClasses_transition`), gated on that last
row (`needed_transition`). The next row stays inside the block (`Gated.transitions`) and
is the state's own row in the next iteration (`at_next`, `openedClasses_row`). The group's
word root or its bit roots carry the value onto that row (`transition_template`).
-/

@[expose] public section

namespace Heka.Sound

open Statement Hekate Heka.Check

variable {cutBound : ℕ}

/-- A state's place among its loop's states, its nodes distinct. -/
theorem findIdx_state {L : Graph.Loop} (hnd : (L.states.map (·.node)).Nodup) {si : ℕ}
    (hsi : si < L.states.length) :
    L.states.findIdx? (·.node == L.states[si].node) = some si := by
  rw [List.findIdx?_eq_some_iff_getElem]
  refine ⟨hsi, by simp, fun j hj => ?_⟩
  simp only [beq_iff_eq]
  intro hj'
  have heq : (L.states.map (·.node))[j]'(by simp; omega) =
      (L.states.map (·.node))[si]'(by simpa using hsi) := by
    simp [hj']
  have := (List.Nodup.getElem_inj_iff hnd).mp heq
  omega

/-- A state live in an iteration past its run's opening reads the
value its path passes it, in the iteration before, on that
iteration's last row. -/
theorem stepReads_state {env : Env} {k p : ℕ} (hk : k < env.table.nodes.length)
    (hop : env.table.nodes[k].op = .state) {e : ℕ} (hsc : (env.scopes[k]?).getD none = some e)
    {L : Graph.Loop} (hL : env.table.loops[e]? = some L) {si : ℕ} (hsi : si < L.states.length)
    (hst : L.states[si].node = env.base.nodes + k) (hnd : (L.states.map (·.node)).Nodup)
    {it' it : Iteration} (hit' : env.frames.at (some e) (p + 1) = some it')
    (hit : env.frames.at (some e) p = some it) (hc : it'.counter L ≠ 0) {q : ℕ}
    (hq : Check.firstPath env.cx.graph it.inside L.paths = some q) {path : Graph.Path}
    (hpath : L.paths[q]? = some path) {a : Graph.Arg} (ha : path.next[si]? = some a)
    {rs : List Read} (h : env.stepReads k (p + 1) = .ok rs) :
    rs = [⟨some e, p, it.row + ((env.body.loops[e]?).map (·.block)).getD 1 - 1, a⟩] := by
  have hfind : L.states.findIdx? (·.node == env.base.nodes + k) = some si := by
    rw [← hst]
    exact findIdx_state hnd hsi
  unfold Env.stepReads at h
  simp only [List.getElem?_eq_getElem hk, hsc, hit', hop, hL, hfind, Nat.add_sub_cancel,
    hit] at h
  simp only [beq_iff_eq, hc, ↓reduceIte, hq, hpath, Option.bind_some, ha] at h
  simp only [pure, Except.pure, Except.ok.injEq] at h
  exact h.symm

/-- Where `demandedClasses` accepts, a state live by classes in an iteration past its run's
opening is passed on by a group of transition roots for the path the iteration before takes. -/
theorem demandedClasses_transition {env : Env} {fixed : List FixedRead}
    (hcx : env.cx = Context.of env.cx.graph)
    (hp : passClasses env.cx env.index env.table env.base env.body fixed cutBound = .ok env.lcs)
    (hlen : env.body.loops.length = env.table.loops.length)
    (hix : env.classIndex = env.lcs.map ClassIndex.of) {cl : ClassLiveness}
    {entries : Array (Option Lowered)} (h : demandedClasses env cl entries = .ok ()) {e : ℕ}
    {L : Graph.Loop} (hL : env.table.loops[e]? = some L) {p : ℕ} {it : Iteration}
    (hit : env.frames.at (some e) p = some it) (hc : it.counter L < L.trip) {q : ℕ}
    (hq : Check.firstPath env.cx.graph it.inside L.paths = some q) {st : Graph.State}
    (hst : st ∈ L.states) (hsc : (env.scopes[st.node - env.base.nodes]?).getD none = some e)
    (hlive : cl.Live env (st.node - env.base.nodes) (p + 1)) :
    ∃ r ∈ env.body.roots, r.kind = .transition ∧ r.demand = .step st.node q := by
  have hsize := (passClasses_at hp hlen).1
  have hel : e < env.table.loops.length := (List.getElem?_eq_some_iff.mp hL).1
  have hl : e < env.lcs.size := by omega
  have hLe : env.table.loops[e] = L :=
    Option.some.inj ((List.getElem?_eq_getElem hel).symm.trans hL)
  obtain ⟨-, htrip, -⟩ := loop_at hp hlen hel hl
  rw [at_eq] at hit
  cases hy : (passList env.lcs env.table.loops.length (some e))[p]? with
  | none => rw [hy] at hit; cases hit
  | some y =>
  rw [hy, Option.map_some, Option.some.injEq] at hit
  subst hit
  obtain ⟨C0, hC0, hm0, hyC0⟩ :=
    ((passList_spec hp hlen e hl).1 y).mp (List.mem_of_getElem? hy)
  have hcnt : (passFrame env.lcs env.table.loops.length (some e) y).counter L =
      y.getD (C0.box.length - 1) 0 := by
    rw [← hLe]
    exact pass_counter hp hlen hl hel (box_frame hl hC0 hm0) hyC0
  have hyl : y.length = C0.box.length := length_of_points hyC0
  have hylen := passList_length hp hlen hy
  have hdpos := dims_pos hp hlen hl
  simp only [Option.bind_some, Array.getElem?_eq_getElem hl, Option.map_some,
    Option.getD_some] at hylen
  have hyne : y ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hysplit : y = y.dropLast ++ [y.getLast hyne] := (List.dropLast_append_getLast hyne).symm
  have hj : y.getLast hyne < env.lcs[e].trip := by
    have : y.getLast hyne = y.getD (C0.box.length - 1) 0 := by
      rw [List.getLast_eq_getElem, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by omega)]
      simp only [Option.getD_some]
      congr 1
      omega
    rw [this, ← hcnt, htrip, hLe]
    exact hc
  have hnext := next_pass hp hlen hl (by rw [← hysplit]; exact hy) hj
  obtain ⟨c, D, y', hD, hy', hy'D, hkc⟩ := hlive
  rw [hsc] at hD hy'
  rw [hnext, Option.some.injEq] at hy'
  subst hy'
  have hDl : (y.dropLast ++ [y.getLast hyne + 1]).length = D.length := length_of_points hy'D
  have hne : D ≠ [] := List.ne_nil_of_length_pos (by simp at hDl; omega)
  have hDsplit : D = D.dropLast ++ [D.getLast hne] := (List.dropLast_append_getLast hne).symm
  have hwj := mem_points_snoc.mp (by rw [← hDsplit]; exact hy'D)
  have hjtrip : y.getLast hyne + 1 ∈ List.range' 1 L.trip 1 := by
    rw [htrip, hLe] at hj
    exact List.mem_range'.mpr ⟨y.getLast hyne, by omega, by omega⟩
  obtain ⟨J, hJ, hyb⟩ := prev_piece hne hwj.1 hwj.2 hjtrip
  rw [Nat.add_sub_cancel, ← hysplit] at hyb
  obtain ⟨B, hB, hyB⟩ := mem_boxInter.mpr ⟨hyb, hyC0⟩
  have hfB : pointAt B (B.map fun _ => 0) ∈ points C0.box := by
    rw [pointAt_map]
    simp only [Nat.zero_mul, Nat.add_zero]
    exact (mem_boxInter.mp ⟨B, hB, firsts_mem hyB⟩).2
  have hfp : firstPath env.cx.graph (passFrame env.lcs env.table.loops.length (some e)
      (pointAt B (B.map fun _ => 0))).inside L.paths =
      firstPath env.cx.graph (passFrame env.lcs env.table.loops.length (some e) y).inside
        L.paths := by
    apply firstPath_congr
    intro P hP
    have hrows : P.selector ∈ marksOn env.cx env.table env.base e := by
      simp only [marksOn, List.mem_append]
      refine .inl (.inl (.inl (.inl (.inr ?_))))
      rw [hL]
      exact List.mem_map.mpr ⟨P, hP, rfl⟩
    exact marks_stable hcx hp hlen hl hrows hC0 hm0 hfB hyC0
  unfold demandedClasses at h
  simp only at h
  obtain ⟨⟨⟩, -, h⟩ := bind_ok.mp h
  obtain ⟨⟨⟩, -, h⟩ := bind_ok.mp h
  obtain ⟨⟨⟩, hloops, -⟩ := bind_ok.mp h
  have hx := forIn_each (by yields) hloops (L, e) (List.mem_zipIdx_iff_getElem?.mpr hL)
  obtain ⟨⟨⟩, hx, -⟩ := bind_ok.mp hx
  have hz := forIn_each (by yields) hx st hst
  obtain ⟨⟨⟩, hz, -⟩ := bind_ok.mp hz
  have hw' := forIn_each (by yields) hz (D, c) (List.mem_zipIdx_iff_getElem?.mpr hD)
  simp only [hkc, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    List.getLast?_eq_some_getLast hne, hJ] at hw'
  obtain ⟨⟨⟩, hw', -⟩ := bind_ok.mp hw'
  obtain ⟨c0, hc0l, hc0⟩ := List.getElem_of_mem (box_frame hl hC0 hm0)
  have hmeet : (C0.box, c0) ∈
      env.meeting (some e) (D.dropLast ++ [⟨J.first - 1, J.step, J.count⟩]) := by
    refine (mem_meeting hix hp hlen).mpr
      ⟨(List.getElem?_eq_getElem hc0l).trans (congrArg some hc0), ?_⟩
    obtain ⟨B', hB', -⟩ := mem_boxInter.mpr ⟨hyC0, hyb⟩
    simp [hB']
  have hv := forIn_each (by yields) hw' _ hmeet
  simp only [hB, hfp, hq] at hv
  obtain ⟨⟨⟩, hreq, -⟩ := bind_ok.mp hv
  rw [require_ok] at hreq
  simp only [rootsSet_any, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hreq
  obtain ⟨r, hr, hk, hd⟩ := hreq
  exact ⟨r, hr, hk, hd⟩

/-- A template of a group of transition roots: the state's next word
against the passed value's word, or the two bit by bit where the
passed node's bits match the state's, under the group's gate. -/
theorem transition_template {env : Env} {o : Certificate.Offsets} {faces : Array Faces}
    {entries : Array (Option Lowered)} {r : Certificate.Roots} {st q : ℕ}
    (hk : r.kind = .transition) (hd : r.demand = .step st q) {wants : List (List Poly)}
    (h : groupTemplates env o faces entries r = .ok wants) {w : List Poly} (hw : w ∈ wants) :
    ∃ next p0, env.table.loops.findSome? (fun L => do
        let si ← L.states.findIdx? (·.node == st)
        let path ← L.paths[q]?
        path.next[si]?) = some next ∧
      env.body.faces.find? (·.index == st) = some p0 ∧
      ((∃ wn, argWord env faces next = .ok wn ∧ gatedBy env o r.gate
          [(placed o p0 (((env.table.nodes[st - env.base.nodes]?).map (·.ty)).getD (.int 0))
            true).wordOf + wn] = .ok w) ∨
        (∃ v f, next = .node v ∧ faces[v - env.base.nodes]? = some f ∧ f.bits ≠ [] ∧
          f.bits.length = (placed o p0 (((env.table.nodes[st - env.base.nodes]?).map
            (·.ty)).getD (.int 0)) true).bits.length ∧
          gatedBy env o r.gate (((placed o p0 (((env.table.nodes[st - env.base.nodes]?).map
            (·.ty)).getD (.int 0)) true).bits.zip f.bits).map fun (a, b) => a + b) = .ok w)) := by
  unfold groupTemplates at h
  simp only [hk, hd, Env.faceAt_eq, Env.nodes_getElem?] at h
  split at h
  · rename_i next hnext
    cases hfind : env.body.faces.find? (·.index == st) with
    | none =>
      simp only [hfind] at h
      cases h
    | some p0 =>
      simp only [hfind, pure, Except.pure, bind, Except.bind] at h
      refine ⟨next, p0, hnext, rfl, ?_⟩
      split at h
      · cases h
      · rename_i wn hwn
        split at h
        · cases h
        · rename_i words hwords
          split at h
          · rename_i v
            split at h
            · rename_i f hf
              split at h
              · rename_i hcond
                split at h
                · cases h
                · rename_i bits hbits
                  simp only [Except.ok.injEq] at h
                  subst h
                  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true',
                    List.isEmpty_eq_false_iff] at hcond
                  have hwb : w = words ∨ w = bits := by
                    simp only [List.filter] at hw
                    split at hw <;> split at hw <;> simp_all
                  rcases hwb with rfl | rfl
                  · exact .inl ⟨wn, hwn, hwords⟩
                  · exact .inr ⟨v, f, rfl, hf, hcond.2, hcond.1, hbits⟩
              · simp only [Except.ok.injEq] at h
                subst h
                simp only [List.filter, List.isEmpty_nil] at hw
                split at hw <;> simp_all
            · simp only [Except.ok.injEq] at h
              subst h
              simp only [List.filter, List.isEmpty_nil] at hw
              split at hw <;> simp_all
          · simp only [Except.ok.injEq] at h
            subst h
            simp only [List.filter, List.isEmpty_nil] at hw
            split at hw <;> simp_all
  · cases h

/-- Where `ordered` accepts, every state of a loop sits in that loop, its scope. -/
theorem ordered_states {index : ℕ} {table : Graph.Table} {base : Base}
    (h : ordered index table base = .ok ()) {e : ℕ} {L : Graph.Loop}
    (hL : table.loops[e]? = some L) : ∀ st ∈ L.states, scope table st.node = some e := by
  unfold ordered at h
  simp only at h
  obtain ⟨⟨⟩, -, h⟩ := bind_ok.mp h
  obtain ⟨⟨⟩, -, h⟩ := bind_ok.mp h
  obtain ⟨⟨⟩, -, h⟩ := bind_ok.mp h
  obtain ⟨⟨⟩, hloop, -⟩ := bind_ok.mp h
  have hx := forIn_each (by yields) hloop (L, e) (List.mem_zipIdx_iff_getElem?.mpr hL)
  simp only at hx
  obtain ⟨⟨⟩, -, hx⟩ := bind_ok.mp hx
  obtain ⟨⟨⟩, -, hx⟩ := bind_ok.mp hx
  obtain ⟨⟨⟩, h3, -⟩ := bind_ok.mp hx
  rw [require_ok, List.all_eq_true] at h3
  intro st hst
  simpa using h3 st hst

/-- A transition group is needed on the last row of each iteration
before its run's exit that takes its path. -/
theorem needed_transition {env : Env} {r : Certificate.Roots} (hk : r.kind = .transition)
    {st q : ℕ} (hd : r.demand = .step st q) {e : ℕ} {L : Graph.Loop}
    (hfirst : env.table.loops.zipIdx.find? (fun (L, _) => L.states.any (·.node == st)) =
      some (L, e)) {p : ℕ} {it : Iteration} (hit : env.frames.at (some e) p = some it)
    (hc : it.counter L < L.trip) (hq : Check.firstPath env.cx.graph it.inside L.paths = some q)
    (hb : 0 < ((env.body.loops[e]?).map (·.block)).getD 1)
    {rows : List ℕ} (hn : needed env env.body r = .ok rows) :
    it.row + ((env.body.loops[e]?).map (·.block)).getD 1 - 1 ∈ rows := by
  obtain ⟨scope, at_, hin, hall⟩ := needed_mem hn
  unfold neededIn at hin
  simp only [hk, hd, hfirst, pure, Except.pure, bind, Except.bind, Except.ok.injEq,
    Prod.mk.injEq] at hin
  obtain ⟨rfl, rfl⟩ := hin
  obtain ⟨o, ho, hmem⟩ := hall it (List.mem_of_getElem? (list_of_at hit))
  simp only [hc, ↓reduceIte, hq, beq_self_eq_true, Except.ok.injEq] at ho
  rw [Nat.add_sub_assoc hb]
  exact hmem _ ho.symm

/-- Where `types` accepts, every state a loop carries is a node that carries state. -/
theorem types_state {g : Graph} (h : types g = .ok ()) {i : ℕ} {t : Graph.Table}
    (ht : g.tables[i]? = some t) {e : ℕ} {L : Graph.Loop} (hL : t.loops[e]? = some L)
    {st : Graph.State} (hst : st ∈ L.states) {k : ℕ} (hk : k < t.nodes.length)
    (hkn : st.node = (base g i).nodes + k) : t.nodes[k].op = .state := by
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
  obtain ⟨⟨⟩, h3, -⟩ := bind_ok.mp hy
  rw [require_ok] at h3
  have hc : (t.loops.flatMap fun L => L.states.map (·.node)).contains
      ((base g i).nodes + k) = true := by
    rw [List.contains_iff_mem, List.mem_flatMap]
    exact ⟨L, List.mem_of_getElem? hL, List.mem_map.mpr ⟨st, hst, hkn⟩⟩
  rw [hc] at h3
  revert h3
  cases t.nodes[k].op <;> simp

/-- `types` accepted, a loop's checks: each state starts at a value of
its type, and each path passes it one, neither a node G's run writes
nothing to. -/
theorem types_loop {g : Graph} (h : types g = .ok ()) {i : ℕ} {t : Graph.Table}
    (ht : g.tables[i]? = some t) {e : ℕ} {L : Graph.Loop} (hL : t.loops[e]? = some L) :
    (∀ st ∈ L.states, ∃ node, (Context.of g).nodes[st.node]? = some node ∧
      readsAs (Context.of g) node.ty st.start = true ∧ valueless (Context.of g) st.start = false) ∧
    ∀ path ∈ L.paths, ∀ si (hsi : si < L.states.length) a, path.next[si]? = some a →
      ∃ node, (Context.of g).nodes[L.states[si].node]? = some node ∧
        readsAs (Context.of g) node.ty a = true ∧ valueless (Context.of g) a = false := by
  unfold types at h
  simp only at h
  obtain ⟨⟨⟩, -, h⟩ := bind_ok.mp h
  obtain ⟨⟨⟩, -, h⟩ := bind_ok.mp h
  obtain ⟨⟨⟩, hloop, -⟩ := bind_ok.mp h
  have hx := forIn_each (by yields) hloop (t, i) (List.mem_zipIdx_iff_getElem?.mpr ht)
  simp only at hx
  obtain ⟨⟨⟩, -, hx⟩ := bind_ok.mp hx
  obtain ⟨⟨⟩, -, hx⟩ := bind_ok.mp hx
  obtain ⟨⟨⟩, -, hx⟩ := bind_ok.mp hx
  obtain ⟨⟨⟩, -, hx⟩ := bind_ok.mp hx
  obtain ⟨⟨⟩, hloops, -⟩ := bind_ok.mp hx
  have hy := forIn_each (by yields) hloops (L, e) (List.mem_zipIdx_iff_getElem?.mpr hL)
  simp only at hy
  obtain ⟨⟨⟩, -, hy⟩ := bind_ok.mp hy
  obtain ⟨⟨⟩, -, hy⟩ := bind_ok.mp hy
  obtain ⟨⟨⟩, hstarts, hy⟩ := bind_ok.mp hy
  obtain ⟨⟨⟩, hpaths, -⟩ := bind_ok.mp hy
  have reads : ∀ (m : ℕ) (a : Graph.Arg),
      ((Option.map (fun s => readsAs (Context.of g) s a)
        (Option.map (·.ty) (Context.of g).nodes[m]?)).getD false &&
        !valueless (Context.of g) a) = true →
      ∃ node, (Context.of g).nodes[m]? = some node ∧
        readsAs (Context.of g) node.ty a = true ∧ valueless (Context.of g) a = false := by
    intro m a hra
    cases hn : (Context.of g).nodes[m]? with
    | none => simp [hn] at hra
    | some node =>
      simp only [hn, Option.map_some, Option.getD_some, Bool.and_eq_true,
        Bool.not_eq_true'] at hra
      exact ⟨node, rfl, hra.1, hra.2⟩
  refine ⟨fun st hst => ?_, fun path hp si hsi a ha => ?_⟩
  · have hz := forIn_each (by yields) hstarts st hst
    obtain ⟨⟨⟩, hreq, -⟩ := bind_ok.mp hz
    rw [require_ok] at hreq
    exact reads _ _ hreq
  · obtain ⟨q, hq⟩ := List.mem_iff_getElem?.mp hp
    have hz := forIn_each (by yields) hpaths (path, q) (List.mem_zipIdx_iff_getElem?.mpr hq)
    simp only at hz
    obtain ⟨⟨⟩, -, hz⟩ := bind_ok.mp hz
    obtain ⟨⟨⟩, hzip, -⟩ := bind_ok.mp hz
    have hmem : (L.states[si], a) ∈ L.states.zip path.next := by
      apply List.mem_of_getElem? (i := si)
      rw [List.getElem?_zip_eq_some]
      exact ⟨List.getElem?_eq_getElem hsi, ha⟩
    have hw := forIn_each (by yields) hzip _ hmem
    obtain ⟨⟨⟩, hreq, -⟩ := bind_ok.mp hw
    rw [require_ok] at hreq
    exact reads _ _ hreq

/-- `ordered` accepted: a loop's states start at nodes of its table
evaluated before it opens, and its paths pass values of nodes before
its last. -/
theorem ordered_values {index : ℕ} {table : Graph.Table} {base : Base}
    (h : ordered index table base = .ok ()) {e : ℕ} {L : Graph.Loop}
    (hL : table.loops[e]? = some L) :
    (∀ st ∈ L.states, ∀ m, st.start = .node m → base.nodes ≤ m ∧ m < L.nodes.1) ∧
    ∀ path ∈ L.paths, ∀ a ∈ path.next, ∀ m, a = .node m →
      base.nodes ≤ m ∧ m < L.nodes.1 + L.nodes.2 := by
  unfold ordered at h
  simp only at h
  obtain ⟨⟨⟩, -, h⟩ := bind_ok.mp h
  obtain ⟨⟨⟩, -, h⟩ := bind_ok.mp h
  obtain ⟨⟨⟩, -, h⟩ := bind_ok.mp h
  obtain ⟨⟨⟩, hloop, -⟩ := bind_ok.mp h
  have hx := forIn_each (by yields) hloop (L, e) (List.mem_zipIdx_iff_getElem?.mpr hL)
  simp only at hx
  obtain ⟨⟨⟩, -, hx⟩ := bind_ok.mp hx
  obtain ⟨⟨⟩, -, hx⟩ := bind_ok.mp hx
  obtain ⟨⟨⟩, -, hx⟩ := bind_ok.mp hx
  obtain ⟨⟨⟩, h4, hx⟩ := bind_ok.mp hx
  obtain ⟨⟨⟩, h5, -⟩ := bind_ok.mp hx
  rw [require_ok, List.all_eq_true] at h4 h5
  refine ⟨fun st hst m hm => ?_, fun path hp a ha m hm => ?_⟩
  · have := h4 st hst
    rw [hm] at this
    simpa using this
  · have := List.all_eq_true.mp (h5 path hp) a ha
    rw [hm] at this
    simpa using this

/-- `boundaries` accepted: every state live on its run's opening is
opened. -/
theorem boundaries_opened {env : Env} {cl : ClassLiveness} {t : Table}
    {o next : Certificate.Offsets} {declared : ℕ} {b : Certificate.Body} {opens : List ℕ}
    (h : boundaries env cl t o next declared b opens = .ok ()) :
    openedClasses env cl b opens = .ok () := by
  unfold boundaries at h
  simp only at h
  obtain ⟨⟨⟩, -, h⟩ := bind_ok.mp h
  obtain ⟨⟨⟩, hop, -⟩ := bind_ok.mp h
  exact hop

/-- The loop a state is carried by, found among the table's loops:
the one that scopes it, every state sitting in its own loop. -/
theorem loopOf_state {index : ℕ} {table : Graph.Table} {base : Base}
    (h : ordered index table base = .ok ()) {e : ℕ} {L : Graph.Loop}
    (hL : table.loops[e]? = some L) {st : Graph.State} (hst : st ∈ L.states) :
    table.loops.zipIdx.find? (fun (L, _) => L.states.any (·.node == st.node)) = some (L, e) := by
  have he : e < table.loops.length := (List.getElem?_eq_some_iff.mp hL).1
  have hscope := ordered_states h hL st hst
  rw [List.find?_eq_some_iff_getElem]
  refine ⟨by simp [List.any_eq_true]; exact ⟨st, hst, rfl⟩, e, by simpa using he, ?_, ?_⟩
  · simp [(List.getElem?_eq_some_iff.mp hL).2]
  · intro j hj
    simp only [List.getElem_zipIdx, Nat.zero_add, Bool.not_eq_true', List.any_eq_false,
      beq_iff_eq]
    intro x hx hxst
    have := ordered_states h (List.getElem?_eq_getElem (by omega)) x hx
    rw [hxst, hscope, Option.some.injEq] at this
    omega

/-- The value a path passes a state, found among the table's loops: the
one its own loop's path passes, every state sitting in its own loop. -/
theorem passed_state {index : ℕ} {table : Graph.Table} {base : Base}
    (h : ordered index table base = .ok ()) {e : ℕ} {L : Graph.Loop}
    (hL : table.loops[e]? = some L) (hnd : (L.states.map (·.node)).Nodup) {si : ℕ}
    (hsi : si < L.states.length) {q : ℕ} {path : Graph.Path} (hpath : L.paths[q]? = some path)
    {a : Graph.Arg} (ha : path.next[si]? = some a) :
    table.loops.findSome? (fun L' => do
        let si' ← L'.states.findIdx? (·.node == L.states[si].node)
        let path' ← L'.paths[q]?
        path'.next[si']?) = some a := by
  have he : e < table.loops.length := (List.getElem?_eq_some_iff.mp hL).1
  have hLe : table.loops[e] = L := (List.getElem?_eq_some_iff.mp hL).2
  have hscope := ordered_states h hL _ (List.getElem_mem hsi)
  rw [← List.take_append_drop e table.loops, List.findSome?_append,
    List.drop_eq_getElem_cons he, List.findSome?_cons, hLe]
  have hnone : (table.loops.take e).findSome? (fun L' => do
      let si' ← L'.states.findIdx? (·.node == L.states[si].node)
      let path' ← L'.paths[q]?
      path'.next[si']?) = none := by
    rw [List.findSome?_eq_none_iff]
    intro L' hL'
    obtain ⟨j, hj, hjL⟩ := List.getElem_of_mem hL'
    rw [List.length_take] at hj
    have hLj : table.loops[j]? = some L' := by
      rw [← hjL, List.getElem_take]
      exact List.getElem?_eq_getElem (by omega)
    cases hf : L'.states.findIdx? (·.node == L.states[si].node) with
    | none => simp
    | some s' =>
      exfalso
      obtain ⟨hs', hps, -⟩ := List.findIdx?_eq_some_iff_getElem.mp hf
      simp only [beq_iff_eq] at hps
      have := ordered_states h hLj _ (List.getElem_mem hs')
      rw [hps, hscope, Option.some.injEq] at this
      omega
  rw [hnone, Option.none_or, findIdx_state hnd hsi]
  simp [hpath, ha]

/-- A template of a seed group: the state's word against its start's
word, under the group's gate. -/
theorem seed_template {env : Env} {o : Certificate.Offsets} {faces : Array Faces}
    {entries : Array (Option Lowered)} {r : Certificate.Roots} {st : ℕ}
    (hk : r.kind = .seed) (hd : r.demand = .start st) {wants : List (List Poly)}
    (h : groupTemplates env o faces entries r = .ok wants) {w : List Poly} (hw : w ∈ wants) :
    ∃ start p0, env.table.loops.findSome? (fun L =>
        (L.states.find? (·.node == st)).map (·.start)) = some start ∧
      env.body.faces.find? (·.index == st) = some p0 ∧
      ∃ ws, argWord env faces start = .ok ws ∧ gatedBy env o r.gate
        [(placed o p0 (((env.table.nodes[st - env.base.nodes]?).map (·.ty)).getD (.int 0))
          false).wordOf + ws] = .ok w := by
  unfold groupTemplates at h
  simp only [hk, hd, Env.faceAt_eq, Env.nodes_getElem?] at h
  split at h
  · rename_i start hstart
    cases hfind : env.body.faces.find? (·.index == st) with
    | none =>
      simp only [hfind] at h
      cases h
    | some p0 =>
      simp only [hfind, pure, Except.pure, bind, Except.bind] at h
      refine ⟨start, p0, hstart, rfl, ?_⟩
      split at h
      · cases h
      · rename_i ws hws
        split at h
        · cases h
        · rename_i x hx
          simp only [Except.ok.injEq] at h
          subst h
          rw [List.mem_singleton] at hw
          subst hw
          exact ⟨ws, hws, hx⟩
  · cases h

/-- A seed group is needed on the opening row of each run of its
state's loop. -/
theorem needed_seed {env : Env} {r : Certificate.Roots} (hk : r.kind = .seed) {st : ℕ}
    (hd : r.demand = .start st) {e : ℕ} {L : Graph.Loop}
    (hfirst : env.table.loops.zipIdx.find? (fun (L, _) => L.states.any (·.node == st)) =
      some (L, e)) {p : ℕ} {it : Iteration} (hit : env.frames.at (some e) p = some it)
    (hc : it.counter L = 0) {rows : List ℕ} (hn : needed env env.body r = .ok rows) :
    it.row ∈ rows := by
  obtain ⟨scope, at_, hin, hall⟩ := needed_mem hn
  unfold neededIn at hin
  simp only [hk, hd, hfirst, pure, Except.pure, bind, Except.bind, Except.ok.injEq,
    Prod.mk.injEq] at hin
  obtain ⟨rfl, rfl⟩ := hin
  obtain ⟨o, ho, hmem⟩ := hall it (List.mem_of_getElem? (list_of_at hit))
  simp only [hc, beq_self_eq_true, ↓reduceIte, Except.ok.injEq] at ho
  simpa using hmem _ ho.symm

/-- The start a seed template finds for a state, among the table's
loops: its own, every state sitting in its own loop. -/
theorem started_state {index : ℕ} {table : Graph.Table} {base : Base}
    (h : ordered index table base = .ok ()) {e : ℕ} {L : Graph.Loop}
    (hL : table.loops[e]? = some L) (hnd : (L.states.map (·.node)).Nodup) {si : ℕ}
    (hsi : si < L.states.length) :
    table.loops.findSome? (fun L' =>
        (L'.states.find? (·.node == L.states[si].node)).map (·.start)) =
      some L.states[si].start := by
  have he : e < table.loops.length := (List.getElem?_eq_some_iff.mp hL).1
  have hLe : table.loops[e] = L := (List.getElem?_eq_some_iff.mp hL).2
  have hscope := ordered_states h hL _ (List.getElem_mem hsi)
  rw [← List.take_append_drop e table.loops, List.findSome?_append,
    List.drop_eq_getElem_cons he, List.findSome?_cons, hLe]
  have hnone : (table.loops.take e).findSome? (fun L' =>
      (L'.states.find? (·.node == L.states[si].node)).map (·.start)) = none := by
    rw [List.findSome?_eq_none_iff]
    intro L' hL'
    obtain ⟨j, hj, hjL⟩ := List.getElem_of_mem hL'
    rw [List.length_take] at hj
    have hLj : table.loops[j]? = some L' := by
      rw [← hjL, List.getElem_take]
      exact List.getElem?_eq_getElem (by omega)
    cases hf : L'.states.find? (·.node == L.states[si].node) with
    | none => simp
    | some s' =>
      exfalso
      have hs' := List.mem_of_find?_eq_some hf
      have hps := List.find?_some hf
      simp only [beq_iff_eq] at hps
      have := ordered_states h hLj _ hs'
      rw [hps, hscope, Option.some.injEq] at this
      omega
  rw [hnone, Option.none_or]
  have hfst : L.states.find? (·.node == L.states[si].node) = some L.states[si] := by
    rw [List.find?_eq_some_iff_getElem]
    refine ⟨by simp, si, hsi, rfl, fun j hj => ?_⟩
    simp only [Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq]
    intro hj'
    have heq : (L.states.map (·.node))[j]'(by simp; omega) =
        (L.states.map (·.node))[si]'(by simpa using hsi) := by
      simp [hj']
    have := (List.Nodup.getElem_inj_iff hnd).mp heq
    omega
  rw [hfst]
  rfl

/-- Where `openedClasses` accepts, every state sits on its loop's first row. -/
theorem openedClasses_row {env : Env} {cl : ClassLiveness} {b : Certificate.Body}
    {opens : List ℕ} (h : openedClasses env cl b opens = .ok ()) {e : ℕ} {L : Graph.Loop}
    (hL : env.table.loops[e]? = some L) {st : Graph.State} (hst : st ∈ L.states) :
    env.row (st.node - env.base.nodes) = 0 := by
  unfold openedClasses at h
  simp only at h
  obtain ⟨⟨⟩, h, -⟩ := bind_ok.mp h
  have hx := forIn_each (by yields) h (L, e) (List.mem_zipIdx_iff_getElem?.mpr hL)
  obtain ⟨⟨⟩, hx, -⟩ := bind_ok.mp hx
  have hy := forIn_each (by yields) hx st hst
  obtain ⟨⟨⟩, hreq, -⟩ := bind_ok.mp hy
  rw [require_ok, beq_iff_eq] at hreq
  exact hreq

/-- Where `openedClasses` accepts, a state live by classes on its run's opening is opened by
its seed root, by a literal at the main table's top, or by its `:pair` table's response. -/
theorem openedClasses_open {env : Env} {fixed : List FixedRead}
    (hp : passClasses env.cx env.index env.table env.base env.body fixed cutBound = .ok env.lcs)
    (hlen : env.body.loops.length = env.table.loops.length) {cl : ClassLiveness}
    {b : Certificate.Body} {opens : List ℕ} (h : openedClasses env cl b opens = .ok ())
    {e : ℕ} {L : Graph.Loop} (hL : env.table.loops[e]? = some L) {st : Graph.State}
    (hst : st ∈ L.states) (hsc : (env.scopes[st.node - env.base.nodes]?).getD none = some e)
    {p : ℕ} {it : Iteration} (hit : env.frames.at (some e) p = some it)
    (hc : it.counter L = 0) (hlive : cl.Live env (st.node - env.base.nodes) p) :
    (b.roots.any fun r => r.kind == .seed && r.demand == .start st.node) = true ∨
      (env.index = 0 ∧ L.parent = none ∧ ∃ c, st.start = .const c) ∨ st.node ∈ opens := by
  obtain ⟨c, D, y, hD, hy, hyD, hkc⟩ := hlive
  rw [hsc] at hD hy
  have hsize := (passClasses_at hp hlen).1
  have hel : e < env.table.loops.length := (List.getElem?_eq_some_iff.mp hL).1
  have hl : e < env.lcs.size := by omega
  have hLe : env.table.loops[e] = L :=
    Option.some.inj ((List.getElem?_eq_getElem hel).symm.trans hL)
  rw [at_eq, hy, Option.map_some, Option.some.injEq] at hit
  subst hit
  have hDf : D ∈ frameBoxes env.lcs (some e) := List.mem_of_getElem? hD
  have hcnt : (passFrame env.lcs env.table.loops.length (some e) y).counter L =
      y.getD (D.length - 1) 0 := by
    rw [← hLe]
    exact pass_counter hp hlen hl hel hDf hyD
  rw [hc] at hcnt
  have hyl : y.length = D.length := length_of_points hyD
  have hylen := passList_length hp hlen hy
  have hdpos := dims_pos hp hlen hl
  simp only [Option.bind_some, Array.getElem?_eq_getElem hl, Option.map_some,
    Option.getD_some] at hylen
  have hne : D ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hyne : y ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hDsplit : D = D.dropLast ++ [D.getLast hne] := (List.dropLast_append_getLast hne).symm
  have hysplit : y = y.dropLast ++ [y.getLast hyne] := (List.dropLast_append_getLast hyne).symm
  have hwj := mem_points_snoc.mp (by rw [← hysplit, ← hDsplit]; exact hyD)
  have hlast0 : y.getLast hyne = 0 := by
    rw [List.getLast_eq_getElem, hcnt, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by omega)]
    simp only [Option.getD_some]
    congr 1
    omega
  have hc0 : (D.getLast hne).contains 0 = true := by
    rw [contains_iff_mem, ← hlast0]
    exact hwj.2
  unfold openedClasses at h
  simp only at h
  obtain ⟨⟨⟩, h, -⟩ := bind_ok.mp h
  have hx := forIn_each (by yields) h (L, e) (List.mem_zipIdx_iff_getElem?.mpr hL)
  obtain ⟨⟨⟩, hx, -⟩ := bind_ok.mp hx
  have hy' := forIn_each (by yields) hx st hst
  obtain ⟨⟨⟩, -, hy'⟩ := bind_ok.mp hy'
  have hany : ((frameBoxes env.lcs (some e)).zipIdx.any fun (D, c) =>
      isLive cl.live (st.node - env.base.nodes) c &&
        (D.getLast?.map (·.contains 0)).getD false) = true := by
    rw [List.any_eq_true]
    refine ⟨(D, c), List.mem_zipIdx_iff_getElem?.mpr hD, ?_⟩
    simp [hkc, List.getLast?_eq_some_getLast hne, hc0]
  simp only [hany, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hy'
  obtain ⟨⟨⟩, hreq, -⟩ := bind_ok.mp hy'
  rw [require_ok] at hreq
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at hreq
  rcases hreq with (hs | ⟨⟨h0, hp'⟩, hcst⟩) | ho
  · exact .inl hs
  · refine .inr (.inl ⟨h0, by simpa using hp', ?_⟩)
    cases hs : st.start with
    | const c => exact ⟨c, rfl⟩
    | node m => rw [hs] at hcst; cases hcst
  · exact .inr (.inr ho)

/-- `boundaries` accepted on a trace whose boundaries hold: each cell
of a literal start holds its part of the start's value. -/
theorem literals_held {env : Env} {cl : ClassLiveness} {t : Table} {o next : Certificate.Offsets}
    {declared : ℕ} {b : Certificate.Body} {opens : List ℕ} {P : ℕ → ℕ → GF256} {nv : ℕ}
    {pub : List GF256} (ht : t.Holds P nv pub)
    (h : boundaries env cl t o next declared b opens = .ok ()) :
    ∃ cells, literals env b = .ok cells ∧ ∀ c r val, (c, r, val) ∈ cells →
      t.virtualTrace P (o.columns + c) r = Coords.ofNat val := by
  unfold boundaries at h
  simp only at h
  obtain ⟨⟨⟩, -, h⟩ := bind_ok.mp h
  obtain ⟨⟨⟩, -, h⟩ := bind_ok.mp h
  have hperm : ∃ cells, literals env b = .ok cells ∧
      ((List.filterMap (fun bc : BoundaryConstraint => match bc.target with
          | .constant v => some (bc.col, bc.row, Coords.toNat v)
          | .publicInput _ => none)
          ((t.boundaries.drop o.boundaries).take (next.boundaries - o.boundaries))).isPerm
        (cells.map fun x => (o.columns + x.1, x.2.1, x.2.2))) = true := by
    split at h
    · obtain ⟨⟨⟩, -, h⟩ := bind_ok.mp h
      obtain ⟨cells, hcells, h⟩ := bind_ok.mp h
      refine ⟨cells, hcells, ?_⟩
      split at h
      · obtain ⟨⟨⟩, -, h⟩ := bind_ok.mp h
        obtain ⟨sl, -, h⟩ := bind_ok.mp h
        obtain ⟨slot, -, h⟩ := bind_ok.mp h
        obtain ⟨⟨⟩, -, h⟩ := bind_ok.mp h
        obtain ⟨⟨⟩, hp, -⟩ := bind_ok.mp h
        exact require_ok.mp hp
      · obtain ⟨slot, -, h⟩ := bind_ok.mp h
        obtain ⟨⟨⟩, -, h⟩ := bind_ok.mp h
        obtain ⟨⟨⟩, hp, -⟩ := bind_ok.mp h
        exact require_ok.mp hp
    · obtain ⟨cells, hcells, h⟩ := bind_ok.mp h
      refine ⟨cells, hcells, ?_⟩
      split at h
      · obtain ⟨⟨⟩, -, h⟩ := bind_ok.mp h
        obtain ⟨sl, -, h⟩ := bind_ok.mp h
        obtain ⟨slot, -, h⟩ := bind_ok.mp h
        obtain ⟨⟨⟩, -, h⟩ := bind_ok.mp h
        obtain ⟨⟨⟩, hp, -⟩ := bind_ok.mp h
        exact require_ok.mp hp
      · obtain ⟨slot, -, h⟩ := bind_ok.mp h
        obtain ⟨⟨⟩, -, h⟩ := bind_ok.mp h
        obtain ⟨⟨⟩, hp, -⟩ := bind_ok.mp h
        exact require_ok.mp hp
  obtain ⟨cells, hcells, hperm⟩ := hperm
  refine ⟨cells, hcells, fun c r val hmem => ?_⟩
  rw [List.isPerm_iff] at hperm
  have hlit : (o.columns + c, r, val) ∈ cells.map fun (c, r, v) => (o.columns + c, r, v) :=
    List.mem_map.mpr ⟨(c, r, val), hmem, rfl⟩
  obtain ⟨bc, hbc, hbm⟩ := List.mem_filterMap.mp (hperm.mem_iff.mpr hlit)
  have hbt : bc ∈ t.boundaries := List.mem_of_mem_drop (List.mem_of_mem_take hbc)
  obtain ⟨-, -, hres⟩ := List.forall_iff_forall_mem.mp ht.2.2.1 bc hbt
  cases htg : bc.target with
  | publicInput i => rw [htg] at hbm; cases hbm
  | constant x =>
    rw [htg] at hbm hres
    simp only [Option.some.injEq, Prod.mk.injEq] at hbm
    obtain ⟨hcol, hrow, hval⟩ := hbm
    simp only [BoundaryTarget.resolve, Option.some.injEq] at hres
    rw [← hcol, ← hrow, ← hres, ← hval, Coords.ofNat_toNat]

/-- `literals` accepted: a state at the main table's top that starts
at a constant and no seed root opens lists, on its run's opening row,
its face's cells, each with its part of the value G's run starts it
at. -/
theorem literals_state {env : Env} {b : Certificate.Body} {cells : List (ℕ × ℕ × ℕ)}
    (h : literals env b = .ok cells) (h0 : env.index = 0) {e : ℕ} {L : Graph.Loop}
    (hL : env.table.loops[e]? = some L) (hp : L.parent = none) {first : Iteration}
    (hfirst : ∀ o, env.frameOf e 0 = .ok o → o = some first)
    {st : Graph.State} (hst : st ∈ L.states) {c : ℕ} (hc : st.start = .const c)
    (hseed : (b.roots.any fun r => r.kind == .seed && r.demand == .start st.node) = false) :
    ∃ ty v p, (⟨env.table, env.base.nodes, env.base.loops⟩ : Graph.Placed).ty st.node = some ty ∧
      constAs env ty c = some v ∧ faceOf env (st.node - env.base.nodes) = some p ∧
      ∀ x ∈ (match p.word with
        | some w => (List.range (limbs ty)).map fun k =>
            (w + k, first.row, limbOf ty v.number k)
        | none => (List.range p.count).map fun k =>
            (p.first + k, first.row, if v.number.testBit k then 1 else 0)), x ∈ cells := by
  unfold literals at h
  simp only [h0, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at h
  obtain ⟨out, hfor, hout⟩ := bind_ok.mp h
  simp only [pure, Except.pure, Except.ok.injEq] at hout
  subst hout
  have hmem : (L, e) ∈ env.table.loops.zipIdx := List.mem_zipIdx_iff_getElem?.mpr hL
  obtain ⟨s0, r0, hran⟩ := forIn_ran (by yields) hfor hmem
  simp only [hp, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at hran
  obtain ⟨o, hfo, hran⟩ := bind_ok.mp hran
  obtain rfl := hfirst o hfo
  simp only at hran
  obtain ⟨inner, hin, -⟩ := bind_ok.mp hran
  obtain ⟨s1, r1, hran1⟩ := forIn_ran (by yields) hin hst
  simp only [hc, hseed, Bool.false_eq_true, ↓reduceIte] at hran1
  cases hty : (⟨env.table, env.base.nodes, env.base.loops⟩ : Graph.Placed).ty st.node with
  | none =>
    simp only [hty] at hran1
    simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hran1
  | some ty =>
    simp only [hty] at hran1
    cases hv : constAs env ty c with
    | none =>
      simp only [hv] at hran1
      simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hran1
    | some v =>
      cases hpf : faceOf env (st.node - env.base.nodes) with
      | none =>
        simp only [hv, hpf] at hran1
        simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hran1
      | some p =>
        refine ⟨ty, v, p, rfl, hv, rfl, fun x hx => ?_⟩
        refine forIn_adds (fun a s r hr => ?_) (a := (L, e)) (fun s r hr => ?_) _ [] out hmem hfor
        · split at hr
          · simp only [pure, Except.pure, Except.ok.injEq] at hr
            exact ⟨_, hr.symm, fun y hy => hy⟩
          · obtain ⟨o, -, hr⟩ := bind_ok.mp hr
            split at hr
            · obtain ⟨inner', hin', hr⟩ := bind_ok.mp hr
              simp only [pure, Except.pure, Except.ok.injEq] at hr
              exact ⟨_, hr.symm, forIn_keeps (fun a s r hr => by
                repeat' split at hr
                all_goals simp only [pure, Except.pure, Except.ok.injEq, throw, throwThe,
                  MonadExceptOf.throw, bind, Except.bind, reduceCtorEq] at hr
                all_goals exact ⟨_, hr.symm, fun y hy => by simp [hy]⟩) _ s inner' hin'⟩
            · simp only [pure, Except.pure, Except.ok.injEq] at hr
              exact ⟨_, hr.symm, fun y hy => hy⟩
        · simp only [hp, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at hr
          obtain ⟨o', hfo', hr⟩ := bind_ok.mp hr
          obtain rfl := hfirst o' hfo'
          simp only at hr
          obtain ⟨inner', hin', hr⟩ := bind_ok.mp hr
          simp only [pure, Except.pure, Except.ok.injEq] at hr
          refine ⟨_, hr.symm, ?_⟩
          refine forIn_adds (fun a s r hr => by
              repeat' split at hr
              all_goals simp only [pure, Except.pure, Except.ok.injEq, throw, throwThe,
                MonadExceptOf.throw, bind, Except.bind, reduceCtorEq] at hr
              all_goals exact ⟨_, hr.symm, fun y hy => by simp [hy]⟩)
            (a := st) (fun s r hr => ?_) _ s inner' hst hin'
          simp only [hc, hseed, Bool.false_eq_true, ↓reduceIte, hty, hv, hpf, pure,
            Except.pure, Except.ok.injEq] at hr
          exact ⟨_, hr.symm, List.mem_append_right _ hx⟩

/-- Every node `inputsBySlot` lists is an input of the table. -/
theorem inputsBySlot_input {table : Graph.Table} {first m : ℕ}
    (h : m ∈ inputsBySlot table first) :
    ∃ slot, first ≤ m ∧ (table.nodes[m - first]?).map (·.op) = some (.input slot) := by
  unfold inputsBySlot at h
  obtain ⟨⟨slot, m'⟩, hp, rfl⟩ := List.mem_map.mp h
  rw [List.mem_mergeSort] at hp
  obtain ⟨⟨node, k⟩, hk, hf⟩ := List.mem_filterMap.mp hp
  have hnk : table.nodes[k]? = some node := List.mem_zipIdx_iff_getElem?.mp hk
  cases hop : node.op with
  | input s =>
    simp only [hop, Option.some.injEq, Prod.mk.injEq] at hf
    obtain ⟨rfl, rfl⟩ := hf
    exact ⟨s, Nat.le_add_right _ _, by rw [Nat.add_sub_cancel_left, hnk, Option.map_some, hop]⟩
  | _ => simp [hop] at hf

/-- `pairOpened` accepted: each state the response opens belongs to a
table function and to a loop at its top, and starts at an input C
commits nowhere or a seed root ties to it. -/
theorem pairOpened_start {env : Env} {opens : List ℕ} (h : pairOpened env = .ok opens)
    {m : ℕ} (hm : m ∈ opens) :
    env.index ≠ 0 ∧ ∃ L ∈ env.table.loops, L.parent = none ∧ ∃ st ∈ L.states, st.node = m ∧
      ∃ a slot, st.start = .node a ∧ env.base.nodes ≤ a ∧
        (env.table.nodes[a - env.base.nodes]?).map (·.op) = some (.input slot) ∧
        (faceOf env (a - env.base.nodes) = none ∨
          env.body.roots.any (fun r => r.kind == .seed && r.demand == .start m) = true) := by
  have hnil : ¬ (pure [] : Except Refusal (List ℕ)) = .ok opens := by
    intro h'
    simp only [pure, Except.pure, Except.ok.injEq] at h'
    subst h'
    cases hm
  unfold pairOpened at h
  cases hproto : env.table.protocol with
  | args => simp [hproto] at h; exact absurd h hnil
  | pair =>
    by_cases h0 : env.index = 0
    · simp [hproto, h0] at h
      exact absurd h hnil
    simp only [hproto, h0, beq_iff_eq, Bool.not_true, Bool.or_false, ↓reduceIte] at h
    obtain ⟨⟨⟩, -, h⟩ := bind_ok.mp h
    obtain ⟨res, hfor, h⟩ := bind_ok.mp h
    simp only [pure, Except.pure, Except.ok.injEq] at h
    subst h
    obtain ⟨⟨a, input⟩, hmem, s, s', hf, hns, hms⟩ :=
      forIn_added (mem := fun x (s : Option ℕ × List ℕ) => x ∈ s.2) (by yields) hfor hm
        (by simp)
    refine ⟨h0, ?_⟩
    simp only at hf hns hms
    split at hf
    · rename_i m'
      split at hf
      · rename_i L l hfind
        obtain ⟨⟨⟩, hreq1, hf⟩ := bind_ok.mp hf
        obtain ⟨⟨⟩, hreq2, hf⟩ := bind_ok.mp hf
        obtain ⟨⟨⟩, hreq3, hf⟩ := bind_ok.mp hf
        simp only [pure, Except.pure, Except.ok.injEq, ForInStep.yield.injEq] at hf
        subst hf
        simp only [List.mem_append, List.mem_singleton] at hms
        obtain rfl : m = m' := hms.resolve_left hns
        have hLl := List.mem_zipIdx_iff_getElem?.mp (List.mem_of_find?_eq_some hfind)
        rw [require_ok, Bool.and_eq_true, Option.isNone_iff_eq_none] at hreq1
        rw [require_ok, List.any_eq_true] at hreq2
        obtain ⟨st, hst, hall⟩ := hreq2
        simp only [Bool.and_eq_true, beq_iff_eq] at hall
        obtain ⟨⟨⟨hnode, hin⟩, -⟩, -⟩ := hall
        have hinput : input ∈ inputsBySlot env.table env.base.nodes := (List.of_mem_zip hmem).2
        obtain ⟨slot, hle, hop⟩ := inputsBySlot_input hinput
        rw [require_ok, Bool.or_eq_true, Option.isNone_iff_eq_none] at hreq3
        refine ⟨L, List.mem_of_getElem? hLl, hreq1.1, st, hst, hnode, input, slot, ?_, hle, hop,
          hreq3⟩
        cases hs : st.start with
        | node i =>
          rw [hs] at hin
          simp only [isNode, beq_iff_eq] at hin
          rw [hin]
        | const c => rw [hs] at hin; cases hin
      · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hf
    · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hf

namespace Held

variable {H : Held}

/-- The values the paths pass the loops' states, on a held seat: each
state live in the next iteration takes the value its path passes,
good on its row there. -/
theorem passStep (hf : H.Facts) {g : Graph} {pl : Graph.Placed}
    {tape : List (Option Graph.Value)} (wf : (H.sim g pl tape).WF) :
    (H.sim g pl tape).PassStep := by
  intro e L p it path hL hit hc hpath r ha si h1 h2 hlive
  have hL' : H.env.table.loops[e]? = some L := hL
  have he : e < H.env.table.loops.length := (List.getElem?_eq_some_iff.mp hL').1
  have hLe : H.env.table.loops[e] = L := (List.getElem?_eq_some_iff.mp hL').2
  have hgr : H.env.cx.graph = g := wf.graph
  have hcs : H.env.cx.consts = g.consts.toArray := by rw [consts_of hf, hgr]
  have hnd : (L.states.map (·.node)).Nodup := wf.statesNodup e L hL'
  have hstmem : L.states[si] ∈ L.states := List.getElem_mem h1
  have hrng : L.nodes.1 ≤ L.states[si].node ∧ L.states[si].node < L.nodes.1 + L.nodes.2 :=
    wf.statesRange e L hL' _ hstmem
  have hin : H.env.base.nodes ≤ L.nodes.1 ∧
      L.nodes.1 + L.nodes.2 ≤ H.env.base.nodes + H.env.table.nodes.length :=
    wf.loopsIn e L hL'
  have hiters : iterations H.env.cx H.env.index H.env.table H.env.base H.env.body =
      .ok H.env.frames := wf.iters
  have hloopsLen : H.env.body.loops.length = H.env.table.loops.length := wf.loopsLen
  have hit0 : H.env.frames.at (some e) p = some it := hit
  obtain ⟨k, hstk⟩ : ∃ k, L.states[si].node = H.env.base.nodes + k :=
    ⟨L.states[si].node - H.env.base.nodes, by omega⟩
  have hk : k < H.env.table.nodes.length := by omega
  have hkk : L.states[si].node - H.env.base.nodes = k := by omega
  have hop : H.env.table.nodes[k].op = .state :=
    types_state hf.typesOk hf.tableAt hL' hstmem hk (by rw [← hf.baseOf]; exact hstk)
  have hsc : (H.env.scopes[k]?).getD none = some e := by
    have h1' : (H.env.scopes[k]?).getD none = Check.scope H.env.table (H.env.base.nodes + k) :=
      wf.scopes k hk
    rw [h1', ← hstk]
    exact ordered_states hf.orderedOk hL' _ hstmem
  obtain ⟨it', hit', hrow', hpar', hcnt'⟩ := at_next hiters hloopsLen he hit0
    (by rw [hLe]; exact hc)
  rw [hLe] at hcnt'
  have hpath' : Graph.firstPath H.env.cx.graph it.inside L.paths = some path := by
    rw [hgr]
    exact hpath
  obtain ⟨q, hq, hpq⟩ := firstPath_index hpath'
  obtain ⟨a, ha'⟩ : ∃ a, path.next[si]? = some a := ⟨_, List.getElem?_eq_getElem h2⟩
  obtain ⟨_, -, -, -, hreadsOf⟩ := closed hf
  have hlive' : H.cl.Live H.env k (p + 1) := by
    have h' : H.cl.Live H.env (L.states[si].node - H.env.base.nodes) (p + 1) := hlive
    rwa [hkk] at h'
  obtain ⟨rs, hrs, hall⟩ := hreadsOf k (p + 1) hlive'
  have hrs' := stepReads_state hk hop hsc hL' h1 hstk hnd hit' hit0 (by omega) hq hpq ha' hrs
  subst hrs'
  obtain ⟨t, ht, hrecs⟩ := hall _ List.mem_cons_self
  have hbl : e < H.env.body.loops.length := by omega
  have hblock : 0 < (H.env.body.loops[e]'hbl).block := hf.blocks _ (List.getElem_mem hbl)
  have hblk : ((H.env.body.loops[e]?).map (·.block)).getD 1 = (H.env.body.loops[e]'hbl).block := by
    simp [List.getElem?_eq_getElem hbl]
  rw [hblk] at ht hrecs
  have hcn : H.env.cx.nodes[L.states[si].node]? = some H.env.table.nodes[k] := by
    have := context_nodes hf.tableAt hk
    rwa [← hf.context, ← hf.baseOf, ← hstk] at this
  obtain ⟨-, hpass⟩ := types_loop hf.typesOk hf.tableAt hL'
  obtain ⟨node, hnode, hra, -⟩ := hpass path (List.mem_of_getElem? hpq) si h1 a ha'
  rw [← hf.context] at hnode hra
  rw [hcn, Option.some.injEq] at hnode
  subst hnode
  obtain ⟨v, hargv, hfitv, hscv, hreadv⟩ : ∃ v,
      Graph.argOf g.consts pl r H.env.table.nodes[k].ty a = some v ∧ Fits v ∧
      v.scalar = H.env.table.nodes[k].ty ∧
      ∀ m, a = .node m → ∃ km pm, km = m - H.env.base.nodes ∧ H.env.base.nodes ≤ m ∧
        km < H.env.table.nodes.length ∧ r.value pl m = some v ∧
        H.cl.Live H.env km pm ∧
        H.cl.Reads H.env km pm (it.row + (H.env.body.loops[e]'hbl).block - 1) ∧
        Hold (H.view (H.blk * H.h.block + (it.row + (H.env.body.loops[e]'hbl).block - 1)))
          (H.faces.getD km default) v := by
    cases a with
    | node m =>
      obtain ⟨km, pm, rfl⟩ := target_some rfl ht
      obtain ⟨mm, hmm, hkm, hlo, hhi, hloc, -⟩ := target_spec ht
      cases hmm
      obtain ⟨hlivem, hrecm⟩ := hrecs km pm rfl
      have hmL := (ordered_values hf.orderedOk hL').2 path (List.mem_of_getElem? hpq)
        (.node m) (List.mem_of_getElem? ha') m rfl
      have hkn : km < L.nodes.1 + L.nodes.2 - H.env.base.nodes := by omega
      obtain ⟨v, hv, hs, hgood⟩ := ha km hkn pm hloc hlivem
      have hv2 : r.value pl (H.env.base.nodes + km) = some v := hv
      have hbm : H.env.base.nodes + km = m := by omega
      obtain ⟨v', hv', -, -, hhold⟩ := read_hold hf.trace hf.shapes hf.fit hf.pass hf.facesOk
        (copied hf) hf.rootsOk hf.inc hf.range hf.count hf.placedSome hf.inside (fixed_hold hf)
        (agrees_reads ha) rfl rfl ht hkn hlivem hrecm
      rw [hv2, Option.some.injEq] at hv'
      subst hv'
      rw [hbm] at hv2
      have hkml : km < H.env.table.nodes.length := by omega
      have hty : v.scalar = H.env.table.nodes[k].ty := by
        have hcm := context_nodes hf.tableAt hkml
        rw [← hf.context, ← hf.baseOf, hbm] at hcm
        simp only [readsAs, hcm, Option.map_some, Option.getD_some, beq_iff_eq] at hra
        have hs' : v.scalar = H.env.table.nodes[km].ty := by
          rw [hs]
          simp [Sim.ty, sim, List.getElem?_eq_getElem hkml]
        rw [hs', hra]
      refine ⟨v, by simp [Graph.argOf, Graph.operand, hv2, Graph.Operand.typed, hty],
        hgood.1, hty, fun m' hm' => ?_⟩
      cases hm'
      exact ⟨km, pm, hkm, hlo, hkml, hv2, hlivem, hrecm, hhold⟩
    | const c =>
      obtain ⟨v, hv⟩ := readsAs_argOf (pl := pl) (r := r) hcs (fun m v hm => by cases hm) hra
        (fun m hm => by cases hm)
      obtain ⟨o, -, ho⟩ := argOf_operand hv
      exact ⟨v, hv, argOf_fits (hf.arith _ (List.getElem_mem hk)) (fun m u hm => by cases hm) hv,
        typed_scalar ho, fun m hm => by cases hm⟩
  have hnext : path.next[si] = a := Option.some.inj ((List.getElem?_eq_getElem h2).symm.trans ha')
  have hpty : pl.ty L.states[si].node = some H.env.table.nodes[k].ty := by
    have hpn : pl.node = H.env.base.nodes := wf.node
    have hpt : pl.table = H.env.table := wf.table
    simp only [Graph.Placed.ty, hpn, hpt, hstk, Nat.le_add_right, ↓reduceIte,
      Nat.add_sub_cancel_left, List.getElem?_eq_getElem hk, Option.map_some]
  refine ⟨v, ?_, ?_⟩
  · show (pl.ty L.states[si].node >>= fun ty => Graph.argOf g.consts pl r ty path.next[si]) =
      some v
    rw [hpty, hnext]
    exact hargv
  show H.good tape (L.states[si].node - H.env.base.nodes) (p + 1) v
  rw [hkk]
  refine ⟨hfitv, ?_, fun c _ h => by simp [List.getElem?_eq_getElem hk, hop] at h,
    fun slot h => by simp [List.getElem?_eq_getElem hk, hop] at h,
    fun _ _ _ h => by simp [List.getElem?_eq_getElem hk, hop] at h,
    fun _ _ _ _ hna => absurd (asserted_prim (List.getElem?_eq_getElem hk) hna) (by simp [hop]),
    fun _ _ _ _ h => by simp [List.getElem?_eq_getElem hk, hop] at h⟩
  obtain ⟨-, hgroups, hdem⟩ := rooted hf
  obtain ⟨grp, hgrp, hgk, hgd⟩ := demandedClasses_transition hf.context hf.classesOk hloopsLen
    (congrArg Env.classIndex hf.envOf) hdem hL' hit0 hc hq hstmem (by rw [hkk]; exact hsc)
    (by rw [hkk]; exact hlive')
  obtain ⟨wants, htpl, w, hw, -, hvan⟩ := hgroups grp hgrp fun m hke _ => by
    rw [hgk] at hke
    cases hke
  obtain ⟨next, p0, hnx, hfind, halt⟩ := transition_template hgk hgd htpl hw
  have hna : next = a := by
    have := passed_state hf.orderedOk hL' hnd h1 hpq ha'
    rw [hnx] at this
    exact Option.some.inj this
  subst hna
  have hp0 : p0 ∈ H.env.body.faces := List.mem_of_find?_eq_some hfind
  have hp0i : p0.index = H.env.base.nodes + k := by
    have := List.find?_some hfind
    simp only [beq_iff_eq] at this
    rw [this, hstk]
  have hfaces : H.faces.getD k default = (placed H.o p0 H.env.table.nodes[k].ty false).through
      (Arena.of H.t.ast rootCap tableBudget symbolTerms) := by
    rw [faces_kept hf.pass hk (.inr (.inr (.inr (.inl hop))))]
    simp [ownFaces, ← hstk, hfind]
  rw [hfaces, view_through]
  have hty0 : ((H.env.table.nodes[L.states[si].node - H.env.base.nodes]?).map (·.ty)).getD
      (.int 0) = H.env.table.nodes[k].ty := by
    simp [hkk, List.getElem?_eq_getElem hk]
  rw [hty0] at halt
  obtain ⟨rows, hrows, hnext1⟩ := hf.gatedOk.transitions grp hgrp hgk
  have hb : 0 < ((H.env.body.loops[e]?).map (·.block)).getD 1 := by
    rw [hblk]
    exact hf.blocks _ (List.getElem_mem hbl)
  have hR0 := needed_transition hgk hgd (loopOf_state hf.orderedOk hL' hstmem) hit0 hc hq hb hrows
  rw [hblk] at hR0
  have hR0b := hnext1 _ hR0
  have hR1 : H.blk * H.h.block + (it.row + (H.env.body.loops[e]'hbl).block - 1) + 1 <
      2 ^ H.nv := by
    have hmul := Nat.mul_le_mul_right H.h.block (show H.blk + 1 ≤ H.h.blocks from hf.inside)
    rw [Nat.add_mul, Nat.one_mul] at hmul
    have := hf.fit
    omega
  have hrowk : H.row k (p + 1) =
      H.blk * H.h.block + (it.row + (H.env.body.loops[e]'hbl).block - 1) + 1 := by
    obtain ⟨_, _, _, -, hbd⟩ := hf.boundariesOk
    have h0 := openedClasses_row (boundaries_opened hbd) hL' hstmem
    rw [hkk] at h0
    simp only [Held.row, hsc, Env.frameRow, hit', Option.map_some, Option.getD_some, h0, hrow']
    omega
  rw [hrowk]
  have hon : ∀ s c, grp.gate = .bit s → Check.control H.env H.o s = .ok c →
      eval (H.view (H.blk * H.h.block + (it.row + (H.env.body.loops[e]'hbl).block - 1))) c ≠ 0 := by
    intro s c hs' hc'
    rw [(gate_on hf hgrp (by rw [hgk]; decide) hs' (fun rows' hrows' => by
      have := needed_transition hgk hgd (loopOf_state hf.orderedOk hL' hstmem) hit0 hc hq hb hrows'
      rwa [hblk] at this) hc').1]
    exact one_ne_zero
  obtain ⟨val, hvs, hvf, hvh⟩ := hf.placedSome p0 hp0 H.env.table.nodes[k]
    (by rw [hp0i, Nat.add_sub_cancel_left]; exact List.getElem?_eq_getElem hk) _ hR1
  have hcount := hf.count p0 hp0
  have hR1' : H.blk * H.h.block + (it.row + (H.env.body.loops[e]'hbl).block - 1) < 2 ^ H.nv := by
    omega
  have hvan' := hvan (H.blk * H.h.block + (it.row + (H.env.body.loops[e]'hbl).block - 1)) hR1'
  have hpc : ∀ c next, Proper (column H.o c next).terms :=
    fun c next => (cell_eval (fun _ => 0) _ next).2
  rcases halt with ⟨wn, hwn, hgw⟩ | ⟨vn, f, hvn, hf', hne, hlen, hgw⟩
  · have hheld : ∀ m, next = .node m → ∃ u, r.value pl m = some u ∧ Fits u ∧
        Hold (H.view (H.blk * H.h.block + (it.row + (H.env.body.loops[e]'hbl).block - 1)))
          (H.faces.getD (m - H.env.base.nodes) default) u := fun m hm => by
      obtain ⟨km, pm, hkm, -, -, hvm, -, -, hhold⟩ := hreadv m hm
      exact ⟨v, hvm, hfitv, hkm ▸ hhold⟩
    obtain ⟨ewn, pwn⟩ := argWord_hold hwn hcs (pl := pl) (r := r) hargv hfitv hheld
    have pw := placed_proper H.o p0 H.env.table.nodes[k].ty true hcount
    obtain ⟨ea, pa⟩ := add_eval
      (H.view (H.blk * H.h.block + (it.row + (H.env.body.loops[e]'hbl).block - 1))) pw pwn
    have hz := gated_vanish hgw pa hvan' hon
    rw [ea, ewn] at hz
    have hword := CharTwo.add_eq_zero.mp hz
    have hnx' := wordOf_next (ast := H.t.ast) (H.t.virtualTrace H.P) hR1 H.o p0
      H.env.table.nodes[k].ty hcount
    have hword' : eval (H.view (H.blk * H.h.block +
        (it.row + (H.env.body.loops[e]'hbl).block - 1) + 1))
        (placed H.o p0 H.env.table.nodes[k].ty false).wordOf = face v := by
      rw [← hword]
      exact hnx'.symm
    exact committed_hold _ hvh hvf hfitv (hvs.trans hscv.symm) (fun _ => hword')
  · subst hvn
    obtain ⟨km, pm, hkm, -, -, hvm, -, -, hhold⟩ := hreadv vn rfl
    have hfk : H.faces.getD km default = f := by
      rw [hkm, Array.getD_eq_getD_getElem?, hf', Option.getD_some]
    rw [hfk] at hhold
    obtain ⟨-, hfprop, hfb⟩ := hhold
    rcases hfb with h0 | ⟨hflen, hfbits⟩
    · exact absurd h0 hne
    have hcols : ∀ next, ∀ i (hi : i < p0.count),
        ((placed H.o p0 H.env.table.nodes[k].ty next).bits[i]'(by simp [placed]; exact hi)) =
          column H.o (p0.first + i) next := by
      intro next i hi
      simp [placed]
    have hplen : ∀ next, (placed H.o p0 H.env.table.nodes[k].ty next).bits.length = p0.count := by
      intro next
      simp [placed]
    rw [hplen] at hlen
    have hpairs := gated_vanish_all hgw (by
      intro x hx
      obtain ⟨⟨b1, b2⟩, hb, rfl⟩ := List.mem_map.mp hx
      have hb1 := List.of_mem_zip hb
      simp only [placed, List.mem_map, List.mem_range] at hb1
      obtain ⟨⟨j, -, rfl⟩, hb2⟩ := hb1
      exact (add_eval (fun _ => 0) (hpc _ true) (hfprop b2 hb2)).2)
      hvan' hon
    have hstbits : ∀ i (hi : i < (placed H.o p0 H.env.table.nodes[k].ty false).bits.length),
        eval (H.view (H.blk * H.h.block + (it.row + (H.env.body.loops[e]'hbl).block - 1) + 1))
          ((placed H.o p0 H.env.table.nodes[k].ty false).bits[i]) =
            bit (v.number.testBit i) := by
      intro i hi
      rw [hplen] at hi
      have hfi : i < f.bits.length := by omega
      have hmem : (column H.o (p0.first + i) true + f.bits[i]) ∈
          ((placed H.o p0 H.env.table.nodes[k].ty true).bits.zip f.bits).map
            fun (a, b) => a + b := by
        apply List.mem_map.mpr
        refine ⟨(column H.o (p0.first + i) true, f.bits[i]), ?_, rfl⟩
        apply List.mem_of_getElem? (i := i)
        rw [List.getElem?_zip_eq_some]
        refine ⟨?_, List.getElem?_eq_getElem hfi⟩
        rw [List.getElem?_eq_getElem (by rw [hplen]; exact hi), hcols true i hi]
      have hz := hpairs _ hmem
      obtain ⟨ea, -⟩ := add_eval
        (H.view (H.blk * H.h.block + (it.row + (H.env.body.loops[e]'hbl).block - 1)))
        (hpc (p0.first + i) true) (hfprop _ (List.getElem_mem hfi))
      rw [ea] at hz
      have hcb := CharTwo.add_eq_zero.mp hz
      rw [hfbits i hfi] at hcb
      rw [hcols false i hi, ← hcb]
      exact (column_next (H.t.virtualTrace H.P) hR1 H.o (p0.first + i)).symm
    have hval := bits_value hvh (by
      intro h0
      have : (placed H.o p0 H.env.table.nodes[k].ty false).bits.length = 0 := by rw [h0]; rfl
      rw [hplen] at this
      have : f.bits.length = 0 := by omega
      exact hne (List.eq_nil_of_length_eq_zero this)) hstbits (hvs.trans hscv.symm) hvf hfitv
    subst hval
    exact hvh

/-- The starts the loops' states open with, on a held seat: each state
live on its run's opening takes its start, good on its row there. -/
theorem startStep (hf : H.Facts) {g : Graph} {pl : Graph.Placed}
    {tape : List (Option Graph.Value)} (wf : (H.sim g pl tape).WF) (htape : H.TapeHeld tape)
    {sc : Option ℕ} {q : ℕ} {it : Iteration} (hit : H.env.frames.at sc q = some it) :
    (H.sim g pl tape).StartStep sc q it := by
  intro e L hL hpe hm r ha si h hlive
  have hL' : H.env.table.loops[e]? = some L := hL
  have he : e < H.env.table.loops.length := (List.getElem?_eq_some_iff.mp hL').1
  have hLe : H.env.table.loops[e] = L := (List.getElem?_eq_some_iff.mp hL').2
  have hgr : H.env.cx.graph = g := wf.graph
  have hcs : H.env.cx.consts = g.consts.toArray := by rw [consts_of hf, hgr]
  have hnd : (L.states.map (·.node)).Nodup := wf.statesNodup e L hL'
  have hstmem : L.states[si] ∈ L.states := List.getElem_mem h
  have hrng : L.nodes.1 ≤ L.states[si].node ∧ L.states[si].node < L.nodes.1 + L.nodes.2 :=
    wf.statesRange e L hL' _ hstmem
  have hin : H.env.base.nodes ≤ L.nodes.1 ∧
      L.nodes.1 + L.nodes.2 ≤ H.env.base.nodes + H.env.table.nodes.length :=
    wf.loopsIn e L hL'
  have hiters : iterations H.env.cx H.env.index H.env.table H.env.base H.env.body =
      .ok H.env.frames := wf.iters
  have hloopsLen : H.env.body.loops.length = H.env.table.loops.length := wf.loopsLen
  have hpe' : parentOf H.env.table H.env.base e = sc := hpe
  obtain ⟨k, hstk⟩ : ∃ k, L.states[si].node = H.env.base.nodes + k :=
    ⟨L.states[si].node - H.env.base.nodes, by omega⟩
  have hk : k < H.env.table.nodes.length := by omega
  have hkk : L.states[si].node - H.env.base.nodes = k := by omega
  have hop : H.env.table.nodes[k].op = .state :=
    types_state hf.typesOk hf.tableAt hL' hstmem hk (by rw [← hf.baseOf]; exact hstk)
  have hsc : (H.env.scopes[k]?).getD none = some e := by
    have h1' : (H.env.scopes[k]?).getD none = Check.scope H.env.table (H.env.base.nodes + k) :=
      wf.scopes k hk
    rw [h1', ← hstk]
    exact ordered_states hf.orderedOk hL' _ hstmem
  have hbl : e < H.env.body.loops.length := by omega
  obtain ⟨hq, hpq⟩ := parents_at hpe' hit
  have hfr := frames_at hiters hloopsLen he (q := q) hq
  simp only [hpq, hLe] at hfr
  rcases hfr with ⟨-, -, hits⟩ | ⟨hm', -⟩
  swap
  · have hm0 : Graph.marks g it.inside L.rows = some true := hm
    have hm'' : Graph.marks g it.inside L.rows = some false := by rw [← hgr]; exact hm'
    rw [hm0] at hm''
    cases hm''
  have hqd : (sc.map fun _ => q).getD 0 = q := by
    cases sc with
    | none => simp [(at_top hit).1]
    | some _ => rfl
  set p0 := runsAt H.env e q * (L.trip + 1) with hp0
  have hit0 : H.env.frames.at (some e) p0 =
      some ⟨it.row + (H.env.body.loops[e]'hbl).start,
        ((H.env.body.loops[e]'hbl).index, p0) :: it.inside, sc.map fun _ => q⟩ := by
    have := hits 0 (Nat.zero_le _)
    simp only [Nat.add_zero, Nat.zero_mul] at this
    exact this
  have hc0 : (⟨it.row + (H.env.body.loops[e]'hbl).start,
      ((H.env.body.loops[e]'hbl).index, p0) :: it.inside, sc.map fun _ => q⟩ : Iteration).counter
        L = 0 := by
    simp [Iteration.counter, Iteration.index, hp0]
  set R0 := it.row + (H.env.body.loops[e]'hbl).start
  obtain ⟨_, -, -, -, hreadsOf⟩ := closed hf
  have hlive' : H.cl.Live H.env k p0 := by
    have h' : H.cl.Live H.env (L.states[si].node - H.env.base.nodes) p0 := hlive
    rwa [hkk] at h'
  obtain ⟨rs, hrs, hall⟩ := hreadsOf k p0 hlive'
  rw [stepReads_start hk hop hsc hL' h (by rw [← hstk]; exact findIdx_state hnd h) hit0 hc0,
    Except.ok.injEq] at hrs
  subst hrs
  obtain ⟨t, ht, hrecs⟩ := hall _ List.mem_cons_self
  simp only [hqd, hpe'] at ht hrecs
  have hcn : H.env.cx.nodes[L.states[si].node]? = some H.env.table.nodes[k] := by
    have := context_nodes hf.tableAt hk
    rwa [← hf.context, ← hf.baseOf, ← hstk] at this
  obtain ⟨hstarts, -⟩ := types_loop hf.typesOk hf.tableAt hL'
  obtain ⟨node, hnode, hra, -⟩ := hstarts _ hstmem
  rw [← hf.context] at hnode hra
  rw [hcn, Option.some.injEq] at hnode
  subst hnode
  obtain ⟨v, hargv, hfitv, hscv, hreadv⟩ : ∃ v,
      Graph.argOf g.consts pl r H.env.table.nodes[k].ty L.states[si].start = some v ∧ Fits v ∧
      v.scalar = H.env.table.nodes[k].ty ∧
      ∀ m, L.states[si].start = .node m → ∃ km pm, km = m - H.env.base.nodes ∧
        H.env.base.nodes ≤ m ∧ km < H.env.table.nodes.length ∧ r.value pl m = some v ∧
        H.good tape km pm v ∧
        Hold (H.view (H.blk * H.h.block + R0)) (H.faces.getD km default) v := by
    cases hstart : L.states[si].start with
    | node m =>
      rw [hstart] at ht hra
      obtain ⟨km, pm, rfl⟩ := target_some rfl ht
      obtain ⟨mm, hmm, hkm, hlo, hhi, hloc, -⟩ := target_spec ht
      cases hmm
      obtain ⟨hlivem, hrecm⟩ := hrecs km pm rfl
      have hmL := (ordered_values hf.orderedOk hL').1 _ hstmem m hstart
      have hkn : km < L.nodes.1 - H.env.base.nodes := by omega
      obtain ⟨v, hv, hs, hgood⟩ := ha km hkn pm hloc hlivem
      have hv2 : r.value pl (H.env.base.nodes + km) = some v := hv
      have hbm : H.env.base.nodes + km = m := by omega
      obtain ⟨v', hv', -, -, hhold⟩ := read_hold hf.trace hf.shapes hf.fit hf.pass hf.facesOk
        (copied hf) hf.rootsOk hf.inc hf.range hf.count hf.placedSome hf.inside (fixed_hold hf)
        (agrees_reads ha) rfl rfl ht hkn hlivem hrecm
      rw [hv2, Option.some.injEq] at hv'
      subst hv'
      rw [hbm] at hv2
      have hkml : km < H.env.table.nodes.length := by omega
      have hty : v.scalar = H.env.table.nodes[k].ty := by
        have hcm := context_nodes hf.tableAt hkml
        rw [← hf.context, ← hf.baseOf, hbm] at hcm
        simp only [readsAs, hcm, Option.map_some, Option.getD_some, beq_iff_eq] at hra
        have hs' : v.scalar = H.env.table.nodes[km].ty := by
          rw [hs]
          simp [Sim.ty, sim, List.getElem?_eq_getElem hkml]
        rw [hs', hra]
      refine ⟨v, by simp [Graph.argOf, Graph.operand, hv2, Graph.Operand.typed, hty],
        hgood.1, hty, fun m' hm' => ?_⟩
      cases hm'
      exact ⟨km, pm, hkm, hlo, hkml, hv2, hgood, hhold⟩
    | const c =>
      rw [hstart] at hra
      obtain ⟨v, hv⟩ := readsAs_argOf (pl := pl) (r := r) hcs (fun m v hm => by cases hm) hra
        (fun m hm => by cases hm)
      obtain ⟨o, -, ho⟩ := argOf_operand hv
      exact ⟨v, hv, argOf_fits (hf.arith _ (List.getElem_mem hk)) (fun m u hm => by cases hm) hv,
        typed_scalar ho, fun m hm => by cases hm⟩
  have hpty : pl.ty L.states[si].node = some H.env.table.nodes[k].ty := by
    have hpn : pl.node = H.env.base.nodes := wf.node
    have hpt : pl.table = H.env.table := wf.table
    simp only [Graph.Placed.ty, hpn, hpt, hstk, Nat.le_add_right, ↓reduceIte,
      Nat.add_sub_cancel_left, List.getElem?_eq_getElem hk, Option.map_some]
  refine ⟨v, ?_, ?_⟩
  · show (pl.ty L.states[si].node >>= fun ty =>
      Graph.argOf g.consts pl r ty L.states[si].start) = some v
    rw [hpty]
    exact hargv
  show H.good tape (L.states[si].node - H.env.base.nodes) p0 v
  rw [hkk]
  refine ⟨hfitv, ?_, fun c _ h => by simp [List.getElem?_eq_getElem hk, hop] at h,
    fun slot h => by simp [List.getElem?_eq_getElem hk, hop] at h,
    fun _ _ _ h => by simp [List.getElem?_eq_getElem hk, hop] at h,
    fun _ _ _ _ hna => absurd (asserted_prim (List.getElem?_eq_getElem hk) hna) (by simp [hop]),
    fun _ _ _ _ h => by simp [List.getElem?_eq_getElem hk, hop] at h⟩
  obtain ⟨next, declared, opens, hpo, hbd⟩ := hf.boundariesOk
  have hrowk : H.row k p0 = H.blk * H.h.block + R0 := by
    have h0 := openedClasses_row (boundaries_opened hbd) hL' hstmem
    rw [hkk] at h0
    simp only [Held.row, hsc, Env.frameRow, hit0, Option.map_some, Option.getD_some, h0,
      Nat.add_zero]
  have hR0 : H.blk * H.h.block + R0 < 2 ^ H.nv := hrowk ▸ row_lt hf hlive'
  rw [hrowk]
  have hfaceOf : ∀ p1, H.env.body.faces.find? (·.index == L.states[si].node) = some p1 →
      H.faces.getD k default = (placed H.o p1 H.env.table.nodes[k].ty false).through
        (Arena.of H.t.ast rootCap tableBudget symbolTerms) := by
    intro p1 hfind
    rw [faces_kept hf.pass hk (.inr (.inr (.inr (.inl hop))))]
    simp [ownFaces, ← hstk, hfind]
  have hindex : ∀ p1, H.env.body.faces.find? (·.index == L.states[si].node) = some p1 →
      H.env.table.nodes[p1.index - H.env.base.nodes]? = some H.env.table.nodes[k] := by
    intro p1 hfind
    have := List.find?_some hfind
    simp only [beq_iff_eq] at this
    rw [this, hstk, Nat.add_sub_cancel_left]
    exact List.getElem?_eq_getElem hk
  by_cases hseed : (H.env.body.roots.any fun r =>
      r.kind == .seed && r.demand == .start L.states[si].node) = true
  · obtain ⟨grp, hgrp, hgk, hgd⟩ : ∃ grp ∈ H.env.body.roots, grp.kind = .seed ∧
        grp.demand = .start L.states[si].node := by
      rw [List.any_eq_true] at hseed
      obtain ⟨grp, hgrp, hg⟩ := hseed
      simp only [Bool.and_eq_true, beq_iff_eq] at hg
      exact ⟨grp, hgrp, hg.1, hg.2⟩
    obtain ⟨-, hgroups, -⟩ := rooted hf
    obtain ⟨wants, htpl, w, hw, -, hvan⟩ := hgroups grp hgrp fun m hke _ => by
      rw [hgk] at hke
      cases hke
    obtain ⟨start, p1, hstart, hfind, ws, hws, hgw⟩ := seed_template hgk hgd htpl hw
    have hsta : start = L.states[si].start := by
      have := started_state hf.orderedOk hL' hnd h
      rw [hstart] at this
      exact Option.some.inj this
    subst hsta
    have hp1 : p1 ∈ H.env.body.faces := List.mem_of_find?_eq_some hfind
    rw [hfaceOf p1 hfind, view_through]
    have hty0 : ((H.env.table.nodes[L.states[si].node - H.env.base.nodes]?).map (·.ty)).getD
        (.int 0) = H.env.table.nodes[k].ty := by
      simp [hkk, List.getElem?_eq_getElem hk]
    rw [hty0] at hgw
    have hon : ∀ s c, grp.gate = .bit s → Check.control H.env H.o s = .ok c →
        eval (H.view (H.blk * H.h.block + R0)) c ≠ 0 := by
      intro s c hs' hc'
      rw [(gate_on hf hgrp (by rw [hgk]; decide) hs' (fun rows' hrows' =>
        needed_seed hgk hgd (loopOf_state hf.orderedOk hL' hstmem) hit0 hc0 hrows') hc').1]
      exact one_ne_zero
    have hheld : ∀ m, L.states[si].start = .node m → ∃ u, r.value pl m = some u ∧ Fits u ∧
        Hold (H.view (H.blk * H.h.block + R0)) (H.faces.getD (m - H.env.base.nodes) default)
          u := fun m hm => by
      obtain ⟨km, pm, hkm, -, -, hvm, -, hhold⟩ := hreadv m hm
      exact ⟨v, hvm, hfitv, hkm ▸ hhold⟩
    obtain ⟨ews, pws⟩ := argWord_hold hws hcs (pl := pl) (r := r) hargv hfitv hheld
    have pw := placed_proper H.o p1 H.env.table.nodes[k].ty false (hf.count p1 hp1)
    obtain ⟨ea, pa⟩ := add_eval (H.view (H.blk * H.h.block + R0)) pw pws
    have hz := gated_vanish hgw pa (hvan _ hR0) hon
    rw [ea, ews] at hz
    have hword := CharTwo.add_eq_zero.mp hz
    obtain ⟨val, hvs, hvf, hvh⟩ := hf.placedSome p1 hp1 H.env.table.nodes[k]
      (hindex p1 hfind) _ hR0
    exact committed_hold _ hvh hvf hfitv (hvs.trans hscv.symm) (fun _ => hword)
  have hseed' : (H.env.body.roots.any fun r =>
      r.kind == .seed && r.demand == .start L.states[si].node) = false := by
    simpa using hseed
  rcases openedClasses_open hf.classesOk hloopsLen (boundaries_opened hbd) hL' hstmem
      (by rw [hkk]; exact hsc) hit0 hc0 (by rw [hkk]; exact hlive')
    with hs | ⟨hidx, hpar, c, hcst⟩ | hopen
  · exact absurd hs hseed
  · have hsc0 : sc = none := by
      rw [← hpe']
      simp [parentOf, hL', hpar]
    subst hsc0
    obtain ⟨rfl, rfl⟩ := at_top hit
    have hruns : runsAt H.env e 0 = 0 := by
      simp [runsAt, hL', runsBefore]
    have hp00 : p0 = 0 := by rw [hp0, hruns, Nat.zero_mul]
    rw [hp00] at hit0
    obtain ⟨cells, hcells, hcellv⟩ := literals_held hf.trace hbd
    obtain ⟨ty, v', p, hty, hv', hpf, hxs⟩ :=
      literals_state hcells hidx hL' hpar
        (fun o ho => (frameOf_at hf.classesOk hloopsLen ho).trans hit0)
        hstmem hcst hseed'
    dsimp only at hxs
    have hblk0 : H.blk = 0 := by
      have := hf.inside
      rw [hf.main hidx] at this
      omega
    have hR : H.blk * H.h.block + R0 = R0 := by rw [hblk0, Nat.zero_mul, Nat.zero_add]
    have htyk : ty = H.env.table.nodes[k].ty := by
      simp only [Graph.Placed.ty, hstk, Nat.le_add_right, ↓reduceIte, Nat.add_sub_cancel_left,
        List.getElem?_eq_getElem hk, Option.map_some, Option.some.injEq] at hty
      exact hty.symm
    subst htyk
    have hvv : v' = v := by
      rw [hcst] at hargv
      have : constAs H.env H.env.table.nodes[k].ty c = some v := by
        rw [← hargv, constAs, hgr]
        simp [Graph.argOf, Graph.operand]
      rw [hv', Option.some.injEq] at this
      exact this
    subst v'
    have hfind : H.env.body.faces.find? (·.index == L.states[si].node) = some p := by
      rw [hkk, faceOf_eq] at hpf
      rw [hstk]
      exact hpf
    rw [hfaceOf p hfind, view_through, hR]
    have hp : p ∈ H.env.body.faces := List.mem_of_find?_eq_some hfind
    obtain ⟨val, hvs, hvf, hvh⟩ := hf.placedSome p hp H.env.table.nodes[k] (hindex p hfind) _
      (hR ▸ hR0)
    cases hw : p.word with
    | some w =>
      rw [hw] at hxs
      have hface := whole_face (ast := H.t.ast) (H.t.virtualTrace H.P) (2 ^ H.nv) R0 H.o hscv
        hfitv.1
        (fun j hj => hcellv _ _ _ (hxs _ (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩)))
      refine committed_hold _ hvh hvf hfitv (hvs.trans hscv.symm) (fun _ => ?_)
      simp only [Faces.wordOf, placed, hw, Option.map_some, Option.getD_some]
      exact hface.1
    | none =>
      rw [hw] at hxs
      have hc : p.count = 0 ∨ p.count = scalarBits H.env.table.nodes[k].ty := by
        rcases hvh.2.2 with h0 | ⟨hlen, -⟩
        · left
          simpa [placed] using h0
        · right
          simp only [placed, List.length_map, List.length_range] at hlen
          rw [hlen, width_of_scalar hvs]
      refine column_placed_hold (H.t.virtualTrace H.P) (2 ^ H.nv) R0 hscv hfitv.1
        (fun w' hw' => by rw [hw] at hw'; cases hw') (fun j hj => ?_) hc
      rw [hcellv _ _ _ (hxs _ (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩))]
      cases v.number.testBit j
      · simpa [bit, Coords.toNat_zero] using Coords.ofNat_toNat (0 : GF256)
      · simpa [bit, toNat_one] using Coords.ofNat_toNat (1 : GF256)
  · obtain ⟨-, L', hL'm, hpar, st', hst', hnode', a, slot, hstart', -, hopa, -⟩ :=
      pairOpened_start hpo hopen
    obtain ⟨e', hLe'⟩ := List.mem_iff_getElem?.mp hL'm
    have hee : e' = e := by
      have h1 := ordered_states hf.orderedOk hLe' st' hst'
      rw [hnode', ordered_states hf.orderedOk hL' _ hstmem, Option.some.injEq] at h1
      exact h1.symm
    subst hee
    rw [hL', Option.some.injEq] at hLe'
    subst hLe'
    have hsti : st' = L.states[si] := by
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hst'
      have heq : (L.states.map (·.node))[j]'(by simpa using hj) =
          (L.states.map (·.node))[si]'(by simpa using h) := by
        simpa using hnode'
      obtain rfl := (List.Nodup.getElem_inj_iff hnd).mp heq
      rfl
    subst hsti
    have hsc0 : sc = none := by
      rw [← hpe']
      simp [parentOf, hL', hpar]
    subst hsc0
    obtain ⟨rfl, rfl⟩ := at_top hit
    have hp00 : p0 = 0 := by
      rw [hp0]
      simp [runsAt, hL', runsBefore]
    obtain ⟨km, pm, hkm, -, -, -, hgood, -⟩ := hreadv a hstart'
    have htv : (tape[slot]?).join = some v := hgood.2.2.2.1 slot (by rw [hkm]; exact hopa)
    have hheld := htape.2.2.2.1 opens hpo k a slot v (by rw [← hstk]; exact hopen)
      ⟨L, List.mem_of_getElem? hL', L.states[si], hstmem, hstk, hstart'⟩ hopa htv
      (by rw [← hp00]; exact hlive')
    rw [← hp00, hrowk] at hheld
    exact hheld

end Held

end Heka.Sound
