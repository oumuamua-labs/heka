-- SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
-- SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
-- SPDX-License-Identifier: MIT OR Apache-2.0

module

public import Heka.Sound.Passes.Live

/-!
# Copies by classes

The copies check runs a class read at a time (`copiesClasses`), and `copiesClasses_read` gives
the proofs downstream, for each read made in a frame, the property they read (`CopiedRead`).
A committed value is read on or after its own row, and its copies keep their gate on
every row between, in every block. A fixed column of G read past its node's own row reads there
as on that row, in every block. Any other value, kept in no column, is read on its own row alone.

A read reaches the pass of its target's scope through the reader's pass up
to the scope where the two meet, then through the exit of each loop below it
(`locate_box`). Over the passes of a read's box, the target's own row moves with
the row of the meet's pass (`passRow_ahead_eq`), and the read's row moves at
least as much (`passRow_ahead_le`), which makes the gap between them least on
the box's first pass and most on its last, the two the check compares. The rows
from the target's own to the one before the read's, and the read's too for a fixed
column of G, lie within the rows past the first of the meet's pass that its checks
read, where a fixed column of Π takes one value on each class (`fixed_row_stable`).
The gate checked on the last pass of a class then holds on every pass of it, and
a fixed column of G compared on that pass reads alike on every pass of the class.
-/

@[expose] public section

namespace Heka.Sound

open Statement Hekate Heka.Check

variable {cutBound : ℕ}

section Copies

/-- Target rows move with the meet row over points `u` and `v` of scope `S`, and reader rows
move at least as much where `v` lies at or above `u`, both at or past the meet row. The target
pass is the point cut at `meet`, the scope where `S` and the target meet, run on through `T`. -/
theorem meet_ahead {env : Env} {fixed : List FixedRead}
    (hp : passClasses env.cx env.index env.table env.base env.body fixed cutBound = .ok env.lcs)
    (hlen : env.body.loops.length = env.table.loops.length) {S target meet : Option ℕ}
    (hmeet : env.meet S target = some meet)
    (hS : ∀ s, S = some s → s < env.table.loops.length)
    (ht : ∀ s, target = some s → s < env.table.loops.length) {u v T : List ℕ}
    (hu : ((meet.bind fun l => env.lcs[l]?).map (·.dims.length)).getD 0 ≤ u.length)
    (hv : ((meet.bind fun l => env.lcs[l]?).map (·.dims.length)).getD 0 ≤ v.length) :
    passRow env.lcs (u.take (((meet.bind fun l => env.lcs[l]?).map (·.dims.length)).getD 0) ++ T)
          env.table.loops.length target + passRow env.lcs v env.table.loops.length meet =
        passRow env.lcs
            (v.take (((meet.bind fun l => env.lcs[l]?).map (·.dims.length)).getD 0) ++ T)
            env.table.loops.length target +
          passRow env.lcs u env.table.loops.length meet ∧
      (List.Forall₂ (· ≤ ·) u v → passRow env.lcs u env.table.loops.length S +
          passRow env.lcs v env.table.loops.length meet ≤
        passRow env.lcs v env.table.loops.length S +
          passRow env.lcs u env.table.loops.length meet) ∧
      passRow env.lcs u env.table.loops.length meet ≤
        passRow env.lcs u env.table.loops.length S ∧
      passRow env.lcs u env.table.loops.length meet ≤
        passRow env.lcs
          (u.take (((meet.bind fun l => env.lcs[l]?).map (·.dims.length)).getD 0) ++ T)
          env.table.loops.length target := by
  have hsize := (passClasses_at hp hlen).1
  have hpb := passClasses_parents hp hlen
  have hfind : (outward env.table env.base env.table.loops.length S).find?
      (outward env.table env.base env.table.loops.length target).contains = some meet := by
    rwa [Env.meet_eq] at hmeet
  have hmS := List.mem_of_find?_eq_some hfind
  have hmt : meet ∈ outward env.table env.base env.table.loops.length target := by
    simpa using List.find?_some hfind
  cases meet with
  | none =>
    refine ⟨by simp [passRow], fun huv => ?_, by simp [passRow], by simp [passRow]⟩
    simp only [passRow, Nat.add_zero]
    exact passRow_mono env.lcs huv _ _
  | some l =>
    cases S with
    | none => simp [outward] at hmS
    | some pr =>
    cases target with
    | none => simp [outward] at hmt
    | some ph =>
    have hprF := hS pr rfl
    have hphF := ht ph rfl
    have hepr := encloses_of_outward hp hlen _ pr hprF (by omega) hmS
    have heph := encloses_of_outward hp hlen _ ph hphF (by omega) hmt
    obtain ⟨hl, -⟩ := chain_prefix hp hlen _ l ph heph (by omega)
    simp only [Option.bind_some, Array.getElem?_eq_getElem hl, Option.map_some,
      Option.getD_some] at hu hv ⊢
    have happ : ∀ w e, w.length = env.lcs[l].dims.length →
        passRow env.lcs (w ++ e) env.table.loops.length (some l) =
          passRow env.lcs w env.table.loops.length (some l) := fun w e hw =>
      passRow_append env.lcs e _ l (encloses_dims hp hlen hl hw _)
    have hut : (u.take env.lcs[l].dims.length).length = env.lcs[l].dims.length := by
      simp only [List.length_take]
      omega
    have hvt : (v.take env.lcs[l].dims.length).length = env.lcs[l].dims.length := by
      simp only [List.length_take]
      omega
    have hu' : passRow env.lcs u env.table.loops.length (some l) =
        passRow env.lcs (u.take env.lcs[l].dims.length) env.table.loops.length (some l) := by
      conv_lhs => rw [← List.take_append_drop env.lcs[l].dims.length u]
      exact happ _ _ hut
    have hv' : passRow env.lcs v env.table.loops.length (some l) =
        passRow env.lcs (v.take env.lcs[l].dims.length) env.table.loops.length (some l) := by
      conv_lhs => rw [← List.take_append_drop env.lcs[l].dims.length v]
      exact happ _ _ hvt
    have hagree : ∀ i, env.lcs[l].dims.length ≤ i →
        (u.take env.lcs[l].dims.length ++ T).getD i 0 =
          (v.take env.lcs[l].dims.length ++ T).getD i 0 := by
      intro i hi
      simp only [List.getD_eq_getElem?_getD]
      rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega), hut, hvt]
    have heq := passRow_ahead_eq hp hlen hl hagree _ ph hphF (by omega) heph
    rw [happ _ T hut, happ _ T hvt] at heq
    refine ⟨?_, fun huv => passRow_ahead_le hpb huv _ pr hprF hepr,
      passRow_enclosing_le hpb u _ pr hprF hepr, ?_⟩
    · rw [hu', hv']
      omega
    · rw [hu', ← happ _ T hut]
      exact passRow_enclosing_le hpb _ _ ph hphF heph

/-- Where `copiesClasses` accepts, every read of node `k` the class sweep records,
made in frame `q` on row `row`, is one that check serves (`CopiedRead`). -/
theorem copiesClasses_read {env : Env} {t : Table} {fs : List FixedColumn} (hfs : SeatPins t fs)
    {o : Certificate.Offsets} {h : Certificate.Height} {n : ℕ}
    (hp : passClasses env.cx env.index env.table env.base env.body (fixedRows fs h n) cutBound =
      .ok env.lcs)
    (hlen : env.body.loops.length = env.table.loops.length)
    (hscopes : ∀ k, k < env.table.nodes.length →
      (env.scopes[k]?).getD none = scope env.table (env.base.nodes + k))
    (hix : env.classIndex = env.lcs.map ClassIndex.of)
    {cl : ClassLiveness}
    (hcop : copiesClasses env cl t o h n env.body (fixedRows fs h n) cutBound = .ok ())
    {k q row : ℕ} (hread : cl.Reads env k q row) : CopiedRead env t o h n k q row := by
  unfold CopiedRead
  obtain ⟨rd, ⟨R, hR, qx, x, hqx, hxR, rfl⟩, htgt, rfl⟩ := hread
  have hsize : env.lcs.size = env.table.loops.length := (passClasses_at hp hlen).1
  unfold Env.target at htgt
  generalize hm : R.node = m at htgt
  simp only at htgt
  obtain ⟨⟨⟩, hin, htgt⟩ := bind_ok.mp htgt
  have hin' := require_ok.mp hin
  simp only [inRange, Bool.and_eq_true, decide_eq_true_eq] at hin'
  split at htgt
  · rename_i q0 hloc0
    obtain ⟨⟨⟩, hrun, htgt⟩ := bind_ok.mp htgt
    simp only [pure, Except.pure, Except.ok.injEq, Option.some.injEq, Prod.mk.injEq] at htgt
    obtain ⟨hkk, hqq⟩ := htgt
    subst k
    subst q
    unfold copiesClasses at hcop
    simp only at hcop
    rw [← Array.forIn_toList] at hcop
    obtain ⟨⟨⟩, hcop, -⟩ := bind_ok.mp hcop
    have hx := forIn_each (by yields) hcop R hR
    simp only [hm] at hx
    have hk : m - env.base.nodes < env.table.nodes.length := by omega
    have hvalid : ∀ t', (env.scopes[m - env.base.nodes]?).getD none = some t' →
        t' < env.table.loops.length := by
      intro t' ht'
      rw [hscopes _ hk] at ht'
      obtain ⟨L, hL, -⟩ := scope_some ht'
      exact (List.getElem?_eq_some_iff.mp hL).1
    split at hx
    · rename_i box hbox
      split at hx
      · rename_i meet hmeet
        obtain ⟨mt, T, hmt, hboxeq, y, -, hy, -, hloc⟩ :=
          locate_box hp hlen hvalid hbox hqx hxR
        rw [hmeet, Option.some.injEq] at hmt
        subst hmt
        subst hy
        have hqy := (hloc q0).mp hloc0
        have hown : env.frameRow ((env.scopes[m - env.base.nodes]?).getD none) q0 =
            passRow env.lcs (x.take (((meet.bind fun l => env.lcs[l]?).map
              (·.dims.length)).getD 0) ++ T) env.table.loops.length
              ((env.scopes[m - env.base.nodes]?).getD none) := by
          unfold Env.frameRow
          rw [at_eq, hqy]
          rfl
        rw [hown]
        simp only [passFrame]
        have hx0 : pointAt R.box (R.box.map fun _ => 0) = R.box.map (·.first) := by
          rw [pointAt_map]
          simp
        have hx1 : pointAt R.box (R.box.map (·.count - 1)) =
            R.box.map fun Q => Q.first + (Q.count - 1) * Q.step := pointAt_map _ _
        have hy0 : pointAt box (box.map fun _ => 0) =
            (R.box.map (·.first)).take
              (((meet.bind fun l => env.lcs[l]?).map (·.dims.length)).getD 0) ++ T := by
          rw [pointAt_map, hboxeq]
          simp [List.map_take, Function.comp_def]
        have hy1 : pointAt box (box.map (·.count - 1)) =
            (R.box.map fun Q => Q.first + (Q.count - 1) * Q.step).take
              (((meet.bind fun l => env.lcs[l]?).map (·.dims.length)).getD 0) ++ T := by
          rw [pointAt_map, hboxeq]
          simp [List.map_take, Function.comp_def]
        have hSv : ∀ s, R.scope = some s → s < env.table.loops.length := by
          intro s hs
          rw [hs] at hqx
          by_contra hge
          rw [passList_past (by omega)] at hqx
          simp at hqx
        obtain ⟨qm, z, hz, hpre, -⟩ :=
          locate_out hp hlen _ R.scope (by rwa [Env.meet_eq] at hmeet) hqx
        have hzlen := passList_length hp hlen hz
        have hzx : z = x.take (((meet.bind fun l => env.lcs[l]?).map (·.dims.length)).getD 0) := by
          rw [← hzlen]
          exact List.prefix_iff_eq_take.mp hpre
        have hK : ((meet.bind fun l => env.lcs[l]?).map (·.dims.length)).getD 0 ≤ x.length := by
          rw [← hzlen]
          exact hpre.length_le
        have hxlen : x.length = R.box.length := length_of_points hxR
        obtain ⟨heq0, hle0', -, -⟩ := meet_ahead hp hlen hmeet hSv hvalid
          (u := R.box.map (·.first)) (v := x) (T := T)
          (by simp only [List.length_map]; omega) hK
        obtain ⟨heq1, hle1', hPx, hPy⟩ := meet_ahead hp hlen hmeet hSv hvalid
          (u := x) (v := R.box.map fun Q => Q.first + (Q.count - 1) * Q.step) (T := T)
          hK (by simp only [List.length_map]; omega)
        have hr0 := hle0' (firsts_le hxR)
        have hr1 := hle1' (points_le hxR)
        refine ⟨fun hface => ?_, fun hnone => ?_⟩
        · have hmark := setIfInBounds_marked
            (fun p : Certificate.Place => p.index - env.base.nodes) env.body.faces
            (Array.replicate env.table.nodes.length false) _ (by simpa using hk) hface
          simp only [hmark, ↓reduceIte] at hx
          obtain ⟨⟨⟩, hx, -⟩ := bind_ok.mp hx
          obtain ⟨⟨⟩, h1, hx⟩ := bind_ok.mp hx
          rw [require_ok, decide_eq_true_eq, hx0, hy0] at h1
          refine ⟨by omega, fun hlt => ?_⟩
          have hcond : passRow env.lcs (pointAt box (box.map (·.count - 1)))
                env.table.loops.length ((env.scopes[m - env.base.nodes]?).getD none) +
                env.row (m - env.base.nodes) <
              passRow env.lcs (pointAt R.box (R.box.map (·.count - 1))) env.table.loops.length
                R.scope + R.off := by
            rw [hx1, hy1]
            omega
          simp only [hcond, ↓reduceIte] at hx
          cases meet with
          | none =>
            simp only at hx
            obtain ⟨hlast, hheld, -⟩ := carried_rows hfs hx
            rw [hx1] at hlast
            rw [hx1, hy1] at hheld
            have hP : ∀ w, passRow env.lcs w env.table.loops.length none = 0 := fun _ => by
              simp [passRow]
            simp only [hP, Nat.add_zero] at heq1 hr1
            exact ⟨by omega, copiesHeld_mono (by omega) (by omega) hheld⟩
          | some l =>
            simp only at hx
            obtain ⟨⟨⟩, hspan, hx⟩ := bind_ok.mp hx
            rw [require_ok, decide_eq_true_eq, hx1] at hspan
            obtain ⟨⟨⟩, hfor, -⟩ := bind_ok.mp hx
            have hl : l < env.lcs.size := by
              by_contra hge
              rw [passList_past (by omega)] at hz
              simp at hz
            have hlt' : l < env.table.loops.length := by omega
            have hlb : l < env.body.loops.length := by omega
            obtain ⟨C, hC, hCm, hzC⟩ :=
              ((passList_spec hp hlen l hl).1 z).mp (List.mem_of_getElem? hz)
            have hClen : C.box.length =
                (((some l).bind fun l => env.lcs[l]?).map (·.dims.length)).getD 0 := by
              rw [← length_of_points hzC, hzlen]
            have hzR : z ∈ points (R.box.take C.box.length) := by
              rw [hClen, hzx]
              exact take_points _ hxR
            obtain ⟨I, hI, hzI⟩ := mem_boxInter.mpr ⟨hzC, hzR⟩
            obtain ⟨cC, hcl, hcC⟩ := List.getElem_of_mem (box_frame hl hC hCm)
            have hmeet : (C.box, cC) ∈ env.meeting (some l)
                (R.box.take (((env.lcs[l]?).map (·.dims.length)).getD 0)) := by
              refine (mem_meeting hix hp hlen).mpr
                ⟨(List.getElem?_eq_getElem hcl).trans (congrArg some hcC), ?_⟩
              rw [hClen, Option.bind_some] at hI
              simp [hI]
            have hw := forIn_each (by yields) hfor _ hmeet
            simp only [hI] at hw
            obtain ⟨⟨⟩, hcar, -⟩ := bind_ok.mp hw
            obtain ⟨hlast, hheld, hown⟩ := carried_rows hfs hcar
            have hlI : pointAt I (I.map (·.count - 1)) =
                I.map fun Q => Q.first + (Q.count - 1) * Q.step := pointAt_map _ _
            rw [hx1, hlI] at hlast
            rw [hx1, hy1, hlI] at hheld
            have hlastI := lasts_mem hzI
            have hlastC := (mem_boxInter.mp ⟨I, hI, hlastI⟩).1
            have hzle := passRow_mono env.lcs (points_le hzI) env.table.loops.length (some l)
            have hPz : passRow env.lcs z env.table.loops.length (some l) =
                passRow env.lcs x env.table.loops.length (some l) := by
              rw [hzx]
              conv_rhs => rw [← List.take_append_drop
                ((((some l).bind fun l => env.lcs[l]?).map (·.dims.length)).getD 0) x]
              exact (passRow_append env.lcs _ _ l
                (encloses_dims hp hlen hl (by rw [← hzx, hzlen]; simp [hl]) _)).symm
            refine ⟨by omega, ?_⟩
            unfold CopiesHeld at hheld ⊢
            rcases hheld with hg | ⟨s, s', control, shape, hg, hfind, hpin, hon⟩
            · exact .inl hg
            · refine .inr ⟨s, s', control, shape, hg, hfind, hpin, fun r h1 h2 blk hblk => ?_⟩
              have hpin' := hpin
              unfold Table.pin at hpin'
              obtain ⟨f, hfm, hshape⟩ := Option.map_eq_some_iff.mp hpin'
              have hspan' : passRow env.lcs (R.box.map fun Q => Q.first + (Q.count - 1) * Q.step)
                    env.table.loops.length R.scope + R.off -
                  passRow env.lcs (R.box.map fun Q => Q.first + (Q.count - 1) * Q.step)
                    env.table.loops.length (some l) ≤
                  passSpan env.table env.base env.body l (env.body.loops[l]'hlb) := by
                rw [Array.getElem?_eq_getElem hl, Option.map_some, Option.getD_some,
                  span_at hp hlen hlt' hl] at hspan
                exact hspan
              have hst := fixed_row_stable hp hlen hl hlt' hC hCm hzC hlastC
                (hown s s' control hg hfind f hfm)
                (off := r - passRow env.lcs x env.table.loops.length (some l))
                (lt_of_lt_of_le (by omega) hspan') (by simp only [passFrame]; omega)
                (by simp only [passFrame]; omega) hblk
              simp only [passFrame, hshape] at hst
              rw [show r = passRow env.lcs z env.table.loops.length (some l) +
                (r - passRow env.lcs x env.table.loops.length (some l)) by omega, hst]
              exact hon _ (by omega) (by omega) blk hblk
        · have hfalse : ((List.foldl (fun a p => a.setIfInBounds (p.index - env.base.nodes) true)
              (Array.replicate env.table.nodes.length false)
                env.body.faces)[m - env.base.nodes]?).getD false = false := by
            by_contra hc
            rw [Bool.not_eq_false] at hc
            rcases setIfInBounds_marks (fun p : Certificate.Place => p.index - env.base.nodes)
              env.body.faces _ _ hc with h0 | ⟨p, hp', hpk⟩
            · rw [Array.getElem?_replicate] at h0
              split at h0 <;> simp at h0
            · exact hnone p hp' hpk
          simp only [hfalse, Bool.false_eq_true, ↓reduceIte] at hx
          split at hx
          · rename_i c hopc
            rw [Env.nodes_getElem?] at hopc
            obtain ⟨⟨⟩, hx, -⟩ := bind_ok.mp hx
            obtain ⟨⟨⟩, h1, hx⟩ := bind_ok.mp hx
            rw [require_ok, decide_eq_true_eq, hx0, hy0] at h1
            refine or_iff_not_imp_left.mpr fun hne => ⟨c, hopc, ?_⟩
            have hcond : passRow env.lcs (pointAt box (box.map (·.count - 1)))
                  env.table.loops.length ((env.scopes[m - env.base.nodes]?).getD none) +
                  env.row (m - env.base.nodes) <
                passRow env.lcs (pointAt R.box (R.box.map (·.count - 1))) env.table.loops.length
                  R.scope + R.off := by
              rw [hx1, hy1]
              omega
            simp only [hcond, ↓reduceIte] at hx
            have move : ∀ (s : FixedShape) (a b : ℕ), a = b → ∀ blk : ℕ,
                s.valueAtRow (blk * h.block + a) n = s.valueAtRow (blk * h.block + b) n :=
              fun _ _ _ hab _ => by rw [hab]
            cases meet with
            | none =>
              simp only at hx
              obtain ⟨hlast, hsteady⟩ := steady_rows hfs hx
              rw [hx1] at hlast
              rw [hx1, hy1] at hsteady
              have hP : ∀ w, passRow env.lcs w env.table.loops.length none = 0 := fun _ => by
                simp [passRow]
              simp only [hP, Nat.add_zero] at heq1 hr1
              refine ⟨by omega, ?_⟩
              intro y hy shape hpin blk hblk
              obtain ⟨f, -, hpin', hval⟩ := hsteady y hy
              rw [hpin] at hpin'
              obtain rfl := Option.some.inj hpin'
              exact (hval _ (by omega) (by omega) blk hblk).trans (move _ _ _ (by omega) blk)
            | some l =>
              simp only at hx
              obtain ⟨⟨⟩, hspan, hx⟩ := bind_ok.mp hx
              rw [require_ok, decide_eq_true_eq, hx1] at hspan
              obtain ⟨⟨⟩, hfor, -⟩ := bind_ok.mp hx
              have hl : l < env.lcs.size := by
                by_contra hge
                rw [passList_past (by omega)] at hz
                simp at hz
              have hlt' : l < env.table.loops.length := by omega
              obtain ⟨C, hC, hCm, hzC⟩ :=
                ((passList_spec hp hlen l hl).1 z).mp (List.mem_of_getElem? hz)
              have hClen : C.box.length =
                  (((some l).bind fun l => env.lcs[l]?).map (·.dims.length)).getD 0 := by
                rw [← length_of_points hzC, hzlen]
              have hzR : z ∈ points (R.box.take C.box.length) := by
                rw [hClen, hzx]
                exact take_points _ hxR
              obtain ⟨I, hI, hzI⟩ := mem_boxInter.mpr ⟨hzC, hzR⟩
              obtain ⟨cC, hcl, hcC⟩ := List.getElem_of_mem (box_frame hl hC hCm)
              have hmeet : (C.box, cC) ∈ env.meeting (some l)
                  (R.box.take (((env.lcs[l]?).map (·.dims.length)).getD 0)) := by
                refine (mem_meeting hix hp hlen).mpr
                  ⟨(List.getElem?_eq_getElem hcl).trans (congrArg some hcC), ?_⟩
                rw [hClen, Option.bind_some] at hI
                simp [hI]
              have hw := forIn_each (by yields) hfor _ hmeet
              simp only [hI] at hw
              obtain ⟨⟨⟩, hst, -⟩ := bind_ok.mp hw
              obtain ⟨hlast, hsteady⟩ := steady_rows hfs hst
              have hlI : pointAt I (I.map (·.count - 1)) =
                  I.map fun Q => Q.first + (Q.count - 1) * Q.step := pointAt_map _ _
              rw [hx1, hlI] at hlast
              rw [hx1, hy1, hlI] at hsteady
              have hlastI := lasts_mem hzI
              have hlastC := (mem_boxInter.mp ⟨I, hI, hlastI⟩).1
              have hzle := passRow_mono env.lcs (points_le hzI) env.table.loops.length (some l)
              have hPz : passRow env.lcs z env.table.loops.length (some l) =
                  passRow env.lcs x env.table.loops.length (some l) := by
                rw [hzx]
                conv_rhs => rw [← List.take_append_drop
                  ((((some l).bind fun l => env.lcs[l]?).map (·.dims.length)).getD 0) x]
                exact (passRow_append env.lcs _ _ l
                  (encloses_dims hp hlen hl (by rw [← hzx, hzlen]; simp [hl]) _)).symm
              rw [Array.getElem?_eq_getElem hl, Option.map_some, Option.getD_some,
                span_at hp hlen hlt' hl] at hspan
              obtain ⟨d1, hd1⟩ := Nat.exists_eq_add_of_le (Nat.le_add_right_of_le (k := R.off) hPx)
              obtain ⟨d0, hd0⟩ := Nat.exists_eq_add_of_le
                (Nat.le_add_right_of_le (k := env.row (m - env.base.nodes)) hPy)
              refine ⟨by omega, ?_⟩
              intro y hy shape hpin blk hblk
              obtain ⟨f, hf, hpin', hval⟩ := hsteady y hy
              rw [hpin] at hpin'
              obtain rfl := Option.some.inj hpin'
              have hon := fixed_row_stable hp hlen hl hlt' hC hCm hzC hlastC hf (off := d1)
                (by omega) (by simp only [passFrame]; omega) (by simp only [passFrame]; omega) hblk
              have hfrom := fixed_row_stable hp hlen hl hlt' hC hCm hzC hlastC hf (off := d0)
                (by omega) (by simp only [passFrame]; omega) (by simp only [passFrame]; omega) hblk
              simp only [passFrame] at hon hfrom
              exact (move _ _ _ (by omega) blk).trans (hon.trans
                ((hval _ (by omega) (by omega) blk hblk).trans ((move _ _ _ (by omega) blk).trans
                  (hfrom.symm.trans (move _ _ _ (by omega) blk)))))
          · obtain ⟨⟨⟩, h1, hx⟩ := bind_ok.mp hx
            obtain ⟨⟨⟩, h2, -⟩ := bind_ok.mp hx
            rw [require_ok, beq_iff_eq, hx0, hy0] at h1
            rw [require_ok, beq_iff_eq, hx1, hy1] at h2
            exact .inl (by omega)
      · cases hx
    · cases hx
  · cases htgt

end Copies

end Heka.Sound
