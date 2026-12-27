-- SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
-- SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
-- SPDX-License-Identifier: MIT OR Apache-2.0

module

public import Heka.Sound.Index
public import Heka.Sound.Passes.Locate
public import Heka.Sound.Passes.Rows
public import Heka.Sound.Unrolled

/-!
# Liveness on pass classes

Where the class sweep accepts (`classLiveness`), the liveness it finds
class by class is closed under the reads of each table frame by frame
(`ClassLiveness.Closed`), which the run simulation reads in two views.
A node is live in a frame where the class holding the frame's pass is live
(`ClassLiveness.Live`), and read live there on a row where a recorded class read,
made at a pass of its box, reaches that frame on that row (`ClassLiveness.Reads`).

Each read a frame makes of a node is one a class read makes at a pass of its box
(`ClassCovers`). The reads a node makes on a pass are those of its class, a state's
path split by the classes of the passes before (`classReads_cover`), and the seed
reads are those of the marked boxes (`seedReads_cover`, through `runsOn_boxes`). Where
`liveTargets` accepts a class read, `Env.target` accepts it at each pass of its box
and names a frame whose pass lies in a class `liveTargets` marks (`liveTargets_frame`).
The read box holds the point `Frames.locate` reaches, and the node read runs alike
on every pass of a member class (`runsAt_class`). What the sweep checks then gives
the closure the run simulation reads (`classLiveness_closed`, `ClassLiveness.Closed`).
-/

@[expose] public section

namespace Heka.Sound

open Statement Hekate Heka.Check

variable {cutBound : ℕ}

/-- Node read `r` names, counted from the table's first, with the classes of its scope
holding a pass `r` reaches. Refused where `r` reaches a pass its loop does not run, or
a class whose passes its guard, or the call it is a result of, does not mark. -/
def _root_.Heka.Check.Env.liveTargets (env : Env) (r : LiveRead) :
    Except Refusal (ℕ × List ℕ) := do
  let (k, box) ← env.readKey r
  let cs ← env.boxTargets r k box
  pure (k, cs)

/-- Classes `boxTargets` gives a node and a box are the same whichever read names the node. -/
theorem boxTargets_read {env : Env} {r r' : LiveRead} {k : ℕ} {box : List Progression}
    {cs : List ℕ} (h : env.boxTargets r k box = .ok cs) : env.boxTargets r' k box = .ok cs := by
  unfold Env.boxTargets at h ⊢
  simp only at h ⊢
  obtain ⟨⟨⟩, hout, h⟩ := bind_ok.mp h
  rw [require_ok.mp hout, require_true_bind]
  split at h
  · cases h
  · exact h

/-- Where `liveTargets` accepts a read, the read names a node of the table, its
box reaches only passes the node's loop runs, and the node runs on the first
pass of each class of its scope the box meets, which are the classes given. -/
theorem liveTargets_ok {env : Env} {r : LiveRead} {k : ℕ} {cs : List ℕ}
    (h : env.liveTargets r = .ok (k, cs)) :
    inRange env.base.nodes env.table.nodes.length r.node = true ∧ k = r.node - env.base.nodes ∧
      ∃ box, env.readBox r.scope r.box ((env.scopes[k]?).getD none) = some box ∧
        (((env.scopes[k]?).getD none).all fun l => !env.meetsOutside l box) = true ∧
        (∀ x ∈ env.meeting ((env.scopes[k]?).getD none) box, env.runsAt k
          (passFrame env.lcs env.table.loops.length ((env.scopes[k]?).getD none)
            (pointAt x.1 (x.1.map fun _ => 0))) = true) ∧
        cs = (env.meeting ((env.scopes[k]?).getD none) box).map (·.2) := by
  unfold Env.liveTargets at h
  obtain ⟨⟨k', box⟩, hkey, h⟩ := bind_ok.mp h
  simp only at h
  obtain ⟨cs', hcs, h⟩ := bind_ok.mp h
  simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  unfold Env.readKey at hkey
  simp only at hkey
  obtain ⟨⟨⟩, hin, hkey⟩ := bind_ok.mp hkey
  rw [require_ok, Env.nodes_size] at hin
  split at hkey
  · rename_i box' hb
    simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hkey
    obtain ⟨rfl, rfl⟩ := hkey
    unfold Env.boxTargets at hcs
    simp only at hcs
    obtain ⟨⟨⟩, hout, hcs⟩ := bind_ok.mp hcs
    rw [require_ok] at hout
    split at hcs
    · cases hcs
    · rename_i hfind
      simp only [pure, Except.pure, Except.ok.injEq] at hcs
      refine ⟨hin, rfl, _, hb, hout, ?_, hcs.symm⟩
      rintro ⟨C, c⟩ hx
      simpa using List.find?_eq_none.mp hfind (C, c) hx
  · cases hkey

/-- Byte `i` of `bs` is byte `i` of its data. -/
theorem bytes_getElem? (bs : ByteArray) (i : ℕ) : bs[i]? = bs.data[i]? := by
  by_cases h : i < bs.size
  · rw [getElem?_pos bs i h, getElem?_pos bs.data i (by rw [ByteArray.size_data]; exact h),
      ByteArray.getElem_eq_getElem_data]
  · rw [getElem?_neg bs i h, getElem?_neg bs.data i (by rw [ByteArray.size_data]; exact h)]

/-- Entries of `l` from `a` up to `b` include entry `a`. -/
theorem sum_take_lt {l : List ℕ} {a b x : ℕ} (hab : a < b) (hx : l[a]? = some x) :
    (l.take a).sum + x ≤ (l.take b).sum := by
  have h1 : l.take b = l.take (a + 1) ++ (l.drop (a + 1)).take (b - (a + 1)) := by
    rw [← List.take_add]
    congr 1
    omega
  rw [h1, List.sum_append, List.take_add_one, List.sum_append, hx]
  simp

/-- `has` holds where node `k`'s count of classes exceeds `p`. -/
theorem LiveBits.has_iff {live : LiveBits} {k p : ℕ} :
    live.has k p = true ↔ ∃ c, live.counts[k]? = some c ∧ p < c := by
  unfold LiveBits.has
  cases live.counts[k]? <;> simp

/-- Each node is live only in classes of its scope. -/
theorem isLive_has {live : LiveBits} {k p : ℕ} (h : isLive live k p = true) :
    live.has k p = true := by
  unfold isLive at h
  rw [Bool.and_eq_true] at h
  exact h.1

/-- No node is live in any class of bits just made. -/
theorem isLive_of (counts : Array ℕ) (k p : ℕ) : isLive (LiveBits.of counts) k p = false := by
  unfold isLive LiveBits.of
  simp only [bytes_getElem?, Array.getElem?_replicate]
  split <;> simp

/-- Node `k`'s bit for class `p` follows the bits of the nodes before it. -/
theorem LiveBits.bit_eq {live : LiveBits} {k p : ℕ} (hk : k < live.counts.size) :
    live.bit k p = (live.counts.toList.take k).sum + p := by
  unfold LiveBits.bit
  rw [live.starts_eq, Array.getD_eq_getD_getElem?, List.getElem?_toArray,
    prefixSums_getElem? 0 _ k (by rw [Array.length_toList]; omega), Option.getD_some,
    Nat.zero_add]

/-- Bits of two classes of the nodes' scopes are apart. -/
theorem LiveBits.bit_inj {live : LiveBits} {k p k' q : ℕ} (h : live.has k p = true)
    (h' : live.has k' q = true) (he : live.bit k p = live.bit k' q) : k = k' ∧ p = q := by
  obtain ⟨c, hc, hp⟩ := LiveBits.has_iff.mp h
  obtain ⟨c', hc', hq⟩ := LiveBits.has_iff.mp h'
  have hk := (Array.getElem?_eq_some_iff.mp hc).1
  have hk' := (Array.getElem?_eq_some_iff.mp hc').1
  rw [LiveBits.bit_eq hk, LiveBits.bit_eq hk'] at he
  rcases Nat.lt_trichotomy k k' with hlt | rfl | hgt
  · have := sum_take_lt hlt (by rw [Array.getElem?_toList]; exact hc)
    omega
  · exact ⟨rfl, by omega⟩
  · have := sum_take_lt hgt (by rw [Array.getElem?_toList]; exact hc')
    omega

/-- Bit of a class of a node's scope lies in the bits' bytes. -/
theorem LiveBits.bit_lt {live : LiveBits} {k p : ℕ} (h : live.has k p = true) :
    live.bit k p / 8 < live.bytes.size := by
  obtain ⟨c, hc, hp⟩ := LiveBits.has_iff.mp h
  have hk := (Array.getElem?_eq_some_iff.mp hc).1
  have hsum := sum_take_lt (b := live.counts.size) hk (by rw [Array.getElem?_toList]; exact hc)
  rw [← Array.length_toList, List.take_length] at hsum
  rw [live.size_eq, LiveBits.bit_eq hk]
  omega

/-- Setting bit `i` of `bs` sets that bit alone. -/
theorem testBit_set {bs : ByteArray} {i x : ℕ} (hi : i / 8 < bs.size) :
    ((bs.set! (i / 8) (UInt8.ofNat (((bs[i / 8]?).getD 0).toNat ||| 2 ^ (i % 8))))[x / 8]?).any
        (fun w => w.toNat.testBit (x % 8)) =
      ((bs[x / 8]?).any (fun w => w.toNat.testBit (x % 8)) || decide (x = i)) := by
  have hdata : (bs.set! (i / 8) (UInt8.ofNat (((bs[i / 8]?).getD 0).toNat ||| 2 ^ (i % 8)))).data =
      bs.data.setIfInBounds (i / 8) (UInt8.ofNat (((bs[i / 8]?).getD 0).toNat ||| 2 ^ (i % 8))) :=
    rfl
  rw [bytes_getElem?, hdata, bytes_getElem?, bytes_getElem?, Array.getElem?_setIfInBounds]
  have hi' : i / 8 < bs.data.size := by rw [ByteArray.size_data]; exact hi
  by_cases hx : i / 8 = x / 8
  · rw [← hx, Array.getElem?_eq_getElem hi']
    simp only [↓reduceIte, hi', Option.getD_some, Option.any_some]
    have hlt : (bs.data[i / 8].toNat ||| 2 ^ (i % 8)) < UInt8.size :=
      Nat.or_lt_two_pow (UInt8.toNat_lt _)
        (Nat.pow_lt_pow_right (by norm_num) (Nat.mod_lt _ (by norm_num)))
    rw [UInt8.toNat_ofNat_of_lt' hlt, Nat.testBit_or, Nat.testBit_two_pow]
    have : (i % 8 = x % 8) ↔ x = i := by omega
    simp only [decide_eq_decide.mpr this]
  · simp only [hx, ↓reduceIte]
    have : x ≠ i := fun h => hx (by rw [h])
    simp [this]

/-- Setting a node's bit leaves its counts, bit positions and every other class as they were. -/
theorem LiveBits.has_set (live : LiveBits) (k p k' q : ℕ) :
    (live.set k p).has k' q = live.has k' q := by
  unfold LiveBits.set
  split <;> rfl

theorem LiveBits.bit_set (live : LiveBits) (k p k' q : ℕ) :
    (live.set k p).bit k' q = live.bit k' q := by
  unfold LiveBits.set
  split <;> rfl

/-- Node `k'` is live in class `q` once node `k`'s bit for class
`p` is set where it was before or where it is that class. -/
theorem isLive_set {live : LiveBits} {k p k' q : ℕ} (h : live.has k p = true) :
    isLive (live.set k p) k' q = (isLive live k' q || (k' == k && q == p)) := by
  have hb : (live.set k p).bytes = live.bytes.set! (live.bit k p / 8)
      (UInt8.ofNat (((live.bytes[live.bit k p / 8]?).getD 0).toNat |||
        2 ^ (live.bit k p % 8))) := by
    unfold LiveBits.set
    simp only [h, ↓reduceIte]
  unfold isLive
  rw [LiveBits.has_set, LiveBits.bit_set, hb, testBit_set (LiveBits.bit_lt h)]
  by_cases hq : live.has k' q = true
  · by_cases he : live.bit k' q = live.bit k p
    · obtain ⟨rfl, rfl⟩ := LiveBits.bit_inj hq h he
      simp [hq]
    · have hne : ¬(k' = k ∧ q = p) := fun ⟨h1, h2⟩ => he (by rw [h1, h2])
      simp only [hq, he, decide_false, Bool.or_false, Bool.true_and]
      rw [Bool.eq_iff_iff]
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]
      tauto
  · have hne : ¬(k' = k ∧ q = p) := fun ⟨h1, h2⟩ => hq (by rw [h1, h2]; exact h)
    simp only [Bool.not_eq_true] at hq
    simp only [hq, Bool.false_and, Bool.false_or]
    rw [Bool.eq_iff_iff]
    simp only [Bool.false_eq_true, false_iff, Bool.and_eq_true, beq_iff_eq]
    exact hne

section Classes

variable {cx : Context} {index : ℕ} {table : Graph.Table} {b : Certificate.Body}
  {fixed : List FixedRead} {lcs : Array LoopClasses}

/-- Whether a node of loop `l` runs takes one value on each pass class of the loop. -/
theorem runsAt_class {bs : Base} (hcx : cx = Context.of cx.graph)
    (hp : passClasses cx index table bs b fixed cutBound = .ok lcs)
    (hlen : b.loops.length = table.loops.length) {k l : ℕ} (hk : k < table.nodes.length)
    (hsc : scope table (bs.nodes + k) = some l) (hl : l < lcs.size)
    {C : PassClass} (hC : C ∈ lcs[l].classes) (hm : C.member = true) {y y' : List ℕ}
    (hy : y ∈ points C.box) (hy' : y' ∈ points C.box) :
    (Env.of cx index table bs b lcs).runsAt k
        (passFrame lcs table.loops.length (some l) y) =
      (Env.of cx index table bs b lcs).runsAt k
        (passFrame lcs table.loops.length (some l) y') := by
  have hmk : ∀ rows ∈ marksOn cx table bs l,
      Graph.marks cx.graph (passFrame lcs table.loops.length (some l) y).inside rows =
        Graph.marks cx.graph (passFrame lcs table.loops.length (some l) y').inside rows :=
    fun rows hrows => marks_stable hcx hp hlen hl hrows hC hm hy hy'
  unfold Env.runsAt
  rw [guards_of hk, Env.nodes_getElem?]
  have hguard : Graph.marks cx.graph (passFrame lcs table.loops.length (some l) y).inside
      (((table.guards.find? (·.1 == bs.nodes + k)).map (·.2)).getD .every) =
      Graph.marks cx.graph (passFrame lcs table.loops.length (some l) y').inside
        (((table.guards.find? (·.1 == bs.nodes + k)).map (·.2)).getD
          .every) := by
    cases hg : table.guards.find? (·.1 == bs.nodes + k) with
    | none => rfl
    | some g =>
      apply hmk
      simp only [marksOn, List.mem_append]
      refine .inl (.inl (.inl (.inr (List.mem_map.mpr
        ⟨g, List.mem_filter.mpr ⟨List.mem_of_find?_eq_some hg, ?_⟩, rfl⟩))))
      have hg1 := List.find?_some hg
      simp only [beq_iff_eq] at hg1
      rw [hg1, hsc]
      simp
  change (Graph.marks cx.graph _ _ == some true && _) =
    (Graph.marks cx.graph _ _ == some true && _)
  rw [hguard]
  congr 1
  change (match ((table.nodes[k]?).map (·.op) : Option Graph.Op) with
      | some (.returned i) => (cx.calls[i]?).any fun (c : Graph.Call) => Graph.marks cx.graph
        (passFrame lcs table.loops.length (some l) y).inside c.selector == some true
      | _ => true) =
    (match ((table.nodes[k]?).map (·.op) : Option Graph.Op) with
      | some (.returned i) => (cx.calls[i]?).any fun (c : Graph.Call) => Graph.marks cx.graph
        (passFrame lcs table.loops.length (some l) y').inside c.selector == some true
      | _ => true)
  cases hnode : table.nodes[k]? with
  | none => rfl
  | some node =>
    simp only [Option.map_some]
    cases hop : node.op
    all_goals try rfl
    rename_i i
    show Option.any (fun (c : Graph.Call) => Graph.marks cx.graph
        (passFrame lcs table.loops.length (some l) y).inside c.selector == some true)
        cx.calls[i]? = Option.any (fun (c : Graph.Call) => Graph.marks cx.graph
        (passFrame lcs table.loops.length (some l) y').inside c.selector == some true)
        cx.calls[i]?
    cases hci : cx.calls[i]? with
    | none => rfl
    | some c =>
      show (Graph.marks cx.graph _ c.selector == some true) =
        (Graph.marks cx.graph _ c.selector == some true)
      rw [hmk]
      simp only [marksOn, List.mem_append]
      refine .inl (.inl (.inr (List.mem_filterMap.mpr ⟨k, List.mem_range.mpr hk, ?_⟩)))
      simp [hsc, hnode, hop, hci]

/-- Box of each member class of loop `l` is among the boxes `frameBoxes` lists for `l`. -/
theorem box_frame {l : ℕ} (hl : l < lcs.size) {C : PassClass} (hC : C ∈ lcs[l].classes)
    (hm : C.member = true) : C.box ∈ frameBoxes lcs (some l) := by
  simp only [frameBoxes, Array.getElem?_eq_getElem hl, Option.map_some, Option.getD_some]
  exact List.mem_map.mpr ⟨C, List.mem_filter.mpr ⟨hC, hm⟩, rfl⟩

/-- Point of a loop's box of counters lies in one of the loop's classes. -/
theorem class_of_point
    (hp : passClasses cx index table (base cx.graph index) b fixed cutBound = .ok lcs)
    (hlen : b.loops.length = table.loops.length) {l : ℕ} (hl : l < lcs.size) {y : List ℕ}
    (hy : y ∈ ipoints lcs[l].dims) : ∃ C ∈ lcs[l].classes, y ∈ points C.box := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hcls⟩ :=
    loop_at hp hlen (by have := (passClasses_at hp hlen).1; omega) hl
  obtain ⟨B, hB, hyB⟩ := exists_box lcs[l].reads hy
  rw [hcls]
  exact ⟨_, List.mem_map.mpr ⟨B, hB, rfl⟩, hyB⟩

/-- Point of loop `l`'s counters in a box meeting no pass the loop does not run is a pass
of the loop, in a class the loop runs on, which holds its own first point as well. -/
theorem member_pass
    (hp : passClasses cx index table (base cx.graph index) b fixed cutBound = .ok lcs)
    (hlen : b.loops.length = table.loops.length) {l : ℕ} (hl : l < lcs.size)
    {box : List Progression}
    (hout : (Env.of cx index table (base cx.graph index) b lcs).meetsOutside l box = false)
    {y : List ℕ} (hyd : y ∈ ipoints lcs[l].dims) (hyb : y ∈ points box) :
    ∃ C ∈ lcs[l].classes, C.member = true ∧ y ∈ points C.box ∧
      pointAt C.box (C.box.map fun _ => 0) ∈ points C.box ∧
      ∃ p c : ℕ, (passList lcs table.loops.length (some l))[p]? = some y ∧
        (frameBoxes lcs (some l))[c]? = some C.box := by
  obtain ⟨C, hC, hyC⟩ := class_of_point hp hlen hl hyd
  have hm : C.member = true := by
    by_contra hm
    have hnone := meetsOutside_false (env := Env.of cx index table (base cx.graph index) b lcs)
      rfl hp hlen hl hout hC (by simpa using hm)
    obtain ⟨I, hI, -⟩ := mem_boxInter.mpr ⟨hyC, hyb⟩
    rw [hI] at hnone
    cases hnone
  have hpass : y ∈ passList lcs table.loops.length (some l) :=
    ((passList_spec hp hlen l hl).1 y).mpr ⟨C, hC, hm, hyC⟩
  obtain ⟨p, hpl, hpy⟩ := List.getElem_of_mem hpass
  obtain ⟨c, hcl, hcD⟩ := List.getElem_of_mem (box_frame hl hC hm)
  obtain ⟨tt, htt, -⟩ := points_pointAt hyC
  have hfirst := pointAt_mem (zeros_mem htt)
  rw [List.map_map] at hfirst
  exact ⟨C, hC, hm, hyC, hfirst, p, c, by rw [List.getElem?_eq_getElem hpl, hpy],
    by rw [List.getElem?_eq_getElem hcl, hcD]⟩

/-- Node runs in no frame of its scope exactly where it runs on the first pass of no class of it. -/
theorem runsNowhere_classes (hcx : cx = Context.of cx.graph)
    (hp : passClasses cx index table (base cx.graph index) b fixed cutBound = .ok lcs)
    (hlen : b.loops.length = table.loops.length) {k : ℕ} (hk : k < table.nodes.length) :
    runsNowhereClasses (Env.of cx index table (base cx.graph index) b lcs) k =
      runsNowhere (Env.of cx index table (base cx.graph index) b lcs) k := by
  set env := Env.of cx index table (base cx.graph index) b lcs with henv
  have elcs : env.lcs = lcs := rfl
  have etab : env.table = table := rfl
  have hsize := (passClasses_at hp hlen).1
  have hsc : (env.scopes[k]?).getD none = scope table ((base cx.graph index).nodes + k) :=
    scopes_of hk
  have hsame : ∀ D ∈ frameBoxes lcs ((env.scopes[k]?).getD none), ∀ y ∈ points D,
      env.runsAt k (passFrame lcs table.loops.length ((env.scopes[k]?).getD none) y) =
        env.runsAt k (passFrame lcs table.loops.length ((env.scopes[k]?).getD none)
          (pointAt D (D.map fun _ => 0))) := by
    intro D hD y hy
    rw [hsc] at hD ⊢
    cases hhere : scope table ((base cx.graph index).nodes + k) with
    | none =>
      rw [hhere] at hD
      simp only [frameBoxes, List.mem_singleton] at hD
      subst hD
      simp only [points, List.mem_singleton] at hy
      subst hy
      rfl
    | some l =>
      rw [hhere] at hD
      have hl : l < lcs.size := by
        by_contra hge
        simp [frameBoxes, Array.getElem?_eq_none_iff.mpr (show lcs.size ≤ l by omega)] at hD
      obtain ⟨C, hC, hm, rfl⟩ := frameBoxes_mem hl _ hD
      exact runsAt_class hcx hp hlen hk hhere hl hC hm hy
        (first_mem (classes_cut hp hlen hl C hC))
  have hfirst : ∀ D ∈ frameBoxes lcs ((env.scopes[k]?).getD none),
      pointAt D (D.map fun _ => 0) ∈ passList lcs table.loops.length
        ((env.scopes[k]?).getD none) := by
    intro D hD
    rw [hsc] at hD ⊢
    cases hhere : scope table ((base cx.graph index).nodes + k) with
    | none =>
      rw [hhere] at hD
      simp only [frameBoxes, List.mem_singleton] at hD
      subst hD
      simp [passList, pointAt]
    | some l =>
      rw [hhere] at hD
      have hl : l < lcs.size := by
        by_contra hge
        simp [frameBoxes, Array.getElem?_eq_none_iff.mpr (show lcs.size ≤ l by omega)] at hD
      obtain ⟨C, hC, hm, rfl⟩ := frameBoxes_mem hl _ hD
      exact ((passList_spec hp hlen l hl).1 _).mpr
        ⟨C, hC, hm, first_mem (classes_cut hp hlen hl C hC)⟩
  have hclass : ∀ y ∈ passList lcs table.loops.length ((env.scopes[k]?).getD none),
      ∃ D ∈ frameBoxes lcs ((env.scopes[k]?).getD none), y ∈ points D := by
    intro y hy
    rw [hsc] at hy ⊢
    cases hhere : scope table ((base cx.graph index).nodes + k) with
    | none =>
      rw [hhere] at hy
      simp only [passList, List.mem_singleton] at hy
      subst hy
      exact ⟨[], by simp [frameBoxes], by simp [points]⟩
    | some l =>
      rw [hhere] at hy
      have hl : l < lcs.size := by
        by_contra hge
        rw [passList_past (by omega)] at hy
        exact absurd hy List.not_mem_nil
      obtain ⟨C, hC, hm, hyC⟩ := ((passList_spec hp hlen l hl).1 y).mp hy
      exact ⟨C.box, box_frame hl hC hm, hyC⟩
  unfold runsNowhereClasses runsNowhere
  simp only
  rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
  constructor
  · intro hcls q hq
    rw [List.mem_range] at hq
    unfold Env.runs
    rw [at_eq (env := env), elcs, etab]
    cases hy : (passList lcs table.loops.length ((env.scopes[k]?).getD none))[q]? with
    | none => rfl
    | some y =>
      simp only [Option.map_some]
      obtain ⟨D, hD, hyD⟩ := hclass y (List.mem_of_getElem? hy)
      rw [hsame D hD y hyD]
      exact hcls D (by rw [elcs]; exact hD)
  · intro hruns D hD
    rw [elcs] at hD
    obtain ⟨q, hq, hqy⟩ := List.getElem_of_mem (hfirst D hD)
    have hr := hruns q (List.mem_range.mpr (by
      rw [size_eq (env := env), elcs, etab]
      exact hq))
    unfold Env.runs at hr
    rw [at_eq (env := env), elcs, etab, List.getElem?_eq_getElem hq, hqy,
      Option.map_some] at hr
    rw [elcs]
    exact hr

/-- Where `liveTargets` accepts a read, `Env.target` accepts the read made at each pass of
its box and names the same node, in a frame whose pass lies in a class `liveTargets` marks. -/
theorem liveTargets_frame (hcx : cx = Context.of cx.graph)
    (hp : passClasses cx index table (base cx.graph index) b fixed cutBound = .ok lcs)
    (hlen : b.loops.length = table.loops.length) {r : LiveRead} {k : ℕ} {cs : List ℕ}
    (ht : (Env.of cx index table (base cx.graph index) b lcs).liveTargets r = .ok (k, cs))
    {q : ℕ} {x : List ℕ} (hq : (passList lcs table.loops.length r.scope)[q]? = some x)
    (hx : x ∈ points r.box) (row : ℕ) :
    ∃ p, (Env.of cx index table (base cx.graph index) b lcs).target
        ⟨r.scope, q, row, .node r.node⟩ = .ok (some (k, p)) ∧ ∃ c ∈ cs, ∃ D y,
        (frameBoxes lcs (((Env.of cx index table (base cx.graph index) b
          lcs).scopes[k]?).getD none))[c]? = some D ∧
        (passList lcs table.loops.length (((Env.of cx index table (base cx.graph index) b
          lcs).scopes[k]?).getD none))[p]? = some y ∧ y ∈ points D := by
  set env := Env.of cx index table (base cx.graph index) b lcs with henv
  have elcs : env.lcs = lcs := rfl
  have etab : env.table = table := rfl
  have hsize := (passClasses_at hp hlen).1
  obtain ⟨hinb, rfl, box, hb, hout, hhit, rfl⟩ := liveTargets_ok ht
  unfold Env.target
  generalize hm : r.node = m at hinb hb hout hhit ⊢
  simp only at ⊢
  have hin' : (base cx.graph index).nodes ≤ m ∧
      m < (base cx.graph index).nodes + table.nodes.length := by
    have := hinb
    simp only [inRange, Bool.and_eq_true, decide_eq_true_eq] at this
    exact this
  have hk : m - env.base.nodes < table.nodes.length := by
    show m - (base cx.graph index).nodes < table.nodes.length
    omega
  have hsc : (env.scopes[m - env.base.nodes]?).getD none =
      scope table ((base cx.graph index).nodes + (m - env.base.nodes)) := scopes_of hk
  rw [hinb, require_true_bind]
  simp only [hsc] at hb hout hhit ⊢
  generalize hhere : scope table ((base cx.graph index).nodes + (m - env.base.nodes)) = here
    at hb hout hhit hsc ⊢
  have hvalid : ∀ l, here = some l → l < table.loops.length := by
    intro l hl
    rw [← hhere] at hl
    obtain ⟨L, hL, -⟩ := scope_some hl
    exact (List.getElem?_eq_some_iff.mp hL).1
  obtain ⟨-, -, -, -, y, hyb, -, hyd, hloc⟩ :=
    locate_box (env := env) hp hlen hvalid hb hq hx
  rw [elcs] at hyd hhit
  obtain ⟨p, c, D, hp', hcD, hyD, hrun⟩ : ∃ p c D,
      (passList lcs table.loops.length here)[p]? = some y ∧
      (frameBoxes lcs here)[c]? = some D ∧ y ∈ points D ∧
      env.runsAt (m - env.base.nodes) (passFrame lcs table.loops.length here y) =
        env.runsAt (m - env.base.nodes)
          (passFrame lcs table.loops.length here (pointAt D (D.map fun _ => 0))) := by
    cases here with
    | none =>
      simp only [Option.bind_none, Option.map_none, Option.getD_none, ipoints,
        List.mem_singleton] at hyd
      subst hyd
      exact ⟨0, 0, [], by simp only [passList]; rfl, rfl, by simp [points], rfl⟩
    | some l =>
      have hl : l < lcs.size := by have := hvalid l rfl; omega
      simp only [Option.bind_some, Array.getElem?_eq_getElem hl, Option.map_some,
        Option.getD_some] at hyd
      obtain ⟨C, hC, hm, hyC, hfirst, p, c, hpy, hcD⟩ :=
        member_pass hp hlen hl (by simpa using hout) hyd hyb
      exact ⟨p, c, C.box, hpy, hcD, hyC,
        runsAt_class hcx hp hlen hk hhere hl hC hm hyC hfirst⟩
  have hmem : (D, c) ∈ env.meeting here box := by
    refine (mem_meeting (env := env) rfl hp hlen).mpr ⟨hcD, ?_⟩
    obtain ⟨I, hI, -⟩ := mem_boxInter.mpr ⟨hyD, hyb⟩
    simp [hI]
  have hruns : env.runs (m - env.base.nodes) p = true := by
    unfold Env.runs
    rw [hsc, at_eq (env := env), elcs, etab, hp', Option.map_some]
    simp only
    rw [hrun]
    exact hhit _ hmem
  rw [(hloc p).mpr (by rw [elcs, etab]; exact hp')]
  simp only [hruns, require_true_bind, pure, Except.pure]
  exact ⟨p, rfl, c, List.mem_map.mpr ⟨(D, c), hmem, rfl⟩, D, y, hcD, hp', hyD⟩

/-- Bit that `Env.testBit` gives a test on box `D` is the bit `Env.frameBit` gives it in
the frame of each pass of `D`, where `liveTargets` accepts the read of the test made from `D`. -/
theorem testBit_frame (hcx : cx = Context.of cx.graph)
    (hp : passClasses cx index table (base cx.graph index) b fixed cutBound = .ok lcs)
    (hlen : b.loops.length = table.loops.length) {here : Option ℕ} {D : List Progression}
    {t : ℕ} {bit : Bool}
    (hbit : (Env.of cx index table (base cx.graph index) b lcs).testBit here D (.node t) =
      some bit) {off : ℕ} {reader : LiveReader} {kc : ℕ × List ℕ}
    (hlive : (Env.of cx index table (base cx.graph index) b lcs).liveTargets
      ⟨here, D, off, t, reader⟩ = .ok kc) {p : ℕ} {y : List ℕ}
    (hy : (passList lcs table.loops.length here)[p]? = some y) (hyD : y ∈ points D) :
    (Env.of cx index table (base cx.graph index) b lcs).frameBit here p (.node t) =
      some bit := by
  set env := Env.of cx index table (base cx.graph index) b lcs with henv
  have elcs : env.lcs = lcs := rfl
  have etab : env.table = table := rfl
  have ecx : env.cx = cx := rfl
  have hsize := (passClasses_at hp hlen).1
  obtain ⟨k', cs'⟩ := kc
  obtain ⟨hinb, rfl, box', hb', hout, -, -⟩ := liveTargets_ok hlive
  replace hinb : inRange env.base.nodes table.nodes.length t = true := hinb
  unfold Env.testBit at hbit
  unfold Env.frameBit
  simp only at hbit hb' hout ⊢
  have hk : t - env.base.nodes < table.nodes.length := by
    have := hinb
    simp only [inRange, Bool.and_eq_true, decide_eq_true_eq] at this
    omega
  have hsc : (env.scopes[t - env.base.nodes]?).getD none =
      scope table ((base cx.graph index).nodes + (t - env.base.nodes)) := scopes_of hk
  have hvalid : ∀ l, scope table ((base cx.graph index).nodes + (t - env.base.nodes)) = some l →
      l < table.loops.length := by
    intro l hl
    obtain ⟨L, hL, -⟩ := scope_some hl
    exact (List.getElem?_eq_some_iff.mp hL).1
  simp only [Env.nodes_size, Env.nodes_getElem?, guard, etab, hinb, ↓reduceIte,
    List.getElem?_eq_getElem hk, Option.map_some, hsc, elcs, ecx, Option.pure_def,
    Option.bind_eq_bind, Option.bind_some] at hbit ⊢
  rw [hsc] at hb' hout
  generalize hop : table.nodes[t - env.base.nodes].op = op at hbit ⊢
  cases op
  case column col =>
    simp only [Option.bind_eq_some_iff] at hbit
    obtain ⟨box, hb, bits, hbits, found, -, _, hall, hpure⟩ := hbit
    have hall' := guard_some hall
    obtain rfl : found = bit := Option.some.inj hpure
    obtain rfl : box = box' := Option.some.inj (hb.symm.trans hb')
    obtain ⟨-, -, -, -, x, hxb, -, hxd, hloc⟩ :=
      locate_box (env := env) hp hlen hvalid hb hy hyD
    rw [elcs] at hxd
    generalize htarget : scope table ((base cx.graph index).nodes + (t - env.base.nodes)) =
      target at hvalid hbits hout hxd hloc ⊢
    obtain ⟨q, c, C, hq, hcC, hxC, hcolumn⟩ : ∃ q c C,
        (passList lcs table.loops.length target)[q]? = some x ∧
        (frameBoxes lcs target)[c]? = some C ∧ x ∈ points C ∧
        Graph.column cx.graph (passInside lcs x table.loops.length target) col =
          Graph.column cx.graph
            (passInside lcs (pointAt C (C.map fun _ => 0)) table.loops.length target) col := by
      cases target with
      | none =>
        simp only [Option.bind_none, Option.map_none, Option.getD_none, ipoints,
          List.mem_singleton] at hxd
        subst hxd
        exact ⟨0, 0, [], by simp only [passList]; rfl, rfl, by simp [points], rfl⟩
      | some l =>
        have hl : l < lcs.size := by have := hvalid l rfl; omega
        simp only [Option.bind_some, Array.getElem?_eq_getElem hl, Option.map_some,
          Option.getD_some] at hxd
        obtain ⟨K, hK, hm, hxK, hfirst, q, c, hq, hcK⟩ :=
          member_pass hp hlen hl (by simpa using hout) hxd hxb
        exact ⟨q, c, K.box, hq, hcK, hxK, read_column_stable hcx hp hlen hl
          (.inr ⟨t - env.base.nodes, htarget,
            by rw [List.getElem?_eq_getElem hk, Option.map_some, hop]⟩) hK hm hxK hfirst⟩
    have hmem : (C, c) ∈ env.meeting target box := by
      refine (mem_meeting (env := env) rfl hp hlen).mpr ⟨hcC, ?_⟩
      obtain ⟨I, hI, -⟩ := mem_boxInter.mpr ⟨hxC, hxb⟩
      simp [hI]
    obtain ⟨j, hj⟩ := List.getElem?_of_mem hmem
    obtain ⟨held, hheld, hfb⟩ := mapM_getElem? hbits j _ hj
    obtain rfl : held = found := by
      simpa using List.all_eq_true.mp hall' held (List.mem_of_getElem? hheld)
    have hlocq : env.frames.locate table env.base here p target = some q :=
      (hloc q).mpr (by rw [elcs, etab]; exact hq)
    have hat : env.frames.at target q = some (passFrame lcs table.loops.length target x) := by
      rw [at_eq (env := env), elcs, etab, hq, Option.map_some]
    simp only [hlocq, hat, Option.bind_some, passFrame]
    rw [hcolumn]
    exact hfb
  all_goals simp only [reduceCtorEq] at hbit

/-- Loop whose step yields from every state holding `P`
a state holding `P` accepts, its result holding `P`. -/
theorem forIn_ok {α σ ε : Type} {f : α → σ → Except ε (ForInStep σ)} (P : σ → Prop) :
    ∀ (l : List α) (init : σ), P init →
      (∀ a ∈ l, ∀ s, P s → ∃ s', f a s = .ok (.yield s') ∧ P s') →
      ∃ res, forIn l init f = .ok res ∧ P res
  | [], init, h, _ => ⟨init, rfl, h⟩
  | a :: l, init, h, hf => by
    obtain ⟨s', hs', hP⟩ := hf a List.mem_cons_self init h
    rw [List.forIn_cons, hs']
    exact forIn_ok P l s' hP fun b hb => hf b (List.mem_cons_of_mem _ hb)

/-- Loop of `forIn_ok` followed by `k`, which accepts from every state
holding `P` with a value holding `Q`, accepts with such a value. -/
theorem forIn_bind_ok {α σ β ε : Type} {f : α → σ → Except ε (ForInStep σ)}
    {k : σ → Except ε β} (P : σ → Prop) (Q : β → Prop) {l : List α} {init : σ} (hinit : P init)
    (hstep : ∀ a ∈ l, ∀ s, P s → ∃ s', f a s = .ok (.yield s') ∧ P s')
    (hk : ∀ s, P s → ∃ v, k s = .ok v ∧ Q v) :
    ∃ v, (forIn l init f >>= k) = .ok v ∧ Q v := by
  obtain ⟨res, hres, hP⟩ := forIn_ok P l init hinit hstep
  rw [hres]
  exact hk res hP

/-- Loop of `forIn_ok` as a step of an outer loop yields its result. -/
theorem forIn_yield {α σ ε : Type} {f : α → σ → Except ε (ForInStep σ)} (P : σ → Prop)
    {l : List α} {init : σ} (hinit : P init)
    (hstep : ∀ a ∈ l, ∀ s, P s → ∃ s', f a s = .ok (.yield s') ∧ P s') :
    ∃ s', (forIn l init f >>= fun s => pure (ForInStep.yield s)) = .ok (.yield s') ∧ P s' := by
  obtain ⟨res, hres, hP⟩ := forIn_ok P l init hinit hstep
  rw [hres]
  exact ⟨res, rfl, hP⟩

/-- Loops a pass stands in, outermost last, are the same for every pass of the scope. -/
theorem passInside_fst (lcs : Array LoopClasses) (x x' : List ℕ) :
    ∀ fuel o, (passInside lcs x fuel o).map (·.1) = (passInside lcs x' fuel o).map (·.1)
  | _, none => by simp [passInside]
  | 0, some _ => by simp [passInside]
  | fuel + 1, some k => by
    simp only [passInside]
    cases lcs[k]? with
    | none => rfl
    | some lc => simp only [List.map_cons, passInside_fst lcs x x' fuel lc.parent]

/-- Pass after a pass of a run before its exit is the pass one counter on. -/
theorem next_pass {base : Base} (hp : passClasses cx index table base b fixed cutBound = .ok lcs)
    (hlen : b.loops.length = table.loops.length) {l : ℕ} (hl : l < lcs.size) {p j : ℕ}
    {w : List ℕ} (hy : (passList lcs table.loops.length (some l))[p]? = some (w ++ [j]))
    (hj : j < lcs[l].trip) :
    (passList lcs table.loops.length (some l))[p + 1]? = some (w ++ [j + 1]) := by
  obtain ⟨hw, hr, hjt, hq⟩ := (getElem?_snoc hp hlen hl).mp hy
  have hwl : w.length + 1 = lcs[l].dims.length := by
    have := pass_length hp hlen hl
      (((passList_spec hp hlen l hl).1 _).mp (List.mem_of_getElem? hy))
    simp only [List.length_append, List.length_singleton] at this
    omega
  refine (getElem?_snoc hp hlen hl).mpr ⟨hw, hr, by omega, ?_⟩
  rw [global_snoc hp hlen hl hwl] at hq ⊢
  omega

/-- Pass before a later pass of a run is the pass one counter back. -/
theorem prev_pass (hp : passClasses cx index table (base cx.graph index) b fixed cutBound = .ok lcs)
    (hlen : b.loops.length = table.loops.length) {l : ℕ} (hl : l < lcs.size) {p j : ℕ}
    {w : List ℕ} (hy : (passList lcs table.loops.length (some l))[p]? = some (w ++ [j]))
    (hj : 0 < j) :
    (passList lcs table.loops.length (some l))[p - 1]? = some (w ++ [j - 1]) := by
  obtain ⟨hw, hr, hjt, hq⟩ := (getElem?_snoc hp hlen hl).mp hy
  have hwl : w.length + 1 = lcs[l].dims.length := by
    have := pass_length hp hlen hl
      (((passList_spec hp hlen l hl).1 _).mp (List.mem_of_getElem? hy))
    simp only [List.length_append, List.length_singleton] at this
    omega
  refine (getElem?_snoc hp hlen hl).mpr ⟨hw, hr, by omega, ?_⟩
  rw [global_snoc hp hlen hl hwl] at hq ⊢
  omega

/-- Progression moved back by one holds `v` exactly where the progression holds `v + 1`. -/
theorem mem_range'_pred {f c s v : ℕ} (hf : 0 < f) :
    v ∈ List.range' (f - 1) c s ↔ v + 1 ∈ List.range' f c s := by
  simp only [List.mem_range']
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact ⟨i, hi, by omega⟩
  · rintro ⟨i, hi, he⟩
    exact ⟨i, hi, by omega⟩

/-- Point `w ++ [j]` of box `D` whose last counter lies in `[1, trip]` has the pass before it in
the box that moves back by one the piece `J` of `D`'s last progression there holding `j`. -/
theorem prev_piece {D : List Progression} (hne : D ≠ []) {w : List ℕ} {j trip : ℕ}
    (hw : w ∈ points D.dropLast)
    (hj : j ∈ List.range' (D.getLast hne).first (D.getLast hne).count (D.getLast hne).step)
    (ht : j ∈ List.range' 1 trip 1) :
    ∃ J, (D.getLast hne).inter ⟨1, 1, trip⟩ = some J ∧
      w ++ [j - 1] ∈ points (D.dropLast ++ [⟨J.first - 1, J.step, J.count⟩]) := by
  obtain ⟨J, hJ, hjJ⟩ := (mem_inter (R := ⟨1, 1, trip⟩)).mpr ⟨hj, ht⟩
  have hJ1 : 1 ≤ J.first := by
    have hJc : 0 < J.count := by
      obtain ⟨i, hi, -⟩ := List.mem_range'.mp hjJ
      omega
    have hJf : J.first ∈ List.range' J.first J.count J.step :=
      List.mem_range'.mpr ⟨0, hJc, by simp⟩
    obtain ⟨-, h1⟩ := (mem_inter (Q := D.getLast hne) (R := ⟨1, 1, trip⟩)).mp ⟨J, hJ, hJf⟩
    obtain ⟨i, -, hi⟩ := List.mem_range'.mp h1
    dsimp only at hi
    omega
  have hj1 : 1 ≤ j := by
    obtain ⟨i, -, hi⟩ := List.mem_range'.mp ht
    omega
  refine ⟨J, hJ, append_mem_points hw (mem_points_cons.mpr ⟨_, ?_, [], by simp [points], rfl⟩)⟩
  rw [mem_range'_pred hJ1, Nat.sub_add_cancel hj1]
  exact hjJ

/-- Point of a box lies at or above the box's first point, coordinate by coordinate. -/
theorem firsts_le : ∀ {B : List Progression} {x : List ℕ}, x ∈ points B →
    List.Forall₂ (· ≤ ·) (B.map (·.first)) x
  | [], x, hx => by
    simp only [points, List.mem_singleton] at hx
    subst hx
    exact .nil
  | Q :: B, x, hx => by
    obtain ⟨v, hv, x', hx', rfl⟩ := mem_points_cons.mp hx
    obtain ⟨m, -, rfl⟩ := List.mem_range'.mp hv
    exact .cons (by dsimp only; omega) (firsts_le hx')

/-- Point at or above another, coordinate by coordinate,
is the other or after it in lexicographic order. -/
theorem eq_or_lexLt : ∀ {a c : List ℕ}, List.Forall₂ (· ≤ ·) a c → a = c ∨ lexLt a c = true
  | [], [], _ => .inl rfl
  | x :: a, y :: c, h => by
    obtain ⟨hxy, h'⟩ := List.forall₂_cons.mp h
    rcases Nat.lt_or_eq_of_le hxy with hlt | rfl
    · exact .inr (by simp [lexLt, hlt])
    · rcases eq_or_lexLt h' with rfl | hl
      · exact .inl rfl
      · exact .inr (by simp [lexLt, hl])

/-- First point of a box that has a point is one of its points. -/
theorem firsts_mem : ∀ {B : List Progression} {x : List ℕ}, x ∈ points B →
    B.map (·.first) ∈ points B
  | [], _, _ => by simp [points]
  | Q :: B, _, hx => by
    obtain ⟨v, hv, x', hx', rfl⟩ := mem_points_cons.mp hx
    have hc : 0 < Q.count := by
      obtain ⟨i, hi, -⟩ := List.mem_range'.mp hv
      omega
    exact mem_points_cons.mpr ⟨Q.first, List.mem_range'.mpr ⟨0, hc, by simp⟩, _,
      firsts_mem hx', rfl⟩

/-- Last point of a box that has a point is one of its points. -/
theorem lasts_mem : ∀ {B : List Progression} {x : List ℕ}, x ∈ points B →
    B.map (fun Q => Q.first + (Q.count - 1) * Q.step) ∈ points B
  | [], _, _ => by simp [points]
  | Q :: B, _, hx => by
    obtain ⟨v, hv, x', hx', rfl⟩ := mem_points_cons.mp hx
    have hc : 0 < Q.count := by
      obtain ⟨i, hi, -⟩ := List.mem_range'.mp hv
      omega
    exact mem_points_cons.mpr ⟨_, List.mem_range'.mpr ⟨Q.count - 1, by omega,
      by rw [Nat.mul_comm]⟩, _, lasts_mem hx', rfl⟩

/-- Global index of a pass of a class lies between those of the class's first and last passes. -/
theorem global_between
    (hp : passClasses cx index table (base cx.graph index) b fixed cutBound = .ok lcs)
    (hlen : b.loops.length = table.loops.length) {l : ℕ} (hl : l < lcs.size) {C : PassClass}
    (hC : C ∈ lcs[l].classes) (hm : C.member = true) {y : List ℕ} (hy : y ∈ points C.box) :
    lcs[l].global (pointAt C.box (C.box.map fun _ => 0)) ≤ lcs[l].global y ∧
      lcs[l].global y ≤ lcs[l].global (pointAt C.box (C.box.map (·.count - 1))) := by
  rw [pointAt_map, pointAt_map]
  simp only [Nat.zero_mul, Nat.add_zero]
  have hpass : ∀ z ∈ points C.box, IsPass lcs[l] z := fun z hz => ⟨C, hC, hm, hz⟩
  constructor
  · rcases eq_or_lexLt (firsts_le hy) with he | hlt
    · exact le_of_eq (congrArg _ he)
    · exact ((global_mono hp hlen hl (hpass _ (firsts_mem hy)) (hpass _ hy)).1 hlt).le
  · rcases eq_or_lexLt (points_le hy) with he | hlt
    · exact le_of_eq (congrArg _ he)
    · exact ((global_mono hp hlen hl (hpass _ hy) (hpass _ (lasts_mem hy))).1 hlt).le

/-- Tape streams at each index between two it streams at. -/
theorem tape_between {tape : Graph.Tape} {a i c : ℕ} (hai : a ≤ i) (hic : i ≤ c)
    (ha : tape.first ≤ a ∧ a < tape.first + tape.count ∧
      0 ≤ (tape.base : ℤ) + tape.stride * ((a : ℤ) - tape.first))
    (hc : tape.first ≤ c ∧ c < tape.first + tape.count ∧
      0 ≤ (tape.base : ℤ) + tape.stride * ((c : ℤ) - tape.first)) :
    tape.first ≤ i ∧ i < tape.first + tape.count ∧
      0 ≤ (tape.base : ℤ) + tape.stride * ((i : ℤ) - tape.first) := by
  refine ⟨by omega, by omega, ?_⟩
  rcases le_or_gt 0 tape.stride with hs | hs
  · have : tape.stride * ((a : ℤ) - tape.first) ≤ tape.stride * ((i : ℤ) - tape.first) :=
      mul_le_mul_of_nonneg_left (by omega) hs
    linarith [ha.2.2]
  · have : tape.stride * ((c : ℤ) - tape.first) ≤ tape.stride * ((i : ℤ) - tape.first) :=
      mul_le_mul_of_nonpos_left (by omega) hs.le
    linarith [hc.2.2]

/-- Where `classReads` accepts class `c` of node `k` and `liveTargets` accepts each read it
gives, `stepReads` accepts at each pass of the class with node reads the class reads cover. -/
theorem classReads_cover (hcx : cx = Context.of cx.graph)
    (hp : passClasses cx index table (base cx.graph index) b fixed cutBound = .ok lcs)
    (hlen : b.loops.length = table.loops.length) (hblock : ∀ L ∈ b.loops, 0 < L.block)
    {k c : ℕ} (hk : k < table.nodes.length) {crs : List LiveRead}
    (hcr : (Env.of cx index table (base cx.graph index) b lcs).classReads k c = .ok crs)
    (hlive : ∀ r ∈ crs, ∃ kc,
      (Env.of cx index table (base cx.graph index) b lcs).liveTargets r = .ok kc)
    {D : List Progression}
    (hD : (frameBoxes lcs (scope table ((base cx.graph index).nodes + k)))[c]? = some D)
    {p : ℕ} {y : List ℕ}
    (hy : (passList lcs table.loops.length (scope table ((base cx.graph index).nodes + k)))[p]? =
      some y) (hyD : y ∈ points D) :
    ∃ rs, (Env.of cx index table (base cx.graph index) b lcs).stepReads k p = .ok rs ∧
      ∀ r ∈ rs, ∀ m, r.arg = .node m → ClassCovers lcs table.loops.length crs r := by
  set env := Env.of cx index table (base cx.graph index) b lcs with henv
  have elcs : env.lcs = lcs := rfl
  have etab : env.table = table := rfl
  have ecx : env.cx = cx := rfl
  have ebody : env.body = b := rfl
  have hsize := (passClasses_at hp hlen).1
  have hsc : (env.scopes[k]?).getD none = scope table ((base cx.graph index).nodes + k) :=
    scopes_of hk
  unfold Env.classReads at hcr
  unfold Env.stepReads
  rw [Env.nodes_getElem?] at hcr
  simp only [env.args_at hk, List.size_toArray, List.getElem?_toArray,
    parents_join env.parents_eq] at hcr
  rw [show env.table.nodes[k]? = some table.nodes[k] from List.getElem?_eq_getElem hk] at hcr ⊢
  simp only [hsc, classBox_eq (env := env) rfl, elcs] at hcr ⊢
  rw [hD] at hcr
  rw [at_eq (env := env), elcs, etab, hy, Option.map_some]
  simp only [etab, ecx, ebody] at hcr ⊢
  generalize hhere : scope table ((base cx.graph index).nodes + k) = here at hD hy hcr ⊢
  have hDb := List.mem_of_getElem? hD
  have hargs : ∀ {cas fas : List Graph.Arg}, (∀ a ∈ fas, a ∈ cas) →
      (pure (cas.filterMap (LiveRead.of here D (env.row k) (.node (env.base.nodes + k)))) :
        Except Refusal (List LiveRead)) = .ok crs →
      ∃ rs, (pure (fas.map fun a => (⟨here, p,
        (passFrame lcs table.loops.length here y).row + env.row k, a⟩ : Read)) :
          Except Refusal (List Read)) = .ok rs ∧
        ∀ r ∈ rs, ∀ m, r.arg = .node m → ClassCovers lcs table.loops.length crs r := by
    intro cas fas hsub h
    simp only [pure, Except.pure, Except.ok.injEq] at h
    subst h
    refine ⟨_, rfl, fun r hr m hm => ?_⟩
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hr
    obtain rfl : a = .node m := hm
    exact ⟨⟨here, D, env.row k, m, .node (env.base.nodes + k)⟩,
      List.mem_filterMap.mpr ⟨_, hsub _ ha, rfl⟩, p, y, hy, hyD, rfl⟩
  generalize hop : table.nodes[k].op = op at hcr ⊢
  cases op
  case prim => exact hargs (fun _ ha => ha) hcr
  case select =>
    simp only at hcr ⊢
    refine hargs (fun a ha => ?_) hcr
    generalize table.nodes[k].args = args at hcr ha ⊢
    rcases args with _ | ⟨test, _ | ⟨u, _ | ⟨v, _ | ⟨w, rest⟩⟩⟩⟩
    · exact ha
    · exact ha
    · exact ha
    · simp only at hcr ⊢
      cases hbit : env.testBit here D test with
      | none => exact selectReads_subset ha
      | some bit =>
        cases test with
        | const value => simp [Env.testBit] at hbit
        | node t =>
          rw [hbit] at hcr
          simp only [pure, Except.pure, Except.ok.injEq] at hcr
          obtain ⟨kc, hkc⟩ := hlive ⟨here, D, env.row k, t, .node (env.base.nodes + k)⟩ (by
            rw [← hcr]
            exact List.mem_filterMap.mpr ⟨.node t, List.mem_cons_self, rfl⟩)
          have hframe : env.frameBit here p (.node t) = some bit :=
            testBit_frame hcx hp hlen hbit hkc hy hyD
          simp only [Env.selectReads, hframe] at ha
          exact ha
    · exact ha
  case gather => exact hargs (fun _ ha => ha) hcr
  case commit => exact hargs (fun _ ha => ha) hcr
  case placeholder => cases hcr
  case recurred => cases hcr
  case input => exact ⟨[], rfl, fun r hr => absurd hr List.not_mem_nil⟩
  case hint => exact ⟨[], rfl, fun r hr => absurd hr List.not_mem_nil⟩
  case returned => exact ⟨[], rfl, fun r hr => absurd hr List.not_mem_nil⟩
  case column col =>
    simp only at hcr ⊢
    cases hcol : cx.columns[col]? with
    | none =>
      rw [hcol] at hcr
      cases hcr
    | some C =>
      simp only [hcol] at hcr ⊢
      obtain ⟨⟨⟩, hreq, -⟩ := bind_ok.mp hcr
      rw [require_ok] at hreq
      have hany : ∀ z, (passInside lcs y table.loops.length here).any (·.1 == C.owner) =
          (passInside lcs z table.loops.length here).any (·.1 == C.owner) := by
        intro z
        have e := congrArg (fun l => l.any (· == C.owner))
          (passInside_fst lcs y z table.loops.length here)
        simpa [List.any_map, Function.comp_def] using e
      have hreq' : (passFrame lcs table.loops.length here y).inside.any (·.1 == C.owner) =
          true := by
        rw [← hreq]
        exact hany _
      rw [hreq', require_true_bind]
      exact ⟨[], rfl, fun r hr => absurd hr List.not_mem_nil⟩
  case stream =>
    simp only at hcr ⊢
    have hhd : ∀ l : List (ℕ × ℕ), l.head?.isSome = (l.map (·.1)).head?.isSome := by
      intro l
      cases l <;> rfl
    obtain ⟨⟨⟩, hreq, hcr⟩ := bind_ok.mp hcr
    rw [require_ok] at hreq
    have hhead : (passFrame lcs table.loops.length here y).inside.head?.isSome = true := by
      show (passInside lcs y table.loops.length here).head?.isSome = true
      rw [hhd, passInside_fst lcs y (pointAt D (D.map fun _ => 0)), ← hhd]
      exact hreq
    rw [hhead, require_true_bind]
    cases here with
    | none =>
      simp [passFrame, passInside] at hhead
    | some l =>
      have hl : l < lcs.size := by
        by_contra hl
        simp [frameBoxes, Array.getElem?_eq_none_iff.mpr (show lcs.size ≤ l by omega)] at hD
      obtain ⟨C, hC, hm, rfl⟩ := frameBoxes_mem hl D hDb
      have hpos : 0 < table.loops.length := by omega
      have hidx : ∀ z, (passFrame lcs table.loops.length (some l) z).index = lcs[l].global z := by
        intro z
        simp only [Iteration.index, passFrame, passInside_head hl z hpos, Option.map_some,
          Option.getD_some]
      obtain ⟨hlo, hhi⟩ := global_between hp hlen hl hC hm hyD
      cases htape : table.tapes.find? (·.1 == env.base.nodes + k) with
      | some tt =>
        obtain ⟨_, tape⟩ := tt
        simp only [htape] at hcr ⊢
        obtain ⟨⟨⟩, hreq2, -⟩ := bind_ok.mp hcr
        rw [require_ok] at hreq2
        simp only [streamsOn, Bool.and_eq_true, decide_eq_true_eq] at hreq2
        rw [hidx, hidx] at hreq2
        have hmid := tape_between hlo hhi hreq2.1 hreq2.2
        rw [hidx, decide_eq_true hmid, require_true_bind]
        exact ⟨[], rfl, fun r hr => absurd hr List.not_mem_nil⟩
      | none =>
        simp only [htape] at hcr ⊢
        obtain ⟨⟨⟩, hreq2, hcr⟩ := bind_ok.mp hcr
        rw [require_ok, decide_eq_true_eq, hidx] at hreq2
        simp only [pure, Except.pure, Except.ok.injEq] at hcr
        subst hcr
        have hlt : lcs[l].global y < table.nodes[k].args.length := by omega
        rw [hidx, List.getElem?_eq_getElem hlt]
        simp only [pure, Except.pure]
        refine ⟨_, rfl, fun r hr m hm => ?_⟩
        rw [List.mem_singleton] at hr
        subst hr
        simp only at hm
        refine ⟨⟨some l, y.map fun v => ⟨v, 1, 1⟩, env.row k, m, .node (env.base.nodes + k)⟩,
          List.mem_filterMap.mpr ⟨y, hyD, ?_⟩, p, y, hy, singles_mem_points y, by rw [hm]⟩
        rw [hidx, List.getElem?_eq_getElem hlt, Option.bind_some, hm]
        rfl
  case state =>
    simp only at hcr ⊢
    cases here with
    | none => cases hcr
    | some l =>
      have hl : l < lcs.size := by
        by_contra hl
        simp [frameBoxes, Array.getElem?_eq_none_iff.mpr (show lcs.size ≤ l by omega)] at hD
      have hlt : l < table.loops.length := by omega
      simp only at hcr ⊢
      cases hL : table.loops[l]? with
      | none =>
        rw [hL] at hcr
        cases hcr
      | some L =>
        simp only [hL] at hcr ⊢
        have hLeq : table.loops[l] = L :=
          Option.some.inj ((List.getElem?_eq_getElem hlt).symm.trans hL)
        cases hsi : L.states.findIdx? (·.node == env.base.nodes + k) with
        | none =>
          rw [hsi] at hcr
          cases hcr
        | some si =>
          simp only [hsi] at hcr ⊢
          obtain ⟨C, hC, hm, rfl⟩ := frameBoxes_mem hl D hDb
          have hbl : C.box.length = lcs[l].dims.length :=
            length_of_cutBox (classes_cut hp hlen hl C hC)
          obtain ⟨-, htrip, -, -, -, -, htop, hpar, -⟩ := loop_at hp hlen hlt hl
          have hdpos : 0 < lcs[l].dims.length := by
            cases hq : lcs[l].parent with
            | none => simp [(htop hq).1]
            | some r =>
              obtain ⟨_, hd, -⟩ := hpar r hq
              simp [hd]
          have hne : C.box ≠ [] := fun h => by simp [h] at hbl; omega
          have hDsplit : C.box = C.box.dropLast ++ [C.box.getLast hne] :=
            (List.dropLast_append_getLast hne).symm
          rw [List.getLast?_eq_some_getLast hne] at hcr
          simp only at hcr
          have hyl : y.length = C.box.length := length_of_points hyD
          have hyne : y ≠ [] := fun h => by simp [h] at hyl; omega
          have hysplit : y = y.dropLast ++ [y.getLast hyne] :=
            (List.dropLast_append_getLast hyne).symm
          have hwj := mem_points_snoc.mp (by rw [← hysplit, ← hDsplit]; exact hyD)
          have hy2 : (passList lcs table.loops.length (some l))[p]? =
              some (y.dropLast ++ [y.getLast hyne]) := by rw [← hysplit]; exact hy
          obtain ⟨hwpar, hwruns, hjt, -⟩ := (getElem?_snoc hp hlen hl).mp hy2
          have hcnt : (passFrame lcs table.loops.length (some l) y).counter L = y.getLast hyne := by
            rw [← hLeq, pass_counter hp hlen hl hlt (box_frame hl hC hm) hyD, hbl,
              List.getD_eq_getElem?_getD, List.getLast_eq_getElem]
            rw [List.getElem?_eq_getElem (by omega)]
            simp only [Option.getD_some]
            congr 1
            omega
          have hstarts : ∀ r ∈ (match (C.box.getLast hne).contains 0, L.states[si]? with
              | true, some st => (LiveRead.of (parentOf table env.base l) C.box.dropLast
                  (((lcs[l]?).map fun (lc : LoopClasses) => lc.start).getD 0)
                  (.node (env.base.nodes + k)) st.start).toList
              | _, _ => []), r ∈ crs := by
            intro r hr
            cases hJ : (C.box.getLast hne).inter ⟨1, 1, L.trip⟩ with
            | none =>
              rw [hJ] at hcr
              simp only [pure, Except.pure, Except.ok.injEq] at hcr
              rw [← hcr]
              exact hr
            | some J =>
              rw [hJ] at hcr
              obtain ⟨paths, -, hcr⟩ := bind_ok.mp hcr
              simp only [pure, Except.pure, Except.ok.injEq] at hcr
              rw [← hcr]
              exact List.mem_append_left _ hr
          rw [hcnt]
          by_cases hj0 : y.getLast hyne = 0
          · simp only [hj0, beq_self_eq_true, ↓reduceIte]
            cases hst : L.states[si]? with
            | none => exact ⟨[], rfl, fun r hr => absurd hr List.not_mem_nil⟩
            | some st =>
              simp only [pure, Except.pure]
              refine ⟨_, rfl, fun r hr m hm => ?_⟩
              rw [List.mem_singleton] at hr
              subst hr
              simp only at hm
              have hc0 : (C.box.getLast hne).contains 0 = true := by
                rw [contains_iff_mem, ← hj0]
                exact hwj.2
              obtain ⟨it, hit, hpx⟩ := at_parent (env := env) hp hlen hl hy
              rw [at_eq (env := env), elcs, etab, hy, Option.map_some,
                Option.some.injEq] at hit
              subst hit
              have hrow := congrArg Iteration.row (frame_snoc hp hlen hl hwpar 0)
              have hy0 : y = y.dropLast ++ [0] := by
                rw [← hj0]
                exact hysplit
              rw [← hy0] at hrow
              simp only [Nat.zero_mul, Nat.add_zero] at hrow
              refine ⟨⟨parentOf table env.base l, C.box.dropLast,
                  ((lcs[l]?).map fun (lc : LoopClasses) => lc.start).getD 0, m,
                  .node (env.base.nodes + k)⟩,
                hstarts _ (by rw [hc0, hst]; simp [hm, LiveRead.of]),
                _, y.dropLast, by rw [elcs, etab] at hpx; exact hpx, hwj.1, ?_⟩
              simp only [Array.getElem?_eq_getElem hl, Option.map_some, Option.getD_some]
              rw [hrow, parent_eq hp hlen hl, hm]
              rfl
          · simp only [beq_iff_eq, hj0, ↓reduceIte]
            have hj1 : 0 < y.getLast hyne := Nat.pos_of_ne_zero hj0
            have hprev := prev_pass hp hlen hl hy2 hj1
            rw [at_eq (env := env), elcs, etab, hprev, Option.map_some]
            simp only
            have hLtrip : L.trip = lcs[l].trip := by rw [← hLeq, htrip]
            have hjtrip : y.getLast hyne ∈ List.range' 1 L.trip 1 :=
              List.mem_range'.mpr ⟨y.getLast hyne - 1, by omega, by omega⟩
            obtain ⟨J, hJ, hy'b⟩ := prev_piece hne hwj.1 hwj.2 hjtrip
            rw [hJ] at hcr
            simp only at hcr
            obtain ⟨paths, hpaths, hcr⟩ := bind_ok.mp hcr
            simp only [pure, Except.pure, Except.ok.injEq] at hcr
            have hy'pass := List.mem_of_getElem? hprev
            obtain ⟨C', hC', hm', hy'C'⟩ := ((passList_spec hp hlen l hl).1 _).mp hy'pass
            obtain ⟨c', hc'l, hc'⟩ := List.getElem_of_mem (box_frame hl hC' hm')
            have hmeet : (C'.box, c') ∈ (Env.of cx index table (base cx.graph index) b lcs).meeting
                (some l) (C.box.dropLast ++ [⟨J.first - 1, J.step, J.count⟩]) := by
              refine (mem_meeting (env := Env.of cx index table (base cx.graph index) b lcs)
                rfl hp hlen).mpr ⟨(List.getElem?_eq_getElem hc'l).trans (congrArg some hc'), ?_⟩
              obtain ⟨B', hB', -⟩ := mem_boxInter.mpr ⟨hy'C', hy'b⟩
              simp [hB']
            obtain ⟨o, hfo, ho⟩ := filterMapM_ok hpaths _ hmeet
            obtain ⟨B, hB, hy'B⟩ := mem_boxInter.mpr ⟨hy'b, hy'C'⟩
            simp only [hB] at hfo
            have hfB : pointAt B (B.map fun _ => 0) ∈ points C'.box := by
              rw [pointAt_map]
              simp only [Nat.zero_mul, Nat.add_zero]
              exact (mem_boxInter.mp ⟨B, hB, firsts_mem hy'B⟩).2
            have hfp : firstPath cx.graph (passFrame lcs table.loops.length (some l)
                (pointAt B (B.map fun _ => 0))).inside L.paths =
                firstPath cx.graph (passFrame lcs table.loops.length (some l)
                  (y.dropLast ++ [y.getLast hyne - 1])).inside L.paths := by
              apply firstPath_congr
              intro P hP
              have hrows : P.selector ∈ marksOn cx table (base cx.graph index) l := by
                simp only [marksOn, List.mem_append]
                refine .inl (.inl (.inl (.inl (.inr ?_))))
                rw [hL]
                exact List.mem_map.mpr ⟨P, hP, rfl⟩
              exact marks_stable hcx hp hlen hl hrows hC' hm' hfB hy'C'
            rw [hfp] at hfo
            cases hq : firstPath cx.graph (passFrame lcs table.loops.length (some l)
                (y.dropLast ++ [y.getLast hyne - 1])).inside L.paths with
            | none =>
              rw [hq] at hfo
              cases hfo
            | some q =>
              simp only [hq] at hfo ⊢
              cases ha : (L.paths[q]?).bind (·.next[si]?) with
              | none =>
                rw [ha] at hfo
                cases hfo
              | some a =>
                simp only [ha, pure, Except.pure, Except.ok.injEq] at hfo ⊢
                refine ⟨_, rfl, fun r hr m hm => ?_⟩
                rw [List.mem_singleton] at hr
                subst hr
                obtain rfl : a = .node m := hm
                have hbl : l < b.loops.length := by omega
                have hb := hblock _ (List.getElem_mem hbl)
                refine ⟨_, by rw [← hcr]; exact List.mem_append_right _ (ho _ hfo.symm),
                  p - 1, _, hprev, hy'B, ?_⟩
                simp only [List.getElem?_eq_getElem hbl, Option.map_some, Option.getD_some,
                  Read.mk.injEq, true_and, and_true]
                omega

/-- Where `markedBoxes` accepts, `runsOn` accepts, each
frame it lists the frame of a pass in a marked box. -/
theorem runsOn_boxes (hcx : cx = Context.of cx.graph)
    (hp : passClasses cx index table (base cx.graph index) b fixed cutBound = .ok lcs)
    (hlen : b.loops.length = table.loops.length) {owner : Option ℕ} {rows : Graph.Rows}
    (hstable : ∀ l, owner = some l → rows ∈ marksOn cx table (base cx.graph index) l)
    {what : String} {Ds : List (List Progression)}
    (hD : (Env.of cx index table (base cx.graph index) b lcs).markedBoxes owner rows what =
      .ok Ds) :
    ∃ qs, (∀ what', (Env.of cx index table (base cx.graph index) b lcs).runsOn owner rows
        what' = .ok qs) ∧ ∀ q ∈ qs, ∃ y D, (passList lcs table.loops.length owner)[q]? = some y ∧
          D ∈ Ds ∧ y ∈ points D := by
  set env := Env.of cx index table (base cx.graph index) b lcs with henv
  have hsize := (passClasses_at hp hlen).1
  have hclass : ∀ y ∈ passList lcs table.loops.length owner, ∃ D ∈ frameBoxes lcs owner,
      y ∈ points D ∧ Graph.marks cx.graph (passInside lcs y table.loops.length owner) rows =
        Graph.marks cx.graph (passInside lcs (pointAt D (D.map fun _ => 0)) table.loops.length
          owner) rows := by
    intro y hy
    cases owner with
    | none =>
      simp only [passList, List.mem_singleton] at hy
      subst hy
      exact ⟨[], by simp [frameBoxes], by simp [points], rfl⟩
    | some l =>
      have hl : l < lcs.size := by
        by_contra hl
        rw [passList_past (by omega)] at hy
        exact absurd hy List.not_mem_nil
      obtain ⟨C, hC, hm, hyC⟩ := ((passList_spec hp hlen l hl).1 y).mp hy
      obtain ⟨tt, htt, -⟩ := points_pointAt hyC
      have hfirst := pointAt_mem (zeros_mem htt)
      rw [List.map_map] at hfirst
      exact ⟨C.box, box_frame hl hC hm, hyC,
        marks_stable hcx hp hlen hl (hstable l rfl) hC hm hyC hfirst⟩
  have elcs : env.lcs = lcs := rfl
  have etab : env.table = table := rfl
  have ecx : env.cx = cx := rfl
  have hmarks : ∀ q, q < (passList lcs table.loops.length owner).length → ∃ y,
      (passList lcs table.loops.length owner)[q]? = some y ∧ ∃ D ∈ frameBoxes lcs owner,
        y ∈ points D ∧ ∃ m, Graph.marks cx.graph (passInside lcs y table.loops.length owner)
          rows = some m ∧ (m = true → D ∈ Ds) := by
    intro q hq
    obtain ⟨y, hyq⟩ : ∃ y, (passList lcs table.loops.length owner)[q]? = some y :=
      ⟨_, List.getElem?_eq_getElem hq⟩
    obtain ⟨D, hDf, hyD, hmk⟩ := hclass y (List.mem_of_getElem? hyq)
    obtain ⟨o, ho, hoD⟩ := filterMapM_ok hD D hDf
    rw [ecx, elcs, etab] at ho
    cases hm : Graph.marks cx.graph (passInside lcs (pointAt D (D.map fun _ => 0))
        table.loops.length owner) rows with
    | none =>
      rw [hm] at ho
      cases ho
    | some m =>
      rw [hm] at ho
      simp only [pure, Except.pure, Except.ok.injEq] at ho
      refine ⟨y, hyq, D, hDf, hyD, m, by rw [hmk, hm], fun hmt => hoD D ?_⟩
      rw [← ho, hmt]
      rfl
  let g : ℕ → Option ℕ := fun q => match (passList lcs table.loops.length owner)[q]? with
    | some y => if Graph.marks cx.graph (passInside lcs y table.loops.length owner) rows =
        some true then some q else none
    | none => none
  refine ⟨(List.range (passList lcs table.loops.length owner).length).filterMap g,
    fun what' => ?_, ?_⟩
  · unfold Env.runsOn
    rw [size_eq (env := env) owner, elcs, etab]
    refine filterMapM_eq (g := g) ?_
    intro q hq
    obtain ⟨y, hyq, D, -, -, m, hm, -⟩ := hmarks q (List.mem_range.mp hq)
    rw [at_eq (env := env)]
    simp only [g, elcs, etab, ecx, hyq, Option.map_some, passFrame, hm]
    cases m <;> rfl
  · intro q hq
    obtain ⟨q', hq', he⟩ := List.mem_filterMap.mp hq
    obtain ⟨y, hyq, D, -, hyD, m, hm, hmD⟩ := hmarks q' (List.mem_range.mp hq')
    simp only [g, hyq, hm] at he
    cases m with
    | false => simp at he
    | true =>
      simp only [↓reduceIte, Option.some.injEq] at he
      subst he
      exact ⟨y, D, hyq, hmD rfl, hyD⟩

/-- Where `seedReads` accepts, `Env.seeds` accepts with node reads the class seed reads cover. -/
theorem seedReads_cover (hcx : cx = Context.of cx.graph)
    (hp : passClasses cx index table (base cx.graph index) b fixed cutBound = .ok lcs)
    (hlen : b.loops.length = table.loops.length)
    (hord : ordered index table (base cx.graph index) = .ok ()) {cs : List LiveRead}
    (hs : (Env.of cx index table (base cx.graph index) b lcs).seedReads = .ok cs) :
    ∃ seeds, (Env.of cx index table (base cx.graph index) b lcs).seeds = .ok seeds ∧
      ∀ r ∈ seeds, ∀ m, r.arg = .node m → ClassCovers lcs table.loops.length cs r := by
  set env := Env.of cx index table (base cx.graph index) b lcs with henv
  have elcs : env.lcs = lcs := rfl
  have etab : env.table = table := rfl
  have hsize := (passClasses_at hp hlen).1
  have okb : ∀ {α β : Type} (a : α) (k : α → Except Refusal β), (Except.ok a >>= k) = k a :=
    fun _ _ => rfl
  have hrow : ∀ {o : Option ℕ} {q : ℕ} {y : List ℕ},
      (passList lcs table.loops.length o)[q]? = some y →
      env.frameRow o q = (passFrame lcs table.loops.length o y).row := by
    intro o q y hy
    unfold Env.frameRow
    rw [at_eq (env := env), elcs, etab, hy]
    rfl
  have hown : ∀ {g : Option ℕ} {l : ℕ}, (∀ l', g = some l' → (base cx.graph index).loops ≤ l') →
      g.map (· - env.base.loops) = some l → g = some ((base cx.graph index).loops + l) := by
    intro g l hg hgl
    obtain ⟨g', rfl, hg'⟩ := Option.map_eq_some_iff.mp hgl
    have h1 := hg g' rfl
    have h2 : env.base.loops = (base cx.graph index).loops := rfl
    rw [Option.some.injEq]
    omega
  have htop : (passList lcs table.loops.length none)[0]? = some [] := by
    simp only [passList]
    rfl
  unfold Env.seedReads at hs
  simp only at hs
  obtain ⟨effs, heffs, hs⟩ := bind_ok.mp hs
  obtain ⟨calls, hcalls, hcs⟩ := bind_ok.mp hs
  simp only [pure, Except.pure, Except.ok.injEq] at hcs
  let P : List Read → Prop := fun s =>
    ∀ r ∈ s, ∀ m, r.arg = .node m → ClassCovers lcs table.loops.length cs r
  unfold Env.seeds
  simp only
  refine forIn_bind_ok P P (fun r hr => absurd hr List.not_mem_nil) ?_ ?_
  · rintro ⟨e, i⟩ hx s hs'
    have he : table.effects[i]? = some e := List.mem_zipIdx_iff_getElem?.mp hx
    obtain ⟨zs, hz, hzs⟩ := flatMapM_ok_mem heffs (e, i) hx
    obtain ⟨Ds, hDs, hz⟩ := bind_ok.mp hz
    have hstab : ∀ l, e.owner.map (· - env.base.loops) = some l →
        e.selector ∈ marksOn cx table (base cx.graph index) l := fun l hl =>
      effect_marksOn cx (List.mem_of_getElem? he)
        (hown (fun l' hl' => ((ordered_effect hord he).1 l' hl').1) hl)
    obtain ⟨qs, hqs, hqsD⟩ := runsOn_boxes hcx hp hlen hstab hDs
    simp only [← henv] at hqs
    simp only [hqs, okb]
    refine forIn_yield P hs' fun q hq s hs => ?_
    refine forIn_yield P hs fun a ha s hs => ?_
    obtain ⟨y, D, hyq, hD, hyD⟩ := hqsD q hq
    cases a with
    | const v => exact ⟨s, rfl, hs⟩
    | node m =>
      obtain ⟨ws, hws, hwz⟩ := flatMapM_ok_mem hz D hD
      obtain ⟨o, ho, hoW⟩ := filterMapM_ok hws (.node m) ha
      cases hrd : env.ready (e.owner.map (· - env.base.loops)) (m - env.base.nodes) with
      | none =>
        simp only [hrd] at ho
        cases ho
      | some rd =>
        simp only [hrd, pure, Except.pure, Except.ok.injEq] at ho
        simp only [hrd]
        refine ⟨_, rfl, fun r hr => ?_⟩
        rcases List.mem_append.mp hr with hr | hr
        · exact hs r hr
        · rw [List.mem_singleton] at hr
          subst hr
          intro _ _
          refine ⟨⟨e.owner.map (· - env.base.loops), D, rd, m, .effect (env.base.effects + i)⟩,
            ?_, q, y, hyq, hyD, by rw [hrow hyq]⟩
          rw [← hcs]
          exact List.mem_append_left _ (List.mem_append_left _
            (List.mem_append_left _ (hzs _ (hwz _ (hoW _ ho.symm)))))
  · intro s1 hs1
    refine forIn_bind_ok P P hs1 ?_ ?_
    · rintro ⟨c, i⟩ hx s hs'
      have hc : table.calls[i]? = some c := List.mem_zipIdx_iff_getElem?.mp hx
      obtain ⟨zs, hz, hzs⟩ := flatMapM_ok_mem hcalls (c, i) hx
      obtain ⟨Ds, hDs, hz⟩ := bind_ok.mp hz
      simp only [pure, Except.pure, Except.ok.injEq] at hz
      have hstab : ∀ l, c.owner.map (· - env.base.loops) = some l →
          c.selector ∈ marksOn cx table (base cx.graph index) l := fun l hl =>
        call_marksOn cx (List.mem_of_getElem? hc)
          (hown (fun l' hl' => ((ordered_call hord hc).1 l' hl').1) hl)
      obtain ⟨qs, hqs, hqsD⟩ := runsOn_boxes hcx hp hlen hstab hDs
      simp only [← henv] at hqs
      simp only [hqs, okb]
      refine forIn_yield P hs' fun q hq s hs => ?_
      obtain ⟨y, D, hyq, hD, hyD⟩ := hqsD q hq
      refine ⟨_, rfl, fun r hr => ?_⟩
      rcases List.mem_append.mp hr with hr | hr
      · exact hs r hr
      · obtain ⟨⟨a, j⟩, ha, rfl⟩ := List.mem_map.mp hr
        intro m hm
        obtain rfl : a = .node m := hm
        refine ⟨⟨c.owner.map (· - env.base.loops), D,
          if env.cx.passes c.table j then env.row (m - env.base.nodes)
          else ((env.body.calls[i]?).map (·.row)).getD 0, m, .call (env.base.calls + i)⟩, ?_,
          q, y, hyq, hyD, by rw [hrow hyq]⟩
        rw [← hcs]
        refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ ?_))
        rw [← hz] at hzs
        exact hzs _ (List.mem_flatMap.mpr ⟨D, hD, List.mem_filterMap.mpr ⟨_, ha, rfl⟩⟩)
    · intro s2 hs2
      have hrow0 : (passFrame lcs table.loops.length none []).row = 0 := by
        simp [passFrame, passRow]
      refine forIn_bind_ok P P hs2 ?_ ?_
      · rintro ⟨node, k⟩ hx s hs
        have hk : table.nodes[k]? = some node := List.mem_zipIdx_iff_getElem?.mp hx
        have hkl : k < table.nodes.length := (List.getElem?_eq_some_iff.mp hk).1
        have hsc : (env.scopes[k]?).getD none = scope table ((base cx.graph index).nodes + k) :=
          scopes_of hkl
        dsimp only
        by_cases href : refuses node = true
        · simp only [href, ↓reduceIte]
          refine forIn_yield P hs fun q hq s hs => ?_
          by_cases hrun : env.runs k q = true
          · simp only [hrun, ↓reduceIte]
            refine ⟨_, rfl, fun r hr => ?_⟩
            rcases List.mem_append.mp hr with hr | hr
            · exact hs r hr
            · rw [List.mem_singleton] at hr
              subst hr
              rw [List.mem_range, size_eq (env := env), elcs, etab] at hq
              obtain ⟨y, hyq⟩ : ∃ y, (passList lcs table.loops.length
                  ((env.scopes[k]?).getD none))[q]? = some y :=
                ⟨_, List.getElem?_eq_getElem hq⟩
              have hry : env.runsAt k (passFrame lcs table.loops.length
                  ((env.scopes[k]?).getD none) y) = true := by
                have := hrun
                unfold Env.runs at this
                rw [at_eq (env := env), elcs, etab, hyq] at this
                exact this
              obtain ⟨D, hD, hyD, hrD⟩ : ∃ D ∈ frameBoxes lcs ((env.scopes[k]?).getD none),
                  y ∈ points D ∧ env.runsAt k (passFrame lcs table.loops.length
                    ((env.scopes[k]?).getD none) (pointAt D (D.map fun _ => 0))) = true := by
                rw [hsc] at hyq hry ⊢
                cases hs' : scope table ((base cx.graph index).nodes + k) with
                | none =>
                  rw [hs'] at hyq hry
                  have hy0 : y = [] := by
                    have := List.mem_of_getElem? hyq
                    simpa [passList] using this
                  subst hy0
                  exact ⟨[], by simp [frameBoxes], by simp [points], hry⟩
                | some l =>
                  rw [hs'] at hyq hry
                  have hl : l < lcs.size := by
                    by_contra hl
                    rw [passList_past (by omega)] at hyq
                    simp at hyq
                  obtain ⟨C, hC, hm, hyC⟩ :=
                    ((passList_spec hp hlen l hl).1 y).mp (List.mem_of_getElem? hyq)
                  obtain ⟨tt, htt, -⟩ := points_pointAt hyC
                  have hfirst : pointAt C.box (C.box.map fun _ => 0) ∈ points C.box := by
                    have := pointAt_mem (zeros_mem htt)
                    rwa [List.map_map] at this
                  refine ⟨C.box, box_frame hl hC hm, hyC, ?_⟩
                  have hst := runsAt_class hcx hp hlen hkl hs' hl hC hm hyC
                    hfirst
                  rw [← henv] at hst
                  rw [← hst]
                  exact hry
              intro _ _
              refine ⟨⟨(env.scopes[k]?).getD none, D, env.row k, env.base.nodes + k, .run⟩, ?_,
                q, y, hyq, hyD, by rw [hrow hyq]⟩
              rw [← hcs]
              refine List.mem_append_left _ (List.mem_append_right _ ?_)
              refine List.mem_flatMap.mpr ⟨(node, k), hx, ?_⟩
              simp only [href, ↓reduceIte]
              exact List.mem_map.mpr ⟨D, List.mem_filter.mpr ⟨hD, hrD⟩, rfl⟩
          · simp only [hrun]
            exact ⟨s, rfl, hs⟩
        · simp only [href]
          exact ⟨s, rfl, hs⟩
      · intro s3 hs3
        have htops : ∀ r ∈ (if env.index > 0 then
            env.table.results.filterMap (LiveRead.of none [] ((env.table.results.map fun
              | .node m => (env.ready none (m - env.base.nodes)).getD 0
              | .const _ => 0).foldl max 0) .answer) ++
              (if env.table.protocol matches .args then
                env.keyed.map fun m =>
                  (⟨none, [], (env.keyed.map fun m =>
                    env.row (m - env.base.nodes)).foldl max 0, m, .answer⟩ : LiveRead)
              else [])
            else []), r ∈ cs := by
          intro r hr
          rw [← hcs]
          exact List.mem_append_right _ hr
        by_cases hi : env.index > 0
        · by_cases hargs : env.table.protocol = .args
          · simp only [hi, ↓reduceIte, hargs, pure, Except.pure]
            refine ⟨_, rfl, fun r hr => ?_⟩
            rcases List.mem_append.mp hr with hr | hr
            · rcases List.mem_append.mp hr with hr | hr
              · exact hs3 r hr
              · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hr
                intro m hm
                obtain rfl : a = .node m := hm
                refine ⟨⟨none, [], _, m, .answer⟩, htops _ ?_, 0, [], htop, by simp [points],
                  by rw [hrow0, Nat.zero_add]⟩
                simp only [hi, ↓reduceIte, hargs]
                exact List.mem_append_left _ (List.mem_filterMap.mpr ⟨_, ha, rfl⟩)
            · obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hr
              intro _ _
              refine ⟨⟨none, [], _, m, .answer⟩, htops _ ?_, 0, [], htop, by simp [points],
                by rw [hrow0, Nat.zero_add]⟩
              simp only [hi, ↓reduceIte, hargs]
              exact List.mem_append_right _ (List.mem_map.mpr ⟨m, hm, rfl⟩)
          · simp only [hi, ↓reduceIte, pure, Except.pure, Bool.false_eq_true]
            refine ⟨_, rfl, fun r hr => ?_⟩
            rcases List.mem_append.mp hr with hr | hr
            · exact hs3 r hr
            · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hr
              intro m hm
              obtain rfl : a = .node m := hm
              refine ⟨⟨none, [], _, m, .answer⟩, htops _ ?_, 0, [], htop, by simp [points],
                by rw [hrow0, Nat.zero_add]⟩
              simp only [hi, ↓reduceIte]
              exact List.mem_append_left _ (List.mem_filterMap.mpr ⟨_, ha, rfl⟩)
        · simp only [hi, ↓reduceIte, pure, Except.pure]
          exact ⟨_, rfl, hs3⟩

/-- Class liveness accepted is closed under the reads of its table. Every
node live in a frame runs there, and every seed read and every read of
a live node names a node live where it is read, recorded with its row. -/
theorem classLiveness_closed (hcx : cx = Context.of cx.graph)
    (hp : passClasses cx index table (base cx.graph index) b fixed cutBound = .ok lcs)
    (hlen : b.loops.length = table.loops.length)
    (hord : ordered index table (base cx.graph index) = .ok ())
    (hblock : ∀ L ∈ b.loops, 0 < L.block) {env : Env}
    (henv : env = Env.of cx index table (base cx.graph index) b lcs)
    {cl : ClassLiveness} (h : classLiveness env = .ok cl) : cl.Closed env := by
  subst henv
  set env := Env.of cx index table (base cx.graph index) b lcs with henv
  unfold ClassLiveness.Closed
  unfold classLiveness at h
  simp only at h
  obtain ⟨cseeds, hcseeds, h⟩ := bind_ok.mp h
  obtain ⟨s1, -, h⟩ := bind_ok.mp h
  obtain ⟨s2, -, h⟩ := bind_ok.mp h
  obtain ⟨⟨⟩, hruns, h⟩ := bind_ok.mp h
  obtain ⟨followed, hfol, h⟩ := bind_ok.mp h
  obtain ⟨reads1, hloop, h⟩ := bind_ok.mp h
  have hfinal : cl.live = s2.live ∧ ∀ x ∈ reads1.1.toList, x ∈ cl.reads.toList := by
    have grown : ∀ {l : List ℕ} {f : ℕ → Array LiveRead →
        Except Refusal (ForInStep (Array LiveRead))} {res : Array LiveRead},
        (∀ a s s', f a s = .ok s' → ∃ t, s' = .yield t ∧ ∀ x ∈ s.toList, x ∈ t.toList) →
        forIn l reads1.1 f = .ok res → ∀ x ∈ reads1.1.toList, x ∈ res.toList := by
      intro l f res hf hl x hx
      obtain ⟨ss, hlen', h0, hN, hstep⟩ := forIn_states (fun a s s' heq => by
        obtain ⟨t, ht, -⟩ := hf a s _ heq
        cases ht) hl
      refine states_grow (mem := fun x (s : Array LiveRead) => x ∈ s.toList)
        (fun i s s' hs hs' x hx => ?_) 0 _ _ _ (Nat.zero_le _) h0 hN x hx
      have hi : i < l.length := by
        have := (List.getElem?_eq_some_iff.mp hs').1
        omega
      obtain ⟨t, t', ht, ht', hft⟩ := hstep i hi
      rw [hs] at ht
      cases ht
      rw [hs'] at ht'
      cases ht'
      obtain ⟨u, hu, hsub⟩ := hf _ _ _ hft
      cases hu
      exact hsub x hx
    split at h <;> split at h <;> first
      | (simp only [pure, Except.pure, Except.ok.injEq] at h
         subst h
         exact ⟨rfl, fun x hx => hx⟩)
      | (obtain ⟨reads2, hloop2, h⟩ := bind_ok.mp h
         simp only [pure, Except.pure, Except.ok.injEq] at h
         subst h
         refine ⟨rfl, grown (fun a s s' hf => ?_) hloop2⟩
         split at hf
         · simp only [pure, Except.pure, Except.ok.injEq] at hf
           subst hf
           exact ⟨_, rfl, fun x hx => by simp [hx]⟩
         · simp only [pure, Except.pure, Except.ok.injEq] at hf
           subst hf
           exact ⟨_, rfl, fun x hx => hx⟩)
  obtain ⟨hlive, hsub⟩ := hfinal
  obtain ⟨ss, hsslen, h0, hN, hstep⟩ := forIn_states (by yields) hloop
  have hstepped : ∀ i (hi : i < (cseeds ++ followed).length), ∃ u u' k box,
      ss[i]? = some u ∧ ss[i + 1]? = some u' ∧
      env.readKey (cseeds ++ followed)[i] = .ok (k, box) ∧
      u'.1 = u.1.push (cseeds ++ followed)[i] ∧
      ((k, box) ∈ u.2 ∧ u'.2 = u.2 ∨
        ∃ cs, env.boxTargets (cseeds ++ followed)[i] k box = .ok cs ∧
          (∀ c ∈ cs, isLive s2.live k c = true) ∧ u'.2 = u.2.insert (k, box)) := by
    intro i hi
    obtain ⟨u, u', hu, hu', hf⟩ := hstep i hi
    obtain ⟨⟨k, box⟩, hkey, hf⟩ := bind_ok.mp hf
    refine ⟨u, u', k, box, hu, hu', hkey, ?_⟩
    simp only at hf
    split at hf
    · rename_i hnew
      obtain ⟨cs, hcs, hf⟩ := bind_ok.mp hf
      obtain ⟨⟨⟩, hreq, hf⟩ := bind_ok.mp hf
      rw [require_ok, List.all_eq_true] at hreq
      simp only [pure, Except.pure, Except.ok.injEq, ForInStep.yield.injEq] at hf
      subst hf
      exact ⟨rfl, .inr ⟨cs, hcs, hreq, rfl⟩⟩
    · rename_i hold
      simp only [pure, Except.pure, Except.ok.injEq, ForInStep.yield.injEq] at hf
      subst hf
      simp only [Bool.not_eq_true'] at hold
      exact ⟨rfl, .inl ⟨Std.HashSet.mem_iff_contains.mpr (by simpa using hold), rfl⟩⟩
  have hinv : ∀ (i : ℕ) (t : Array LiveRead × Std.HashSet (ℕ × List Progression)),
      ss[i]? = some t →
      ∀ key ∈ t.2, ∃ r cs, env.boxTargets r key.1 key.2 = .ok cs ∧
        ∀ c ∈ cs, isLive s2.live key.1 c = true := by
    refine states_inv h0 (fun key hkey => absurd hkey Std.HashSet.not_mem_empty) ?_
    intro i t t' ht ht' hP key hkey
    have hi : i < (cseeds ++ followed).length := by
      have := (List.getElem?_eq_some_iff.mp ht').1
      omega
    obtain ⟨u, u', k, box, hu, hu', -, -, hcase⟩ := hstepped i hi
    rw [ht] at hu
    cases hu
    rw [ht'] at hu'
    cases hu'
    rcases hcase with ⟨-, heq⟩ | ⟨cs, hcs, hall, heq⟩
    · rw [heq] at hkey
      exact hP key hkey
    · rw [heq, Std.HashSet.mem_insert] at hkey
      rcases hkey with hk | hk
      · obtain rfl := eq_of_beq hk
        exact ⟨_, cs, hcs, hall⟩
      · exact hP key hk
  have recorded : ∀ r ∈ cseeds ++ followed, ∃ k cs, env.liveTargets r = .ok (k, cs) ∧
      (∀ c ∈ cs, isLive s2.live k c = true) ∧ r ∈ reads1.1.toList := by
    intro r hr
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hr
    obtain ⟨u, u', k, box, hu, hu', hkey, hpush, hcase⟩ := hstepped i hi
    obtain ⟨cs, hcs, hall⟩ : ∃ cs, env.boxTargets (cseeds ++ followed)[i] k box = .ok cs ∧
        ∀ c ∈ cs, isLive s2.live k c = true := by
      rcases hcase with ⟨hmem, -⟩ | ⟨cs, hcs, hall, -⟩
      · obtain ⟨r, cs, hcs, hall⟩ := hinv i u hu (k, box) hmem
        exact ⟨cs, boxTargets_read hcs, hall⟩
      · exact ⟨cs, hcs, hall⟩
    refine ⟨k, cs, ?_, hall, ?_⟩
    · rw [Env.liveTargets, hkey]
      simp only [bind, Except.bind, hcs, pure, Except.pure]
    · have hin : (cseeds ++ followed)[i] ∈ u'.1.toList := by
        rw [hpush]
        simp
      exact states_grow (mem := fun x (s : Array LiveRead × Std.HashSet (ℕ × List Progression)) =>
          x ∈ s.1.toList)
        (fun j s s' hs hs' x hx => by
          have hj : j < (cseeds ++ followed).length := by
            have := (List.getElem?_eq_some_iff.mp hs').1
            omega
          obtain ⟨v, v', -, -, hv, hv', -, hpush', -⟩ := hstepped j hj
          rw [hs] at hv
          cases hv
          rw [hs'] at hv'
          cases hv'
          rw [hpush']
          simp [hx])
        (i + 1) _ _ _ (by omega) hu' hN _ hin
  have hpairs : ∀ k c, isLive s2.live k c = true →
      (k, c) ∈ (List.range s2.live.counts.size).flatMap fun k =>
        ((List.range (s2.live.counts.getD k 0)).filter (isLive s2.live k)).map (k, ·) := by
    intro k c hkc
    obtain ⟨n, hn, hc⟩ := LiveBits.has_iff.mp (isLive_has hkc)
    have hk := (Array.getElem?_eq_some_iff.mp hn).1
    simp only [List.mem_flatMap, List.mem_range, List.mem_map, List.mem_filter, Prod.mk.injEq]
    refine ⟨k, hk, c, ⟨?_, hkc⟩, rfl, rfl⟩
    rw [Array.getD_eq_getD_getElem?, hn, Option.getD_some]
    exact hc
  have hmono : ∀ {A B : List LiveRead} {rd : Read}, (∀ x ∈ A, x ∈ B) →
      ClassCovers lcs table.loops.length A rd → ClassCovers lcs table.loops.length B rd := by
    rintro A B rd hAB ⟨r', hr', q, x, hq, hx, he⟩
    exact ⟨r', hAB _ hr', q, x, hq, hx, he⟩
  have hread : ∀ rd, (∀ m, rd.arg = .node m →
      ClassCovers lcs table.loops.length (cseeds ++ followed) rd) → ∃ t,
      env.target rd = .ok t ∧ ∀ k q, t = some (k, q) →
        cl.Live env k q ∧ cl.Reads env k q rd.row := by
    intro rd hcov
    cases harg : rd.arg with
    | const v => exact ⟨none, by unfold Env.target; rw [harg]; rfl, fun _ _ h => by cases h⟩
    | node m =>
      obtain ⟨r', hr', q, x, hq, hx, rfl⟩ := hcov m harg
      obtain ⟨k, cs, ht, hlivecs, hrin⟩ := recorded r' hr'
      obtain ⟨p, ht', c, hc, D, y, hD, hy, hyD⟩ := liveTargets_frame hcx hp hlen ht hq hx
        ((passFrame lcs table.loops.length r'.scope x).row + r'.off)
      refine ⟨_, ht', fun k' p' hkp => ?_⟩
      simp only [Option.some.injEq, Prod.mk.injEq] at hkp
      obtain ⟨rfl, rfl⟩ := hkp
      refine ⟨?_, ?_⟩
      · unfold Heka.Check.ClassLiveness.Live
        rw [hlive]
        exact ⟨c, D, y, hD, hy, hyD, hlivecs c hc⟩
      · unfold Heka.Check.ClassLiveness.Reads
        exact ⟨_, ⟨r', hsub _ hrin, q, x, hq, hx, rfl⟩, ht', rfl⟩
  obtain ⟨seeds, hseeds, hcov⟩ := seedReads_cover hcx hp hlen hord hcseeds
  have hsize : env.scopes.size = table.nodes.length := by
    simp [henv, Env.of]
  refine ⟨seeds, hseeds, fun k p hkp => ?_, fun r hr => ?_, fun k p hkp => ?_⟩
  · obtain ⟨c, D, y, hD, hy, hyD, hkc⟩ := hkp
    rw [hlive] at hkc
    have hbody := forIn_each (by yields) hruns _ (hpairs k c hkc)
    simp only at hbody
    rw [classBox_eq (env := env) (by rw [henv]; rfl), hD] at hbody
    obtain ⟨⟨⟩, hreq, -⟩ := bind_ok.mp hbody
    rw [require_ok] at hreq
    unfold Env.runs
    rw [at_eq (env := env), hy, Option.map_some]
    simp only
    cases hsc : (env.scopes[k]?).getD none with
    | none =>
      rw [hsc] at hy hD hreq
      have hy0 : y = [] := by
        have := List.mem_of_getElem? hy
        simpa [passList] using this
      have hD0 : D = [] := by
        have := List.mem_of_getElem? hD
        simpa [frameBoxes] using this
      subst hy0
      subst hD0
      exact hreq
    | some l =>
      rw [hsc] at hy hD hreq
      have hk : k < table.nodes.length := by
        by_contra hkn
        rw [Array.getElem?_eq_none_iff.mpr (by omega)] at hsc
        cases hsc
      have hsc' : scope table ((base cx.graph index).nodes + k) = some l := by
        rw [← scopes_of (cx := cx) (index := index) (b := b) (lcs := lcs) hk]
        exact hsc
      have hD' : (frameBoxes lcs (some l))[c]? = some D := hD
      have hl : l < lcs.size := by
        by_contra hl
        simp [frameBoxes, Array.getElem?_eq_none_iff.mpr (show lcs.size ≤ l by omega)] at hD'
      obtain ⟨C, hC, hm, rfl⟩ := frameBoxes_mem hl D (List.mem_of_getElem? hD')
      obtain ⟨tt, htt, -⟩ := points_pointAt hyD
      have hfirst : pointAt C.box (C.box.map fun _ => 0) ∈ points C.box := by
        have := pointAt_mem (zeros_mem htt)
        rwa [List.map_map] at this
      have hst := runsAt_class hcx hp hlen hk hsc' hl hC hm hyD hfirst
      rw [← henv] at hst
      show env.runsAt k (passFrame lcs table.loops.length (some l) y) = true
      rw [hst]
      exact hreq
  · exact hread r fun m hm => hmono (fun x hx => List.mem_append_left _ hx) (hcov r hr m hm)
  · obtain ⟨c, D, y, hD, hy, hyD, hkc⟩ := hkp
    rw [hlive] at hkc
    obtain ⟨crs, hcrs, hsubr⟩ := flatMapM_ok_mem hfol _ (hpairs k c hkc)
    simp only at hcrs
    by_cases hk : k < table.nodes.length
    · have hsc : (env.scopes[k]?).getD none = scope table ((base cx.graph index).nodes + k) :=
        scopes_of hk
      rw [hsc] at hD hy
      obtain ⟨rs, hrs, hcovs⟩ := classReads_cover hcx hp hlen hblock hk hcrs
        (fun r hr => by
          obtain ⟨n, cs, hn, -⟩ := recorded r (List.mem_append_right _ (hsubr r hr))
          exact ⟨(n, cs), hn⟩) hD hy hyD
      exact ⟨rs, hrs, fun r hr => hread r fun m hm =>
        hmono (fun x hx => List.mem_append_right _ (hsubr x hx)) (hcovs r hr m hm)⟩
    · refine ⟨[], ?_, fun r hr => absurd hr List.not_mem_nil⟩
      unfold Env.stepReads
      rw [show env.table.nodes[k]? = none from List.getElem?_eq_none_iff.mpr (by
        show table.nodes.length ≤ k
        omega)]
      rfl

end Classes

end Heka.Sound
