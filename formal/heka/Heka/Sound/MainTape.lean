-- SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
-- SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
-- SPDX-License-Identifier: MIT OR Apache-2.0

module

public import Heka.Sound.Held.Streams
public import Heka.Sound.Keys
public import Heka.Sound.Publics
public import Heka.Sound.Sweep

/-!
# The main table's tape

The end theorems must name the inputs G runs on, and the trace is where they come from. We build a
tape that the main table's trace holds, laid out from a list of inputs the way G's run lays inputs
out, whose public inputs read as the trace's public vector (`Held.Seat.main_tape`).

A slot of the tape is read by inputs of the main table and by elements of its streams' tapes. The
checker's `tape` gives each slot at most one reader, and it keeps free the slot after a `gf256`,
which takes two (`readers_apart`). Each reader then wants one value that the trace holds for it
(`Held.InputWant`, `Held.ElementWant`). An input C commits wants the value its own cells hold. An
input C commits nowhere wants the value of the one stream row that reads it (`tape_once`). An
element wants the value its stream's cells hold in its iteration. Every reader has such a value
(`Held.inputWant_exists`, `Held.elementWant_exists`).

`build` lays each wanted value at its slot (`build_get`). The result is a padded tape, and `layout`
lays out exactly the padded tapes from lists of inputs (`padded_layout`, `layout_getElem?`). The
trace holds this tape, and the limbs of its public inputs are the values of the cells `slots` reads
them off (`Held.Seat.main_tape`). These are the inputs the end theorems run G on.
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

/-- The slots input `node` reads off the tape. -/
def inputSlots (node : Graph.Node) : List ℕ :=
  match node.op with
  | .input slot => tapeSlots node.ty slot
  | _ => []

/-- The slots element `j` of tape `x` reads, the stream's type `ty`. -/
def elementSlots (ty : Graph.Scalar) (x : ℕ × Graph.Tape) (j : ℕ) : List ℕ :=
  if 0 ≤ (x.2.base : ℤ) + x.2.stride * j then tapeSlots ty ((x.2.base : ℤ) + x.2.stride * j).toNat
  else []

/-- Input `k` of the table reads tape slot `p`. -/
def inputAt (env : Env) (p k : ℕ) : Prop :=
  ∃ hk : k < env.table.nodes.length, env.table.nodes[k].op = .input p

/-- Element `j` of tape `x` of the table reads tape slot `p`. -/
def elementAt (env : Env) (p : ℕ) (x : ℕ × Graph.Tape) (j : ℕ) : Prop :=
  x ∈ env.table.tapes ∧ j < x.2.count ∧ 0 ≤ (x.2.base : ℤ) + x.2.stride * j ∧
    ((x.2.base : ℤ) + x.2.stride * j).toNat = p

/-- Stream `s` reads node `m` off its arguments in its iteration `j`. -/
def streamReads (env : Env) (s j m : ℕ) : Prop :=
  (env.table.nodes[s]?).map (·.op) = some .stream ∧
    env.table.tapes.find? (·.1 == env.base.nodes + s) = none ∧
    (env.table.nodes[s]?).bind (·.args[j]?) = some (.node m)

/-- A value that input `k` of a held seat may take on the tape. It has the input's type and fits
it. Where C commits the input, the input's faces hold the value on its row. Where C commits it
nowhere, the faces of the stream element that reads it hold the value. -/
def Held.InputWant (H : Held) (k : ℕ) (v : Graph.Value) : Prop :=
  v.scalar = ((H.env.table.nodes[k]?).map (·.ty)).getD (.int 0) ∧ Fits v ∧
    (faceOf H.env k ≠ none → H.row k 0 < 2 ^ H.nv →
      Hold (H.view (H.row k 0)) (H.faces.getD k default) v) ∧
    (faceOf H.env k = none → ∀ s j, streamReads H.env s j (H.env.base.nodes + k) →
      H.row s j < 2 ^ H.nv → Hold (H.view (H.row s j)) (H.faces.getD s default) v)

/-- A value that element `j` of tape `x` of a held seat may take. It has the stream's type and fits
it, and the stream's faces hold it on the stream's row in the element's iteration. -/
def Held.ElementWant (H : Held) (x : ℕ × Graph.Tape) (j : ℕ) (v : Graph.Value) : Prop :=
  (∀ node, H.env.table.nodes[x.1 - H.env.base.nodes]? = some node → v.scalar = node.ty) ∧
    Fits v ∧
    (v.slots = 2 → ((H.env.table.nodes[x.1 - H.env.base.nodes]?).map (·.ty)).getD (.int 0) =
      .field .gf256) ∧
    (∀ node, H.env.table.nodes[x.1 - H.env.base.nodes]? = some node → node.op = .stream →
      H.row (x.1 - H.env.base.nodes) (x.2.first + j) < 2 ^ H.nv →
      Hold (H.view (H.row (x.1 - H.env.base.nodes) (x.2.first + j)))
        (H.faces.getD (x.1 - H.env.base.nodes) default) v)

theorem layout_getElem? (vs : List Graph.Value) (s : ℕ) :
    ((Graph.layout vs)[s]?).join = (vs.zip ((vs.map Graph.Value.slots).scanl (· + ·) 0)).findSome?
      (fun x => if x.2 = s then some x.1 else none) := by
  have hnone : ∀ (ws : List Graph.Value) (b c : ℕ), c < b →
      (ws.zip ((ws.map Graph.Value.slots).scanl (· + ·) b)).findSome?
        (fun x => if x.2 = c then some x.1 else none) = none := by
    intro ws
    induction ws with
    | nil => intro b c _; rfl
    | cons w ws ih =>
      intro b c hc
      rw [List.map_cons, List.scanl_cons, List.zip_cons_cons, List.findSome?_cons]
      simp only [show b ≠ c by omega, ↓reduceIte]
      exact ih _ _ (by omega)
  have hpos : ∀ v : Graph.Value, 1 ≤ v.slots := by
    intro v
    unfold Graph.Value.slots
    split <;> omega
  have key : ∀ (vs : List Graph.Value) (a s : ℕ), ((Graph.layout vs)[s]?).join =
      (vs.zip ((vs.map Graph.Value.slots).scanl (· + ·) a)).findSome?
        (fun x => if x.2 = a + s then some x.1 else none) := by
    intro vs
    induction vs with
    | nil => intro a s; simp [Graph.layout]
    | cons v vs ih =>
      intro a s
      have hv := hpos v
      rw [List.map_cons, List.scanl_cons, List.zip_cons_cons, List.findSome?_cons]
      have hl : Graph.layout (v :: vs) =
          (some v :: List.replicate (v.slots - 1) none) ++ Graph.layout vs := by
        simp [Graph.layout]
      rw [hl]
      rcases Nat.eq_zero_or_pos s with rfl | hs
      · simp
      · simp only [show a ≠ a + s by omega, ↓reduceIte]
        by_cases hlt : s < v.slots
        · obtain ⟨s', rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
          rw [List.getElem?_append_left (by simp; omega), hnone _ _ _ (by omega),
            List.getElem?_cons_succ, List.getElem?_replicate]
          split <;> rfl
        · rw [List.getElem?_append_right (by simp; omega), ih (a + v.slots)]
          simp only [List.length_cons, List.length_replicate]
          congr 1
          funext x
          congr 1
          apply propext
          omega
  simpa using key vs 0 s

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

/-- The faces of a node C commits hold, on each row of the trace, some value of the node's type
that fits it. -/
theorem Held.committed_value {H : Held} (hf : H.Facts) {k : ℕ} {p : Certificate.Place}
    (hfo : faceOf H.env k = some p) (hk : k < H.env.table.nodes.length) {R : ℕ}
    (hR : R < 2 ^ H.nv) :
    ∃ v : Graph.Value, v.scalar = H.env.table.nodes[k].ty ∧ Fits v ∧
      Hold (H.view R) (H.faces.getD k default) v := by
  rw [faceOf_eq] at hfo
  have hp : p ∈ H.env.body.faces := List.mem_of_find?_eq_some hfo
  have hpidx : p.index = H.env.base.nodes + k := by simpa using List.find?_some hfo
  rw [faces_committed hf.pass hf.facesOk hk hp hpidx hfo]
  simp only [Held.view_through]
  exact hf.placedSome p hp _
    (by rw [hpidx, Nat.add_sub_cancel_left, List.getElem?_eq_getElem hk]) R hR

/-- A value of a node's type that fits it. -/
theorem Held.typed_value {H : Held} (hf : H.Facts) {k : ℕ} (hk : k < H.env.table.nodes.length) :
    ∃ v : Graph.Value, v.scalar = H.env.table.nodes[k].ty ∧ Fits v := by
  obtain ⟨v, hv, hfit, -, -⟩ :=
    ofNumber_fits (hf.arith _ (List.getElem_mem hk)) (n := 0) (Nat.two_pow_pos _)
  exact ⟨v, ofNumber_scalar hv, hfit⟩

/-- An input or a stream C commits nowhere has no faces: they hold every value. -/
theorem Held.faces_free {H : Held} (hf : H.Facts) {k : ℕ} (hk : k < H.env.table.nodes.length)
    (hop : (∃ s, H.env.table.nodes[k].op = .input s) ∨ H.env.table.nodes[k].op = .stream)
    (hfo : faceOf H.env k = none) (R : ℕ) (v : Graph.Value) :
    Hold (H.view R) (H.faces.getD k default) v := by
  rw [faces_kept hf.pass hk (by rcases hop with h | h; exact .inl h; exact .inr (.inr (.inl h)))]
  have hown : ownFaces H.env H.o (H.env.base.nodes + k) H.env.table.nodes[k].ty = none := by
    unfold ownFaces
    rw [faceOf_eq] at hfo
    rw [hfo]
    rfl
  rw [hown]
  exact hold_empty _ _

/-- The main table's response opens no state. -/
theorem pairOpened_main {env : Env} (h0 : env.index = 0) {opens : List ℕ}
    (h : pairOpened env = .ok opens) : opens = [] := by
  unfold pairOpened at h
  simp only [h0, beq_self_eq_true, Bool.true_or, ↓reduceIte, pure, Except.pure,
    Except.ok.injEq] at h
  exact h.symm

theorem eq_of_mem_le_one {α : Type} {l : List α} (h : l.length ≤ 1) {a b : α} (ha : a ∈ l)
    (hb : b ∈ l) : a = b := by
  match l, h with
  | [], _ => exact absurd ha List.not_mem_nil
  | [x], _ =>
    rw [List.mem_singleton] at ha hb
    rw [ha, hb]

/-- `tape` accepted: an input C commits nowhere is an element of one stream row at most. -/
theorem tape_once {env : Env} (h : tape env = .ok ()) {m : ℕ}
    (hm : m ∈ inputsBySlot env.table env.base.nodes)
    (hfree : faceOf env (m - env.base.nodes) = none) {s s' j j' : ℕ}
    (hs : (env.table.nodes[s]?).map (·.op) = some .stream)
    (ht : env.table.tapes.find? (·.1 == env.base.nodes + s) = none)
    (hj : (env.table.nodes[s]?).bind (·.args[j]?) = some (.node m))
    (hs' : (env.table.nodes[s']?).map (·.op) = some .stream)
    (ht' : env.table.tapes.find? (·.1 == env.base.nodes + s') = none)
    (hj' : (env.table.nodes[s']?).bind (·.args[j']?) = some (.node m)) :
    s = s' ∧ j = j' := by
  unfold tape at h
  simp only at h
  obtain ⟨⟨⟩, -, h⟩ := bind_ok.mp h
  obtain ⟨⟨⟩, -, h⟩ := bind_ok.mp h
  obtain ⟨⟨⟩, -, h⟩ := bind_ok.mp h
  obtain ⟨⟨⟩, -, h⟩ := bind_ok.mp h
  obtain ⟨⟨⟩, -, h⟩ := bind_ok.mp h
  rw [require_ok, List.all_eq_true] at h
  have hlen := h m hm
  rw [hfree] at hlen
  simp only [Option.isSome_none, Bool.false_or, decide_eq_true_eq] at hlen
  have hmem : ∀ s j, (env.table.nodes[s]?).map (·.op) = some .stream →
      env.table.tapes.find? (·.1 == env.base.nodes + s) = none →
      (env.table.nodes[s]?).bind (·.args[j]?) = some (.node m) →
      (s, j) ∈ env.table.nodes.zipIdx.flatMap fun (node, s) =>
        if node.op matches .stream && !env.table.tapes.any (·.1 == env.base.nodes + s) then
          (node.args.zipIdx.filter (isNode m ·.1)).map fun (_, j) => (s, j)
        else [] := by
    intro s j hs ht hj
    have ht : env.table.tapes.any (·.1 == env.base.nodes + s) = false := by
      rw [List.any_eq_false]
      exact fun x hx hxe => List.find?_eq_none.mp ht x hx hxe
    cases hn : env.table.nodes[s]? with
    | none => rw [hn] at hs; cases hs
    | some node =>
      rw [hn, Option.map_some, Option.some.injEq] at hs
      rw [hn, Option.bind_some] at hj
      refine List.mem_flatMap.mpr ⟨(node, s), List.mem_zipIdx_iff_getElem?.mpr (by simpa using hn),
        ?_⟩
      simp only [hs, ht, Bool.not_false, Bool.and_true, ↓reduceIte, List.mem_map, List.mem_filter,
        Prod.mk.injEq]
      exact ⟨(.node m, j), ⟨List.mem_zipIdx_iff_getElem?.mpr (by simpa using hj),
        by simp [isNode]⟩, by simp⟩
  have heq := eq_of_mem_le_one hlen (hmem s j hs ht hj) (hmem s' j' hs' ht' hj')
  rw [Prod.mk.injEq] at heq
  exact heq

theorem flatMap_nodup_index {α β : Type} {f : α → List β} {l : List α}
    (h : (l.flatMap f).Nodup) {i j : ℕ} (hi : i < l.length) (hj : j < l.length) {b : β}
    (hbi : b ∈ f l[i]) (hbj : b ∈ f l[j]) : i = j := by
  rw [List.nodup_flatMap] at h
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · exact List.pairwise_iff_getElem.mp h.2 i j hi hj hlt hbi hbj
  · exact List.pairwise_iff_getElem.mp h.2 j i hj hi hgt hbj hbi

/-- Slot a reader of type `ty` at `s` takes is `s`, or `s + 1` for a `gf256`. -/
theorem mem_tapeSlots {ty : Graph.Scalar} {s v : ℕ} (h : v ∈ tapeSlots ty s) :
    v = s ∨ (ty = .field .gf256 ∧ v = s + 1) := by
  unfold tapeSlots at h
  split at h <;> simp_all

/-- Slot element `j` of tape `t` reads, where it lies on the tape, is on `slotProgression t`. -/
theorem slot_mem {t : Graph.Tape} {j : ℕ} (hj : j < t.count)
    (h0 : 0 ≤ (t.base : ℤ) + t.stride * j) :
    ((t.base : ℤ) + t.stride * j).toNat ∈ List.range' (slotProgression t).first
      (slotProgression t).count (slotProgression t).step := by
  rw [List.mem_range']
  unfold slotProgression
  split
  · rename_i hs
    obtain ⟨s, hst⟩ := Int.eq_ofNat_of_zero_le hs
    refine ⟨j, hj, ?_⟩
    have hcast : (t.base : ℤ) + t.stride * j = ((t.base + s * j : ℕ) : ℤ) := by
      rw [hst]
      push_cast
      ring
    rw [hcast, Int.toNat_natCast, hst, Int.toNat_natCast]
  · rename_i hs
    obtain ⟨s, hsd⟩ : ∃ s, t.stride.natAbs = s := ⟨_, rfl⟩
    have hst : t.stride = -(s : ℤ) := by omega
    have hpos : 0 < s := by omega
    have hmul : t.stride * (j : ℤ) = -((s * j : ℕ) : ℤ) := by
      rw [hst]
      push_cast
      ring
    rw [hmul] at h0 ⊢
    have hsj : s * j ≤ t.base := by omega
    dsimp only
    rw [hsd]
    have hjd : j ≤ t.base / s := (Nat.le_div_iff_mul_le hpos).mpr (by rw [Nat.mul_comm]; exact hsj)
    have hjn : j < min t.count (t.base / s + 1) := by omega
    have hA : s * (min t.count (t.base / s + 1) - 1) ≤ t.base :=
      le_trans (Nat.mul_le_mul_left s (by omega)) (Nat.mul_div_le t.base s)
    have hsplit : s * (min t.count (t.base / s + 1) - 1) =
        s * j + s * (min t.count (t.base / s + 1) - 1 - j) := by
      rw [← Nat.mul_add]
      congr 1
      omega
    refine ⟨min t.count (t.base / s + 1) - 1 - j, by omega, ?_⟩
    have hsub : (t.base : ℤ) + -((s * j : ℕ) : ℤ) = ((t.base - s * j : ℕ) : ℤ) := by
      rw [Nat.cast_sub hsj]
      ring
    rw [hsub, Int.toNat_natCast]
    omega

/-- Every slot a stream's elements read is on a progression `streamSlots` gives the stream. -/
theorem elementSlots_mem {ty : Graph.Scalar} {x : ℕ × Graph.Tape} {v : ℕ}
    (hv : v ∈ (List.range x.2.count).flatMap (elementSlots ty x)) :
    ∃ P ∈ streamSlots ty x, v ∈ List.range' P.first P.count P.step := by
  obtain ⟨j, hj, hvj⟩ := List.mem_flatMap.mp hv
  rw [List.mem_range] at hj
  unfold elementSlots at hvj
  split at hvj
  · rename_i h0
    have hm := slot_mem hj h0
    rcases mem_tapeSlots hvj with rfl | ⟨rfl, rfl⟩
    · refine ⟨slotProgression x.2, ?_, hm⟩
      unfold streamSlots
      split <;> simp
    · refine ⟨⟨(slotProgression x.2).first + 1, (slotProgression x.2).step,
        (slotProgression x.2).count⟩, by simp [streamSlots], ?_⟩
      rw [List.mem_range'] at hm ⊢
      obtain ⟨i, hi, he⟩ := hm
      exact ⟨i, hi, by dsimp only; omega⟩
  · cases hvj

/-- Where `sharedIndex` finds no shared index, no two of the progressions share one. -/
theorem sharedIndex_none : ∀ {Ps : List Progression}, sharedIndex Ps = none →
    Ps.Pairwise fun P Q => P.inter Q = none
  | [], _ => List.Pairwise.nil
  | P :: Ps, h => by
    simp only [sharedIndex, Option.orElse_eq_none, List.findSome?_eq_none_iff,
      Option.map_eq_none_iff] at h
    exact List.pairwise_cons.mpr ⟨h.1, sharedIndex_none h.2⟩

/-- Elements of a stream read distinct slots where no
progression of it repeats a slot and no two share one. -/
theorem elementSlots_nodup {ty : Graph.Scalar} {x : ℕ × Graph.Tape}
    (hrep : ∀ P ∈ streamSlots ty x, ¬(1 < P.count ∧ P.step = 0))
    (hpw : (streamSlots ty x).Pairwise fun P Q => P.inter Q = none) :
    ((List.range x.2.count).flatMap (elementSlots ty x)).Nodup := by
  have hp : slotProgression x.2 ∈ streamSlots ty x := by
    unfold streamSlots
    split <;> simp
  have hslot : ∀ {j j' : ℕ}, j < x.2.count → j' < x.2.count → j < j' →
      0 ≤ (x.2.base : ℤ) + x.2.stride * j → 0 ≤ (x.2.base : ℤ) + x.2.stride * j' →
      ((x.2.base : ℤ) + x.2.stride * j).toNat ≠ ((x.2.base : ℤ) + x.2.stride * j').toNat := by
    intro j j' hj hj' hlt h0 h0' heq
    have hint : (x.2.base : ℤ) + x.2.stride * j = x.2.base + x.2.stride * j' := by omega
    have hz : x.2.stride = 0 := by
      by_contra hne
      have := mul_left_cancel₀ hne (add_left_cancel hint)
      omega
    apply hrep _ hp
    unfold slotProgression
    simp only [hz, le_refl, ↓reduceIte]
    exact ⟨by omega, rfl⟩
  have hgf : ty = .field .gf256 → ∀ {j j' : ℕ}, j < x.2.count → j' < x.2.count →
      0 ≤ (x.2.base : ℤ) + x.2.stride * j → 0 ≤ (x.2.base : ℤ) + x.2.stride * j' →
      ((x.2.base : ℤ) + x.2.stride * j).toNat + 1 ≠
        ((x.2.base : ℤ) + x.2.stride * j').toNat := by
    intro hty j j' hj hj' h0 h0' heq
    subst hty
    have hp1 := slot_mem hj h0
    have hp2 := slot_mem hj' h0'
    generalize ((x.2.base : ℤ) + x.2.stride * j).toNat = a at hp1 heq
    generalize ((x.2.base : ℤ) + x.2.stride * j').toNat = a' at hp2 heq
    subst heq
    have hpw' : (slotProgression x.2).inter ⟨(slotProgression x.2).first + 1,
        (slotProgression x.2).step, (slotProgression x.2).count⟩ = none := by
      simpa [streamSlots] using hpw
    obtain ⟨I, hI, -⟩ := (mem_inter (Q := slotProgression x.2)
      (R := ⟨(slotProgression x.2).first + 1, (slotProgression x.2).step,
        (slotProgression x.2).count⟩) (v := a + 1)).mpr
      ⟨hp2, by
        rw [List.mem_range'] at hp1 ⊢
        obtain ⟨i, hi, he⟩ := hp1
        exact ⟨i, hi, by dsimp only; omega⟩⟩
    rw [hpw'] at hI
    cases hI
  rw [List.nodup_flatMap]
  refine ⟨fun j _ => ?_, ?_⟩
  · unfold elementSlots
    split
    · unfold tapeSlots
      split <;> simp
    · exact List.nodup_nil
  · refine (List.pairwise_lt_range (n := x.2.count)).imp_of_mem fun {j j'} hj hj' hlt => ?_
    rw [List.mem_range] at hj hj'
    intro v hv hv'
    unfold elementSlots at hv hv'
    split at hv
    · split at hv'
      · rename_i h0 h0'
        rcases mem_tapeSlots hv with rfl | ⟨hty, rfl⟩ <;>
          rcases mem_tapeSlots hv' with he | ⟨hty', he⟩
        · exact hslot hj hj' hlt h0 h0' he
        · exact hgf hty' hj' hj h0' h0 he.symm
        · exact hgf hty hj hj' h0 h0' he
        · exact hslot hj hj' hlt h0 h0' (by omega)
      · cases hv'
    · cases hv

/-- `tape` accepted: no slot is two readers'. -/
theorem tape_nodup {env : Env} (h : tape env = .ok ()) :
    ((env.table.nodes.flatMap inputSlots) ++
      env.table.tapes.flatMap fun x => (List.range x.2.count).flatMap
        (elementSlots (((env.table.nodes[x.1 - env.base.nodes]?).map (·.ty)).getD (.int 0))
          x)).Nodup := by
  unfold tape at h
  simp only [Env.nodes_getElem?] at h
  obtain ⟨⟨⟩, hI, h⟩ := bind_ok.mp h
  obtain ⟨⟨⟩, hB, h⟩ := bind_ok.mp h
  obtain ⟨⟨⟩, hC, h⟩ := bind_ok.mp h
  obtain ⟨⟨⟩, hD, -⟩ := bind_ok.mp h
  rw [require_ok, Option.isNone_iff_eq_none, Option.map_eq_none_iff] at hI
  rw [require_ok, Option.isNone_iff_eq_none] at hB hC hD
  rw [List.find?_eq_none] at hB hD
  have hpw := sharedIndex_none hC
  rw [List.pairwise_flatMap] at hpw
  rw [List.nodup_append]
  refine ⟨nodup_of_mergeSort hI, List.nodup_flatMap.mpr ⟨fun x hx =>
    elementSlots_nodup (fun P hP hb => ?_) (hpw.1 x hx), hpw.2.imp fun hPQ v hv hv' => ?_⟩,
    fun v hvI w hvS hvw => ?_⟩
  · exact hB P (List.mem_flatMap.mpr ⟨x, hx, hP⟩) (by simpa using hb)
  · obtain ⟨P, hP, hvP⟩ := elementSlots_mem hv
    obtain ⟨Q, hQ, hvQ⟩ := elementSlots_mem hv'
    obtain ⟨I, hIs, -⟩ := mem_inter.mpr ⟨hvP, hvQ⟩
    rw [hPQ P hP Q hQ] at hIs
    cases hIs
  · subst hvw
    obtain ⟨x, hx, hvx⟩ := List.mem_flatMap.mp hvS
    obtain ⟨P, hP, hvP⟩ := elementSlots_mem hvx
    apply hD v hvI
    rw [List.any_eq_true]
    exact ⟨P, List.mem_flatMap.mpr ⟨x, hx, hP⟩, contains_iff_mem.mpr hvP⟩

/-- Two inputs reading one slot are one node. -/
theorem input_unique {env : Env} (h : tape env = .ok ()) {k k' p : ℕ}
    (hk : k < env.table.nodes.length) (hk' : k' < env.table.nodes.length)
    (h1 : p ∈ inputSlots env.table.nodes[k]) (h2 : p ∈ inputSlots env.table.nodes[k']) :
    k = k' :=
  flatMap_nodup_index (List.nodup_append.mp (tape_nodup h)).1 hk hk' h1 h2

/-- No input reads a slot a tape element reads. -/
theorem input_element {env : Env} (h : tape env = .ok ()) {k e j p : ℕ}
    (hk : k < env.table.nodes.length) (he : e < env.table.tapes.length)
    (hj : j < env.table.tapes[e].2.count) (h1 : p ∈ inputSlots env.table.nodes[k])
    (h2 : p ∈ elementSlots (((env.table.nodes[env.table.tapes[e].1 - env.base.nodes]?).map
      (·.ty)).getD (.int 0)) env.table.tapes[e] j) : False := by
  have hd := (List.nodup_append.mp (tape_nodup h)).2.2
  exact hd p (List.mem_flatMap.mpr ⟨_, List.getElem_mem hk, h1⟩) p
    (List.mem_flatMap.mpr ⟨_, List.getElem_mem he,
      List.mem_flatMap.mpr ⟨j, List.mem_range.mpr hj, h2⟩⟩) rfl

/-- Two tape elements reading one slot are one element. -/
theorem element_unique {env : Env} (h : tape env = .ok ()) {e e' j j' p : ℕ}
    (he : e < env.table.tapes.length) (he' : e' < env.table.tapes.length)
    (hj : j < env.table.tapes[e].2.count) (hj' : j' < env.table.tapes[e'].2.count)
    (h1 : p ∈ elementSlots (((env.table.nodes[env.table.tapes[e].1 - env.base.nodes]?).map
      (·.ty)).getD (.int 0)) env.table.tapes[e] j)
    (h2 : p ∈ elementSlots (((env.table.nodes[env.table.tapes[e'].1 - env.base.nodes]?).map
      (·.ty)).getD (.int 0)) env.table.tapes[e'] j') : e = e' ∧ j = j' := by
  have hn := (List.nodup_append.mp (tape_nodup h)).2.1
  have hee : e = e' := flatMap_nodup_index hn he he'
    (List.mem_flatMap.mpr ⟨j, List.mem_range.mpr hj, h1⟩)
    (List.mem_flatMap.mpr ⟨j', List.mem_range.mpr hj', h2⟩)
  subst hee
  refine ⟨rfl, ?_⟩
  have hin := (List.nodup_flatMap.mp hn).1 _ (List.getElem_mem he)
  have := flatMap_nodup_index hin (i := j) (j := j') (by simpa using hj) (by simpa using hj')
    (b := p) (by simpa using h1) (by simpa using h2)
  exact this

theorem inputAt_slots {env : Env} {p k : ℕ} (h : inputAt env p k) :
    ∃ hk : k < env.table.nodes.length, p ∈ inputSlots env.table.nodes[k] ∧
      (env.table.nodes[k].ty = .field .gf256 → p + 1 ∈ inputSlots env.table.nodes[k]) := by
  obtain ⟨hk, hop⟩ := h
  refine ⟨hk, ?_, fun hty => ?_⟩ <;> simp only [inputSlots, hop]
  · unfold tapeSlots
    split <;> simp
  · rw [hty]
    simp [tapeSlots]

theorem elementAt_slots {env : Env} {p : ℕ} {x : ℕ × Graph.Tape} {j : ℕ} (h : elementAt env p x j)
    (ty : Graph.Scalar) :
    p ∈ elementSlots ty x j ∧ (ty = .field .gf256 → p + 1 ∈ elementSlots ty x j) := by
  obtain ⟨-, -, h0, hp⟩ := h
  refine ⟨?_, fun hty => ?_⟩ <;> simp only [elementSlots, h0, ↓reduceIte, hp]
  · unfold tapeSlots
    split <;> simp
  · rw [hty]
    simp [tapeSlots]

/-- `tape` accepted: one reader at most reads each slot, and none the slot after a `gf256`'s. -/
theorem readers_apart {env : Env} (h : tape env = .ok ()) :
    (∀ p k k', inputAt env p k → inputAt env p k' → k = k') ∧
    (∀ p k x j, inputAt env p k → elementAt env p x j → False) ∧
    (∀ p x x' j j', elementAt env p x j → elementAt env p x' j' → x = x' ∧ j = j') ∧
    (∀ p k, inputAt env p k →
      (env.table.nodes[k]?).map (·.ty) = some (.field .gf256) →
      (∀ k', ¬ inputAt env (p + 1) k') ∧ ∀ x j, ¬ elementAt env (p + 1) x j) ∧
    (∀ p x j, elementAt env p x j →
      ((env.table.nodes[x.1 - env.base.nodes]?).map (·.ty)).getD (.int 0) = .field .gf256 →
      (∀ k', ¬ inputAt env (p + 1) k') ∧ ∀ x' j', ¬ elementAt env (p + 1) x' j') := by
  have hidx : ∀ {x : ℕ × Graph.Tape}, x ∈ env.table.tapes →
      ∃ e, ∃ he : e < env.table.tapes.length, env.table.tapes[e] = x := fun hx => by
    obtain ⟨e, he, rfl⟩ := List.getElem_of_mem hx
    exact ⟨e, he, rfl⟩
  have hIE : ∀ r k (hk : k < env.table.nodes.length) x j, r ∈ inputSlots env.table.nodes[k] →
      x ∈ env.table.tapes → j < x.2.count →
      r ∈ elementSlots (((env.table.nodes[x.1 - env.base.nodes]?).map (·.ty)).getD (.int 0))
        x j → False := by
    intro r k hk x j hr hx hj hrx
    obtain ⟨e, he, rfl⟩ := hidx hx
    exact input_element h hk he hj hr hrx
  have hEE : ∀ r x x' j j', elementAt env r x' j' → x ∈ env.table.tapes → j < x.2.count →
      r ∈ elementSlots (((env.table.nodes[x.1 - env.base.nodes]?).map (·.ty)).getD (.int 0))
        x j → x = x' ∧ j = j' := by
    intro r x x' j j' hel' hx hj hr
    obtain ⟨e, he, rfl⟩ := hidx hx
    obtain ⟨e', he', rfl⟩ := hidx hel'.1
    obtain ⟨rfl, rfl⟩ := element_unique h he he' hj hel'.2.1 hr (elementAt_slots hel' _).1
    exact ⟨rfl, rfl⟩
  refine ⟨fun p k k' h1 h2 => ?_, fun p k x j h1 h2 => ?_, fun p x x' j j' h1 h2 => ?_,
    fun p k h1 hty => ⟨fun k' h2 => ?_, fun x j h2 => ?_⟩,
    fun p x j h1 hty => ⟨fun k' h2 => ?_, fun x' j' h2 => ?_⟩⟩
  · obtain ⟨hk, hp1, -⟩ := inputAt_slots h1
    obtain ⟨hk', hp2, -⟩ := inputAt_slots h2
    exact input_unique h hk hk' hp1 hp2
  · obtain ⟨hk, hp1, -⟩ := inputAt_slots h1
    exact hIE p k hk x j hp1 h2.1 h2.2.1 (elementAt_slots h2 _).1
  · exact hEE p x x' j j' h2 h1.1 h1.2.1 (elementAt_slots h1 _).1
  · obtain ⟨hk, -, hnext⟩ := inputAt_slots h1
    obtain ⟨hk', hp2, -⟩ := inputAt_slots h2
    have hty' : env.table.nodes[k].ty = .field .gf256 := by
      simpa [List.getElem?_eq_getElem hk] using hty
    have hkk := input_unique h hk hk' (hnext hty') hp2
    obtain ⟨hk1, hop1⟩ := h1
    obtain ⟨hk2, hop2⟩ := h2
    subst hkk
    rw [hop1, Graph.Op.input.injEq] at hop2
    omega
  · obtain ⟨hk, -, hnext⟩ := inputAt_slots h1
    have hty' : env.table.nodes[k].ty = .field .gf256 := by
      simpa [List.getElem?_eq_getElem hk] using hty
    exact hIE (p + 1) k hk x j (hnext hty') h2.1 h2.2.1 (elementAt_slots h2 _).1
  · obtain ⟨hk', hp2, -⟩ := inputAt_slots h2
    exact hIE (p + 1) k' hk' x j hp2 h1.1 h1.2.1 ((elementAt_slots h1 _).2 hty)
  · obtain ⟨rfl, rfl⟩ := hEE (p + 1) x x' j j' h2 h1.1 h1.2.1 ((elementAt_slots h1 _).2 hty)
    have := h1.2.2.2.symm.trans h2.2.2.2
    omega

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

/-- A stream reading an input off its arguments is of the input's type. -/
theorem Held.stream_ty {H : Held} (hf : H.Facts) {s j k : ℕ}
    (hk : k < H.env.table.nodes.length) (hr : streamReads H.env s j (H.env.base.nodes + k)) :
    ∃ hs : s < H.env.table.nodes.length, H.env.table.nodes[s].op = .stream ∧
      H.env.table.nodes[s].ty = H.env.table.nodes[k].ty := by
  obtain ⟨hsop, hst, hsa⟩ := hr
  have hs : s < H.env.table.nodes.length := by
    cases hn : H.env.table.nodes[s]? with
    | none => rw [hn] at hsop; cases hsop
    | some _ => exact (List.getElem?_eq_some_iff.mp hn).1
  have hop : H.env.table.nodes[s].op = .stream := by
    simpa [List.getElem?_eq_getElem hs] using hsop
  refine ⟨hs, hop, ?_⟩
  have hreads := types_stream hf.typesOk hf.tableAt hs hop (by rw [← hf.baseOf]; exact hst)
  rw [← hf.context] at hreads
  have harg : Graph.Arg.node (H.env.base.nodes + k) ∈ H.env.table.nodes[s].args := by
    rw [List.getElem?_eq_getElem hs, Option.bind_some] at hsa
    exact List.mem_of_getElem? hsa
  have hr := hreads _ harg
  have hcx := context_nodes hf.tableAt hk
  rw [← hf.context, ← hf.baseOf] at hcx
  simp only [readsAs, hcx, Option.map_some, Option.getD_some, beq_iff_eq] at hr
  exact hr.symm

/-- A stream live in frame `q` of its scope runs in the iteration whose index is `q`. -/
theorem Held.stream_index {H : Held} (hf : H.Facts)
    (hiter : iterations H.env.cx H.env.index H.env.table H.env.base H.env.body =
      .ok H.env.frames)
    (hlen : H.env.body.loops.length = H.env.table.loops.length) {s q : ℕ} {it : Iteration}
    (hs : s < H.env.table.nodes.length) (hop : H.env.table.nodes[s].op = .stream)
    (hit : H.env.frames.at ((H.env.scopes[s]?).getD none) q = some it)
    (hlive : H.cl.Live H.env s q) : it.index = q := by
  obtain ⟨_, -, -, -, hreadsOf⟩ := Held.closed hf
  obtain ⟨rs, hrs, -⟩ := hreadsOf s q hlive
  obtain ⟨l, hhead, -⟩ := stepReads_stream hs hop hit hrs
  cases hsc : (H.env.scopes[s]?).getD none with
  | none =>
    rw [hsc] at hit
    cases q with
    | zero =>
      simp only [Frames.at, Option.some.injEq] at hit
      subst hit
      simp [Iteration.top] at hhead
    | succ q => simp [Frames.at] at hit
  | some e =>
    rw [hsc] at hit
    exact at_index hiter hlen hit

theorem slots_two {v : Graph.Value} (h : v.slots = 2) : v.scalar = .field .gf256 := by
  cases v with
  | word w x => simp [Graph.Value.slots] at h
  | field t c => cases t <;> simp_all [Graph.Value.slots, Graph.Value.scalar]

theorem fits_ofBool (b : Bool) : Fits (Graph.Value.ofBool b) := by
  cases b <;> simp [Fits, Graph.Value.ofBool, Graph.Value.number, Graph.Value.width]

theorem Held.elementWant_exists {H : Held} (hf : H.Facts) (x : ℕ × Graph.Tape) (j : ℕ) :
    ∃ v, H.ElementWant x j v := by
  cases hn : H.env.table.nodes[x.1 - H.env.base.nodes]? with
  | none =>
    exact ⟨.ofBool false, fun _ h => absurd (hn.symm.trans h) (by simp), fits_ofBool false,
      fun h => by simp [Graph.Value.ofBool, Graph.Value.slots] at h,
      fun _ h => absurd (hn.symm.trans h) (by simp)⟩
  | some node =>
    obtain ⟨hk, rfl⟩ := List.getElem?_eq_some_iff.mp hn
    have hsc : ∀ v : Graph.Value, v.scalar = H.env.table.nodes[x.1 - H.env.base.nodes].ty →
        (∀ node', H.env.table.nodes[x.1 - H.env.base.nodes]? = some node' →
          v.scalar = node'.ty) ∧
        (v.slots = 2 → ((H.env.table.nodes[x.1 - H.env.base.nodes]?).map (·.ty)).getD
          (.int 0) = .field .gf256) := fun v hs =>
      ⟨fun node' h => by rw [hn, Option.some.injEq] at h; rw [← h, hs],
        fun h2 => by rw [hn, Option.map_some, Option.getD_some, ← hs]; exact slots_two h2⟩
    by_cases hR : H.row (x.1 - H.env.base.nodes) (x.2.first + j) < 2 ^ H.nv
    · cases hfo : faceOf H.env (x.1 - H.env.base.nodes) with
      | some pf =>
        obtain ⟨v, hs, hfit, hh⟩ := Held.committed_value hf hfo hk hR
        exact ⟨v, (hsc v hs).1, hfit, (hsc v hs).2, fun _ _ _ _ => hh⟩
      | none =>
        obtain ⟨v, hs, hfit⟩ := Held.typed_value hf hk
        refine ⟨v, (hsc v hs).1, hfit, (hsc v hs).2, fun node' h hop _ => ?_⟩
        rw [hn, Option.some.injEq] at h
        exact Held.faces_free hf hk (.inr (h ▸ hop)) hfo _ _
    · obtain ⟨v, hs, hfit⟩ := Held.typed_value hf hk
      exact ⟨v, (hsc v hs).1, hfit, (hsc v hs).2, fun _ _ _ h => absurd h hR⟩

theorem Held.inputWant_exists {H : Held} (hf : H.Facts) (htape : tape H.env = .ok ()) {p k : ℕ}
    (hin : inputAt H.env p k) : ∃ v, H.InputWant k v := by
  obtain ⟨hk, hop⟩ := hin
  have hty : ∀ v : Graph.Value, v.scalar = H.env.table.nodes[k].ty →
      v.scalar = ((H.env.table.nodes[k]?).map (·.ty)).getD (.int 0) := fun v hs => by
    rw [List.getElem?_eq_getElem hk, Option.map_some, Option.getD_some, hs]
  cases hfo : faceOf H.env k with
  | some pf =>
    by_cases hR : H.row k 0 < 2 ^ H.nv
    · obtain ⟨v, hs, hfit, hh⟩ := Held.committed_value hf hfo hk hR
      exact ⟨v, hty v hs, hfit, fun _ _ => hh, fun h => absurd (hfo.symm.trans h) (by simp)⟩
    · obtain ⟨v, hs, hfit⟩ := Held.typed_value hf hk
      exact ⟨v, hty v hs, hfit, fun _ h => absurd h hR,
        fun h => absurd (hfo.symm.trans h) (by simp)⟩
  | none =>
    have hmem : H.env.base.nodes + k ∈ inputsBySlot H.env.table H.env.base.nodes := by
      obtain ⟨ℓ, hℓ, he⟩ := input_mem (first := H.env.base.nodes) hk hop
      rw [← he]
      exact List.getElem_mem hℓ
    have hfree : faceOf H.env (H.env.base.nodes + k - H.env.base.nodes) = none := by
      rwa [Nat.add_sub_cancel_left]
    by_cases hex : ∃ s j, streamReads H.env s j (H.env.base.nodes + k) ∧ H.row s j < 2 ^ H.nv
    · obtain ⟨s0, j0, hr0, hR0⟩ := hex
      obtain ⟨hs0, hop0, hty0⟩ := Held.stream_ty hf hk hr0
      obtain ⟨hs0op, hs0t, hs0a⟩ := hr0
      cases hfo0 : faceOf H.env s0 with
      | some ps =>
        obtain ⟨v, hs, hfit, hh⟩ := Held.committed_value hf hfo0 hs0 hR0
        refine ⟨v, hty v (hs.trans hty0), hfit, fun h => absurd hfo h, fun _ s j hr _ => ?_⟩
        obtain ⟨rfl, rfl⟩ := tape_once htape hmem hfree hs0op hs0t hs0a hr.1 hr.2.1 hr.2.2
        exact hh
      | none =>
        obtain ⟨v, hs, hfit⟩ := Held.typed_value hf hk
        refine ⟨v, hty v hs, hfit, fun h => absurd hfo h, fun _ s j hr _ => ?_⟩
        obtain ⟨rfl, rfl⟩ := tape_once htape hmem hfree hs0op hs0t hs0a hr.1 hr.2.1 hr.2.2
        exact Held.faces_free hf hs0 (.inr hop0) hfo0 _ _
    · obtain ⟨v, hs, hfit⟩ := Held.typed_value hf hk
      exact ⟨v, hty v hs, hfit, fun h => absurd hfo h,
        fun _ s j hr hR => absurd ⟨s, j, hr, hR⟩ hex⟩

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

/-- The main table's seat holds the tape `layout` makes
of some list of inputs, each fitting its level, and the
tape holds a value of each reader's type at that reader's
slot. The public inputs G's run reads off that tape, split
into limbs, are the values of the cells `slots` reads them
from, wherever on the trace those cells may lie. -/
theorem Held.Seat.main_tape {g : Graph} {π : Program} {c : Certificate} {hs : Heights}
    {pub : List GF256} {T : ℕ → ℕ → ℕ → GF256} {q i : ℕ} {H : Held}
    (hS : H.Seat g π c cutBound hs pub T q i) (h0 : H.env.index = 0) :
    ∃ inputs : List Graph.Value, H.TapeHeld (Graph.layout inputs) ∧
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
  obtain ⟨hII, hIE, hEE, hIn, hEn⟩ := readers_apart htape
  have hblk : H.blk = 0 := by
    have := hf.inside
    rw [hf.main h0] at this
    omega
  have hgt : H.env.index < g.tables.length := by
    have := hf.tableAt
    rw [hS.cx_eq] at this
    exact (List.getElem?_eq_some_iff.mp this).1
  have wf := hS.wf (placed_getElem? g hgt) []
  have hiter : iterations H.env.cx H.env.index H.env.table H.env.base H.env.body =
      .ok H.env.frames := wf.iters
  have hlen : H.env.body.loops.length = H.env.table.loops.length := wf.loopsLen
  obtain ⟨_, -, hruns, -, -⟩ := Held.closed hf
  have hspec : ∀ p, ∃ o : Option Graph.Value,
      (o = none → (∀ k, ¬ inputAt H.env p k) ∧ ∀ x j, ¬ elementAt H.env p x j) ∧
      ∀ v, o = some v → Fits v ∧ ((∃ k, inputAt H.env p k ∧ H.InputWant k v) ∨
        ∃ x j, elementAt H.env p x j ∧ H.ElementWant x j v) := by
    intro p
    by_cases hin : ∃ k, inputAt H.env p k
    · obtain ⟨k, hk⟩ := hin
      obtain ⟨v, hv⟩ := Held.inputWant_exists hf htape hk
      refine ⟨some v, fun h => absurd h (by simp), fun v' h => ?_⟩
      rw [Option.some.injEq] at h
      subst h
      exact ⟨hv.2.1, .inl ⟨k, hk, hv⟩⟩
    · by_cases hel : ∃ x j, elementAt H.env p x j
      · obtain ⟨x, j, hxj⟩ := hel
        obtain ⟨v, hv⟩ := Held.elementWant_exists hf x j
        refine ⟨some v, fun h => absurd h (by simp), fun v' h => ?_⟩
        rw [Option.some.injEq] at h
        subst h
        exact ⟨hv.2.1, .inr ⟨x, j, hxj, hv⟩⟩
      · exact ⟨none, fun _ => ⟨fun k hk => hin ⟨k, hk⟩, fun x j h => hel ⟨x, j, h⟩⟩,
          fun v h => absurd h (by simp)⟩
  choose want hwant using hspec
  have hinW : ∀ p k, inputAt H.env p k → ∃ v, want p = some v ∧ H.InputWant k v := by
    intro p k hk
    cases hw : want p with
    | none => exact absurd hk (((hwant p).1 hw).1 k)
    | some v =>
      rcases ((hwant p).2 v hw).2 with ⟨k', hk', hv⟩ | ⟨x, j, hxj, -⟩
      · rw [hII p k k' hk hk']
        exact ⟨v, rfl, hv⟩
      · exact absurd (hIE p k x j hk hxj) id
  have helW : ∀ p x j, elementAt H.env p x j → ∃ v, want p = some v ∧ H.ElementWant x j v := by
    intro p x j hxj
    cases hw : want p with
    | none => exact absurd hxj (((hwant p).1 hw).2 x j)
    | some v =>
      rcases ((hwant p).2 v hw).2 with ⟨k, hk, -⟩ | ⟨x', j', hxj', hv⟩
      · exact absurd (hIE p k x j hk hxj) id
      · obtain ⟨rfl, rfl⟩ := hEE p x x' j j' hxj hxj'
        exact ⟨v, rfl, hv⟩
  have hnext : ∀ s v, want s = some v → v.slots = 2 → want (s + 1) = none := by
    intro s v hw h2
    have hno : (∀ k', ¬ inputAt H.env (s + 1) k') ∧ ∀ x j, ¬ elementAt H.env (s + 1) x j := by
      rcases ((hwant s).2 v hw).2 with ⟨k, hk, hv⟩ | ⟨x, j, hxj, hv⟩
      · refine hIn s k hk ?_
        obtain ⟨hkl, -⟩ := hk
        have h1 := hv.1
        rw [slots_two h2, List.getElem?_eq_getElem hkl, Option.map_some, Option.getD_some] at h1
        rw [List.getElem?_eq_getElem hkl, Option.map_some, ← h1]
      · exact hEn s x j hxj (hv.2.2.1 h2)
    cases hw' : want (s + 1) with
    | none => rfl
    | some v' =>
      rcases ((hwant (s + 1)).2 v' hw').2 with ⟨k', hk', -⟩ | ⟨x', j', hxj', -⟩
      · exact absurd hk' (hno.1 k')
      · exact absurd hxj' (hno.2 x' j')
  obtain ⟨N, hbound⟩ : ∃ N, ∀ p v, want p = some v → p < N := by
    refine ⟨((H.env.table.nodes.flatMap inputSlots) ++
      H.env.table.tapes.flatMap fun x => (List.range x.2.count).flatMap
        (elementSlots (((H.env.table.nodes[x.1 - H.env.base.nodes]?).map (·.ty)).getD (.int 0))
          x)).sum + 1, fun p v hw => ?_⟩
    have hmem : p ∈ (H.env.table.nodes.flatMap inputSlots) ++
        H.env.table.tapes.flatMap fun x => (List.range x.2.count).flatMap
          (elementSlots (((H.env.table.nodes[x.1 - H.env.base.nodes]?).map (·.ty)).getD
            (.int 0)) x) := by
      rcases ((hwant p).2 v hw).2 with ⟨k, hk, -⟩ | ⟨x, j, hxj, -⟩
      · obtain ⟨hkl, hp, -⟩ := inputAt_slots hk
        exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨_, List.getElem_mem hkl, hp⟩)
      · exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨x, hxj.1,
          List.mem_flatMap.mpr ⟨j, List.mem_range.mpr hxj.2.1, (elementAt_slots hxj _).1⟩⟩)
    have := List.le_sum_of_mem hmem
    omega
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
        by_cases h0 : 0 ≤ (tp.base : ℤ) + tp.stride * j
        · obtain ⟨v, hw, hv⟩ := helW _ (n, tp) j ⟨hx, hj, h0, rfl⟩
          simp [h0, hget _ v hw, hv.1 node hnode]
        · simp [h0]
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
    fun opens' hpo' k a slot v hmem => ?_, hfits⟩, hfitAll, htyped, vals, hvals,
    fun inParts hparts hrow => ?_⟩
  · obtain ⟨hk, rfl⟩ := List.getElem?_eq_some_iff.mp hnode
    obtain ⟨v, hw, hv⟩ := hinW slot k ⟨hk, hop⟩
    have hq : q = 0 := by
      have hsc := hscIn k slot hk hop
      have hr := hruns k q hlive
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
    have hidx := Held.stream_index hf hiter hlen hs hop hit hlive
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
    have hidx := Held.stream_index hf hiter hlen hs hop hit hlive
    have hm : m = H.env.base.nodes + s := by simpa using List.find?_some htp
    have hcast : (it.index : ℤ) - tp.first = ((it.index - tp.first : ℕ) : ℤ) := by omega
    have hel : elementAt H.env ((tp.base : ℤ) + tp.stride * ((it.index : ℤ) - tp.first)).toNat
        (m, tp) (it.index - tp.first) :=
      ⟨List.mem_of_find?_eq_some htp, show it.index - tp.first < tp.count by omega,
        by rw [← hcast]; exact h3, by rw [hcast]⟩
    obtain ⟨v, hw, hv⟩ := helW _ _ _ hel
    have hms : m - H.env.base.nodes = s := by omega
    have hnode' : H.env.table.nodes[(m, tp).1 - H.env.base.nodes]? =
        some H.env.table.nodes[s] := by
      show H.env.table.nodes[m - H.env.base.nodes]? = _
      rw [hms, List.getElem?_eq_getElem hs]
    refine ⟨v, hget _ v hw, hv.1 _ hnode', hv.2.1, ?_⟩
    have hq : tp.first + (it.index - tp.first) = q := by omega
    have hhold := hv.2.2.2 _ hnode' hop
    simp only [hms, hq] at hhold
    exact hhold (Held.row_lt hf hlive)
  · rw [pairOpened_main h0 hpo'] at hmem
    exact absurd hmem List.not_mem_nil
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
