-- SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
-- SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
-- SPDX-License-Identifier: MIT OR Apache-2.0

module

public import Heka.Sound.Demands

/-!
# Lanes of the tape bus

C binds two readers of one tape slot with lanes, one endpoint of Π's tape bus each. One lane is
the holder, from whose cell the tape takes the slot's value, and the other its follower, whose
cell the bus holds equal to it (`Certificate.Role`). The proof that the bus holds the two cells
equal reads every lane off the checks that accept it. A bind that `bindEmits` accepts names one
of three readers (`bindEmits_ok`). It names a stream of the circuit's body that reads a tape in
a loop at table top, an input of the body, or, in a table function, a stream that a call passes
the table by tape. `bindLane` gives the lane its bind's reader, role and emits with the three
numbers its key opens with, and holds a holder's key to open with its own row and one channel
(`bindLane_ok`). `bindLanes` gives one lane for each bind in C's order (`bindLanes_ok`).

A lane's key opens with three numbers, the holder's row, the follower's row and a channel
(`Lane`), and they are the ones its endpoint's opening slots hold on the row of each emit
(`opening_ok`, through `through_ok` and `laneValues_eq`). A stream passed by tape is one that
a call of the body passes at an operand, with the runs of that call (`PassedAt`). `passedStreams`
gives each such operand one stream and no stream besides (`passedStreams_ok`, `PassedAt.unique`),
and a table function that no stream is passed to binds nothing (`bindLanes_nil`), which lets
the proof read the lanes of every seat on the one list of streams the circuit's body finds.
-/

@[expose] public section

namespace Heka.Sound

open Statement Hekate Heka.Check

variable {cutBound : ℕ}

/-- Number that `Affine.through` gives holds each value of the list on the emit of its index. -/
theorem through_ok {vs : List ℕ} {a : Affine} (h : Affine.through vs = some a) :
    ∀ j (hj : j < vs.length), ((vs[j] : ℕ) : ℤ) = a.at j := by
  unfold Affine.through at h
  cases vs with
  | nil => cases h
  | cons first rest =>
    simp only at h
    obtain ⟨hall, ha⟩ := Option.ite_none_right_eq_some.mp h
    rw [Option.some.injEq] at ha
    subst ha
    intro j hj
    have hmem : ((first :: rest)[j], j) ∈ (first :: rest).zipIdx :=
      List.mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem hj)
    have := List.all_eq_true.mp hall _ hmem
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at this
    exact this.2

/-- `laneValues` reads a shape on the row of each emit as `valueAtRow` reads it. -/
theorem laneValues_eq (shape : FixedShape) (n row rows count : ℕ) :
    laneValues shape n row rows count =
      (List.range count).map fun j => shape.valueAtRow (row + rows * j) n := by
  unfold laneValues
  split
  · rename_i entries rows
    apply List.ext_getElem?
    intro k
    simp only [List.getElem?_map, Array.getElem?_toList, bucketsBy_getElem?]
    by_cases hk : k < count
    · simp only [hk, ↓reduceIte, Option.map_some, List.getElem?_range hk,
        FixedShape.valueAtRow, Option.some.injEq]
      congr 2
      apply List.filter_congr
      intro e _
      rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq, Nat.succ_eq_add_one]
      by_cases he : row ≤ e.1 ∧ (e.1 - row) % (rows + 1) = 0
      · simp only [he, and_self, ↓reduceIte, Option.some.injEq]
        obtain ⟨h1, h2⟩ := he
        have hd := Nat.div_add_mod (e.1 - row) (rows + 1)
        rw [h2, Nat.add_zero] at hd
        constructor
        · intro hq
          rw [hq] at hd
          omega
        · intro hq
          have : e.1 - row = (rows + 1) * k := by omega
          rw [this, Nat.mul_div_cancel_left _ (Nat.succ_pos rows)]
      · simp only [he, ↓reduceIte, reduceCtorEq, false_iff]
        intro hq
        apply he
        rw [hq]
        exact ⟨Nat.le_add_right _ _, by simp⟩
    · simp [hk]
  · rename_i values rows
    apply List.map_congr_left
    intro j _
    simp [FixedShape.valueAtRow, List.getD_eq_getElem?_getD]
  · rfl

/-- Where `opening` gives three numbers, the three opening slots of the lane's
key hold them on the row of each of its emits, on a trace whose columns
fixed by Π hold their shapes as a table of `2 ^ n` rows reads them. -/
theorem opening_ok {t : Table} {n count row rows : ℕ} {slots : List Slot} {x y z : Affine}
    (h : opening t n count row rows slots = some (x, y, z)) {e : Endpoint} (hle : e.numVars ≤ 64)
    (hpin : ∀ c shape, t.pin c = some shape → ∀ r, r < 2 ^ e.numVars →
      e.V c r = shape.valueAtRow r n) :
    ∃ a b c rest, slots = a :: b :: c :: rest ∧
      ∀ j, j < count → row + rows * j < 2 ^ e.numVars →
        ((Coords.toNat (e.slotValue (row + rows * j) a) : ℕ) : ℤ) = x.at j ∧
        ((Coords.toNat (e.slotValue (row + rows * j) b) : ℕ) : ℤ) = y.at j ∧
        ((Coords.toNat (e.slotValue (row + rows * j) c) : ℕ) : ℤ) = z.at j := by
  unfold opening at h
  extract_lets number at h
  have key : ∀ (s : Slot) (A : Affine), number s = some A → ∀ j, j < count →
      row + rows * j < 2 ^ e.numVars →
      ((Coords.toNat (e.slotValue (row + rows * j) s) : ℕ) : ℤ) = A.at j := by
    intro s A hs j hj hR
    cases s with
    | const v =>
      simp only [number] at hs
      obtain ⟨hv, hA⟩ := Option.ite_none_right_eq_some.mp hs
      rw [Option.some.injEq] at hA
      subst hA
      simp only [Endpoint.slotValue, Affine.at, zero_mul, add_zero, Nat.cast_inj]
      exact Coords.toNat_ofNat _ (lt_of_lt_of_le hv (Nat.pow_le_pow_right (by omega)
        (show 128 ≤ Coords.width GF256 by decide)))
    | rowIndexLeBytes b =>
      simp only [number] at hs
      obtain ⟨hb, hA⟩ := Option.ite_none_right_eq_some.mp hs
      rw [Option.some.injEq] at hA
      subst hA hb
      have hmod : (row + rows * j) % 2 ^ min (min 8 8 * 8) e.numVars = row + rows * j := by
        apply Nat.mod_eq_of_lt
        have : min (min 8 8 * 8) e.numVars = e.numVars := by omega
        rw [this]
        exact hR
      have hlt : row + rows * j < 2 ^ Coords.width GF256 :=
        lt_of_lt_of_le hR (Nat.pow_le_pow_right (by omega)
          (le_trans hle (show 64 ≤ Coords.width GF256 by decide)))
      simp only [Endpoint.slotValue, rowIndexLeBytes, hmod, ownRow, Affine.at]
      rw [Coords.toNat_ofNat _ hlt]
      by_cases hc : count = 1
      · have hj0 : j = 0 := by omega
        subst hj0
        simp [hc]
      · have hc' : (count == 1) = false := by simpa using hc
        simp only [hc', Bool.false_eq_true, ↓reduceIte]
        push_cast
        ring
    | column c =>
      simp only [number] at hs
      cases hp : t.pin c with
      | none => simp [hp] at hs
      | some shape =>
        simp only [hp, Option.bind_eq_bind, Option.bind_some] at hs
        have hthr := through_ok hs j (by simp [laneValues_eq, hj])
        simp only [List.getElem_map, laneValues_eq, List.getElem_range] at hthr
        simp only [Endpoint.slotValue]
        rw [hpin c shape hp _ hR]
        exact hthr
    | rowIndexByte b => simp [number] at hs
    | emitRank => simp [number] at hs
  split at h
  · rename_i a b c rest
    simp only [Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff, Option.some.injEq,
      Prod.mk.injEq] at h
    obtain ⟨x', hx, y', hy, z', hz, rfl, rfl, rfl⟩ := h
    exact ⟨a, b, c, rest, rfl, fun j hj hR =>
      ⟨key a _ hx j hj hR, key b _ hy j hj hR, key c _ hz j hj hR⟩⟩
  · cases h

/-- Rank among the passes of runs `runs` of a call that pass `p` takes, `none` off those passes. -/
def runRank (runs : List (Progression × ℕ × ℕ)) (p : ℕ) : Option ℕ :=
  runs.findSome? fun r =>
    if r.1.contains p then some (r.2.1 + (p - r.1.first) / r.1.step * r.2.2) else none

/-- Where `bindEmits` accepts, the bind emits on a pass at least, on each pass once,
and names one of three readers. It names a stream of the circuit's body that reads
a tape in a loop at table top and that no call passes by tape, on passes the stream
reads a slot on. It names an input of the circuit's body at table top, once. Or it
names, in a table function, a stream passed to it by tape, on passes of its call
whose ranks rise by one amount, in the cell of the input the stream is passed at. -/
theorem bindEmits_ok {env : Env} {h : Certificate.Height} {passed : List PassedStream}
    {d : Certificate.Bind} {cell slot : ℕ} {stride : ℤ} {row rows : ℕ}
    (hb : bindEmits env h passed d = .ok (cell, slot, stride, row, rows)) :
    0 < d.count ∧ (d.count = 1 ∨ 0 < d.step) ∧
    ((env.index = 0 ∧ ∃ x lc, env.table.tapes.find? (·.1 == d.node) = some x ∧
        passed.any (·.stream == d.node) = false ∧
        ((env.scopes[d.node - env.base.nodes]?).getD none).bind (env.lcs[·]?) = some lc ∧
        lc.parent = none ∧ streamsOn x.2 d.first = true ∧
        streamsOn x.2 (d.first + (d.count - 1) * d.step) = true ∧
        cell = d.node ∧ slot = (tapeSlot x.2 d.first).toNat ∧ stride = x.2.stride * d.step ∧
        row = lc.start + d.first * lc.block + env.row (d.node - env.base.nodes) ∧
        rows = d.step * lc.block) ∨
      (env.index = 0 ∧ env.table.tapes.find? (·.1 == d.node) = none ∧
        env.base.nodes ≤ d.node ∧
        (env.nodes[d.node - env.base.nodes]?).map (·.op) = some (.input slot) ∧
        (env.scopes[d.node - env.base.nodes]?).getD none = none ∧ d.first = 0 ∧ d.count = 1 ∧
        cell = d.node ∧ stride = 1 ∧ row = env.row (d.node - env.base.nodes) ∧ rows = 0) ∨
      (env.index ≠ 0 ∧ ∃ H rank,
        passed.find? (fun H => H.stream == d.node && H.callee == env.index) = some H ∧
        runRank H.runs d.first = some rank ∧
        ((H.runs.filterMap fun r => r.1.inter ⟨d.first, d.step, d.count⟩).map (·.count)).sum =
          d.count ∧
        (∀ I ∈ H.runs.filterMap fun r => r.1.inter ⟨d.first, d.step, d.count⟩,
          ∀ p ∈ [I.first, I.first + (I.count - 1) * I.step],
            runRank H.runs p = some (rank + (p - d.first) / d.step *
              (if d.count == 1 then 0 else (runRank H.runs (d.first + d.step)).getD rank - rank))) ∧
        cell = H.input ∧ slot = (tapeSlot H.tape d.first).toNat ∧
        stride = H.tape.stride * d.step ∧
        row = (H.first + rank) * h.block + env.row (H.input - env.base.nodes) ∧
        rows = (if d.count == 1 then 0 else (runRank H.runs (d.first + d.step)).getD rank - rank) *
          h.block)) := by
  unfold bindEmits at hb
  simp only at hb
  obtain ⟨⟨⟩, h1, hb⟩ := bind_ok.mp hb
  rw [require_ok, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq,
    decide_eq_true_eq] at h1
  refine ⟨h1.1, h1.2, ?_⟩
  split at hb
  · rename_i fst tape hidx htape
    obtain ⟨⟨⟩, h2, hb⟩ := bind_ok.mp hb
    split at hb
    · rename_i lc hlc
      obtain ⟨⟨⟩, h3, hb⟩ := bind_ok.mp hb
      obtain ⟨⟨⟩, h4, hb⟩ := bind_ok.mp hb
      rw [require_ok, Bool.not_eq_true'] at h2
      rw [require_ok, Option.isNone_iff_eq_none] at h3
      rw [require_ok, Bool.and_eq_true] at h4
      simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hb
      exact .inl ⟨hidx, _, lc, htape, h2, hlc, h3, h4.1, h4.2, rfl, rfl, rfl, rfl, rfl⟩
    · simp [throw, throwThe, MonadExceptOf.throw] at hb
  · rename_i slot' hidx htape hop
    obtain ⟨⟨⟩, h2, hb⟩ := bind_ok.mp hb
    obtain ⟨⟨⟩, h3, hb⟩ := bind_ok.mp hb
    rw [require_ok, beq_iff_eq] at h2
    rw [require_ok, Bool.and_eq_true, beq_iff_eq, beq_iff_eq] at h3
    simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hb
    obtain ⟨hle, hop'⟩ := Option.ite_none_right_eq_some.mp hop
    exact .inr (.inl ⟨hidx, htape, hle, hop', h2, h3.1, h3.2, rfl, rfl, rfl, rfl⟩)
  · simp [throw, throwThe, MonadExceptOf.throw] at hb
  · rename_i u hidx
    split at hb
    · rename_i H hH
      split at hb
      · rename_i rank hrank
        obtain ⟨⟨⟩, h2, hb⟩ := bind_ok.mp hb
        obtain ⟨⟨⟩, h3, hb⟩ := bind_ok.mp hb
        rw [require_ok, beq_iff_eq] at h2
        rw [require_ok, List.all_eq_true] at h3
        simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hb
        obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hb
        refine .inr (.inr ⟨by rw [hidx]; exact Nat.succ_ne_zero u, H, rank, hH, hrank, h2,
          fun I hI p hp => ?_, rfl, rfl, rfl, rfl, rfl⟩)
        have := List.all_eq_true.mp (h3 I hI) p hp
        simpa [runRank] using this
      · simp [throw, throwThe, MonadExceptOf.throw] at hb
    · simp [throw, throwThe, MonadExceptOf.throw] at hb

/-- Where `bindLane` accepts, the lane names its bind's reader with the bind's role and
count on the emits `bindEmits` gives, and its three numbers are those the endpoint's key
opens with. A holder's key opens with its own row and one channel. Under a channel below
`2 ^ 64` it names one row of its followers, and any other channel is its reader's own. -/
theorem bindLane_ok {env : Env} {t : Table} {n : ℕ} {h : Certificate.Height}
    {passed : List PassedStream} {d : Certificate.Bind} {spec : BusSpec} {L : Lane}
    (hb : bindLane env t n h passed d spec cutBound = .ok L) :
    L.node = d.node ∧ L.role = d.role ∧ L.count = d.count ∧
      bindEmits env h passed d = .ok (L.cell, L.slot, L.stride, L.row, L.rows) ∧
      opening t n L.count L.row L.rows spec.slots = some (L.x, L.y, L.z) ∧
      (L.role = .holder → L.x = ownRow L.count L.row L.rows ∧ L.z.step = 0 ∧
        (L.z.first < 2 ^ 64 → L.y.step = 0 ∧ L.y.first < 2 ^ 64) ∧
        (¬ L.z.first < 2 ^ 64 → L.z.first = 2 ^ 64 + L.node)) := by
  unfold bindLane at hb
  simp only at hb
  obtain ⟨⟨cell, slot, stride, row, rows⟩, he, hb⟩ := bind_ok.mp hb
  simp only at hb
  obtain ⟨⟨⟩, -, hb⟩ := bind_ok.mp hb
  split at hb
  · rename_i x y z hopen
    cases hr : d.role with
    | holder =>
      rw [hr] at hb
      simp only at hb
      obtain ⟨⟨⟩, h1, hb⟩ := bind_ok.mp hb
      obtain ⟨⟨⟩, h2, hb⟩ := bind_ok.mp hb
      simp only [pure, Except.pure, Except.ok.injEq] at hb
      subst hb
      rw [require_ok, Bool.and_eq_true, beq_iff_eq, beq_iff_eq] at h1
      rw [require_ok] at h2
      refine ⟨rfl, rfl, rfl, he, hopen, fun _ => ⟨h1.1, h1.2, fun hz => ?_, fun hz => ?_⟩⟩
      · simp only [hz, ↓reduceIte] at h2
        simpa using h2
      · simp only [hz, ↓reduceIte] at h2
        simpa using h2
    | follower =>
      rw [hr] at hb
      simp only [pure, Except.pure, Except.ok.injEq] at hb
      subst hb
      exact ⟨rfl, rfl, rfl, he, hopen, fun h => by cases h⟩
  · simp [throw, throwThe, MonadExceptOf.throw] at hb

/-- Where `bindLanes` accepts, it gives one lane for each bind C
lists, in C's order. Lane `m` is what `bindLane` gives bind `m` with
endpoint `m` of the table's last endpoints in Π, one for each bind. -/
theorem bindLanes_ok {env : Env} {t : Table} {o next : Certificate.Offsets} {n : ℕ}
    {h : Certificate.Height} {passed : List PassedStream} {lanes : List Lane}
    (hb : bindLanes env t o next n h passed cutBound = .ok lanes) :
    lanes.length = env.body.binds.length ∧
      ∀ m (hm : m < lanes.length), ∃ d,
        ∃ he : next.endpoints - lanes.length + m < t.buses.length,
          env.body.binds[m]? = some d ∧
          bindLane env t n h passed d (t.buses[next.endpoints - lanes.length + m]).2 cutBound =
            .ok lanes[m] := by
  unfold bindLanes at hb
  simp only at hb
  obtain ⟨⟨⟩, hreq, hb⟩ := bind_ok.mp hb
  rw [require_ok, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hreq
  obtain ⟨hlen, hall⟩ := mapM_ok_getElem hb
  rw [List.length_zip, hreq.2, Nat.min_self] at hlen
  refine ⟨hlen, fun m hm => ?_⟩
  have hz : m < (env.body.binds.zip ((t.buses.take next.endpoints).drop
      (next.endpoints - env.body.binds.length))).length := by
    rw [List.length_zip, hreq.2, Nat.min_self]
    omega
  have hheld := hreq.2
  rw [List.length_drop, List.length_take] at hheld
  have he : next.endpoints - lanes.length + m < t.buses.length := by omega
  have := hall m hz hm
  rw [List.getElem_zip] at this
  refine ⟨_, he, List.getElem?_eq_getElem (by omega), ?_⟩
  simp only [List.getElem_drop, List.getElem_take] at this
  simpa only [hlen] using this

/-- Table function that `bindLanes` accepts on no stream passed by tape
binds nothing, and `bindLanes` accepts it on any list of passed streams. -/
theorem bindLanes_nil {env : Env} {t : Table} {o next : Certificate.Offsets} {n : ℕ}
    {h : Certificate.Height} {lanes : List Lane} (h0 : env.index ≠ 0)
    (hb : bindLanes env t o next n h [] cutBound = .ok lanes) (passed : List PassedStream) :
    lanes = [] ∧ bindLanes env t o next n h passed cutBound = .ok [] := by
  obtain ⟨hlen, hall⟩ := bindLanes_ok hb
  have hbinds : env.body.binds = [] := by
    by_contra hne
    have hm : 0 < lanes.length := by
      rw [hlen]
      exact List.length_pos_iff.mpr hne
    obtain ⟨d, _, -, hl⟩ := hall 0 hm
    obtain ⟨-, -, -, he, -⟩ := bindLane_ok hl
    obtain ⟨-, -, hc | hc | ⟨-, H, -, hH, -⟩⟩ := bindEmits_ok he
    · exact h0 hc.1
    · exact h0 hc.1
    · cases hH
  have hnil : lanes = [] := List.eq_nil_of_length_eq_zero (by rw [hlen, hbinds]; rfl)
  subst hnil
  refine ⟨rfl, ?_⟩
  unfold bindLanes at hb ⊢
  simp only [hbinds, List.zip_nil_left, List.mapM_nil] at hb ⊢
  exact hb

/-- `filterMap` that keeps every element maps each to its result, in order. -/
theorem filterMap_forall₂ {α β : Type} {f : α → Option β} :
    ∀ {l : List α}, (l.filterMap f).length = l.length →
      List.Forall₂ (fun a b => f a = some b) l (l.filterMap f)
  | [], _ => .nil
  | a :: l, h => by
    rw [List.filterMap_cons] at h ⊢
    cases hf : f a with
    | none =>
      rw [hf] at h
      simp only at h
      have := List.length_filterMap_le f l
      simp only [List.length_cons] at h
      omega
    | some b =>
      rw [hf] at h
      simp only [List.length_cons, Nat.add_right_cancel_iff] at h
      exact .cons hf (filterMap_forall₂ h)

/-- Stream `H` is the one call `i` of the table passes by tape at operand `j`. The call runs
in one loop, on the passes of boxes that each hold one progression, and `H` holds the stream's
tape, the table called with its input at `j`, the first rank C records for the call, and one
run for each box, with the rank of its first pass and the ranks from each pass to the next,
joined where two make one (`joinRuns`). C places the stream in no column of the body. -/
def PassedAt (env : Env) (b : Certificate.Body) (i j : ℕ) (H : PassedStream) : Prop :=
  ∃ (c : Graph.Call) (boxes : List (List Progression)) (classed : List (Progression × ℕ × ℕ))
    (record : Certificate.Call) (x : ℕ × Graph.Tape) (callee : Graph.Table),
    env.table.calls[i]? = some c ∧ c.args[j]? = some (.node H.stream) ∧
    env.cx.passes c.table j = true ∧
    env.markedBoxes (c.owner.map (· - env.base.loops)) c.selector
      s!"call {env.base.calls + i}" = .ok boxes ∧
    List.Forall₂ (fun D r => ∃ P, D = [P] ∧
      r = (P, (env.ranksOf (c.owner.map (· - env.base.loops)) boxes).rank [P.first],
        (corners [P.count] fun t =>
          (env.ranksOf (c.owner.map (· - env.base.loops)) boxes).rank (pointAt [P] t)).headD 0))
      boxes classed ∧
    H.runs = joinRuns classed ∧
    b.calls.find? (·.index == env.base.calls + i) = some record ∧ H.first = record.first ∧
    env.table.tapes.find? (·.1 == H.stream) = some x ∧ H.tape = x.2 ∧ H.callee = c.table ∧
    env.cx.graph.tables[c.table]? = some callee ∧
    (inputsBySlot callee (base env.cx.graph c.table).nodes)[j]? = some H.input ∧
    (env.faceAt H.stream).isNone = true

/-- Where `passedStreams` accepts, each stream it gives is one a call passes by tape
at an operand, and each operand a call passes by tape gives one of its streams. -/
theorem passedStreams_ok {env : Env} {b : Certificate.Body} {PS : List PassedStream}
    (h : passedStreams env b = .ok PS) :
    (∀ H ∈ PS, ∃ i j, PassedAt env b i j H) ∧
    ∀ i c j, env.table.calls[i]? = some c → j < c.args.length →
      env.cx.passes c.table j = true → ∃ H ∈ PS, PassedAt env b i j H := by
  unfold passedStreams at h
  obtain ⟨f, h, hf⟩ : ∃ f : Graph.Call × ℕ → Except Refusal (List PassedStream),
      List.flatMapM f env.table.calls.zipIdx = Except.ok PS ∧ f = _ := ⟨_, h, rfl⟩
  have key : ∀ c i zs, env.table.calls[i]? = some c → f (c, i) = .ok zs →
      zs.length = (c.args.zipIdx.filter fun x => env.cx.passes c.table x.2).length ∧
      ∀ k (hk : k < zs.length)
        (hk' : k < (c.args.zipIdx.filter fun x => env.cx.passes c.table x.2).length),
        PassedAt env b i (c.args.zipIdx.filter fun x => env.cx.passes c.table x.2)[k].2
          zs[k] := by
    intro c i zs hc hzs
    subst hf
    simp only at hzs
    split at hzs
    · rename_i hempty
      simp only [pure, Except.pure, Except.ok.injEq] at hzs
      subst hzs
      rw [List.isEmpty_iff] at hempty
      exact ⟨by rw [hempty]; rfl, fun k hk => absurd hk (by simp)⟩
    · obtain ⟨boxes, hboxes, hzs⟩ := bind_ok.mp hzs
      obtain ⟨⟨⟩, hreq, hzs⟩ := bind_ok.mp hzs
      rw [require_ok, beq_iff_eq] at hreq
      split at hzs
      · rename_i record hrecord
        obtain ⟨hlen, hall⟩ := mapM_ok_getElem hzs
        refine ⟨hlen, fun k hk hk' => ?_⟩
        have hstep := hall k hk' hk
        generalize hx : (c.args.zipIdx.filter fun x => env.cx.passes c.table x.2)[k] = aj
          at hstep
        obtain ⟨a, j⟩ := aj
        have hmem : (a, j) ∈ c.args.zipIdx.filter fun x => env.cx.passes c.table x.2 := by
          rw [← hx]
          exact List.getElem_mem _
        obtain ⟨hmem, hpass⟩ := List.mem_filter.mp hmem
        have haj : c.args[j]? = some a := List.mem_zipIdx_iff_getElem?.mp hmem
        simp only at hstep hpass
        cases a with
        | const cc => simp [throw, throwThe, MonadExceptOf.throw] at hstep
        | node m =>
          simp only at hstep
          cases htape : env.table.tapes.find? (·.1 == m) with
          | none => simp [htape, throw, throwThe, MonadExceptOf.throw] at hstep
          | some x =>
            simp only [htape, Option.map_some] at hstep
            cases htab : env.cx.graph.tables[c.table]? with
            | none => simp [htab, throw, throwThe, MonadExceptOf.throw] at hstep
            | some callee =>
              simp only [htab] at hstep
              split at hstep
              · rename_i input hinput
                obtain ⟨⟨⟩, hface, hstep⟩ := bind_ok.mp hstep
                rw [require_ok] at hface
                simp only [pure, Except.pure, Except.ok.injEq] at hstep
                rw [← hstep]
                exact ⟨c, boxes, _, record, x, callee, hc, haj, hpass, hboxes,
                  filterMap_forall₂ hreq |>.imp (fun D r hDr => by
                    split at hDr
                    · rename_i P
                      exact ⟨P, rfl, (Option.some.inj hDr).symm⟩
                    · cases hDr), rfl, hrecord, rfl, htape, rfl, rfl, htab, hinput, hface⟩
              · simp [throw, throwThe, MonadExceptOf.throw] at hstep
      · simp [throw, throwThe, MonadExceptOf.throw] at hzs
  refine ⟨fun H hH => ?_, fun i c j hc hj hp => ?_⟩
  · obtain ⟨⟨c, i⟩, hci, zs, hzs, hHz⟩ := flatMapM_mem h H hH
    obtain ⟨-, hall⟩ := key c i zs (List.mem_zipIdx_iff_getElem?.mp hci) hzs
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hHz
    exact ⟨i, _, hall k hk (by
      rw [← (key c i zs (List.mem_zipIdx_iff_getElem?.mp hci) hzs).1]
      exact hk)⟩
  · obtain ⟨zs, hzs, hsub⟩ := flatMapM_ok_mem h (c, i) (List.mem_zipIdx_iff_getElem?.mpr hc)
    obtain ⟨hlen, hall⟩ := key c i zs hc hzs
    have hmem : (c.args[j], j) ∈ c.args.zipIdx.filter fun x => env.cx.passes c.table x.2 :=
      List.mem_filter.mpr ⟨List.mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem hj), hp⟩
    obtain ⟨k, hk, hek⟩ := List.getElem_of_mem hmem
    have hk' : k < zs.length := by
      rw [hlen]
      exact hk
    have := hall k hk' hk
    rw [hek] at this
    exact ⟨zs[k], hsub _ (List.getElem_mem hk'), this⟩

/-- Lists that a relation with one result per element relates to one list are one list. -/
theorem forall₂_right_unique {α β : Type} {R : α → β → Prop}
    (hR : ∀ a b b', R a b → R a b' → b = b') :
    ∀ {l : List α} {m m' : List β}, List.Forall₂ R l m → List.Forall₂ R l m' → m = m'
  | [], _, _, .nil, .nil => rfl
  | _ :: _, _ :: _, _ :: _, .cons h t, .cons h' t' => by
    rw [hR _ _ _ h h', forall₂_right_unique hR t t']

/-- Operand `j` of call `i` passes one stream by tape at most. -/
theorem PassedAt.unique {env : Env} {b : Certificate.Body} {i j : ℕ} {H H' : PassedStream}
    (h : PassedAt env b i j H) (h' : PassedAt env b i j H') : H = H' := by
  obtain ⟨c, boxes, classed, record, x, callee, hc, harg, -, hboxes, hcl, hruns, hrec, hfirst,
    htape, htp, hcallee, htab, hin, -⟩ := h
  obtain ⟨c', boxes', classed', record', x', callee', hc', harg', -, hboxes', hcl', hruns', hrec',
    hfirst', htape', htp', hcallee', htab', hin', -⟩ := h'
  rw [hc, Option.some.injEq] at hc'
  subst hc'
  rw [harg, Option.some.injEq, Graph.Arg.node.injEq] at harg'
  rw [hboxes, Except.ok.injEq] at hboxes'
  subst hboxes'
  rw [hrec, Option.some.injEq] at hrec'
  subst hrec'
  rw [← harg', htape, Option.some.injEq] at htape'
  subst htape'
  rw [htab, Option.some.injEq] at htab'
  subst htab'
  rw [hin, Option.some.injEq] at hin'
  have hcls : classed = classed' := forall₂_right_unique (fun D r r' hr hr' => by
    obtain ⟨P, hP, rfl⟩ := hr
    obtain ⟨P', hP', rfl⟩ := hr'
    rw [hP, List.cons.injEq] at hP'
    rw [hP'.1]) hcl hcl'
  subst hcls
  cases H
  cases H'
  simp only at harg' hruns hruns' hfirst hfirst' htp htp' hcallee hcallee' hin'
  simp only [PassedStream.mk.injEq]
  exact ⟨harg', htp.trans htp'.symm, hcallee.trans hcallee'.symm, hin', hfirst.trans hfirst'.symm,
    hruns.trans hruns'.symm⟩

end Heka.Sound
