-- SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
-- SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
-- SPDX-License-Identifier: MIT OR Apache-2.0

module

public import Heka.Sound.Held.Seat
public import Heka.Sound.TapeLanes

/-!
# Values the tape bus binds

`check` binds two readers of one tape slot by a follower and a holder whose keys
agree on Π's tape bus, and the run needs their two cells to hold one value on every
trace that satisfies Π. This module proves that they do (`TapeWalk.bound_values`).
A follower and a holder whose keys open with the same three numbers on two emits
read the same values in the slots of their cells, on the rows of those emits.

The proof reads the bus on the trace. `Checked.endpoint` finds the endpoint of a lane
in Π. It is a `Permutation` endpoint whose multiplicity marks the rows of the lane's
emits (`endpoint_marks`). The checker reads the selector's shape at one height, and
a bounded shape ordered there is ordered at every height it is valid at, the table's
own included (`ordered_height`). The endpoint's key on each of those rows opens with
the lane's three numbers (`opening_ok`) and goes on with the slots of the lane's cell.

Hekate holds the bus balanced. Every key has total multiplicity zero over its `Permutation`
endpoints, which in characteristic two makes the emits of the key even in number.
`TapeWalk.follower_met` counts the emits of the key of a follower's emit. Every endpoint
on the bus is a lane's (`TapeWalk.tape_endpoint`) and no other follower's emit carries
the key (`TapeWalk.follower_unique`), hence the count would be one were no holder to emit
it. Some holder therefore emits the same key, with the same values after the three numbers.

That holder need not be the one C binds the follower to. Every holder whose key opens
alike holds the same cell on the same row (`TapeWalk.holders_agree`), which carries
the values to it and gives `bound_values`. The proof of the circuit's tape reads
the one value of each slot through it, between the readers that `bindings` holds bound.
-/

@[expose] public section

namespace Heka.Sound

open Statement Hekate Heka.Check

variable {cutBound : ℕ}

theorem segments_le : ∀ {segs : List CadenceSegment} {prev limit : ℕ},
    FixedShape.SegmentsFit segs prev limit → prev ≤ limit
  | [], _, _, h => h
  | s :: rest, prev, limit, h => by
    have h1 := segments_le h.2
    have h2 := h.1
    have h3 : s.origin ≤ s.origin + s.stride * s.count := Nat.le_add_right _ _
    omega

/-- Each of the segments that fit below `limit` ends at or below it. -/
theorem segments_ends : ∀ {segs : List CadenceSegment} {prev limit : ℕ},
    FixedShape.SegmentsFit segs prev limit → ∀ s ∈ segs, s.origin + s.stride * s.count ≤ limit
  | [], _, _, _, s, hs => absurd hs List.not_mem_nil
  | t :: rest, prev, limit, h, s, hs => by
    rcases List.mem_cons.mp hs with rfl | hs
    · exact segments_le h.2
    · exact segments_ends h.2 s hs

/-- Bounded shape ordered at one height is ordered at every height it is valid at. -/
theorem ordered_height {shape : FixedShape} {ty : ColumnType} {n nv : ℕ}
    (hb : BoundedShape shape = true) (hv : shape.Valid ty nv) (hord : OrderedShape n shape) :
    OrderedShape nv shape := by
  cases shape with
  | cadence stride count origin values => exact ⟨hord.1, hv.2.2.1⟩
  | segments segs =>
    obtain ⟨-, -, hfit⟩ := hv
    refine List.forall_iff_forall_mem.mpr fun s hs => ?_
    exact ⟨(List.forall_iff_forall_mem.mp hord s hs).1, segments_ends hfit s hs⟩
  | sparse entries =>
    refine List.forall_iff_forall_mem.mpr fun e he => ?_
    exact ⟨(List.forall_iff_forall_mem.mp hord e he).1,
      fun _ => List.forall_iff_forall_mem.mp hv.1 e he⟩
  | _ => simp at hb

/-- Two keys that are one list open with the same three numbers and go on alike. -/
theorem key_triple {L L' : Lane} {u u' : ℕ} {X Y Z X' Y' Z' : GF256} {r r' : List GF256}
    (h : X :: Y :: Z :: r = X' :: Y' :: Z' :: r')
    (hX : ((Coords.toNat X : ℕ) : ℤ) = L.x.at u) (hY : ((Coords.toNat Y : ℕ) : ℤ) = L.y.at u)
    (hZ : ((Coords.toNat Z : ℕ) : ℤ) = L.z.at u)
    (hX' : ((Coords.toNat X' : ℕ) : ℤ) = L'.x.at u')
    (hY' : ((Coords.toNat Y' : ℕ) : ℤ) = L'.y.at u')
    (hZ' : ((Coords.toNat Z' : ℕ) : ℤ) = L'.z.at u') : L.keyAt u = L'.keyAt u' ∧ r = r' := by
  simp only [List.cons.injEq] at h
  obtain ⟨rfl, rfl, rfl, rfl⟩ := h
  refine ⟨?_, rfl⟩
  unfold Lane.keyAt
  rw [← hX, ← hY, ← hZ, hX', hY', hZ']

namespace TapeWalk

variable {g : Graph} {π : Program} {c : Certificate}

/-- Endpoint of a lane in Π, on a trace that satisfies Π. It is a `Permutation` endpoint on
the tape bus whose multiplicity marks the rows of the lane's emits. On the row of each emit its
key opens with the three numbers of the lane and goes on with the slots of the lane's cell. -/
theorem Checked.endpoint {W : TapeWalk g π c cutBound} (hcheck : check g π c cutBound = .ok ())
    {hs : Heights} {pub : List GF256} {T : ℕ → ℕ → ℕ → GF256} (hsat : Sat π hs pub T)
    {q i : ℕ} {hi : i < (seated g c q).length} {t : Table} {n : ℕ} {lcs : Array LoopClasses}
    {cl : ClassLiveness} (hC : W.Checked hi t n lcs cl) {m : ℕ} {L : Lane}
    (hL : (W.lanes q i)[m]? = some L) {j : ℕ}
    (hj : j = blockStart (tableList π hs) tableEndpoints q +
      ((seatEnd (Context.of g) c q t i).endpoints - (W.lanes q i).length + m)) :
    ∃ sl, ∃ hq : q < (tableList π hs).length, ∃ hlt : j < (π.endpoints hs T).length,
      ownSlots (seatEnv (Context.of g) (seated g c q)[i] lcs) (seated g c q)[i].body
        (seated g c q)[i].offsets L.cell = .ok sl ∧
      (π.endpoints hs T)[j].busId = tapeBus (Context.of g) ∧
      (π.endpoints hs T)[j].spec.kind = .permutation ∧
      (π.endpoints hs T)[j].numVars = (tableList π hs)[q].1.2 ∧
      Marks (π.endpoints hs T)[j].mult ((List.range L.count).map fun u => L.row + L.rows * u)
        (π.endpoints hs T)[j].numVars ∧
      ∀ u < L.count, ∃ X Y Z,
        (π.endpoints hs T)[j].key (L.row + L.rows * u) =
          X :: Y :: Z :: sl.map (slotOn (t.virtualTrace (T q)) (L.row + L.rows * u)) ∧
        ((Coords.toNat X : ℕ) : ℤ) = L.x.at u ∧ ((Coords.toNat Y : ℕ) : ℤ) = L.y.at u ∧
        ((Coords.toNat Z : ℕ) : ℤ) = L.z.at u := by
  subst hj
  obtain ⟨d, -, he, hbl, hdem⟩ := hC.lane hL
  obtain ⟨-, -, -, -, hopen, -⟩ := bindLane_ok hbl
  obtain ⟨hbus, hkind, hrecv, hown, col, shape, hsel, -, -, hpin, hbd, hord, hrows⟩ :=
    bindDemand_ok hdem
  have hlen : hs.chiplets.length = π.chiplets.length := hsat.1.1.2.1
  obtain ⟨hq1, htq1⟩ := List.getElem?_eq_some_iff.mp hC.table
  have hql : q < (tableList π hs).length := by
    simp only [tableList, List.length_zipIdx, List.length_zip, List.length_cons, hlen]
    simpa using hq1
  obtain ⟨h1, h2, htl⟩ := tableList_getElem π hs hql
  have htq : (tableList π hs)[q].1.1 = t := by
    rw [htl]
    exact htq1
  obtain ⟨hholds, hadmits, hmax⟩ := table_holds hsat hql
  obtain ⟨hq0, before, out, hrun⟩ := seated_program hcheck hi
  have hshapes := (program_seats hrun).2
  rw [htq1] at hshapes
  rw [htq] at hholds hadmits
  have he' : (seatEnd (Context.of g) c q t i).endpoints - (W.lanes q i).length + m <
      (tableList π hs)[q].1.1.buses.length := by
    rw [htq]
    exact he
  obtain ⟨hjp, hplaced⟩ := placed_at π hs hql he'
  simp only [htq] at hplaced
  have hlt : blockStart (tableList π hs) tableEndpoints q +
      ((seatEnd (Context.of g) c q t i).endpoints - (W.lanes q i).length + m) <
        (π.endpoints hs T).length := by
    rw [endpoints_length]
    exact hjp
  obtain ⟨hebus, hespec, heV, henv, -⟩ := endpoints_getElem π hs T hjp
  obtain ⟨e, hedef⟩ : ∃ e, e = (π.endpoints hs T)[blockStart (tableList π hs) tableEndpoints q +
      ((seatEnd (Context.of g) c q t i).endpoints - (W.lanes q i).length + m)]'hlt := ⟨_, rfl⟩
  rw [← hedef, hplaced] at hebus hespec heV henv
  simp only at hebus hespec heV henv
  have hsel' : ((π.placed hs)[blockStart (tableList π hs) tableEndpoints q +
      ((seatEnd (Context.of g) c q t i).endpoints - (W.lanes q i).length + m)]'hjp
        ).OrderedSelector := by
    obtain ⟨ty, hvalid⟩ := pin_valid hadmits.2.2.2.1 hpin
    rw [hplaced]
    simp only [Placed.OrderedSelector, hsel, hpin]
    exact ordered_height hbd hvalid hord
  have hmk := endpoint_marks hsat hjp (by rw [hplaced]; exact hrecv) hsel'
  rw [← hedef, hplaced] at hmk
  simp only [Placed.selectorShape, hsel, Option.bind_some, hpin] at hmk
  rw [emitRows_bounded hbd _ n, hrows, ← henv] at hmk
  have hle : e.numVars ≤ 64 := by
    rw [henv]
    unfold maxTableVars at hmax
    omega
  obtain ⟨a, b, c', rest, hslots, hval⟩ := opening_ok hopen (e := e) hle (by
    intro c'' shape'' hp r hr
    rw [heV]
    exact pinned_value hholds.2.2.2 hshapes hp (by rwa [henv] at hr) n)
  rw [hslots] at hown
  simp only [List.drop_succ_cons, List.drop_zero] at hown
  have hplain := ownSlots_plain hown
  refine ⟨rest, hql, hlt, hown, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← hedef, hebus]
    exact hbus
  · rw [← hedef, hespec]
    exact hkind
  · rw [← hedef]
    exact henv
  · rw [← hedef]
    exact hmk
  · rw [← hedef]
    intro u hu
    have hx : L.row + L.rows * u < 2 ^ e.numVars :=
      hmk.2.2 _ (List.mem_map.mpr ⟨u, List.mem_range.mpr hu, rfl⟩)
    obtain ⟨hX, hY, hZ⟩ := hval u hu hx
    refine ⟨_, _, _, ?_, hX, hY, hZ⟩
    unfold Endpoint.key
    rw [hespec, hslots, List.map_cons, List.map_cons, List.map_cons,
      List.map_congr_left fun s hs => slotValue_plain (hplain s hs) _, heV]

/-- Key that a follower emits is emitted by a holder too, on a trace that satisfies Π. The holder's
key opens with the follower's three numbers, and the slots of its cell hold on the row of
its emit what the slots of the follower's cell hold on the row of the follower's emit. -/
theorem follower_met (W : TapeWalk g π c cutBound) (hcheck : check g π c cutBound = .ok ())
    {hs : Heights} {pub : List GF256} {T : ℕ → ℕ → ℕ → GF256} (hsat : Sat π hs pub T)
    {q i m : ℕ} {hi : i < (seated g c q).length} {t : Table} {n : ℕ} {lcs : Array LoopClasses}
    {cl : ClassLiveness} (hC : W.Checked hi t n lcs cl) {f : Lane}
    (hL : (W.lanes q i)[m]? = some f) (hr : f.role = .follower) {u : ℕ} (hu : u < f.count)
    {sl : List Slot}
    (hsl : ownSlots (seatEnv (Context.of g) (seated g c q)[i] lcs) (seated g c q)[i].body
      (seated g c q)[i].offsets f.cell = .ok sl) :
    ∃ (q' i' m' : ℕ), ∃ hi' : i' < (seated g c q').length, ∃ t' n' lcs' cl' h u' sl',
      W.Checked hi' t' n' lcs' cl' ∧ (W.lanes q' i')[m']? = some h ∧ h.role = .holder ∧
      u' < h.count ∧ h.keyAt u' = f.keyAt u ∧
      ownSlots (seatEnv (Context.of g) (seated g c q')[i'] lcs') (seated g c q')[i'].body
        (seated g c q')[i'].offsets h.cell = .ok sl' ∧
      sl'.map (slotOn (t'.virtualTrace (T q')) (h.row + h.rows * u')) =
        sl.map (slotOn (t.virtualTrace (T q)) (f.row + f.rows * u)) := by
  obtain ⟨main, hmain, R, hap⟩ := W.readers
  obtain ⟨J, hJ⟩ : ∃ J, J = blockStart (tableList π hs) tableEndpoints q +
      ((seatEnd (Context.of g) c q t i).endpoints - (W.lanes q i).length + m) := ⟨_, rfl⟩
  obtain ⟨sl0, hq, hlt, hown, hbus, hkind, hnv, hmk, hkeys⟩ := hC.endpoint hcheck hsat hL hJ
  obtain rfl : sl0 = sl := Except.ok.inj (hown.symm.trans hsl)
  obtain ⟨X, Y, Z, hK, hX, hY, hZ⟩ := hkeys u hu
  have hxmem : f.row + f.rows * u ∈ (List.range f.count).map fun u => f.row + f.rows * u :=
    List.mem_map.mpr ⟨u, List.mem_range.mpr hu, rfl⟩
  by_contra hno
  have hbal := List.forall_iff_forall_mem.mp hsat.2.2.2.1 _ (List.getElem_mem hlt) hkind
    (f.row + f.rows * u) (hmk.2.2 _ hxmem)
  have hone : (π.endpoints hs T)[J].count
      ((π.endpoints hs T)[J].key (f.row + f.rows * u)) = 1 := by
    rw [count_marks hmk]
    have hfil : (((List.range f.count).map fun u => f.row + f.rows * u).filter fun x =>
        (π.endpoints hs T)[J].key x = (π.endpoints hs T)[J].key (f.row + f.rows * u)) =
        ((List.range f.count).map fun u => f.row + f.rows * u).filter
          fun y => decide (y = f.row + f.rows * u) := by
      apply List.filter_congr
      intro x hx
      simp only [decide_eq_decide]
      constructor
      · intro hkey
        obtain ⟨u', hu', rfl⟩ := List.mem_map.mp hx
        rw [List.mem_range] at hu'
        obtain ⟨X', Y', Z', hK', hX', hY', hZ'⟩ := hkeys u' hu'
        rw [hK', hK] at hkey
        obtain ⟨hk3, -⟩ := key_triple hkey hX' hY' hZ' hX hY hZ
        obtain ⟨-, -, -, rfl⟩ := W.follower_unique hmain R hap hi hi hL hL hr hr hu' hu hk3
        rfl
      · rintro rfl
        rfl
    rw [hfil, filter_eq_one hmk.2.1 hxmem, Nat.cast_one]
  have hzero : ∀ j (hj : j < (π.endpoints hs T).length), j ≠ J →
      ((π.endpoints hs T)[j].busId = (π.endpoints hs T)[J].busId ∧
        (π.endpoints hs T)[j].spec.kind = .permutation) →
      (π.endpoints hs T)[j].count ((π.endpoints hs T)[J].key (f.row + f.rows * u)) = 0 := by
    intro j hj hjJ hP
    have hj' : j < (π.placed hs).length := by rwa [endpoints_length] at hj
    obtain ⟨hbusj, -, -, -, -⟩ := endpoints_getElem π hs T hj'
    have hbj : (π.placed hs)[j].busId = tapeBus (Context.of g) := by
      rw [← hbusj, hP.1, hbus]
    obtain ⟨q', i', m', t', hi', hm', ht', hjeq⟩ := W.tape_endpoint hs hj' hbj
    obtain ⟨t'', n', lcs', cl', hC'⟩ := W.checked hi'
    obtain rfl : t'' = t' := Option.some.inj (hC'.table.symm.trans ht')
    have hL' : (W.lanes q' i')[m']? = some (W.lanes q' i')[m'] := List.getElem?_eq_getElem hm'
    obtain ⟨sl', hq', hlt', hown', -, -, -, hmk', hkeys'⟩ := hC'.endpoint hcheck hsat hL' hjeq
    rw [count_marks hmk']
    have hfil : (((List.range (W.lanes q' i')[m'].count).map fun u =>
        (W.lanes q' i')[m'].row + (W.lanes q' i')[m'].rows * u).filter fun x =>
        (π.endpoints hs T)[j].key x = (π.endpoints hs T)[J].key (f.row + f.rows * u)) = [] := by
      rw [List.filter_eq_nil_iff]
      intro x hx hkey
      obtain ⟨u', hu', rfl⟩ := List.mem_map.mp hx
      rw [List.mem_range] at hu'
      obtain ⟨X', Y', Z', hK', hX', hY', hZ'⟩ := hkeys' u' hu'
      have hkey' := of_decide_eq_true hkey
      rw [hK', hK] at hkey'
      obtain ⟨hk3, hvals⟩ := key_triple hkey' hX' hY' hZ' hX hY hZ
      cases hrole : (W.lanes q' i')[m'].role with
      | follower =>
        obtain ⟨rfl, rfl, rfl, -⟩ :=
          W.follower_unique hmain R hap hi' hi hL' hL hrole hr hu' hu hk3
        obtain rfl : t'' = t := Option.some.inj (ht'.symm.trans hC.table)
        exact hjJ (hjeq.trans hJ.symm)
      | holder =>
        exact hno ⟨q', i', m', hi', _, _, _, _, _, u', sl', hC', hL', hrole, hu', hk3, hown',
          hvals⟩
    rw [hfil, List.length_nil, Nat.cast_zero]
  have hsum := sum_filter_one (L := π.endpoints hs T)
    (fun e' => e'.busId = (π.endpoints hs T)[J].busId ∧ e'.spec.kind = .permutation)
    (fun e' => e'.count ((π.endpoints hs T)[J].key (f.row + f.rows * u))) (k := J) hlt
    ⟨rfl, hkind⟩ hone hzero
  rw [hsum] at hbal
  exact one_ne_zero hbal

/-- Follower and holder whose keys open with the same three numbers on two emits read
one value. The slots of the follower's cell hold on the row of its emit what the slots of
the holder's cell hold on the row of the holder's emit, on every trace that satisfies Π. -/
theorem bound_values (W : TapeWalk g π c cutBound) (hcheck : check g π c cutBound = .ok ())
    {hs : Heights} {pub : List GF256} {T : ℕ → ℕ → ℕ → GF256} (hsat : Sat π hs pub T)
    {qf jf mf qh jh mh : ℕ} {hif : jf < (seated g c qf).length}
    {hih : jh < (seated g c qh).length} {tf th : Table} {nf nh : ℕ}
    {lcsf lcsh : Array LoopClasses} {clf clh : ClassLiveness}
    (hCf : W.Checked hif tf nf lcsf clf) (hCh : W.Checked hih th nh lcsh clh) {f h : Lane}
    (hLf : (W.lanes qf jf)[mf]? = some f) (hLh : (W.lanes qh jh)[mh]? = some h)
    (hrf : f.role = .follower) (hrh : h.role = .holder) {u v : ℕ} (hu : u < f.count)
    (hv : v < h.count) (hkey : f.keyAt u = h.keyAt v) {slf slh : List Slot}
    (hslf : ownSlots (seatEnv (Context.of g) (seated g c qf)[jf] lcsf) (seated g c qf)[jf].body
      (seated g c qf)[jf].offsets f.cell = .ok slf)
    (hslh : ownSlots (seatEnv (Context.of g) (seated g c qh)[jh] lcsh) (seated g c qh)[jh].body
      (seated g c qh)[jh].offsets h.cell = .ok slh) :
    slf.map (slotOn (tf.virtualTrace (T qf)) (f.row + f.rows * u)) =
      slh.map (slotOn (th.virtualTrace (T qh)) (h.row + h.rows * v)) := by
  obtain ⟨q', i', m', hi', t', n', lcs', cl', h', u', sl', hC', hL', hr', hu', hk3, hown',
    hvals⟩ := W.follower_met hcheck hsat hCf hLf hrf hu hslf
  obtain ⟨rfl, rfl, hcell, hrow, -⟩ :=
    W.holders_agree hi' hih hL' hLh hr' hrh hu' hv (hk3.trans hkey)
  obtain rfl : t' = th := Option.some.inj (hC'.table.symm.trans hCh.table)
  obtain rfl := hC'.classes.eq hCh.classes
  rw [hcell] at hown'
  obtain rfl : sl' = slh := Except.ok.inj (hown'.symm.trans hslh)
  rw [← hvals, hrow]

end TapeWalk

end Heka.Sound
