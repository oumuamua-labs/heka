-- SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
-- SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
-- SPDX-License-Identifier: MIT OR Apache-2.0

module

public import Heka.Sound.Accept

/-!
# A table of Π accepted

Each seat's facts come from `program` accepting the table of Π the seat sits in, and this
acceptance is taken apart here. `program` accepted holds Π's table to the layout its expander
gives and to shapes that do not move with the height (`program_seats`), and it accepts every
table of G seated in it, from its offsets to where the next seat starts (`seatEnd`,
`program_tiles`). The seats are checked in order. Each takes the streams passed by tape that
the seat before it gives, and the program's calls and lanes are the seats' in that order.

A seat accepted (`checkSeat_ok`) is each of its checks accepted. These are its
offsets, records, claims and cover, its roots and fixed columns counted, its height,
a power of two its blocks fit, and, on its pass classes and the class liveness of its
environment (`seatEnv`), its values, copies, gated rows, boundaries, buses, roots and
the lanes of its binds. The pass classes are cut against the fixed columns the seat
pins, its link columns left out (`seatReads`), which is what `SeatClasses` names.

The checks read fixed shapes at C's recorded height, while the trace stands at the height `Sat`
holds it at. The two agree: every shape `program` admits takes one value per row at every height
(`valueAtRow_height`), and no height Π admits cuts a seat's blocks (`program_fit`).
-/

@[expose] public section

namespace Heka.Sound

open Statement Hekate Heka.Check

variable {cutBound : ℕ}

/-- Offsets seat `i` of table `p` of Π ends at, which are those
the next seat starts at, and the table's totals for the last seat. -/
def seatEnd (cx : Context) (c : Certificate) (p : ℕ) (t : Table) (i : ℕ) : Certificate.Offsets :=
  (((seated cx.graph c p).drop 1).map (fun s : Seated => s.offsets) ++
    [(⟨t.virtualLayout.length, t.ast.roots.length, t.fixed.length, t.boundaries.length,
      t.buses.length⟩ : Certificate.Offsets)]).getD i ⟨0, 0, 0, 0, 0⟩

/-- Environment the checks of a seat read, with G,
the table, C's records of it and its pass classes. -/
def seatEnv (cx : Context) (s : Seated) (lcs : Array LoopClasses) : Env :=
  Env.of cx s.index s.table (base cx.graph s.index) s.body lcs

/-- Reads of the fixed columns seat `s` pins in Π's table `t`, in a table of `2 ^ n` rows.
The seat's link columns `links` are left out, which only the keys of its binds read. -/
def seatReads (cx : Context) (t : Table) (s : Seated) (links : List ℕ) (n : ℕ) :
    List FixedRead :=
  fixedRows ((seatFixed t s.offsets
    (fixedColumns cx t s.offsets.columns s.body ++ links).length).filter fun f =>
      !links.contains (f.col - s.offsets.columns)) s.height n

/-- `lcs` are the pass classes `checkSeat` builds under bound `cutBound` for seat `s`,
which sits in place `i` of table `q` of Π. Its cut is read against the fixed columns
the seat pins at its height, the link columns of its binds left out (`linkColumns`,
`seatReads`), on a seat whose certificate records one loop per loop of its table. -/
def SeatClasses (cx : Context) (c : Certificate) (π : Program) (cutBound q i : ℕ) (s : Seated)
    (lcs : Array LoopClasses) : Prop :=
  ∃ t n links, (π.main :: π.chiplets)[q]? = some t ∧ numVars s.height.height = some n ∧
    linkColumns s.index t s.offsets (seatEnd cx c q t i) s.body.binds.length = .ok links ∧
    passClasses cx s.index s.table (base cx.graph s.index) s.body (seatReads cx t s links n)
      cutBound = .ok lcs ∧ s.body.loops.length = s.table.loops.length

/-- `checkSeat` builds one array of pass classes for a seat. -/
theorem SeatClasses.eq {cx : Context} {c : Certificate} {π : Program} {q i : ℕ} {s : Seated}
    {lcs lcs' : Array LoopClasses} (h : SeatClasses cx c π cutBound q i s lcs)
    (h' : SeatClasses cx c π cutBound q i s lcs') : lcs = lcs' := by
  obtain ⟨t, n, links, ht, hn, hl, hp, -⟩ := h
  obtain ⟨t', n', links', ht', hn', hl', hp', -⟩ := h'
  rw [ht, Option.some.injEq] at ht'
  rw [hn, Option.some.injEq] at hn'
  subst ht' hn'
  rw [hl, Except.ok.injEq] at hl'
  subst hl'
  exact Except.ok.inj (hp.symm.trans hp')

/-- `program` accepted holds Π's table to the layout its expander
gives and to fixed shapes whose values do not move with the height. -/
theorem program_seats {cx : Context} {c : Certificate} {declared p : ℕ} {t : Table}
    {passed : List PassedStream} {out : List (ℕ × ℕ × ℕ) × List Lane × List PassedStream}
    (h : program cx c declared p t passed cutBound = .ok out) :
    t.virtualLayout = expandedLayout t ∧
    (t.fixed.all fun f => !(f.shape matches .lastRow | .custom _)) = true := by
  unfold program at h
  simp only at h
  obtain ⟨⟨⟩, h1, h⟩ := bind_ok.mp h
  obtain ⟨⟨⟩, h2, h⟩ := bind_ok.mp h
  rw [require_ok, Bool.and_eq_true, beq_iff_eq, beq_iff_eq] at h1
  rw [require_ok] at h2
  exact ⟨h1.2, h2⟩

theorem flatMap_zip_fst {α β γ δ : Type} (F : α → γ → List δ) :
    ∀ (L : List α) (E : List β) (R : List γ), L.length ≤ E.length →
      ((L.zip E).zip R).flatMap (fun x => F x.1.1 x.2) = (L.zip R).flatMap fun x => F x.1 x.2
  | [], _, _, _ => by simp
  | _ :: _, [], _, h => by simp at h
  | _ :: _, _ :: _, [], _ => by simp
  | a :: L, b :: E, r :: R, h => by
    simp only [List.zip_cons_cons, List.flatMap_cons]
    rw [flatMap_zip_fst F L E R (by simpa using h)]

/-- `program` accepted. The seats of table `p` start at nothing, and each is accepted from its
offsets to its end (`seatEnd`), on the streams passed by tape that the seat before it gives,
the first on `passed`. The program's calls are the seats' in order, each with its seat's table,
its lanes are the seats' in order, and its streams passed by tape are those its last seat gives. -/
theorem program_tiles {cx : Context} {c : Certificate} {declared p : ℕ} {t : Table}
    {passed : List PassedStream} {out : List (ℕ × ℕ × ℕ) × List Lane × List PassedStream}
    (h : program cx c declared p t passed cutBound = .ok out) :
    ∃ first, (seated cx.graph c p).head? = some first ∧ first.offsets = ⟨0, 0, 0, 0, 0⟩ ∧
      ∃ rs : List (List (ℕ × ℕ) × List Lane × List PassedStream),
        rs.length = (seated cx.graph c p).length ∧
        out.1 = ((seated cx.graph c p).zip rs).flatMap
          (fun x => x.2.1.map fun y => (x.1.index, y.1, y.2)) ∧
        out.2.1 = rs.flatMap (·.2.1) ∧
        (passed :: rs.map (·.2.2)).getLast? = some out.2.2 ∧
        ∀ i (hi : i < (seated cx.graph c p).length) (hr : i < rs.length),
          ∃ before, (passed :: rs.map (·.2.2))[i]? = some before ∧
            checkSeat cx declared p t (Arena.of t.ast rootCap tableBudget symbolTerms)
              (seated cx.graph c p)[i] (seatEnd cx c p t i) before cutBound = .ok rs[i] := by
  unfold program at h
  simp only at h
  obtain ⟨⟨⟩, -, h⟩ := bind_ok.mp h
  obtain ⟨⟨⟩, -, h⟩ := bind_ok.mp h
  split at h
  · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
  · rename_i first hfirst
    obtain ⟨⟨⟩, h0, h⟩ := bind_ok.mp h
    obtain ⟨⟨⟩, -, h⟩ := bind_ok.mp h
    obtain ⟨st, hloop, h⟩ := bind_ok.mp h
    simp only [pure, Except.pure, Except.ok.injEq] at h
    subst h
    rw [require_ok, beq_iff_eq] at h0
    obtain ⟨rs, hlen, hruns, hlanes, hlast, hstep⟩ := forIn_thread
      (f := fun (x : Seated × Certificate.Offsets) P =>
        checkSeat cx declared p t (Arena.of t.ast rootCap tableBudget symbolTerms) x.1 x.2 P
          cutBound)
      (g := fun (x : Seated × Certificate.Offsets) (calls : List (ℕ × ℕ)) =>
        calls.map fun y => (x.1.index, y.1, y.2))
      (fun x s => rfl) _ [] [] passed st hloop
    have hzip : ((seated cx.graph c p).zip
        ((List.drop 1 (seated cx.graph c p)).map (·.offsets) ++
          [⟨t.virtualLayout.length, t.ast.roots.length, t.fixed.length, t.boundaries.length,
            t.buses.length⟩])).length = (seated cx.graph c p).length := by
      simp only [List.length_zip, List.length_append, List.length_map, List.length_drop,
        List.length_singleton]
      have hne : 0 < (seated cx.graph c p).length := by
        cases hseats : seated cx.graph c p with
        | nil =>
          rw [hseats] at hfirst
          cases hfirst
        | cons _ _ => simp
      omega
    rw [hzip] at hlen
    refine ⟨first, hfirst, h0, rs, hlen, ?_, by simpa using hlanes, hlast, fun i hi hr => ?_⟩
    · rw [hruns, List.nil_append]
      refine flatMap_zip_fst
        (fun (s : Seated) (r : List (ℕ × ℕ) × List Lane × List PassedStream) =>
          r.1.map fun y => (s.index, y.1, y.2)) _ _ rs ?_
      simp only [List.length_zip] at hzip
      omega
    · obtain ⟨before, hb, hc⟩ := hstep i (by rw [hzip]; exact hi) hr
      refine ⟨before, hb, ?_⟩
      have he : seatEnd cx c p t i = ((List.drop 1 (seated cx.graph c p)).map (·.offsets) ++
          [⟨t.virtualLayout.length, t.ast.roots.length, t.fixed.length, t.boundaries.length,
            t.buses.length⟩])[i]'(by simp; omega) := by
        unfold seatEnd
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp; omega),
          Option.getD_some]
      rw [he]
      simpa only [List.getElem_zip] using hc

/-- `fits` accepting the claims of every record together accepts each record's claims. -/
theorem fits_flatten {table : ℕ} {layout : List ColumnType} {first width : ℕ}
    {records : List (List Claim)} (h : fits table layout first width records.flatten = .ok ()) :
    ∀ cs ∈ records, fits table layout first width cs = .ok () := by
  intro cs hcs
  unfold fits at h ⊢
  exact forM_ok_of_each fun c hc => forM_each h c (List.mem_flatten.mpr ⟨cs, hcs, hc⟩)

/-- What `checkSeat` accepting seat `s` gives, each of its checks accepted on the pass
classes of the seat and the class liveness of its environment. `found` are the streams
passed by tape, which the circuit's body finds and any other seat takes as `passed`. -/
theorem checkSeat_ok {cx : Context} {declared p : ℕ} {t : Table} {ar : Arena}
    {s : Seated} {next : Certificate.Offsets} {passed found : List PassedStream}
    {calls : List (ℕ × ℕ)} {lanes : List Lane}
    (h : checkSeat cx declared p t ar s next passed cutBound = .ok (calls, lanes, found)) :
    ∃ links, linkColumns s.index t s.offsets next s.body.binds.length = .ok links ∧
    s.offsets.columns ≤ next.columns ∧ s.offsets.boundaries ≤ next.boundaries ∧
    s.offsets.endpoints ≤ next.endpoints ∧
    records cx s.index s.table s.body = .ok () ∧
    (∀ cs ∈ claims cx s.body,
      fits s.index t.virtualLayout s.offsets.columns (next.columns - s.offsets.columns) cs =
        .ok ()) ∧
    covers s.index (next.columns - s.offsets.columns)
      (claims cx s.body ++ links.map fun c => [⟨c, .atLeast 32, s!"link {c}"⟩]) = .ok () ∧
    s.offsets.roots + (s.body.roots.map (·.count)).sum = next.roots ∧
    s.offsets.fixed + (fixedColumns cx t s.offsets.columns s.body ++ links).length =
      next.fixed ∧
    ∃ n lcs cl opens,
      numVars s.height.height = some n ∧ s.height.blocks * s.height.block ≤ s.height.height ∧
      admits t n = true ∧
      ordered s.index s.table (base cx.graph s.index) = .ok () ∧
      passClasses cx s.index s.table (base cx.graph s.index) s.body (seatReads cx t s links n)
        cutBound = .ok lcs ∧
      (seatEnv cx s lcs).paths = .ok () ∧
      classLiveness (seatEnv cx s lcs) = .ok cl ∧
      valuesClasses (seatEnv cx s lcs) cl t s.offsets s.height n s.body
        (seatReads cx t s links n) cutBound = .ok () ∧
      copiesClasses (seatEnv cx s lcs) cl t s.offsets s.height n s.body
        (seatReads cx t s links n) cutBound = .ok () ∧
      inBlockClasses (seatEnv cx s lcs) cl s.height = .ok () ∧
      gated (seatEnv cx s lcs) s.offsets s.height n s.body (seatReads cx t s links n)
        cutBound = .ok () ∧
      pairOpened (seatEnv cx s lcs) = .ok opens ∧
      boundaries (seatEnv cx s lcs) cl t s.offsets next declared s.body opens = .ok () ∧
      buses (seatEnv cx s lcs) t s.offsets next n s.height s.body opens lanes cutBound =
        .ok calls ∧
      roots (seatEnv cx s lcs) cl t s.offsets ar = .ok () ∧
      (seatEnv cx s lcs).guarded = .ok () ∧
      (if s.index == 0 then passedStreams (seatEnv cx s lcs) s.body else pure passed) =
        .ok found ∧
      bindLanes (seatEnv cx s lcs) t s.offsets next n s.height found cutBound = .ok lanes ∧
      0 < s.height.block := by
  unfold checkSeat at h
  simp only at h
  obtain ⟨⟨⟩, h1, h⟩ := bind_ok.mp h
  obtain ⟨⟨⟩, hrec, h⟩ := bind_ok.mp h
  obtain ⟨⟨⟩, -, h⟩ := bind_ok.mp h
  obtain ⟨links, hlinks, h⟩ := bind_ok.mp h
  obtain ⟨⟨⟩, hfits, h⟩ := bind_ok.mp h
  obtain ⟨⟨⟩, hcov, h⟩ := bind_ok.mp h
  obtain ⟨⟨⟩, h2, h⟩ := bind_ok.mp h
  obtain ⟨⟨⟩, h3, h⟩ := bind_ok.mp h
  obtain ⟨⟨⟩, -, h⟩ := bind_ok.mp h
  rw [require_ok] at h1
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
  rw [require_ok, beq_iff_eq] at h2 h3
  split at h
  · rename_i n hn
    obtain ⟨⟨⟩, -, h⟩ := bind_ok.mp h
    obtain ⟨⟨⟩, hrows, h⟩ := bind_ok.mp h
    obtain ⟨⟨⟩, h4, h⟩ := bind_ok.mp h
    rw [require_ok, decide_eq_true_eq] at hrows h4
    obtain ⟨⟨⟩, hadm, h⟩ := bind_ok.mp h
    rw [require_ok] at hadm
    obtain ⟨⟨⟩, hord, h⟩ := bind_ok.mp h
    obtain ⟨lcs, hlcs, h⟩ := bind_ok.mp h
    obtain ⟨⟨⟩, hpaths, h⟩ := bind_ok.mp h
    obtain ⟨⟨⟩, hguarded, h⟩ := bind_ok.mp h
    obtain ⟨cl, hcl, h⟩ := bind_ok.mp h
    obtain ⟨⟨⟩, hval, h⟩ := bind_ok.mp h
    obtain ⟨⟨⟩, hcop, h⟩ := bind_ok.mp h
    obtain ⟨⟨⟩, hblock, h⟩ := bind_ok.mp h
    obtain ⟨⟨⟩, hgat, h⟩ := bind_ok.mp h
    obtain ⟨opens, hop, h⟩ := bind_ok.mp h
    split at h
    all_goals
      rename_i hbody
      obtain ⟨found', hfound, h⟩ := bind_ok.mp h
      obtain ⟨lanes', hlanes, h⟩ := bind_ok.mp h
      obtain ⟨⟨⟩, hbnd, h⟩ := bind_ok.mp h
      obtain ⟨calls', hbus, h⟩ := bind_ok.mp h
      obtain ⟨⟨⟩, hroots, h⟩ := bind_ok.mp h
      simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      refine ⟨links, hlinks, h1.1.1, h1.1.2, h1.2, hrec,
        fun cs hcs => fits_flatten hfits cs (List.mem_append_left _ hcs), hcov, h2, h3, n, lcs,
        cl, opens, hn, h4, hadm, hord, hlcs, hpaths, hcl, hval, hcop, hblock, hgat, hop, hbnd,
        hbus, hroots, hguarded, ?_, hlanes, hrows⟩
      simp only [hbody, ↓reduceIte]
      exact hfound
  · cases h

/-- Every fixed shape but the last row's takes one value per row at every height. -/
theorem valueAtRow_height {shape : FixedShape} (h : (shape matches .lastRow) = false)
    (r n n' : ℕ) : shape.valueAtRow r n = shape.valueAtRow r n' := by
  cases shape <;> simp_all [FixedShape.valueAtRow]

end Heka.Sound
