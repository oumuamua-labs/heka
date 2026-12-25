-- SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
-- SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
-- SPDX-License-Identifier: MIT OR Apache-2.0

module

public import Heka.Sound.Accept

/-!
# A table of Π accepted

Each seat's facts come from `program` accepting the table of Π the seat sits in, and this
acceptance is taken apart here. `program` accepted holds Π's table to the layout its expander
gives and to shapes that do not move with the height, and it accepts every table of G seated
in it (`program_seats`). A seat accepted (`checkSeat_ok`) is each of its checks accepted.
These are its offsets, records, claims and cover, its roots and fixed columns counted, its
height, a power of two its blocks fit, and, on its pass classes and the class liveness of
its environment (`seatEnv`), its values, copies, gated rows, boundaries, buses and roots.

The checks read fixed shapes at C's recorded height, while the trace stands at the height `Sat`
holds it at. The two agree: every shape `program` admits takes one value per row at every height
(`valueAtRow_height`), and no height Π admits cuts a seat's blocks (`program_fit`).
-/

@[expose] public section

namespace Heka.Sound

open Statement Hekate Heka.Check

variable {cutBound : ℕ}

/-- Environment the checks of a seat read, with G,
the table, C's records of it and its pass classes. -/
def seatEnv (cx : Context) (s : Seated) (lcs : Array LoopClasses) : Env :=
  Env.of cx s.index s.table (base cx.graph s.index) s.body lcs

/-- Reads of the fixed columns seat `s` pins in Π's table `t`, in a table of `2 ^ n` rows. -/
def seatReads (cx : Context) (t : Table) (s : Seated) (n : ℕ) : List FixedRead :=
  fixedRows (seatFixed t s.offsets (fixedColumns cx t s.offsets.columns s.body).length) s.height n

/-- `lcs` are the pass classes `checkSeat` builds for seat `s` of table `q` of Π
under bound `cutBound`, its cut read against the fixed columns the seat pins at
its height, on a seat whose certificate records one loop per loop of its table. -/
def SeatClasses (cx : Context) (π : Program) (cutBound q : ℕ) (s : Seated)
    (lcs : Array LoopClasses) : Prop :=
  ∃ t n, (π.main :: π.chiplets)[q]? = some t ∧ numVars s.height.height = some n ∧
    passClasses cx s.index s.table (base cx.graph s.index) s.body (seatReads cx t s n)
      cutBound = .ok lcs ∧ s.body.loops.length = s.table.loops.length

/-- `checkSeat` builds one array of pass classes for a seat. -/
theorem SeatClasses.eq {cx : Context} {π : Program} {q : ℕ} {s : Seated}
    {lcs lcs' : Array LoopClasses} (h : SeatClasses cx π cutBound q s lcs)
    (h' : SeatClasses cx π cutBound q s lcs') : lcs = lcs' := by
  obtain ⟨t, n, ht, hn, hp, -⟩ := h
  obtain ⟨t', n', ht', hn', hp', -⟩ := h'
  rw [ht, Option.some.injEq] at ht'
  rw [hn, Option.some.injEq] at hn'
  subst ht' hn'
  exact Except.ok.inj (hp.symm.trans hp')

theorem program_seats {cx : Context} {c : Certificate} {declared p : ℕ} {t : Table}
    {runs : List (ℕ × ℕ × ℕ)} (h : program cx c declared p t cutBound = .ok runs) :
    t.virtualLayout = expandedLayout t ∧
    (t.fixed.all fun f => !(f.shape matches .lastRow | .custom _)) = true ∧
    ∀ s ∈ seated cx.graph c p, ∃ next calls,
      checkSeat cx declared p t (Arena.of t.ast rootCap tableBudget symbolTerms) s next cutBound =
        .ok calls := by
  unfold program at h
  simp only at h
  obtain ⟨⟨⟩, h1, h⟩ := bind_ok.mp h
  obtain ⟨⟨⟩, h2, h⟩ := bind_ok.mp h
  rw [require_ok, Bool.and_eq_true, beq_iff_eq, beq_iff_eq] at h1
  rw [require_ok] at h2
  refine ⟨h1.2, h2, fun s hs => ?_⟩
  split at h
  · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
  · rename_i first hfirst
    obtain ⟨⟨⟩, -, h⟩ := bind_ok.mp h
    obtain ⟨⟨⟩, -, h⟩ := bind_ok.mp h
    obtain ⟨st, hloop, -⟩ := bind_ok.mp h
    obtain ⟨ss, hlen, -, -, hstep⟩ := forIn_states (by yields) hloop
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hs
    have hne : 0 < (seated cx.graph c p).length := by
      cases hseats : seated cx.graph c p with
      | nil =>
        rw [hseats] at hfirst
        cases hfirst
      | cons _ _ => simp
    have hz : i < ((seated cx.graph c p).zip
        ((List.drop 1 (seated cx.graph c p)).map (·.offsets) ++
          [⟨t.virtualLayout.length, t.ast.roots.length, t.fixed.length, t.boundaries.length,
            t.buses.length⟩])).length := by
      simp only [List.length_zip, List.length_append, List.length_map, List.length_drop,
        List.length_singleton]
      omega
    obtain ⟨s0, s1, -, -, hf⟩ := hstep i hz
    obtain ⟨calls, hc, -⟩ := bind_ok.mp hf
    simp only [List.getElem_zip] at hc
    exact ⟨_, calls, hc⟩

/-- `fits` accepting the claims of every record together accepts each record's claims. -/
theorem fits_flatten {table : ℕ} {layout : List ColumnType} {first width : ℕ}
    {records : List (List Claim)} (h : fits table layout first width records.flatten = .ok ()) :
    ∀ cs ∈ records, fits table layout first width cs = .ok () := by
  intro cs hcs
  unfold fits at h ⊢
  exact forM_ok_of_each fun c hc => forM_each h c (List.mem_flatten.mpr ⟨cs, hcs, hc⟩)

/-- What `checkSeat` accepting seat `s` gives, each of its checks accepted
on the pass classes of the seat and the class liveness of its environment. -/
theorem checkSeat_ok {cx : Context} {declared p : ℕ} {t : Table} {ar : Arena}
    {s : Seated} {next : Certificate.Offsets} {calls : List (ℕ × ℕ)}
    (h : checkSeat cx declared p t ar s next cutBound = .ok calls) :
    s.offsets.columns ≤ next.columns ∧ s.offsets.boundaries ≤ next.boundaries ∧
    s.offsets.endpoints ≤ next.endpoints ∧
    records cx s.index s.table s.body = .ok () ∧
    (∀ cs ∈ claims cx s.body,
      fits s.index t.virtualLayout s.offsets.columns (next.columns - s.offsets.columns) cs =
        .ok ()) ∧
    covers s.index (next.columns - s.offsets.columns) (claims cx s.body) = .ok () ∧
    s.offsets.roots + (s.body.roots.map (·.count)).sum = next.roots ∧
    s.offsets.fixed + (fixedColumns cx t s.offsets.columns s.body).length = next.fixed ∧
    ∃ n lcs cl opens,
      numVars s.height.height = some n ∧ s.height.blocks * s.height.block ≤ s.height.height ∧
      admits t n = true ∧
      ordered s.index s.table (base cx.graph s.index) = .ok () ∧
      passClasses cx s.index s.table (base cx.graph s.index) s.body (seatReads cx t s n)
        cutBound = .ok lcs ∧
      (seatEnv cx s lcs).paths = .ok () ∧
      classLiveness (seatEnv cx s lcs) = .ok cl ∧
      valuesClasses (seatEnv cx s lcs) cl t s.offsets s.height n s.body (seatReads cx t s n)
        cutBound = .ok () ∧
      copiesClasses (seatEnv cx s lcs) cl t s.offsets s.height n s.body (seatReads cx t s n)
        cutBound = .ok () ∧
      inBlockClasses (seatEnv cx s lcs) cl s.height = .ok () ∧
      gated (seatEnv cx s lcs) s.offsets s.height n s.body (seatReads cx t s n) cutBound =
        .ok () ∧
      pairOpened (seatEnv cx s lcs) = .ok opens ∧
      boundaries (seatEnv cx s lcs) cl t s.offsets next declared s.body opens = .ok () ∧
      buses (seatEnv cx s lcs) t s.offsets next n s.height s.body opens cutBound = .ok calls ∧
      roots (seatEnv cx s lcs) cl t s.offsets ar = .ok () ∧
      (seatEnv cx s lcs).guarded = .ok () := by
  unfold checkSeat at h
  simp only at h
  obtain ⟨⟨⟩, h1, h⟩ := bind_ok.mp h
  obtain ⟨⟨⟩, hrec, h⟩ := bind_ok.mp h
  obtain ⟨⟨⟩, -, h⟩ := bind_ok.mp h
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
    obtain ⟨⟨⟩, -, h⟩ := bind_ok.mp h
    obtain ⟨⟨⟩, h4, h⟩ := bind_ok.mp h
    rw [require_ok, decide_eq_true_eq] at h4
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
    obtain ⟨⟨⟩, hbnd, h⟩ := bind_ok.mp h
    obtain ⟨calls', hbus, h⟩ := bind_ok.mp h
    obtain ⟨⟨⟩, hroots, h⟩ := bind_ok.mp h
    simp only [pure, Except.pure, Except.ok.injEq] at h
    subst h
    exact ⟨h1.1.1, h1.1.2, h1.2, hrec, fits_flatten hfits, hcov, h2, h3, n, lcs, cl, opens,
      hn, h4, hadm, hord, hlcs, hpaths, hcl, hval, hcop, hblock, hgat, hop, hbnd, hbus, hroots,
      hguarded⟩
  · cases h

/-- Every fixed shape but the last row's takes one value per row at every height. -/
theorem valueAtRow_height {shape : FixedShape} (h : (shape matches .lastRow) = false)
    (r n n' : ℕ) : shape.valueAtRow r n = shape.valueAtRow r n' := by
  cases shape <;> simp_all [FixedShape.valueAtRow]

end Heka.Sound
