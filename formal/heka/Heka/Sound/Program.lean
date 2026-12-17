-- SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
-- SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
-- SPDX-License-Identifier: MIT OR Apache-2.0

module

public import Heka.Sound.Accept

/-!
# A table of Π accepted

Each seat's facts come from `program` accepting the table of Π the seat sits in, and this
acceptance is taken apart here. `program` accepted holds Π's table to the layout its expander gives
and to shapes that do not move with the height, and it accepts every table of G seated in it
(`program_seats`). A seat accepted (`checkSeat_ok`) is each of its checks accepted. These are its
offsets, records, claims and cover, its roots and fixed columns counted, its height, a power of two
its blocks fit, and, on the frames `iterations` gives and the liveness of its environment
(`seatEnv`), its values, copies, gated rows, boundaries, buses and roots.

The checks read fixed shapes at C's recorded height, while the trace stands at the height `Sat`
holds it at. The two agree: every shape `program` admits takes one value per row at every height
(`valueAtRow_height`), and no height Π admits cuts a seat's blocks (`program_fit`).
-/

@[expose] public section

namespace Heka.Sound

open Statement Hekate Heka.Check

/-- The environment the checks of a seat read: G, the table, C's records of it and its frames. -/
def seatEnv (cx : Context) (s : Seated) (frames : Frames) : Env :=
  Env.of cx s.index s.table (base cx.graph s.index) s.body frames

theorem program_seats {cx : Context} {c : Certificate} {declared p : ℕ} {t : Table}
    {runs : List (ℕ × ℕ × ℕ)} (h : program cx c declared p t = .ok runs) :
    t.virtualLayout = expandedLayout t ∧
    (t.fixed.all fun f => !(f.shape matches .lastRow | .custom _)) = true ∧
    ∀ s ∈ seated cx.graph c p, ∃ next calls,
      checkSeat cx declared p t (Arena.of t.ast rootCap tableBudget symbolTerms) s next =
        .ok calls := by
  unfold program at h
  simp only at h
  obtain ⟨⟨⟩, h1, h⟩ := bind_ok.mp h
  obtain ⟨⟨⟩, h2, h⟩ := bind_ok.mp h
  rw [require_ok, beq_iff_eq] at h1
  rw [require_ok] at h2
  refine ⟨h1, h2, fun s hs => ?_⟩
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

/-- A seat accepted: each of its checks accepted, on the frames `iterations` gives it and the
liveness of its environment. -/
theorem checkSeat_ok {cx : Context} {declared p : ℕ} {t : Table} {ar : Arena}
    {s : Seated} {next : Certificate.Offsets} {calls : List (ℕ × ℕ)}
    (h : checkSeat cx declared p t ar s next = .ok calls) :
    s.offsets.columns ≤ next.columns ∧ s.offsets.boundaries ≤ next.boundaries ∧
    s.offsets.endpoints ≤ next.endpoints ∧
    records cx s.index s.table s.body = .ok () ∧
    (∀ cs ∈ claims cx s.body,
      fits s.index t.virtualLayout s.offsets.columns (next.columns - s.offsets.columns) cs =
        .ok ()) ∧
    covers s.index (next.columns - s.offsets.columns) (claims cx s.body) = .ok () ∧
    s.offsets.roots + (s.body.roots.map (·.count)).sum = next.roots ∧
    s.offsets.fixed + (fixedColumns cx t s.offsets.columns s.body).length = next.fixed ∧
    ∃ n frames lv opens,
      numVars s.height.height = some n ∧ s.height.blocks * s.height.block ≤ s.height.height ∧
      ordered s.index s.table (base cx.graph s.index) = .ok () ∧
      iterations cx s.index s.table (base cx.graph s.index) s.body = .ok frames ∧
      (seatEnv cx s frames).paths = .ok () ∧
      liveness (seatEnv cx s frames) = .ok lv ∧
      values (seatEnv cx s frames) lv.live t s.offsets s.height n s.body = .ok () ∧
      copies (seatEnv cx s frames) lv t s.offsets s.height n s.body = .ok () ∧
      inBlock (seatEnv cx s frames) lv s.height = .ok () ∧
      gated (seatEnv cx s frames) t s.offsets s.height n s.body = .ok () ∧
      pairOpened (seatEnv cx s frames) = .ok opens ∧
      boundaries (seatEnv cx s frames) lv t s.offsets next declared s.body opens = .ok () ∧
      buses (seatEnv cx s frames) t s.offsets next n s.height s.body opens = .ok calls ∧
      roots (seatEnv cx s frames) lv t s.offsets ar = .ok () ∧
      (seatEnv cx s frames).guarded = .ok () := by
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
    obtain ⟨⟨⟩, hord, h⟩ := bind_ok.mp h
    obtain ⟨frames, hit, h⟩ := bind_ok.mp h
    obtain ⟨⟨⟩, hpaths, h⟩ := bind_ok.mp h
    obtain ⟨⟨⟩, hguarded, h⟩ := bind_ok.mp h
    obtain ⟨lv, hlv, h⟩ := bind_ok.mp h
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
    refine ⟨h1.1.1, h1.1.2, h1.2, hrec, fun cs hcs => ?_, hcov, h2, h3, n, frames, lv, opens, hn,
      h4, hord, hit, hpaths, hlv, hval, hcop, hblock, hgat, hop, hbnd, hbus, hroots, hguarded⟩
    have hstep := forIn_each (by yields) hfits cs hcs
    obtain ⟨⟨⟩, hu, -⟩ := bind_ok.mp hstep
    exact hu
  · cases h

/-- Every fixed shape but the last row's takes one value per row at every height. -/
theorem valueAtRow_height {shape : FixedShape} (h : (shape matches .lastRow) = false)
    (r n n' : ℕ) : shape.valueAtRow r n = shape.valueAtRow r n' := by
  cases shape <;> simp_all [FixedShape.valueAtRow]

end Heka.Sound
