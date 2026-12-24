-- SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
-- SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
-- SPDX-License-Identifier: MIT OR Apache-2.0

module

public import Heka.Check.Basic
public import Mathlib.Data.Nat.ModEq

/-!
# Classes of passes

Classes of a loop's passes let a check made once stand for every pass of a class. A pass
of a loop nested d deep is a point of d coordinates, the counters of its loops, and a box
is the set of passes one progression of counters per coordinate gives. A class is a box on
which every column a check reads holds one value. Every such column, of G or of Π, holds
one value between its breakpoints on rows of one residue modulo its period (`shapeBreaks`,
`shapePeriod`, `fixedBreaks`, `fixedPeriod`), and a pass reads it on a window of rows from a row
affine in the pass's counters. `cut` splits one coordinate between consecutive breakpoints,
one progression per residue modulo the common period, and `cutBox` applies it coordinate by
coordinate. Each breakpoint sets apart every counter whose rows reach across it (`reachBreaks`).
A read splits a coordinate by its period in passes (`cycle`), or before each counter whose rows
may read another column value than the counter before, at the residues where its column's value
differs from the row before (`differBreaks`), whichever gives fewer pieces. `cutBoxWithin`
builds the boxes while their count stays within the bound heka-check takes from the size of its
input, and the boxes it builds are the loop's classes, on each of which the checks run once.
-/

@[expose] public section

namespace Heka.Check

open Statement Hekate

/-- Indices `first + i * step` for `i < count`. -/
structure Progression where
  first : ℕ
  step : ℕ
  count : ℕ
deriving Repr, Inhabited, DecidableEq, Hashable

/-- Rows bounding the pieces of G's shape, on each of which it repeats with period `shapePeriod`. -/
def shapeBreaks : Graph.Shape → List ℕ
  | .cadence stride count origin _ => [origin, origin + stride * count]
  | .segments runs _ => runs.flatMap fun (origin, count) => [origin, origin + count]
  | .sparse rows _ => rows.flatMap fun row => [row, row + 1]
  | .dense values => List.range (values.length + 1)

/-- Period with which G's shape repeats its value between its breakpoints. -/
def shapePeriod : Graph.Shape → ℕ
  | .cadence stride _ _ _ => max stride 1
  | _ => 1

/-- Rows bounding the pieces of Π's fixed column shape in a table of `2 ^ numVars`
rows, on each of which the shape repeats its value with period `fixedPeriod`. -/
def fixedBreaks (numVars : ℕ) : FixedShape → List ℕ
  | .firstRow => [0, 1]
  | .lastRow => [2 ^ numVars - 1, 2 ^ numVars]
  | .custom bits => [bitsToNat bits, bitsToNat bits + 1]
  | .periodic period values => if period = 0 then List.range (values.length + 1) else []
  | .sparse entries => entries.flatMap fun (row, _) => [row, row + 1]
  | .dense values => List.range (values.length + 1)
  | .cadence stride count origin _ => [origin, origin + stride * count]
  | .segments segs => segs.flatMap fun s => [s.origin, s.origin + s.stride * s.count]

/-- Period with which Π's fixed column shape repeats its value between its breakpoints. -/
def fixedPeriod : FixedShape → ℕ
  | .periodic period _ => max period 1
  | .cadence stride _ _ _ => max stride 1
  | .segments segs => segs.foldl (fun m s => Nat.lcm m (max s.stride 1)) 1
  | _ => 1

/-- Classes of indices in `[lo, hi)`, one progression per residue modulo `step`. -/
def residues (step lo hi : ℕ) : List Progression :=
  (List.range (min step (hi - lo))).map fun r => ⟨lo + r, step, (hi - lo - r + step - 1) / step⟩

/-- Classes of indices in `[lo, hi)` cut at each of ascending bounds `bs`,
one progression per residue modulo `step` between consecutive bounds. -/
def between (step lo : ℕ) : List ℕ → ℕ → List Progression
  | [], hi => residues step lo hi
  | b :: bs, hi => residues step lo b ++ between step b bs hi

/-- `between` as a loop, the classes of the intervals before each bound collected in order. -/
def betweenLoop (step lo : ℕ) (bs : List ℕ) (hi : ℕ) : List Progression :=
  go lo bs #[]
where
  /-- Classes from bound `start` through bounds `bs` to `hi`, after those in `acc`. -/
  go (start : ℕ) : List ℕ → Array Progression → List Progression
    | [], acc => (acc ++ residues step start hi).toList
    | b :: bs, acc => go b bs (acc ++ residues step start b)

/-- `betweenLoop.go` gives what it collected, then `between`'s classes from its bound on. -/
theorem betweenLoop_go (step hi : ℕ) : ∀ (start : ℕ) (bs : List ℕ) (acc : Array Progression),
    betweenLoop.go step hi start bs acc = acc.toList ++ between step start bs hi
  | start, [], acc => by simp [betweenLoop.go, between]
  | start, b :: bs, acc => by
    rw [betweenLoop.go, betweenLoop_go step hi b bs, between]
    simp

/-- `between` runs as its loop, whose stack does not grow with its bounds. -/
@[csimp] theorem between_eq_loop : @between = @betweenLoop := by
  funext step lo bs hi
  simp [betweenLoop, betweenLoop_go]

/-- Classes of `count` passes: between consecutive breaks, one
progression per residue modulo `period`, every pass in exactly one. -/
def cut (count period : ℕ) (breaks : List ℕ) : List Progression :=
  between (max period 1) 0 ((breaks.filter (· < count)).mergeSort (· ≤ ·)) count

/-- Ascending list `l` with each run of equal entries kept once. -/
def dedupSorted : List ℕ → List ℕ
  | a :: b :: l => if a = b then dedupSorted (b :: l) else a :: dedupSorted (b :: l)
  | l => l

/-- `dedupSorted` as a loop, the entries it keeps collected in reverse. -/
def dedupSortedLoop (l : List ℕ) : List ℕ := go l []
where
  /-- Entries of `l` each run kept once, after those in `acc`, which holds them reversed. -/
  go : List ℕ → List ℕ → List ℕ
    | a :: b :: l, acc => if a = b then go (b :: l) acc else go (b :: l) (a :: acc)
    | l, acc => acc.reverseAux l

/-- `dedupSortedLoop.go` gives what it collected, then `dedupSorted` of the rest. -/
theorem dedupSortedLoop_go : ∀ (l acc : List ℕ),
    dedupSortedLoop.go l acc = acc.reverseAux (dedupSorted l)
  | [], acc => by simp [dedupSortedLoop.go, dedupSorted]
  | [a], acc => by simp [dedupSortedLoop.go, dedupSorted]
  | a :: b :: l, acc => by
    unfold dedupSortedLoop.go dedupSorted
    split
    · exact dedupSortedLoop_go (b :: l) acc
    · exact dedupSortedLoop_go (b :: l) (a :: acc)

/-- `dedupSorted` runs as its loop, whose stack does not grow with its list. -/
@[csimp] theorem dedupSorted_eq_loop : @dedupSorted = @dedupSortedLoop := by
  funext l
  rw [dedupSortedLoop, dedupSortedLoop_go]
  rfl

/-- Deduplicated list keeps exactly the members of the list (`dedupSorted`). -/
theorem mem_dedupSorted {b : ℕ} : ∀ {l : List ℕ}, b ∈ dedupSorted l ↔ b ∈ l
  | [] => by simp [dedupSorted]
  | [_] => by simp [dedupSorted]
  | a :: c :: l => by
    have ih := @mem_dedupSorted b (c :: l)
    simp only [dedupSorted]
    split_ifs with hac
    · rw [ih, hac]
      simp
    · rw [List.mem_cons, ih, ← List.mem_cons]

/-- Ascending list keeps each entry once in `dedupSorted`, strictly ascending. -/
theorem dedupSorted_lt : ∀ {l : List ℕ}, List.Pairwise (· ≤ ·) l →
    List.Pairwise (· < ·) (dedupSorted l)
  | [], _ => by simp [dedupSorted]
  | [_], _ => by simp [dedupSorted]
  | a :: c :: l, h => by
    have ih := dedupSorted_lt (List.Pairwise.of_cons h)
    simp only [dedupSorted]
    split_ifs with hac
    · exact ih
    · refine List.Pairwise.cons (fun x hx => ?_) ih
      have hac' : a ≤ c := List.rel_of_pairwise_cons h List.mem_cons_self
      rcases List.mem_cons.mp (mem_dedupSorted.mp hx) with rfl | hx'
      · omega
      · have := List.rel_of_pairwise_cons (List.Pairwise.of_cons h) hx'
        omega

/-- Entries of `l` in rising order, each once, as an array. -/
def rising (l : List ℕ) : Array ℕ := (dedupSorted l.mergeSort).toArray

/-- Array `rising l` holds exactly the entries of `l`. -/
theorem mem_rising {b : ℕ} {l : List ℕ} : b ∈ rising l ↔ b ∈ l := by
  rw [Array.mem_def, rising, List.toList_toArray, mem_dedupSorted, List.mem_mergeSort]

/-- Entries of `rising l` rise. -/
theorem rising_lt (l : List ℕ) : (rising l).toList.Pairwise (· < ·) := by
  unfold rising
  rw [List.toList_toArray]
  exact dedupSorted_lt (List.pairwise_mergeSort' (· ≤ ·) l)

/-- `insertRow` is `List.orderedInsert` at `≤`. -/
theorem insertRow_eq (r : ℕ) : ∀ l : List ℕ, insertRow r l = l.orderedInsert (· ≤ ·) r
  | [] => by rw [insertRow, List.orderedInsert_nil]
  | s :: rest => by rw [insertRow, insertRow_eq r rest, List.orderedInsert_cons]

/-- `sortRows` is `List.insertionSort` at `≤`. -/
theorem sortRows_eq : ∀ l : List ℕ, sortRows l = l.insertionSort (· ≤ ·)
  | [] => by rw [sortRows, List.insertionSort_nil]
  | r :: rest => by rw [sortRows, sortRows_eq rest, insertRow_eq, List.insertionSort_cons]

/-- `sortRows` reorders its rows. -/
theorem sortRows_perm (l : List ℕ) : (sortRows l).Perm l := by
  rw [sortRows_eq]
  exact List.perm_insertionSort _ l

/-- `sortRows` gives its rows in ascending order. -/
theorem sortRows_sorted (l : List ℕ) : (sortRows l).Pairwise (· ≤ ·) := by
  rw [sortRows_eq]
  exact List.pairwise_insertionSort _ l

/-- Rows `l` in ascending order, merged. -/
def sortRowsMerge (l : List ℕ) : List ℕ := l.mergeSort (· ≤ ·)

/-- `sortRows` runs as a merge sort, which gives the same
rows in their order in time log-linear in their count. -/
@[csimp] theorem sortRows_eq_merge : @sortRows = @sortRowsMerge := by
  funext l
  rw [sortRows_eq, sortRowsMerge]
  exact (List.mergeSort_eq_insertionSort (· ≤ ·) l).symm

/-- First position of rising array `a` whose entry is at
or past `x`, its size where none is, found by halving. -/
def lowerBound (a : Array ℕ) (x : ℕ) : ℕ :=
  go 0 a.size
where
  /-- First position in `[lo, hi)` whose entry is at or past `x`, `hi` where none is. -/
  go (lo hi : ℕ) : ℕ :=
    if h : lo < hi then
      if a.getD ((lo + hi) / 2) 0 < x then go ((lo + hi) / 2 + 1) hi else go lo ((lo + hi) / 2)
    else lo
  termination_by hi - lo
  decreasing_by all_goals omega

/-- Entries of rising array `a` in `[lo, hi)`, found by halving. -/
def breaksIn (a : Array ℕ) (lo hi : ℕ) : Array ℕ := a.extract (lowerBound a lo) (lowerBound a hi)

/-- Entries of a rising array between two positions rise. -/
theorem extract_rising {a : Array ℕ} (h : a.toList.Pairwise (· < ·)) (i j : ℕ) :
    (a.extract i j).toList.Pairwise (· < ·) := by
  rw [Array.toList_extract]
  exact (h.sublist (List.drop_sublist _ _)).sublist (List.take_sublist _ _)

/-- Pass period of column with row period `period`, read `step` rows further on each pass. -/
def cycle (step period : ℕ) : ℕ := max period 1 / Nat.gcd step (max period 1)

/-- Count of the progressions `between step lo bs hi` gives. -/
def betweenCount (step lo : ℕ) : List ℕ → ℕ → ℕ
  | [], hi => min step (hi - lo)
  | b :: bs, hi => min step (b - lo) + betweenCount step b bs hi

/-- `betweenCount` as a loop, the counts of the intervals before each bound summed. -/
def betweenCountLoop (step lo : ℕ) (bs : List ℕ) (hi : ℕ) : ℕ :=
  go lo bs 0
where
  /-- Count from bound `start` through bounds `bs` to `hi`, added to `acc`. -/
  go (start : ℕ) : List ℕ → ℕ → ℕ
    | [], acc => acc + min step (hi - start)
    | b :: bs, acc => go b bs (acc + min step (b - start))

/-- `betweenCountLoop.go` gives what it summed plus `betweenCount` from its bound on. -/
theorem betweenCountLoop_go (step hi : ℕ) : ∀ (start : ℕ) (bs : List ℕ) (acc : ℕ),
    betweenCountLoop.go step hi start bs acc = acc + betweenCount step start bs hi
  | start, [], acc => by simp [betweenCountLoop.go, betweenCount]
  | start, b :: bs, acc => by
    rw [betweenCountLoop.go, betweenCountLoop_go step hi b bs, betweenCount]
    omega

/-- `betweenCount` runs as its loop, whose stack does not grow with its bounds. -/
@[csimp] theorem betweenCount_eq_loop : @betweenCount = @betweenCountLoop := by
  funext step lo bs hi
  simp [betweenCountLoop, betweenCountLoop_go]

/-- Count of the classes `cut count period breaks` gives, read without building them. -/
def cutCount (count period : ℕ) (breaks : List ℕ) : ℕ :=
  betweenCount (max period 1) 0 ((breaks.filter (· < count)).mergeSort (· ≤ ·)) count

/-- First value `i` of a coordinate whose row `base + i * step` reaches `row`. -/
def firstReaching (base step row : ℕ) : ℕ :=
  if row ≤ base then 0 else (row - base + step - 1) / step

/-- Column read on `window` rows from row `base + Σ steps[k] * i[k]` at each point `i` of box
`[0, n₁) × ⋯ × [0, n_d)`, with its breakpoints and period over rows and, per coordinate,
the residues modulo the period of the rows that may read another value one step on. -/
structure BoxRead where
  breaks : Array ℕ
  /-- Breakpoints rise, which lets the cut find the ones a coordinate's rows reach by halving. -/
  rising : breaks.toList.Pairwise (· < ·)
  period : ℕ
  base : ℕ
  steps : List ℕ
  window : ℕ
  /-- Per coordinate, residues of the rows that may differ from the row one step on,
  `none` where the cut splits that coordinate by residue alone. -/
  differs : List (Option (List ℕ))

/-- First row read `r` reads at point `i`. -/
def BoxRead.eval (r : BoxRead) (i : List ℕ) : ℕ := r.base + (List.zipWith (· * ·) r.steps i).sum

/-- Read `r` on the inner coordinates once the outer one is held at `x`, its
breakpoints kept where `keep` and dropped otherwise. An outer step that moves
the read's row by other than a multiple of its period shifts the residues
of the inner coordinates, which then differ between the outer values. -/
def BoxRead.inner (r : BoxRead) (x : ℕ) (keep : Bool) : BoxRead :=
  ⟨if keep then r.breaks else #[], by split; exact r.rising; exact .nil, r.period,
    r.base + r.steps.headD 0 * x, r.steps.tail, r.window,
    if r.steps.headD 0 % max r.period 1 = 0 then r.differs.tail
    else r.differs.tail.map fun _ => none⟩

/-- Span of `Σ steps[k] * i[k]` over the points of box `[0, n₁) × ⋯ × [0, n_d)`. -/
def width (steps counts : List ℕ) : ℕ := (List.zipWith (fun c n => c * (n - 1)) steps counts).sum

/-- Breaks on the outer coordinate of `n` values for read `r` of inner width `w`. At each
breakpoint past its first row they are every value whose rows reach across it and the first
whose rows all lie past it, and halving skips each breakpoint whose values the one before gave. -/
def reachBreaks (n w : ℕ) (r : BoxRead) : List ℕ :=
  let c := r.steps.headD 0
  if c = 0 then [] else (go c (lowerBound r.breaks (r.base + 1)) #[]).toList
where
  /-- Breaks `acc` holds, then those of the breakpoints from position `i` on. -/
  go (c i : ℕ) (acc : Array ℕ) : Array ℕ :=
    if h : i < r.breaks.size then
      let b := r.breaks[i]
      if r.base + c * (n - 1) + w + r.window ≤ b then acc
      else
        let lo := firstReaching r.base c (b + 1 - (w + r.window))
        let hi := min (firstReaching r.base c b + 1) n
        if hi = n then acc ++ List.range' lo (hi - lo)
        else
          go c (max (i + 1) (lowerBound r.breaks (r.base + c * (hi - 1) + 1)))
            (acc ++ List.range' lo (hi - lo))
    else acc
  termination_by r.breaks.size - i

/-- Rows from `base` below `base + span` that agree with `e` modulo `P`. -/
def residueRows (base span P e : ℕ) : List ℕ :=
  let first := base + (e % P + P - base % P) % P
  (List.range ((base + span + P - 1 - first) / P)).map fun k => first + k * P

/-- Values of the outer coordinate of `n` before which read `r` of inner width `w` may read
another value than on the value before, at its rows of a residue in `ds` modulo its period. -/
def differBreaks (n w : ℕ) (r : BoxRead) (ds : List ℕ) : List ℕ :=
  let c := r.steps.headD 0
  if c = 0 ∨ n < 2 then [] else
    ds.flatMap fun e =>
      (residueRows r.base (c * (n - 2) + w + r.window) (max r.period 1) e).flatMap fun ρ =>
        let lo := firstReaching r.base c (ρ + 1 - (w + r.window))
        (List.range' lo (min ((ρ - r.base) / c) (n - 2) + 1 - lo)).map (· + 1)

/-- Residues at which read `r` of inner width `w` breaks its outer coordinate of `n` values
between differing neighbors, where that gives fewer pieces than its period, `none` otherwise. -/
def BoxRead.compares (n w : ℕ) (r : BoxRead) : Option (List ℕ) :=
  match r.differs.headD none with
  | some ds =>
    let c := r.steps.headD 0
    if c ≠ 0 ∧ ds.length * ((c * n + w + r.window) / max r.period 1 + 1) *
        ((w + r.window) / c + 2) < cycle c r.period then some ds else none
  | none => none

/-- Period in passes by which read `r` of inner width `w` splits its outer coordinate of `n`. -/
def BoxRead.pieceCycle (n w : ℕ) (r : BoxRead) : ℕ :=
  if (r.compares n w).isSome then 1 else cycle (r.steps.headD 0) r.period

/-- Breaks that read `r` of inner width `w` puts on its outer coordinate of `n` values. -/
def BoxRead.pieceBreaks (n w : ℕ) (r : BoxRead) : List ℕ :=
  reachBreaks n w r ++ ((r.compares n w).map (differBreaks n w r)).getD []

/-- Bound on the breaks that read `r` of inner width `w` puts on its outer coordinate of `n`. -/
def BoxRead.breakBound (n w : ℕ) (r : BoxRead) : ℕ :=
  let c := r.steps.headD 0
  if c = 0 then 0 else
    min n (lowerBound r.breaks (r.base + c * (n - 1) + w + r.window) -
      lowerBound r.breaks (r.base + 1)) * ((w + r.window) / c + 2) +
      ((r.compares n w).map fun ds => ds.length *
        ((c * n + w + r.window) / max r.period 1 + 1) * ((w + r.window) / c + 2)).getD 0

/-- Boxes cutting `[0, n₁) × ⋯ × [0, n_d)` coordinate by coordinate,
on each of which every read of `reads` holds one value on each row of its window. -/
def cutBox : List ℕ → List BoxRead → List (List Progression)
  | [], _ => [[]]
  | n :: ns, reads =>
    let period := reads.foldl (fun m r => Nat.lcm m (r.pieceCycle n (width r.steps.tail ns))) 1
    let breaks := reads.flatMap fun r => r.pieceBreaks n (width r.steps.tail ns)
    (cut n period breaks).flatMap fun Q =>
      (cutBox ns (reads.map fun r => r.inner Q.first (Q.count == 1 || r.steps.headD 0 == 0))).map
        (Q :: ·)

/-- Boxes of `cutBox` where the breaks, classes and boxes it makes stay within `budget` at
every coordinate, built only that far, and `none` where they would pass it. -/
def cutBoxWithin : ℕ → List ℕ → List BoxRead → Option (List (List Progression))
  | budget, [], _ => if 0 < budget then some [[]] else none
  | budget, n :: ns, reads =>
    if budget < (reads.map fun r => r.breakBound n (width r.steps.tail ns)).sum then none else
    let period := reads.foldl (fun m r => Nat.lcm m (r.pieceCycle n (width r.steps.tail ns))) 1
    let breaks := reads.flatMap fun r => r.pieceBreaks n (width r.steps.tail ns)
    if budget < cutCount n period breaks then none else
    ((cut n period breaks).foldr (init := some ([], 0)) fun Q acc =>
      acc.bind fun (rest, built) => (cutBoxWithin (budget - built) ns
        (reads.map fun r => r.inner Q.first (Q.count == 1 || r.steps.headD 0 == 0))).map
          fun inner => (inner.map (Q :: ·) ++ rest, inner.length + built)).map (·.1)

/-- `cutBoxWithin` passing no reads past the last coordinate, which reads none, where
each piece of that coordinate would otherwise rebuild every read before the call. -/
def cutBoxWithinLast : ℕ → List ℕ → List BoxRead → Option (List (List Progression))
  | budget, [], _ => if 0 < budget then some [[]] else none
  | budget, n :: ns, reads =>
    if budget < (reads.map fun r => r.breakBound n (width r.steps.tail ns)).sum then none else
    let period := reads.foldl (fun m r => Nat.lcm m (r.pieceCycle n (width r.steps.tail ns))) 1
    let breaks := reads.flatMap fun r => r.pieceBreaks n (width r.steps.tail ns)
    if budget < cutCount n period breaks then none else
    ((cut n period breaks).foldr (init := some ([], 0)) fun Q acc =>
      acc.bind fun (rest, built) => (cutBoxWithinLast (budget - built) ns
        (if ns.isEmpty then []
          else reads.map fun r => r.inner Q.first (Q.count == 1 || r.steps.headD 0 == 0))).map
          fun inner => (inner.map (Q :: ·) ++ rest, inner.length + built)).map (·.1)

/-- `cutBoxWithin` runs as `cutBoxWithinLast`. -/
@[csimp] theorem cutBoxWithin_eq_last : @cutBoxWithin = @cutBoxWithinLast := by
  funext budget ns reads
  induction ns generalizing budget reads with
  | nil => rfl
  | cons n ns ih =>
    simp only [cutBoxWithin, cutBoxWithinLast, ih]
    cases ns <;> simp [cutBoxWithinLast]

/-- Read `r` as the cut meets it at coordinate `i`, its first `i` coordinates held. -/
def BoxRead.at (r : BoxRead) : ℕ → BoxRead
  | 0 => r
  | i + 1 => (r.inner 0 true).at i

/-- Step of every piece `cutBox` makes on each coordinate of `counts`, read by `reads`. -/
def cutSteps (reads : List BoxRead) (counts : List ℕ) : List ℕ :=
  (List.range counts.length).map fun i =>
    max (reads.foldl (fun m r => Nat.lcm m ((r.at i).pieceCycle (counts.getD i 0)
      (width (r.at i).steps.tail (counts.drop (i + 1))))) 1) 1

/-- Points of box of progressions, one coordinate per progression, in lexicographic order. -/
def points : List Progression → List (List ℕ)
  | [] => [[]]
  | P :: Ps => (List.range' P.first P.count P.step).flatMap fun i => (points Ps).map (i :: ·)

/-- Point of box `C` at index tuple `t`. -/
def pointAt (C : List Progression) (t : List ℕ) : List ℕ :=
  List.zipWith (fun Q i => Q.first + i * Q.step) C t

/-- Count of the indices of progression `Q` below `v`. -/
def below (Q : Progression) (v : ℕ) : ℕ :=
  if v ≤ Q.first then 0 else min Q.count ((v - Q.first + Q.step - 1) / Q.step)

/-- Whether `v` is one of the indices of progression `Q`. -/
def Progression.contains (Q : Progression) (v : ℕ) : Bool :=
  Q.first ≤ v && (v - Q.first) % Q.step == 0 && (v - Q.first) / Q.step < Q.count

/-- Indices progressions `Q` and `R` share, as one progression, `none` where
they share none. Past both firsts the indices they share are one residue modulo
the least common multiple of their steps, the one the Chinese remainder gives, and
they run from the least of them past both firsts to the lower of the two lasts. -/
def Progression.inter (Q R : Progression) : Option Progression :=
  if Q.count = 0 ∨ R.count = 0 then none
  else if Q.count = 1 ∨ Q.step = 0 then
    if R.contains Q.first then some ⟨Q.first, 1, 1⟩ else none
  else if R.count = 1 ∨ R.step = 0 then
    if Q.contains R.first then some ⟨R.first, 1, 1⟩ else none
  else if h : Q.first ≡ R.first [MOD Nat.gcd Q.step R.step] then
    let l := Nat.lcm Q.step R.step
    let lo := max Q.first R.first
    let x := lo + ((Nat.chineseRemainder' h).1 % l + l - lo % l) % l
    let hi := min (Q.first + (Q.count - 1) * Q.step) (R.first + (R.count - 1) * R.step)
    if x ≤ hi then some ⟨x, l, (hi - x) / l + 1⟩ else none
  else none

/-- Points boxes `B` and `D` share, one progression per coordinate, `none` where they share none. -/
def boxInter : List Progression → List Progression → Option (List Progression)
  | [], [] => some []
  | Q :: B, R :: D => do
    let I ← Q.inter R
    let J ← boxInter B D
    pure (I :: J)
  | [], _ :: _ | _ :: _, [] => none

/-- Count of the points of box `B` before point `x` in lexicographic order. -/
def lexCount : List Progression → List ℕ → ℕ
  | Q :: B, v :: x =>
    below Q v * (B.map (·.count)).prod + if Q.contains v then lexCount B x else 0
  | _, _ => 0

/-- Coefficients of `f` on the index tuples of counts `ns`: the rise of `f` over one
step from the origin along each coordinate, zero where the count is at most one. -/
def corners : List ℕ → (List ℕ → ℕ) → List ℕ
  | [], _ => []
  | n :: ns, f =>
    (if 1 < n then f (1 :: ns.map fun _ => 0) - f (0 :: ns.map fun _ => 0) else 0) ::
      corners ns fun t => f (0 :: t)

end Heka.Check
