-- SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
-- SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
-- SPDX-License-Identifier: MIT OR Apache-2.0

module

public import Heka.Check.Classes
public import Std.Data.HashSet

/-!
# Trees of a cut

The checks ask of a cut, many times over, which of its boxes meet a box of passes and how
many chosen passes come before a pass. Scanning the boxes for each question, over as many
questions as boxes, would cost their square, and heka-check keeps the cut as a tree instead
(`cutTree`), built the way `cutBox` builds its boxes. A node holds its coordinate's period
and its intervals between breakpoints, with the tree of the coordinates after it under
each residue of an interval. `CutTree.meeting` walks the tree coordinate by coordinate.
It finds each interval a box's values reach by halving (`lastBy`) and the residues they
take there by arithmetic (`hitPieces`), at a cost that follows the boxes the box meets.

A rank tree (`RankTree`) lays the count of chosen points under each piece over
the same tree, with running counts per interval and per residue. The count of chosen
points before a point (`RankTree.rank`), whether a point is chosen (`RankTree.has`)
and the chosen point of a given rank (`RankTree.select`) each cost one descent of
the tree. A loop finds a pass of its parent by its rank this way (`RankIndex`), and
a call numbers the passes of the boxes it runs on (`Env.ranksOf`).

A chosen tree (`ChosenTree`) keeps at each node the pieces whose trees hold a chosen
box. One descent along a point lists the pieces of the next coordinate under it that
lead to a chosen box (`ChosenTree.under`), and the walk of the publishes finds this way
the passes of a loop that publish under a pass of its parent (`publishingAt`).
-/

@[expose] public section

namespace Heka.Check

/-- Piece of residue `ρ` modulo `P` that `cut` makes in the interval `[l, h)`. -/
def piece (P l h ρ : ℕ) : Progression := ⟨l + ρ, P, (h - l - ρ + P - 1) / P⟩

/-- Position of the last entry of `xs`, in ascending order of `key`,
whose key is at most `v`, found by halving; 0 where none is. -/
def lastBy {α : Type} (key : α → ℕ) (xs : Array α) (v : ℕ) : ℕ :=
  go 0 xs.size
where
  /-- Search of positions below `hi`, where position `lo` is known to be at most `v`. -/
  go (lo hi : ℕ) : ℕ :=
    if h : lo + 1 < hi then
      if ((xs[(lo + hi) / 2]?).map key).getD 0 ≤ v then go ((lo + hi) / 2) hi
      else go lo ((lo + hi) / 2)
    else lo
  termination_by hi - lo

/-- Search tree of the boxes `cutBox` makes over `d` coordinates. A node holds its coordinate's
period and its intervals between breakpoints in order, each with a tree per residue. -/
def CutTree : ℕ → Type
  | 0 => Unit
  | d + 1 => ℕ × Array (ℕ × ℕ × Array (CutTree d))

/-- Tree of the boxes `cutBox ns reads` makes, cut as `cutBox` cuts them. -/
def cutTree : (ns : List ℕ) → List BoxRead → CutTree ns.length
  | [], _ => ()
  | n :: ns, reads =>
    let P := max (reads.foldl (fun m r => Nat.lcm m (r.pieceCycle n (width r.steps.tail ns))) 1) 1
    let bs := ((reads.flatMap fun r => r.pieceBreaks n (width r.steps.tail ns)).filter
      (· < n)).mergeSort (· ≤ ·)
    (P, (((0 :: bs).zip (bs ++ [n])).map fun (l, h) =>
      (l, h, ((List.range (min P (h - l))).map fun ρ =>
        cutTree ns (reads.map fun r => r.inner (piece P l h ρ).first
          ((piece P l h ρ).count == 1 || r.steps.headD 0 == 0))).toArray)).toArray)

/-- `cutTree` passing no reads past the last coordinate, which reads none, where
each piece of that coordinate would otherwise rebuild every read before the call. -/
def cutTreeLast : (ns : List ℕ) → List BoxRead → CutTree ns.length
  | [], _ => ()
  | n :: ns, reads =>
    let P := max (reads.foldl (fun m r => Nat.lcm m (r.pieceCycle n (width r.steps.tail ns))) 1) 1
    let bs := ((reads.flatMap fun r => r.pieceBreaks n (width r.steps.tail ns)).filter
      (· < n)).mergeSort (· ≤ ·)
    (P, (((0 :: bs).zip (bs ++ [n])).map fun (l, h) =>
      (l, h, ((List.range (min P (h - l))).map fun ρ =>
        cutTreeLast ns (if ns.isEmpty then [] else reads.map fun r => r.inner (piece P l h ρ).first
          ((piece P l h ρ).count == 1 || r.steps.headD 0 == 0))).toArray)).toArray)

/-- `cutTree` runs as `cutTreeLast`. -/
@[csimp] theorem cutTree_eq_last : @cutTree = @cutTreeLast := by
  funext ns reads
  induction ns generalizing reads with
  | nil => rfl
  | cons n ns ih =>
    simp only [cutTree, cutTreeLast, ih]
    cases ns <;> rfl

/-- Pieces of `cut` with period `P` and intervals `spans` that progression `R` meets, each with
its interval, its residue and the item its interval holds for it, in `cut`'s order. -/
def hitPieces {α : Type} (P : ℕ) (spans : Array (ℕ × ℕ × Array α)) (R : Progression) :
    List (ℕ × ℕ × ℕ × α) :=
  go 0
where
  /-- Pieces met by the values of `R` from its `t`-th on, an interval at a time. The residues
  its values take in an interval are those of their first `cycle` values there. -/
  go (t : ℕ) : List (ℕ × ℕ × ℕ × α) :=
    if _ : t < R.count then
      match spans[lastBy (·.1) spans (R.first + t * R.step)]? with
      | some (l, h, kids) =>
        if _ : l ≤ R.first + t * R.step ∧ R.first + t * R.step < h then
          let stop := if R.step = 0 then R.count
            else min R.count ((h - R.first + R.step - 1) / R.step)
          let ρs := ((List.range (min (stop - t) (cycle R.step P))).map fun i =>
            (R.first + (t + i) * R.step - l) % P).mergeSort (· ≤ ·)
          (ρs.filterMap fun ρ => (kids[ρ]?).map fun u => (l, h, ρ, u)) ++ go stop
        else []
      | none => []
    else []
  termination_by R.count - t
  decreasing_by
    split
    · omega
    · rename_i h0
      have hle : t + 1 ≤ (h - R.first + R.step - 1) / R.step := by
        rw [Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero h0), Nat.succ_mul]
        omega
      omega

/-- Boxes of tree `t` over `d` coordinates that meet box `B`, in `cutBox`'s order. -/
def CutTree.meeting : (d : ℕ) → CutTree d → List Progression → List (List Progression)
  | 0, _, [] => [[]]
  | 0, _, _ :: _ => []
  | _ + 1, _, [] => []
  | d + 1, t, R :: B => (hitPieces t.1 t.2 R).flatMap fun (l, h, ρ, u) =>
      (CutTree.meeting d u B).map (piece t.1 l h ρ :: ·)

/-- Bounds of the intervals tree `t` over `d` coordinates holds on each of its first `n`
coordinates, those of every node of a coordinate together, outermost coordinate first. -/
def CutTree.bounds : (d : ℕ) → CutTree d → ℕ → List (List ℕ)
  | _, _, 0 => []
  | 0, _, _ + 1 => []
  | d + 1, t, n + 1 =>
    let below := t.2.toList.flatMap fun (_, _, kids) =>
      kids.toList.map fun u => CutTree.bounds d u n
    (t.2.toList.flatMap fun (l, h, _) => [l, h]) ::
      (List.range n).map fun i => below.flatMap (·.getD i [])

/-- Running sums of `xs` from `a`, the sum before each entry and then the sum of all. -/
def prefixSums (a : ℕ) (xs : List ℕ) : List ℕ := xs.scanl (· + ·) a

/-- Counts of the chosen points of a cut's boxes over `d` coordinates, laid over its tree. A node
holds its count, its period and, for each interval, its bounds, the count before it, the running
counts of its residues' trees and those trees. A leaf holds 1 for a chosen box, else 0. -/
def RankTree : ℕ → Type
  | 0 => ℕ
  | d + 1 => ℕ × ℕ × Array (ℕ × ℕ × ℕ × Array ℕ × Array (RankTree d))

/-- Count of the chosen points of rank tree `t`. -/
def RankTree.weight : (d : ℕ) → RankTree d → ℕ
  | 0, w => w
  | _ + 1, t => t.1

/-- Rank tree of cut tree `t`, each box chosen where `chosen` holds of it. -/
def RankTree.of : (d : ℕ) → CutTree d → (List Progression → Bool) → RankTree d
  | 0, _, chosen => (if chosen [] then 1 else 0 : ℕ)
  | d + 1, t, chosen =>
    let spans := t.2.toList.map fun (l, h, kids) =>
      (l, h, kids.toList.mapIdx fun ρ u =>
        RankTree.of d u fun rest => chosen (piece t.1 l h ρ :: rest))
    let counts := spans.map fun (l, h, sub) =>
      (sub.mapIdx fun ρ u => (piece t.1 l h ρ).count * RankTree.weight d u).sum
    (counts.sum, t.1, ((spans.zip (prefixSums 0 counts)).map fun ((l, h, sub), before) =>
      (l, h, before, (prefixSums 0 (sub.map (RankTree.weight d))).toArray, sub.toArray)).toArray)

/-- Count of the chosen points of rank tree `t` before point `x` in lexicographic order. -/
def RankTree.rank : (d : ℕ) → RankTree d → List ℕ → ℕ
  | 0, _, _ => 0
  | _ + 1, _, [] => 0
  | d + 1, t, v :: x =>
    match t.2.2[lastBy (·.1) t.2.2 v]? with
    | some (l, h, before, sums, sub) =>
      if l ≤ v ∧ v < h then
        before + (v - l) / t.2.1 * sums.getD sub.size 0 + sums.getD ((v - l) % t.2.1) 0 +
          ((sub[(v - l) % t.2.1]?).map fun u => RankTree.rank d u x).getD 0
      else t.1
    | none => t.1

/-- Whether point `x` lies in a chosen box of rank tree `t`. -/
def RankTree.has : (d : ℕ) → RankTree d → List ℕ → Bool
  | 0, w, [] => 0 < RankTree.weight 0 w
  | 0, _, _ :: _ => false
  | _ + 1, _, [] => false
  | d + 1, t, v :: x =>
    match t.2.2[lastBy (·.1) t.2.2 v]? with
    | some (l, h, _, _, sub) =>
      l ≤ v && v < h && ((sub[(v - l) % t.2.1]?).map fun u => RankTree.has d u x).getD false
    | none => false

/-- Candidate for the chosen point of rank `r` in rank tree `t`, found by
descending the tree. `RankIndex.select` holds it to its rank and its box. -/
def RankTree.select : (d : ℕ) → RankTree d → ℕ → Option (List ℕ)
  | 0, w, r => if r = 0 ∧ 0 < RankTree.weight 0 w then some [] else none
  | d + 1, t, r =>
    match t.2.2[lastBy (·.2.2.1) t.2.2 r]? with
    | some (l, _, before, sums, sub) =>
      if sums.getD sub.size 0 = 0 then none else
      let rest := (r - before) % sums.getD sub.size 0
      match sub[lastBy id sums rest]? with
      | some u => (RankTree.select d u (rest - sums.getD (lastBy id sums rest) 0)).map
          ((l + (r - before) / sums.getD sub.size 0 * t.2.1 + lastBy id sums rest) :: ·)
      | none => none
    | none => none

/-- Ranks of points among the points of chosen boxes of a cut over `depth` coordinates. -/
structure RankIndex where
  depth : ℕ
  tree : RankTree depth

/-- Rank index of boxes `Ds` of the cut with tree `t` over `d` coordinates. -/
def RankIndex.of (d : ℕ) (t : CutTree d) (Ds : List (List Progression)) : RankIndex :=
  ⟨d, RankTree.of d t (Std.HashSet.ofList Ds).contains⟩

/-- Count of the chosen points before point `x` in lexicographic order. -/
def RankIndex.rank (ri : RankIndex) (x : List ℕ) : ℕ := RankTree.rank ri.depth ri.tree x

/-- Count of the chosen points. -/
def RankIndex.size (ri : RankIndex) : ℕ := RankTree.weight ri.depth ri.tree

/-- Whether point `x` is chosen. -/
def RankIndex.has (ri : RankIndex) (x : List ℕ) : Bool := RankTree.has ri.depth ri.tree x

/-- Chosen point of rank `r`, found by descending the tree and held to its rank and its box. -/
def RankIndex.select (ri : RankIndex) (r : ℕ) : Option (List ℕ) :=
  match RankTree.select ri.depth ri.tree r with
  | some x => if ri.has x && ri.rank x == r then some x else none
  | none => none

/-- Chosen boxes of a cut over `d` coordinates, laid over its tree. A node
holds its period, its intervals with a tree per residue, and the pieces whose
trees hold a chosen box. A leaf holds whether its box is chosen. -/
def ChosenTree : ℕ → Type
  | 0 => Bool
  | d + 1 => ℕ × Array (ℕ × ℕ × Array (ChosenTree d)) × List Progression

/-- Whether chosen tree `t` holds a chosen box. -/
def ChosenTree.any : (d : ℕ) → ChosenTree d → Bool
  | 0, b => b
  | _ + 1, t => !t.2.2.isEmpty

/-- Chosen tree of cut tree `t`, each box chosen where `chosen` holds of it. -/
def ChosenTree.of : (d : ℕ) → CutTree d → (List Progression → Bool) → ChosenTree d
  | 0, _, chosen => chosen []
  | d + 1, t, chosen =>
    let spans := t.2.toList.map fun (l, h, kids) =>
      (l, h, kids.toList.mapIdx fun ρ u =>
        ChosenTree.of d u fun rest => chosen (piece t.1 l h ρ :: rest))
    (t.1, (spans.map fun (l, h, sub) => (l, h, sub.toArray)).toArray,
      spans.flatMap fun (l, h, sub) =>
        (sub.mapIdx fun ρ u => (piece t.1 l h ρ, ChosenTree.any d u)).filterMap fun (Q, b) =>
          if b then some Q else none)

/-- Pieces of coordinate `x.length` whose trees in chosen tree `t` hold
a chosen box, under the pieces that hold point `x` on the coordinates before it. -/
def ChosenTree.under : (d : ℕ) → ChosenTree d → List ℕ → List Progression
  | 0, _, _ => []
  | _ + 1, t, [] => t.2.2
  | d + 1, t, v :: x =>
    match t.2.1[lastBy (·.1) t.2.1 v]? with
    | some (l, h, sub) =>
      if l ≤ v ∧ v < h then ((sub[(v - l) % t.1]?).map fun u => ChosenTree.under d u x).getD []
      else []
    | none => []

/-- Boxes chosen among the boxes of a cut over `depth` coordinates, laid over its tree. -/
structure ChosenIndex where
  depth : ℕ
  tree : ChosenTree depth

/-- Chosen index of boxes `Ds` of the cut with tree `t` over `d` coordinates. -/
def ChosenIndex.of (d : ℕ) (t : CutTree d) (Ds : List (List Progression)) : ChosenIndex :=
  ⟨d, ChosenTree.of d t (Std.HashSet.ofList Ds).contains⟩

/-- Whether the index chooses a box. -/
def ChosenIndex.any (ci : ChosenIndex) : Bool := ChosenTree.any ci.depth ci.tree

/-- Pieces of coordinate `x.length` holding a chosen box under the pieces that hold point `x`. -/
def ChosenIndex.under (ci : ChosenIndex) (x : List ℕ) : List Progression :=
  ChosenTree.under ci.depth ci.tree x

end Heka.Check
