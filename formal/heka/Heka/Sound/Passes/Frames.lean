-- SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
-- SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
-- SPDX-License-Identifier: MIT OR Apache-2.0

module

public import Heka.Sound.Passes.Stable
public import Heka.Sound.Schedule

/-!
# Classes cover the frames

Each frame G's run makes is the frame of a pass in one class (`frame_class`), which
lets a check the checker makes once per class answer for each frame the soundness
proofs read. Those proofs read the frames `Env.frames` reads off the classes, which
are the frames `iterations` builds wherever the classes are built (`iterations_eq`,
`iterations_classes`). The frames `iterations` gives a loop are the frames of its
passes in lexicographic order, each at its global index (`frames_passes`). On each
class the selectors and guards G decides take one value (`marks_stable`), as does
a pass's place in its run (`ends_stable`). A fixed column a node of the loop reads
takes one value there too (`read_column_stable`). A check's proof takes a frame to
its class with `frame_class` and carries the check's verdict there from the class's
first pass through these values, as `paths_frames` and `guarded_frames` do.
-/

@[expose] public section

namespace Heka.Sound

open Statement Hekate Heka.Check

variable {fixed : List FixedRead}
variable {cutBound : ℕ}

section Frames

/-- Context built from G (`Context.of`) holds G's columns at their indices. -/
theorem cx_columns {cx : Context} (hcx : cx = Context.of cx.graph) (c : ℕ) :
    cx.columns[c]? = cx.graph.columns[c]? := by
  have hc : cx.columns = cx.graph.columns.toArray := by
    rw [hcx]
    rfl
  rw [hc, List.getElem?_toArray]

/-- Column that loop `p` reads, by a `.marked` selector (`marksOn`) or by
a node of its own, takes one value on every pass of a class of `p`. -/
theorem read_column_stable {cx : Context} {index : ℕ} {table : Graph.Table} {base : Base}
    {b : Certificate.Body} {lcs : Array LoopClasses} (hcx : cx = Context.of cx.graph)
    (h : passClasses cx index table base b fixed cutBound = .ok lcs)
    (hlen : b.loops.length = table.loops.length) {p : ℕ} (hp : p < lcs.size) {c : ℕ}
    (hread : (∃ rows ∈ marksOn cx table base p, rows = .marked c) ∨
      ∃ m, scope table (base.nodes + m) = some p ∧
        (table.nodes[m]?).map (·.op) = some (.column c))
    {C : PassClass} (hC : C ∈ lcs[p].classes) (hm : C.member = true) {z z' : List ℕ}
    (hz : z ∈ points C.box) (hz' : z' ∈ points C.box) :
    Graph.column cx.graph (passInside lcs z table.loops.length (some p)) c =
      Graph.column cx.graph (passInside lcs z' table.loops.length (some p)) c := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, ⟨_, _, hreads, hchild, -⟩, -⟩ :=
    loop_at h hlen (by have := (passClasses_at h hlen).1; omega) hp
  unfold Graph.column
  cases hcol : cx.graph.columns[c]? with
  | none => rfl
  | some col =>
    simp only [Option.bind_eq_bind, Option.bind_some]
    rw [find_passInside, find_passInside]
    cases ho : enclosing lcs col.owner table.loops.length (some p) with
    | none => rfl
    | some o =>
      obtain ⟨rs, hrs, hcr⟩ :=
        hchild c col o (by rw [cx_columns hcx]; exact hcol) ho hread
      have hin : ∀ r ∈ rs, r ∈ lcs[p].reads := fun r hr' => by
        rw [hreads]
        exact List.mem_append_left _ (List.mem_append_right _ (List.mem_flatten.mpr ⟨rs, hrs, hr'⟩))
      simp only [Option.map_some, Option.bind_some]
      rw [column_stable h hlen hp hC hm ho hcr (shapePeriod_pos _) (shape_stable _) hin hz hz']

/-- Mark G reads on the passes of loop `p` takes one value on each of its pass classes. -/
theorem marks_stable {cx : Context} {index : ℕ} {table : Graph.Table} {base : Base}
    {b : Certificate.Body} {lcs : Array LoopClasses} (hcx : cx = Context.of cx.graph)
    (h : passClasses cx index table base b fixed cutBound = .ok lcs)
    (hlen : b.loops.length = table.loops.length) {p : ℕ} (hp : p < lcs.size)
    {rows : Graph.Rows} (hrows : rows ∈ marksOn cx table base p)
    {C : PassClass} (hC : C ∈ lcs[p].classes) (hm : C.member = true) {z z' : List ℕ}
    (hz : z ∈ points C.box) (hz' : z' ∈ points C.box) :
    Graph.marks cx.graph (passInside lcs z table.loops.length (some p)) rows =
      Graph.marks cx.graph (passInside lcs z' table.loops.length (some p)) rows := by
  cases hr : rows with
  | every => rfl
  | never => rfl
  | marked c =>
    simp only [Graph.marks,
      read_column_stable hcx h hlen hp (.inl ⟨rows, hrows, hr⟩) hC hm hz hz']

/-- Path `firstPath` picks depends on how G marks the paths' selectors alone. -/
theorem firstPath_congr (g : Graph) {i i' : List (ℕ × ℕ)} :
    ∀ ps : List Graph.Path, (∀ p ∈ ps, Graph.marks g i p.selector = Graph.marks g i' p.selector) →
      firstPath g i ps = firstPath g i' ps
  | [], _ => rfl
  | p :: ps, h => by
    simp only [firstPath]
    rw [h p List.mem_cons_self,
      firstPath_congr g ps fun p' hp' => h p' (List.mem_cons_of_mem _ hp')]

/-- `rows` of each loop inside loop `k` is among the marks G reads on `k`'s passes (`marksOn`). -/
theorem rows_marksOn (cx : Context) {table : Graph.Table} {base : Base} {k : ℕ}
    {M : Graph.Loop} (hM : M ∈ table.loops) (hMp : M.parent = some (base.loops + k)) :
    M.rows ∈ marksOn cx table base k := by
  unfold marksOn
  simp only [List.mem_append]
  exact .inl (.inl (.inl (.inl (.inl (List.mem_map_of_mem
    (List.mem_filter.mpr ⟨hM, by simp [hMp]⟩))))))

/-- Selector of a call loop `k` owns is a mark the loop's cut reads. -/
theorem call_marksOn (cx : Context) {table : Graph.Table} {base : Base} {k : ℕ}
    {c : Graph.Call} (hc : c ∈ table.calls) (hco : c.owner = some (base.loops + k)) :
    c.selector ∈ marksOn cx table base k := by
  unfold marksOn
  simp only [List.mem_append]
  exact .inr (List.mem_map.mpr ⟨_, List.mem_filter.mpr ⟨hc, by simp [hco]⟩, rfl⟩)

/-- Selector of an effect loop `k` owns is a mark the loop's cut reads. -/
theorem effect_marksOn (cx : Context) {table : Graph.Table} {base : Base} {k : ℕ}
    {e : Graph.Effect} (he : e ∈ table.effects) (heo : e.owner = some (base.loops + k)) :
    e.selector ∈ marksOn cx table base k := by
  unfold marksOn
  simp only [List.mem_append]
  exact .inl (.inr (List.mem_map.mpr ⟨_, List.mem_filter.mpr ⟨he, by simp [heo]⟩, rfl⟩))

/-- Global index of a point ignores coordinates past the loop's counters. -/
theorem global_append (K : LoopClasses) (hd : 0 < K.dims.length) {z : List ℕ}
    (hz : K.dims.length ≤ z.length) (e : List ℕ) : K.global (z ++ e) = K.global z := by
  unfold LoopClasses.global
  rw [List.take_append_of_le_length (by omega)]
  congr 1
  simp only [List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_left (by omega)]

/-- Loops a pass stands in, read at the pass followed
by more counters, give what they give at the pass. -/
theorem passInside_append (lcs : Array LoopClasses) {z : List ℕ} (e : List ℕ) :
    ∀ fuel p, (∀ a, Encloses lcs a fuel p → ∀ A, lcs[a]? = some A →
      0 < A.dims.length ∧ A.dims.length ≤ z.length) →
      passInside lcs (z ++ e) fuel (some p) = passInside lcs z fuel (some p)
  | 0, _, _ => rfl
  | fuel + 1, p, hall => by
    cases hlc : lcs[p]? with
    | none => simp [passInside, hlc]
    | some lc =>
      simp only [passInside, hlc]
      obtain ⟨hd, hz⟩ := hall p (.inl rfl) lc hlc
      rw [global_append lc hd hz]
      cases hq : lc.parent with
      | none => cases fuel <;> rfl
      | some q =>
        rw [passInside_append lcs e fuel q fun a ha A hA =>
          hall a (.inr ⟨lc, q, hlc, hq, ha⟩) A hA]

/-- Row of a pass ignores coordinates past the counters of every loop it stands in. -/
theorem passRow_append (lcs : Array LoopClasses) {z : List ℕ} (e : List ℕ) :
    ∀ fuel p, (∀ a, Encloses lcs a fuel p → ∀ A, lcs[a]? = some A →
      0 < A.dims.length ∧ A.dims.length ≤ z.length) →
      passRow lcs (z ++ e) fuel (some p) = passRow lcs z fuel (some p)
  | 0, _, _ => rfl
  | fuel + 1, p, hall => by
    cases hlc : lcs[p]? with
    | none => simp [passRow, hlc]
    | some lc =>
      simp only [passRow, hlc]
      obtain ⟨hd, hz⟩ := hall p (.inl rfl) lc hlc
      have hget : (z ++ e).getD (lc.dims.length - 1) 0 = z.getD (lc.dims.length - 1) 0 := by
        simp only [List.getD_eq_getElem?_getD]
        rw [List.getElem?_append_left (by omega)]
      rw [hget]
      cases hq : lc.parent with
      | none => cases fuel <;> rfl
      | some q =>
        rw [passRow_append lcs e fuel q fun a ha A hA =>
          hall a (.inr ⟨lc, q, hlc, hq, ha⟩) A hA]

/-- Row of a pass of loop `m` takes one value for any fuel past `m`. -/
theorem passRow_fuel {lcs : Array LoopClasses} (hpb : ParentsBefore lcs) (x : List ℕ)
    {m F₁ F₂ : ℕ} (h₁ : m < F₁) (h₂ : m < F₂) :
    passRow lcs x F₁ (some m) = passRow lcs x F₂ (some m) :=
  chain_fuel hpb (passRow lcs x)
    (fun lc r => lc.start + x.getD (lc.dims.length - 1) 0 * lc.block + r) 0
    (fun _ _ => by simp [passRow]) (fun _ _ lc hlc => by simp [passRow, hlc])
    (fun _ _ hlc => by simp [passRow, hlc]) m F₁ F₂ h₁ h₂

/-- Every loop around loop `p`, `p` included, has
at least one counter and at most as many as `p`. -/
theorem encloses_dims {cx : Context} {index : ℕ} {table : Graph.Table} {base : Base}
    {b : Certificate.Body} {lcs : Array LoopClasses}
    (h : passClasses cx index table base b fixed cutBound = .ok lcs)
    (hlen : b.loops.length = table.loops.length) {p : ℕ} (hp : p < lcs.size) {z : List ℕ}
    (hz : z.length = lcs[p].dims.length) (fuel : ℕ) :
    ∀ a, Encloses lcs a fuel p → ∀ A, lcs[a]? = some A →
      0 < A.dims.length ∧ A.dims.length ≤ z.length := by
  intro a ha A hA
  obtain ⟨hak, ms, hdims, -⟩ := chain_prefix h hlen fuel a p ha hp
  have hpos := dims_pos h hlen hak
  rw [Option.some.inj ((Array.getElem?_eq_getElem hak).symm.trans hA)] at hdims hpos
  rw [hz, hdims, List.length_append]
  omega

/-- Passes of the run of loop `K` on the pass at point
`z` of its parent: the point followed by each counter. -/
def runPasses (K : LoopClasses) (z : List ℕ) : List (List ℕ) :=
  (List.range (K.trip + 1)).map fun j => z ++ [j]

/-- Passes of scope `o` in lexicographic order: the block's empty point at table top,
and for a loop each pass of its parent it runs on followed by each counter of its run. -/
def passList (lcs : Array LoopClasses) : ℕ → Option ℕ → List (List ℕ)
  | _, none => [[]]
  | 0, some _ => []
  | fuel + 1, some k =>
    match lcs[k]? with
    | some K => ((passList lcs fuel K.parent).filter (runsOn K)).flatMap (runPasses K)
    | none => []

/-- Frames of each loop of `env`'s table in one block, read off its pass
classes. Frame `p` of a loop is the frame of its `p`-th pass in lexicographic
order, and the exit of the loop's run in a frame of its parent is the global
index of the run's last pass, `none` where the loop does not run there. -/
def _root_.Heka.Check.Env.frames (env : Env) : Frames :=
  let fuel := env.table.loops.length
  ⟨env.lcs.mapIdx fun k _ =>
      ((passList env.lcs fuel (some k)).map (passFrame env.lcs fuel (some k))).toArray,
    env.lcs.map fun lc => ((passList env.lcs fuel lc.parent).map fun z =>
      if runsOn lc z then some (lc.global (z ++ [lc.trip])) else none).toArray⟩

/-- Passes of loop `k` are its run's passes on each pass of its parent it runs on, in order. -/
theorem passList_eq {cx : Context} {index : ℕ} {table : Graph.Table} {base : Base}
    {b : Certificate.Body} {lcs : Array LoopClasses}
    (h : passClasses cx index table base b fixed cutBound = .ok lcs)
    (hlen : b.loops.length = table.loops.length) {k : ℕ} (hk : k < lcs.size) :
    passList lcs table.loops.length (some k) =
      ((passList lcs table.loops.length lcs[k].parent).filter (runsOn lcs[k])).flatMap
        (runPasses lcs[k]) := by
  have hsize := (passClasses_at h hlen).1
  have hpb := passClasses_parents h hlen
  obtain ⟨N, hN⟩ : ∃ N, table.loops.length = N + 1 := ⟨table.loops.length - 1, by omega⟩
  rw [hN]
  simp only [passList, Array.getElem?_eq_getElem hk]
  cases hq : lcs[k].parent with
  | none => simp [passList]
  | some p =>
    have hpk := hpb k hk p hq
    rw [chain_fuel hpb (passList lcs) (fun K r => (r.filter (runsOn K)).flatMap (runPasses K))
      [] (fun _ _ => by simp [passList]) (fun _ _ K hK => by simp [passList, hK])
      (fun _ _ hK => by simp [passList, hK]) p N (N + 1) (by omega) (by omega)]

/-- Flattening blocks of length `n` gives `n` entries
per block, entry `j` of block `r` at `r * n + j`. -/
theorem flatMap_uniform {α β : Type} (f : α → List β) {n : ℕ} (hf : ∀ a, (f a).length = n) :
    ∀ l : List α, (l.flatMap f).length = l.length * n ∧
      ∀ r (hr : r < l.length) j, j < n → (l.flatMap f)[r * n + j]? = (f l[r])[j]?
  | [] => ⟨by simp, fun r hr => absurd hr (by simp)⟩
  | a :: l => by
    obtain ⟨hl, hat⟩ := flatMap_uniform f hf l
    refine ⟨by rw [List.flatMap_cons, List.length_append, hl, hf, List.length_cons,
      Nat.add_one_mul]; omega, fun r hr j hj => ?_⟩
    rw [List.flatMap_cons]
    cases r with
    | zero =>
      rw [Nat.zero_mul, Nat.zero_add, List.getElem?_append_left (by rw [hf]; exact hj)]
      rfl
    | succ r =>
      rw [List.getElem?_append_right (by rw [hf, Nat.add_one_mul]; omega), hf,
        show (r + 1) * n + j - n = r * n + j by rw [Nat.add_one_mul]; omega]
      exact hat r (by simpa using hr) j hj

/-- Entries of a lexicographically increasing list below entry `i` are its first `i` entries. -/
theorem filter_before : ∀ {T : List (List ℕ)}, T.Pairwise (fun a b => lexLt a b = true) →
    ∀ i (hi : i < T.length), T.filter (lexLt · T[i]) = T.take i
  | [], _, _, hi => absurd hi (by simp)
  | a :: T, hT, 0, _ => by
    rw [List.getElem_cons_zero, List.take_zero, List.filter_cons, lexLt_irrefl,
      ite_eq_right Bool.false_ne_true, List.filter_eq_nil_iff]
    intro x hx hlt
    have := lexLt_trans (List.rel_of_pairwise_cons hT hx) hlt
    rw [lexLt_irrefl] at this
    cases this
  | a :: T, hT, i + 1, hi => by
    rw [List.getElem_cons_succ, List.take_succ_cons, List.filter_cons,
      ite_eq_left (List.rel_of_pairwise_cons hT (List.getElem_mem _)),
      filter_before hT.of_cons i (by simpa using hi)]

/-- Lexicographically increasing list of points has no duplicates. -/
theorem nodup_of_sorted {T : List (List ℕ)} (hT : T.Pairwise fun a b => lexLt a b = true) :
    T.Nodup :=
  hT.imp fun {a b} hab heq => by
    subst heq
    rw [lexLt_irrefl] at hab
    cases hab

/-- Count of the points matching `P` in a list holding the points
of boxes `Ds`, each once: the sum of the counts in the boxes. -/
theorem length_filter_boxes {T : List (List ℕ)} {Ds : List (List Progression)} (hT : T.Nodup)
    (hDs : (Ds.flatMap points).Nodup) (hmem : ∀ x, x ∈ T ↔ ∃ D ∈ Ds, x ∈ points D)
    (P : List ℕ → Bool) :
    (T.filter P).length = (Ds.map fun D => ((points D).filter P).length).sum := by
  have hperm : T.Perm (Ds.flatMap points) :=
    (List.perm_ext_iff_of_nodup hT hDs).mpr fun x => by rw [hmem, List.mem_flatMap]
  rw [(hperm.filter P).length_eq, List.filter_flatMap, List.length_flatMap]

/-- Loop `k` runs on a pass of its parent exactly
where one of the boxes it runs in holds the pass. -/
theorem runsOn_iff {cx : Context} {index : ℕ} {table : Graph.Table} {base : Base}
    {b : Certificate.Body} {lcs : Array LoopClasses}
    (h : passClasses cx index table base b fixed cutBound = .ok lcs)
    (hlen : b.loops.length = table.loops.length) {k : ℕ} (hk : k < lcs.size) (z : List ℕ) :
    runsOn lcs[k] z = true ↔ ∃ D ∈ lcs[k].runsIn, z ∈ points D := by
  rw [runsOn, runs_has h hlen hk, List.any_eq_true]
  exact exists_congr fun D => and_congr_right fun hD =>
    holds_iff (runsIn_boxes h hlen hk D hD).2.1

/-- Boxes loop `k` runs in share no pass of its parent. -/
theorem runsIn_points_nodup {cx : Context} {index : ℕ} {table : Graph.Table} {base : Base}
    {b : Certificate.Body} {lcs : Array LoopClasses}
    (h : passClasses cx index table base b fixed cutBound = .ok lcs)
    (hlen : b.loops.length = table.loops.length) {k : ℕ} (hk : k < lcs.size) :
    (lcs[k].runsIn.flatMap points).Nodup := by
  have hsize := (passClasses_at h hlen).1
  obtain ⟨-, -, -, -, -, -, -, hpar, hruns, -⟩ := loop_at h hlen (by omega) hk
  rw [hruns]
  refine (List.filter_sublist.flatMap points).nodup ?_
  cases hq : lcs[k].parent with
  | none => simp [frameBoxes, points]
  | some p =>
    obtain ⟨hpk, -⟩ := hpar p hq
    have hfb : (frameBoxes lcs (some p)).Sublist (cutBox lcs[p].dims lcs[p].reads) := by
      simp only [frameBoxes, Array.getElem?_eq_getElem hpk, Option.map_some, Option.getD_some]
      rw [← classes_boxes h hlen hpk]
      exact List.filter_sublist.map _
    exact (hfb.flatMap points).nodup
      ((cutBox_perm lcs[p].dims lcs[p].reads).nodup_iff.mpr (nodup_ipoints _))

/-- Sorted passes of its parent a loop runs on, each followed by the counters of its run, are
its passes sorted, each at its global index, and the runs before each counted by its classes. -/
theorem loop_list {cx : Context} {index : ℕ} {table : Graph.Table} {base : Base}
    {b : Certificate.Body} {lcs : Array LoopClasses}
    (h : passClasses cx index table base b fixed cutBound = .ok lcs)
    (hlen : b.loops.length = table.loops.length) {k : ℕ} (hk : k < lcs.size)
    {T : List (List ℕ)} (hT : T.Pairwise fun a b => lexLt a b = true)
    (hmem : ∀ z, z ∈ T ↔ ∃ D ∈ lcs[k].runsIn, z ∈ points D) :
    (∀ y, y ∈ T.flatMap (runPasses lcs[k]) ↔ IsPass lcs[k] y) ∧
      (T.flatMap (runPasses lcs[k])).Pairwise (fun a b => lexLt a b = true) ∧
      (∀ z ∈ T, (lcs[k].runsIn.map fun D => lexCount D z).sum = (T.filter (lexLt · z)).length) ∧
      (∀ r (hr : r < T.length) j, lcs[k].global (T[r] ++ [j]) = r * (lcs[k].trip + 1) + j) ∧
      ∀ i (hi : i < (T.flatMap (runPasses lcs[k])).length),
        lcs[k].global (T.flatMap (runPasses lcs[k]))[i] = i := by
  have hbox := runsIn_boxes h hlen hk
  have hzl : ∀ z ∈ T, z.length + 1 = lcs[k].dims.length := fun z hz => by
    obtain ⟨D, hD, hzD⟩ := (hmem z).mp hz
    rw [length_of_points hzD]
    exact (hbox D hD).1
  have hcount : ∀ z ∈ T, (lcs[k].runsIn.map fun D => lexCount D z).sum =
      (T.filter (lexLt · z)).length := by
    intro z hz
    rw [length_filter_boxes (nodup_of_sorted hT) (runsIn_points_nodup h hlen hk) hmem]
    refine congrArg List.sum (List.map_congr_left fun D hD => ?_)
    obtain ⟨hDl, hDs, -, -⟩ := hbox D hD
    exact lexCount_count D z hDs (by have := hzl z hz; omega)
  have hglob : ∀ r (hr : r < T.length) j,
      lcs[k].global (T[r] ++ [j]) = r * (lcs[k].trip + 1) + j := by
    intro r hr j
    have hmemr := List.getElem_mem hr
    rw [global_snoc h hlen hk (hzl _ hmemr), hcount _ hmemr, filter_before hT r hr,
      List.length_take,
      Nat.min_eq_left (Nat.le_of_lt hr)]
  obtain ⟨hSl, hSat⟩ :=
    flatMap_uniform (runPasses lcs[k]) (n := lcs[k].trip + 1) (fun z => by simp [runPasses]) T
  refine ⟨fun y => ?_, ?_, hcount, hglob, fun i hi => ?_⟩
  · rw [pass_iff h hlen hk y, List.mem_flatMap]
    constructor
    · rintro ⟨z, hz, hy⟩
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hy
      obtain ⟨D, hD, hzD⟩ := (hmem z).mp hz
      exact ⟨D, hD, z, hzD, j, List.mem_range.mp hj, rfl⟩
    · rintro ⟨D, hD, z, hzD, j, hj, rfl⟩
      exact ⟨z, (hmem z).mpr ⟨D, hD, hzD⟩, List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩⟩
  · rw [List.pairwise_flatMap]
    refine ⟨fun z _ => ?_, hT.imp_of_mem fun {a c} ha hc hac => ?_⟩
    · unfold runPasses
      rw [List.pairwise_map]
      exact List.pairwise_lt_range.imp fun hjj => (lexLt_snoc rfl).mpr (.inr ⟨rfl, hjj⟩)
    · intro x hx y hy
      obtain ⟨j, -, rfl⟩ := List.mem_map.mp hx
      obtain ⟨j', -, rfl⟩ := List.mem_map.mp hy
      exact (lexLt_snoc (by have := hzl a ha; have := hzl c hc; omega)).mpr (.inl hac)
  · have hi' : i < T.length * (lcs[k].trip + 1) := hSl ▸ hi
    have hr : i / (lcs[k].trip + 1) < T.length :=
      Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hi')
    have hj := Nat.mod_lt i (Nat.succ_pos lcs[k].trip)
    have hget := hSat _ hr _ hj
    rw [Nat.div_add_mod', List.getElem?_eq_getElem hi] at hget
    simp only [runPasses, List.getElem?_map, List.getElem?_range hj, Option.map_some] at hget
    rw [Option.some.inj hget, hglob _ hr, Nat.div_add_mod']

/-- Passes of the parent scope of loop `k`, from those of its parent: sorted, one counter
short of the loop's, and those the loop runs on exactly the points of the boxes it runs in. -/
theorem parent_list {cx : Context} {index : ℕ} {table : Graph.Table} {base : Base}
    {b : Certificate.Body} {lcs : Array LoopClasses}
    (h : passClasses cx index table base b fixed cutBound = .ok lcs)
    (hlen : b.loops.length = table.loops.length) {k : ℕ} (hk : k < lcs.size)
    (ih : ∀ p (hp : p < lcs.size), p < k →
      (∀ y, y ∈ passList lcs table.loops.length (some p) ↔ IsPass lcs[p] y) ∧
        (passList lcs table.loops.length (some p)).Pairwise fun a b => lexLt a b = true) :
    (passList lcs table.loops.length lcs[k].parent).Pairwise (fun a b => lexLt a b = true) ∧
      (∀ z ∈ passList lcs table.loops.length lcs[k].parent, z.length + 1 = lcs[k].dims.length) ∧
      ∀ z, z ∈ (passList lcs table.loops.length lcs[k].parent).filter (runsOn lcs[k]) ↔
        ∃ D ∈ lcs[k].runsIn, z ∈ points D := by
  have hsize := (passClasses_at h hlen).1
  have hpb := passClasses_parents h hlen
  have hcover : (∀ D ∈ lcs[k].runsIn, ∀ z ∈ points D,
      z ∈ passList lcs table.loops.length lcs[k].parent) →
      ∀ z, z ∈ (passList lcs table.loops.length lcs[k].parent).filter (runsOn lcs[k]) ↔
        ∃ D ∈ lcs[k].runsIn, z ∈ points D := fun hc z => by
    rw [List.mem_filter, runsOn_iff h hlen hk]
    exact ⟨fun hz => hz.2, fun hz => ⟨let ⟨D, hD, hzD⟩ := hz; hc D hD z hzD, hz⟩⟩
  obtain ⟨-, -, -, -, -, -, htop, hpar, hruns, -⟩ := loop_at h hlen (by omega) hk
  cases hq : lcs[k].parent with
  | none =>
    rw [hq] at hcover
    refine ⟨by simp [passList], fun z hz => ?_, hcover fun D hD z hz => ?_⟩
    · simp only [passList, List.mem_singleton] at hz
      subst hz
      simp [(htop hq).1]
    · rw [hruns, hq] at hD
      simp only [frameBoxes, List.mem_filter, List.mem_singleton] at hD
      rw [hD.1] at hz
      simp only [points, List.mem_singleton] at hz
      simp [passList, hz]
  | some p =>
    rw [hq] at hcover
    obtain ⟨hpl, hdims, -⟩ := hpar p hq
    obtain ⟨hmem, hsorted⟩ := ih p hpl (hpb k hk p hq)
    refine ⟨hsorted, fun z hz => ?_, hcover fun D hD z hz => ?_⟩
    · rw [pass_length h hlen hpl ((hmem z).mp hz), hdims]
      simp
    · obtain ⟨-, -, -, hpass⟩ := runsIn_boxes h hlen hk D hD
      obtain ⟨_, hzp⟩ := hpass p hq
      exact (hmem z).mpr (hzp z hz)

/-- `passList` gives a loop's passes in lexicographic order, each at its global index. -/
theorem passList_spec {cx : Context} {index : ℕ} {table : Graph.Table} {base : Base}
    {b : Certificate.Body} {lcs : Array LoopClasses}
    (h : passClasses cx index table base b fixed cutBound = .ok lcs)
    (hlen : b.loops.length = table.loops.length) :
    ∀ k (hk : k < lcs.size),
      (∀ y, y ∈ passList lcs table.loops.length (some k) ↔ IsPass lcs[k] y) ∧
        (passList lcs table.loops.length (some k)).Pairwise (fun a b => lexLt a b = true) ∧
        ∀ i (hi : i < (passList lcs table.loops.length (some k)).length),
          lcs[k].global (passList lcs table.loops.length (some k))[i] = i := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hk
    obtain ⟨hsorted, -, hmemT⟩ := parent_list h hlen hk fun p hp hpk =>
      ⟨(ih p hpk hp).1, (ih p hpk hp).2.1⟩
    obtain ⟨hmem, hpw, -, -, hpos⟩ := loop_list h hlen hk (hsorted.filter (runsOn lcs[k])) hmemT
    rw [passList_eq h hlen hk]
    exact ⟨hmem, hpw, hpos⟩

/-- Loop's `rows` mark the frame of a pass of its parent scope
exactly where the loop runs on that pass, and never fail there. -/
theorem marks_runsOn {cx : Context} {index : ℕ} {table : Graph.Table} {base : Base}
    {b : Certificate.Body} {lcs : Array LoopClasses} (hcx : cx = Context.of cx.graph)
    (h : passClasses cx index table base b fixed cutBound = .ok lcs)
    (hlen : b.loops.length = table.loops.length) {k : ℕ} (hk : k < table.loops.length)
    (hkl : k < lcs.size) {z : List ℕ}
    (hz : z ∈ passList lcs table.loops.length lcs[k].parent) :
    Graph.marks cx.graph (passInside lcs z table.loops.length lcs[k].parent)
      table.loops[k].rows = some (runsOn lcs[k] z) := by
  have hruns_iff := runsOn_iff h hlen hkl z
  obtain ⟨-, -, -, -, hparK, hparT, -, hpar, hruns, hnone, -⟩ := loop_at h hlen hk hkl
  cases hq : lcs[k].parent with
  | none =>
    rw [hq] at hz
    simp only [passList, List.mem_singleton] at hz
    subst hz
    have hne := hnone [] (by rw [hq]; simp [frameBoxes])
    rw [hq] at hne
    simp only [passInside] at hne ⊢
    rw [runsOn, runs_has h hlen hkl, hruns, hq]
    cases hm : Graph.marks cx.graph [] table.loops[k].rows with
    | none => exact absurd hm hne
    | some v => cases v <;> simp [frameBoxes, holds, passInside, hm]
  | some p =>
    rw [hq] at hz
    obtain ⟨hpl, -⟩ := hpar p hq
    obtain ⟨C, hC, hm, hzC⟩ := ((passList_spec h hlen p hpl).1 z).mp hz
    have hcut := classes_cut h hlen hpl C hC
    have hkp : table.loops[k].parent = some (base.loops + p) := by
      rw [hq] at hparK
      obtain ⟨p', hp', hpp⟩ := Option.map_eq_some_iff.mp hparK.symm
      have := (hparT p' hp').1
      rw [hp']
      congr 1
      omega
    have hst := marks_stable hcx h hlen hpl (rows_marksOn cx (List.getElem_mem hk) hkp) hC hm hzC
      (first_mem hcut)
    have hCbox : C.box ∈ frameBoxes lcs (some p) := by
      simp only [frameBoxes, Array.getElem?_eq_getElem hpl, Option.map_some, Option.getD_some,
        List.mem_map, List.mem_filter]
      exact ⟨C, ⟨hC, hm⟩, rfl⟩
    have hne := hnone C.box (by rw [hq]; exact hCbox)
    rw [hq] at hne hruns
    rw [hst]
    cases hmk : Graph.marks cx.graph (passInside lcs (pointAt C.box (C.box.map fun _ => 0))
        table.loops.length (some p)) table.loops[k].rows with
    | none => exact absurd hmk hne
    | some v =>
      congr 1
      cases v with
      | true =>
        refine (hruns_iff.mpr ⟨C.box, ?_, hzC⟩).symm
        rw [hruns]
        exact List.mem_filter.mpr ⟨hCbox, by rw [hmk]; rfl⟩
      | false =>
        refine (Bool.eq_false_iff.mpr fun hrun => ?_).symm
        obtain ⟨D, hD, hzD⟩ := hruns_iff.mp hrun
        rw [hruns] at hD
        obtain ⟨hDf, hDm⟩ := List.mem_filter.mp hD
        obtain ⟨C', hC', -, rfl⟩ := frameBoxes_mem hpl D hDf
        rw [box_unique (classes_cut h hlen hpl C' hC') hcut hzD hzC, hmk] at hDm
        cases hDm

/-- Frame of a loop's pass: the frame of its parent's pass moved by the loop's
first row and its counter's passes, inside the loop at its global index. -/
theorem frame_snoc {cx : Context} {index : ℕ} {table : Graph.Table} {base : Base}
    {b : Certificate.Body} {lcs : Array LoopClasses}
    (h : passClasses cx index table base b fixed cutBound = .ok lcs)
    (hlen : b.loops.length = table.loops.length) {k : ℕ} (hk : k < lcs.size) {z : List ℕ}
    (hz : z ∈ passList lcs table.loops.length lcs[k].parent) (j : ℕ) :
    passFrame lcs table.loops.length (some k) (z ++ [j]) =
      ⟨(passFrame lcs table.loops.length lcs[k].parent z).row + lcs[k].start + j * lcs[k].block,
        (lcs[k].index, lcs[k].global (z ++ [j])) ::
          (passFrame lcs table.loops.length lcs[k].parent z).inside,
        lcs[k].parent.bind fun p => (lcs[p]?).map (·.global z)⟩ := by
  have hsize := (passClasses_at h hlen).1
  have hpb := passClasses_parents h hlen
  have hzl := (parent_list h hlen hk fun p hp _ =>
    ⟨(passList_spec h hlen p hp).1, (passList_spec h hlen p hp).2.1⟩).2.1 z hz
  obtain ⟨N, hN⟩ : ∃ N, table.loops.length = N + 1 := ⟨table.loops.length - 1, by omega⟩
  have hget : (z ++ [j]).getD (lcs[k].dims.length - 1) 0 = j := by
    rw [show lcs[k].dims.length - 1 = z.length by omega]
    simp
  have hrowk : passRow lcs (z ++ [j]) table.loops.length (some k) =
      lcs[k].start + j * lcs[k].block + passRow lcs (z ++ [j]) N lcs[k].parent := by
    rw [hN]
    simp only [passRow, Array.getElem?_eq_getElem hk]
    rw [hget]
  have hinsk : passInside lcs (z ++ [j]) table.loops.length (some k) =
      (lcs[k].index, lcs[k].global (z ++ [j])) :: passInside lcs (z ++ [j]) N lcs[k].parent := by
    rw [hN]
    simp only [passInside, Array.getElem?_eq_getElem hk]
  have hup : passRow lcs (z ++ [j]) N lcs[k].parent =
        passRow lcs z table.loops.length lcs[k].parent ∧
      passInside lcs (z ++ [j]) N lcs[k].parent =
        passInside lcs z table.loops.length lcs[k].parent ∧
      (lcs[k].parent.bind fun p => (lcs[p]?).map (·.global (z ++ [j]))) =
        lcs[k].parent.bind fun p => (lcs[p]?).map (·.global z) := by
    cases hq : lcs[k].parent with
    | none => simp [passRow, passInside]
    | some p =>
      have hpk := hpb k hk p hq
      have hpl : p < lcs.size := by omega
      rw [hq] at hz
      have hzp := pass_length h hlen hpl (((passList_spec h hlen p hpl).1 z).mp hz)
      have hall := encloses_dims h hlen hpl hzp N
      refine ⟨?_, ?_, ?_⟩
      · rw [passRow_append lcs [j] N p hall,
          passRow_fuel hpb z (F₁ := N) (F₂ := table.loops.length) (by omega) (by omega)]
      · rw [passInside_append lcs [j] N p hall, chain_fuel hpb (passInside lcs z)
          (fun lc r => (lc.index, lc.global z) :: r) [] (fun _ _ => by simp [passInside])
          (fun _ _ lc hlc => by simp [passInside, hlc]) (fun _ _ hlc => by simp [passInside, hlc])
          p N table.loops.length (by omega) (by omega)]
      · simp only [Option.bind_some, Array.getElem?_eq_getElem hpl, Option.map_some]
        rw [global_append lcs[p] (dims_pos h hlen hpl) (by omega) [j]]
  obtain ⟨hr, hi, hp⟩ := hup
  simp only [passFrame, Option.bind_some, Array.getElem?_eq_getElem hk]
  rw [hrowk, hinsk, hr, hi, hp, Iteration.mk.injEq]
  exact ⟨by omega, rfl, rfl⟩

/-- Unrolling of a loop: the runs on the parent frames
its `rows` mark, in order, numbered on from `run`. -/
theorem unroll_flat {g : Graph} {L : Graph.Loop} {l : Certificate.Loop} :
    ∀ {run : ℕ} {ps : List (Option ℕ × Iteration)} {is : List Iteration}
      {es : List (Option ℕ)}, unrollList g L l run ps = some (is, es) →
      is = ((ps.filter fun x => Graph.marks g x.2.inside L.rows == some true).mapIdx
        fun r x => runFrames L l (run + r) x.1 x.2).flatten
  | run, [], is, es, h => by
    simp only [unrollList, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp
  | run, (q, it) :: ps, is, es, h => by
    simp only [unrollList] at h
    cases hm : Graph.marks g it.inside L.rows with
    | none => rw [hm] at h; cases h
    | some v =>
      cases v with
      | false =>
        rw [hm] at h
        simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h
        obtain ⟨⟨is', es'⟩, hu, rfl, rfl⟩ := h
        rw [unroll_flat hu]
        simp [hm]
      | true =>
        rw [hm] at h
        simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h
        obtain ⟨⟨is', es'⟩, hu, rfl, rfl⟩ := h
        rw [unroll_flat hu]
        simp only [List.filter_cons, hm, beq_self_eq_true, ite_true, List.mapIdx_cons,
          List.flatten_cons, Nat.add_zero]
        congr 3
        funext r x
        rw [Nat.add_assoc, Nat.add_comm 1 r]

/-- Parent frames loop `k` reads from loop `p` it runs in, each with its
position, are the frames of the passes of `p`, each with its global index. -/
theorem parents_eq {cx : Context} {index : ℕ} {table : Graph.Table} {base : Base}
    {b : Certificate.Body} {lcs : Array LoopClasses}
    (h : passClasses cx index table base b fixed cutBound = .ok lcs)
    (hlen : b.loops.length = table.loops.length) {k : ℕ} (hk : k < lcs.size) {p : ℕ}
    (hq : lcs[k].parent = some p) (hp : p < lcs.size) :
    (((passList lcs table.loops.length (some p)).map
        (passFrame lcs table.loops.length (some p))).mapIdx fun q it => (some q, it)) =
      (passList lcs table.loops.length lcs[k].parent).map fun z =>
        (lcs[k].parent.bind fun p => (lcs[p]?).map (·.global z),
          passFrame lcs table.loops.length lcs[k].parent z) := by
  rw [hq]
  refine List.ext_getElem (by simp) fun i h₁ h₂ => ?_
  simp only [List.getElem_mapIdx, List.getElem_map, Option.bind_some,
    Array.getElem?_eq_getElem hp, Option.map_some]
  rw [(passList_spec h hlen p hp).2.2 i (by simpa using h₁)]

/-- Unrolling of loop `k` over the frames of its parent scope, each the frame of a pass
of it with its position: the frames of its passes in lexicographic order, and its exit in
each frame of its parent the last pass of its run there, `none` where it does not run. -/
theorem unroll_passes {cx : Context} {index : ℕ} {table : Graph.Table} {base : Base}
    {b : Certificate.Body} {lcs : Array LoopClasses} (hcx : cx = Context.of cx.graph)
    (h : passClasses cx index table base b fixed cutBound = .ok lcs)
    (hlen : b.loops.length = table.loops.length) {k : ℕ} (hkt : k < table.loops.length)
    (hk : k < lcs.size) :
    ∃ is es, unrollList cx.graph table.loops[k] (b.loops[k]'(hlen ▸ hkt)) 0
        ((passList lcs table.loops.length lcs[k].parent).map fun z =>
          (lcs[k].parent.bind fun p => (lcs[p]?).map (·.global z),
            passFrame lcs table.loops.length lcs[k].parent z)) = some (is, es) ∧
      is = (passList lcs table.loops.length (some k)).map
        (passFrame lcs table.loops.length (some k)) ∧
      es = (passList lcs table.loops.length lcs[k].parent).map fun z =>
        if runsOn lcs[k] z then some (lcs[k].global (z ++ [lcs[k].trip])) else none := by
  have hspec := passList_spec h hlen
  obtain ⟨hidx, htrip, hstart, hblock, -⟩ := loop_at h hlen hkt hk
  obtain ⟨hsorted, hzl, hmemT⟩ := parent_list h hlen hk fun p hp _ =>
    ⟨(hspec p hp).1, (hspec p hp).2.1⟩
  obtain ⟨-, -, hcount, hglob, -⟩ :=
    loop_list h hlen hk (hsorted.filter (runsOn lcs[k])) hmemT
  have hmarks : ∀ z ∈ passList lcs table.loops.length lcs[k].parent,
      (Graph.marks cx.graph (passFrame lcs table.loops.length lcs[k].parent z).inside
        table.loops[k].rows == some true) = runsOn lcs[k] z := fun z hz => by
    simp only [passFrame]
    rw [marks_runsOn hcx h hlen hkt hk hz]
    cases runsOn lcs[k] z <;> rfl
  obtain ⟨is, es, hu⟩ := unroll_some (g := cx.graph) (L := table.loops[k])
    (l := b.loops[k]'(hlen ▸ hkt)) 0 ((passList lcs table.loops.length lcs[k].parent).map
      fun z => (lcs[k].parent.bind fun p => (lcs[p]?).map (·.global z),
        passFrame lcs table.loops.length lcs[k].parent z)) fun x hx => by
      obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hx
      show Graph.marks cx.graph (passInside lcs z table.loops.length lcs[k].parent)
        table.loops[k].rows ≠ none
      rw [marks_runsOn hcx h hlen hkt hk hz]
      exact Option.some_ne_none _
  refine ⟨is, es, hu, ?_, ?_⟩
  · rw [unroll_flat hu, List.filter_map]
    simp only [Function.comp_def]
    rw [List.filter_congr hmarks, passList_eq h hlen hk, List.map_flatMap, List.flatMap_def]
    congr 1
    refine List.ext_getElem (by simp) fun r h₁ h₂ => ?_
    have hr : r < ((passList lcs table.loops.length lcs[k].parent).filter
        (runsOn lcs[k])).length := by simpa using h₂
    have hzr := (List.mem_filter.mp (List.getElem_mem hr)).1
    rw [List.getElem_mapIdx, List.getElem_map, List.getElem_map]
    simp only [runFrames, runPasses, List.map_map, Nat.zero_add]
    rw [← htrip]
    refine List.map_congr_left fun j _ => ?_
    rw [Function.comp_apply, frame_snoc h hlen hk hzr j, hglob r hr j, hstart, hblock, hidx]
  · obtain ⟨hesl, hesat⟩ := unroll_at hu
    refine List.ext_getElem (by rw [hesl]; simp) fun i h₁ h₂ => ?_
    have hiT : i < (passList lcs table.loops.length lcs[k].parent).length := by simpa using h₂
    have hzi := List.getElem_mem hiT
    rw [List.getElem_map]
    rcases hesat i (by simpa using h₂) with ⟨hm, he, -⟩ | ⟨hm, he⟩
    · have hrun : runsOn lcs[k] (passList lcs table.loops.length lcs[k].parent)[i] = true := by
        rw [← hmarks _ hzi]
        simp only [List.getElem_map] at hm
        rw [hm]
        rfl
      rw [List.getElem?_eq_getElem h₁] at he
      rw [Option.some.inj he, ite_eq_left hrun]
      have hzT := List.mem_filter.mpr ⟨hzi, hrun⟩
      rw [global_snoc h hlen hk (hzl _ hzi), hcount _ hzT, ← htrip]
      congr 3
      unfold runsBefore
      rw [Nat.zero_add, ← List.map_take, List.filter_map, List.length_map]
      simp only [Function.comp_def]
      rw [List.filter_congr fun x hx => hmarks x (List.mem_of_mem_take hx),
        ← filter_before hsorted i hiT, List.filter_filter, List.filter_filter]
      exact congrArg List.length (List.filter_congr fun x _ => Bool.and_comm _ _)
    · have hrun : runsOn lcs[k] (passList lcs table.loops.length lcs[k].parent)[i] = false := by
        rw [← hmarks _ hzi]
        simp only [List.getElem_map] at hm
        rw [hm]
        rfl
      rw [List.getElem?_eq_getElem h₁] at he
      rw [Option.some.inj he, ite_eq_right (by rw [hrun]; exact Bool.false_ne_true)]

/-- Frames `iterations` gives loop `k` are its passes in lexicographic order, and its exit
in each frame of its parent the last pass of its run there, `none` where it does not run. -/
theorem frames_passes {cx : Context} {index : ℕ} {table : Graph.Table} {base : Base}
    {b : Certificate.Body} {lcs : Array LoopClasses} {frames : Frames}
    (hcx : cx = Context.of cx.graph) (hf : iterations cx index table base b = .ok frames)
    (h : passClasses cx index table base b fixed cutBound = .ok lcs)
    (hlen : b.loops.length = table.loops.length) :
    ∀ k (hk : k < lcs.size),
      frames.its[k]! = ((passList lcs table.loops.length (some k)).map
          (passFrame lcs table.loops.length (some k))).toArray ∧
        frames.exits[k]! = ((passList lcs table.loops.length lcs[k].parent).map fun z =>
          if runsOn lcs[k] z then some (lcs[k].global (z ++ [lcs[k].trip])) else none).toArray := by
  have hsize := (passClasses_at h hlen).1
  obtain ⟨-, -, hfr⟩ := iterations_frames hf hlen
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hk
    have hkt : k < table.loops.length := by omega
    obtain ⟨parents, is, es, hnone, hsome, hu, his, hes⟩ := hfr k hkt
    obtain ⟨-, -, -, -, hparK, -⟩ := loop_at h hlen hkt hk
    have hparents : parents = (passList lcs table.loops.length lcs[k].parent).map fun z =>
        (lcs[k].parent.bind fun p => (lcs[p]?).map (·.global z),
          passFrame lcs table.loops.length lcs[k].parent z) := by
      cases hq : lcs[k].parent with
      | none =>
        rw [hq] at hparK
        rw [hnone (Option.map_eq_none_iff.mp hparK.symm)]
        simp [passList, passFrame, passRow, passInside, Iteration.top]
      | some p =>
        rw [hq] at hparK
        obtain ⟨p', hp', hpp⟩ := Option.map_eq_some_iff.mp hparK.symm
        obtain ⟨-, hlt, hps⟩ := hsome p' hp'
        subst hpp
        have hpl : p' - base.loops < lcs.size := by omega
        rw [hps, (ih _ hlt hpl).1, List.toList_toArray]
        have hpe := parents_eq h hlen hk hq hpl
        rw [hq] at hpe
        exact hpe
    subst hparents
    obtain ⟨is', es', hu', his', hes'⟩ := unroll_passes hcx h hlen hkt hk
    have heq := Prod.mk.inj (Option.some.inj (hu.symm.trans hu'))
    rw [his, hes, heq.1, heq.2, his', hes']
    exact ⟨rfl, rfl⟩

/-- `iterations` accepts where `passClasses` does, each loop's
frames the frames of its passes in lexicographic order. -/
theorem iterations_classes {cx : Context} {index : ℕ} {table : Graph.Table} {base : Base}
    {b : Certificate.Body} {lcs : Array LoopClasses} (hcx : cx = Context.of cx.graph)
    (h : passClasses cx index table base b fixed cutBound = .ok lcs)
    (hlen : b.loops.length = table.loops.length) :
    ∃ frames, iterations cx index table base b = .ok frames := by
  have hsize := (passClasses_at h hlen).1
  have hz : (table.loops.zip b.loops).length = table.loops.length := by simp [hlen]
  unfold iterations
  refine (foldlM_ok (fun i (f : Frames) => f.its.size = i ∧
      ∀ j (hj : j < i) (hjl : j < lcs.size), f.its[j]! = ((passList lcs table.loops.length
        (some j)).map (passFrame lcs table.loops.length (some j))).toArray)
    (l := table.loops.zip b.loops) 0 (init := (⟨#[], #[]⟩ : Frames))
    ⟨rfl, fun j hj => absurd hj (Nat.not_lt_zero j)⟩
    fun i hi f hf => ?_).imp fun _ h => h.1
  obtain ⟨hfs, hfc⟩ := hf
  simp only [Nat.zero_add] at hfs hfc ⊢
  have hit : i < table.loops.length := by omega
  have hik : i < lcs.size := by omega
  obtain ⟨-, -, -, -, hparK, hparT, -⟩ := loop_at h hlen hit hik
  obtain ⟨is, es, hu, his, -⟩ := unroll_passes hcx h hlen hit hik
  refine ⟨⟨f.its.push is.toArray, f.exits.push es.toArray⟩, ?_, by simp [hfs],
    fun j hj hjl => ?_⟩
  · simp only [List.getElem_zip]
    cases hq : table.loops[i].parent with
    | none =>
      have hk : lcs[i].parent = none := by rw [hparK, hq]; rfl
      rw [hk] at hu
      simp only [passList, passFrame, passRow, passInside, List.map_cons, List.map_nil,
        Option.bind_none] at hu
      simp only [pure, Except.pure, bind, Except.bind]
      rw [← Array.forIn_toList, show (#[(none, Iteration.top)] : Array _).toList =
        [(none, ⟨0, [], none⟩)] from rfl]
      rw [forIn_unroll (by intro q it iters exits run hm; simp only [hm])
        (by intro q it iters exits run hm; simp only [hm]; rw [forIn_push]; simp [runFrames])
        _ #[] #[] 0 is es (by simp) hu]
      simp
    | some p =>
      obtain ⟨hle, hlt⟩ := hparT p hq
      have hk : lcs[i].parent = some (p - base.loops) := by rw [hparK, hq]; rfl
      have hpl : p - base.loops < lcs.size := by omega
      have hits : f.its[p - base.loops]? = some f.its[p - base.loops] :=
        Array.getElem?_eq_getElem (by omega)
      have hcont := hfc (p - base.loops) hlt hpl
      simp only [getElem!_def, hits] at hcont
      simp only [pure, Except.pure, bind, Except.bind, hits, hle, ite_true]
      rw [← Array.forIn_toList, Array.toList_mapIdx, hcont, List.toList_toArray,
        parents_eq h hlen hik hk hpl]
      rw [forIn_unroll (by intro q it iters exits run hm; simp only [hm])
        (by intro q it iters exits run hm; simp only [hm]; rw [forIn_push]; simp [runFrames])
        _ #[] #[] 0 is es (by simp) hu]
      simp
  · by_cases hji : j < i
    · rw [← hfc j hji hjl]
      simp [getElem!_def, Array.getElem?_push, hfs, Nat.ne_of_lt hji]
    · obtain rfl : j = i := by omega
      subst hfs
      simp [his]

/-- Innermost loop a pass of loop `k` stands in is `k`, at the pass's global index. -/
theorem passInside_head {lcs : Array LoopClasses} {k : ℕ} (hk : k < lcs.size) (x : List ℕ)
    {N : ℕ} (hN : 0 < N) :
    (passInside lcs x N (some k)).head? = some (lcs[k].index, lcs[k].global x) := by
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  simp [passInside, Array.getElem?_eq_getElem hk]

/-- Frames `iterations` gives a loop are the frames of points of its pass classes. -/
theorem frame_class {cx : Context} {index : ℕ} {table : Graph.Table} {base : Base}
    {b : Certificate.Body} {lcs : Array LoopClasses} {frames : Frames}
    (hcx : cx = Context.of cx.graph) (hf : iterations cx index table base b = .ok frames)
    (h : passClasses cx index table base b fixed cutBound = .ok lcs)
    (hlen : b.loops.length = table.loops.length) {l q : ℕ} {it : Iteration}
    (hit : frames.at (some l) q = some it) :
    l < lcs.size ∧ ∃ D ∈ frameBoxes lcs (some l), ∃ y ∈ points D,
      (passList lcs table.loops.length (some l))[q]? = some y ∧
        it = passFrame lcs table.loops.length (some l) y := by
  have hsize := (passClasses_at h hlen).1
  have hfs := (iterations_frames hf hlen).1
  simp only [Frames.at] at hit
  obtain ⟨its, hits, hq⟩ := Option.bind_eq_some_iff.mp hit
  have hl : l < lcs.size := by
    have := (Array.getElem?_eq_some_iff.mp hits).1
    omega
  have hits' := (frames_passes hcx hf h hlen l hl).1
  rw [getElem!_def, hits] at hits'
  simp only at hits'
  subst hits'
  rw [List.getElem?_toArray, List.getElem?_map] at hq
  obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.mp hq
  obtain ⟨C, hC, hm, hyC⟩ := ((passList_spec h hlen l hl).1 y).mp (List.mem_of_getElem? hy)
  refine ⟨hl, C.box, ?_, y, hyC, hy, rfl⟩
  simp only [frameBoxes, Array.getElem?_eq_getElem hl, Option.map_some, Option.getD_some]
  exact List.mem_map.mpr ⟨C, List.mem_filter.mpr ⟨hC, hm⟩, rfl⟩

/-- Where `passClasses` accepts, `iterations` builds the frames `Env.frames`
reads off the classes, and every fact proved about the unrolling holds of them. -/
theorem iterations_eq {env : Env} (hcx : env.cx = Context.of env.cx.graph)
    (h : passClasses env.cx env.index env.table env.base env.body fixed cutBound = .ok env.lcs)
    (hlen : env.body.loops.length = env.table.loops.length) :
    iterations env.cx env.index env.table env.base env.body = .ok env.frames := by
  obtain ⟨f, hf⟩ := iterations_classes hcx h hlen
  have hsize := (passClasses_at h hlen).1
  obtain ⟨hits, hexs, -⟩ := iterations_frames hf hlen
  have hfp := frames_passes hcx hf h hlen
  rw [hf]
  congr 1
  cases f with
  | mk its exits =>
  simp only at hits hexs hfp
  simp only [Env.frames, Frames.mk.injEq]
  constructor
  · apply Array.ext (by simp [hits, hsize])
    intro k hk _
    have := (hfp k (by omega)).1
    rw [getElem!_def, Array.getElem?_eq_getElem hk] at this
    simp [this]
  · apply Array.ext (by simp [hexs, hsize])
    intro k hk _
    have := (hfp k (by omega)).2
    rw [getElem!_def, Array.getElem?_eq_getElem hk] at this
    simp [this]

/-- Frame `q` of scope `owner` is the frame of the pass
`passList` lists there, `none` past the scope's passes. -/
theorem at_eq {env : Env} (owner : Option ℕ) (q : ℕ) :
    env.frames.at owner q = ((passList env.lcs env.table.loops.length owner)[q]?).map
      (passFrame env.lcs env.table.loops.length owner) := by
  cases owner with
  | none =>
    cases q with
    | zero => simp [Frames.at, passList, passFrame, passRow, passInside, Iteration.top]
    | succ q => simp [Frames.at, passList]
  | some p =>
    by_cases hp : p < env.lcs.size
    · simp [Env.frames, Frames.at, hp]
    · cases hfuel : env.table.loops.length with
      | zero => simp [Env.frames, Frames.at, passList, hfuel, Array.getElem?_eq_none_iff.mpr
          (show env.lcs.size ≤ p by omega)]
      | succ f => simp [Env.frames, Frames.at, passList, hfuel, Array.getElem?_eq_none_iff.mpr
          (show env.lcs.size ≤ p by omega)]

/-- Count of the frames of scope `owner` is the count of the passes `passList` lists there. -/
theorem size_eq {env : Env} (owner : Option ℕ) :
    env.frames.size owner = (passList env.lcs env.table.loops.length owner).length := by
  cases owner with
  | none => simp [Frames.size, passList]
  | some p =>
    by_cases hp : p < env.lcs.size
    · simp [Env.frames, Frames.size, hp]
    · cases hfuel : env.table.loops.length with
      | zero => simp [Env.frames, Frames.size, passList, hfuel, Array.getElem?_eq_none_iff.mpr
          (show env.lcs.size ≤ p by omega)]
      | succ f => simp [Env.frames, Frames.size, passList, hfuel, Array.getElem?_eq_none_iff.mpr
          (show env.lcs.size ≤ p by omega)]

/-- Frame `p` of a loop is its iteration `p` as G's run counts them. -/
theorem at_index {cx : Context} {index : ℕ} {table : Graph.Table} {base : Base}
    {b : Certificate.Body} {frames : Frames} (hi : iterations cx index table base b = .ok frames)
    (hlen : b.loops.length = table.loops.length) {e p : ℕ} {it : Iteration}
    (hit : frames.at (some e) p = some it) : it.index = p := by
  obtain ⟨hits, -, hall⟩ := iterations_frames hi hlen
  have he : e < table.loops.length := by
    rw [← hits]
    simp only [Frames.at] at hit
    cases hfe : frames.its[e]? with
    | none => rw [hfe] at hit; cases hit
    | some _ => exact (Array.getElem?_eq_some_iff.mp hfe).1
  obtain ⟨parents, is, es, -, -, hun, his, -⟩ := hall e he
  have hat : frames.at (some e) p = is[p]? := by
    simp only [Frames.at]
    rw [Array.getElem?_eq_getElem (by omega), Option.bind_some,
      ← getElem!_pos frames.its e (by omega), his, List.getElem?_toArray]
  rw [hat] at hit
  obtain ⟨hhead, -⟩ := unroll_next hun p it hit
  simp only [Iteration.index, hhead, Option.map_some, Option.getD_some, Nat.zero_mul,
    Nat.zero_add]

/-- Where `Env.pointOf` accepts, it gives the pass `passList` lists
at that global index of the loop, `none` past the loop's passes. -/
theorem pointOf_at {env : Env}
    (h : passClasses env.cx env.index env.table env.base env.body fixed cutBound = .ok env.lcs)
    (hlen : env.body.loops.length = env.table.loops.length) {l g : ℕ} {o : Option (List ℕ)}
    (ho : env.pointOf l g = .ok o) :
    o = (passList env.lcs env.table.loops.length (some l))[g]? := by
  have hsize := (passClasses_at h hlen).1
  unfold Env.pointOf at ho
  by_cases hl : l < env.lcs.size
  · rw [Array.getElem?_eq_getElem hl] at ho
    obtain ⟨hmem, -, hidx⟩ := passList_spec h hlen l hl
    by_cases ht : env.lcs[l].total ≤ g
    · simp only [ht, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at ho
      subst ho
      refine (List.getElem?_eq_none_iff.mpr ?_).symm
      by_contra hg
      have hgl : g < (passList env.lcs env.table.loops.length (some l)).length := by omega
      have hpass := (hmem _).mp (List.getElem_mem hgl)
      have := (global_mono h hlen hl hpass hpass).2
      rw [hidx g hgl] at this
      omega
    · simp only [ht, ↓reduceIte] at ho
      cases hr : env.lcs[l].runs.select (g / (env.lcs[l].trip + 1)) with
      | none => simp [hr, throw, throwThe, MonadExceptOf.throw] at ho
      | some p =>
        simp only [hr, pure, Except.pure, Except.ok.injEq] at ho
        subst ho
        obtain ⟨hpass, hglob⟩ := rank_pass h hlen hl hr
        obtain ⟨i, hi, hpi⟩ := List.getElem_of_mem ((hmem _).mpr hpass)
        obtain rfl : i = g := by rw [← hidx i hi, hpi, hglob]
        rw [List.getElem?_eq_getElem hi, hpi]
  · rw [Array.getElem?_eq_none_iff.mpr (by omega)] at ho
    simp only [pure, Except.pure, Except.ok.injEq] at ho
    subst ho
    cases hfuel : env.table.loops.length with
    | zero => simp [passList]
    | succ f => simp [passList, Array.getElem?_eq_none_iff.mpr (show env.lcs.size ≤ l by omega)]

/-- Where `Env.frameOf` accepts, it gives the loop's frame
at that global index, `none` past the loop's passes. -/
theorem frameOf_at {env : Env}
    (h : passClasses env.cx env.index env.table env.base env.body fixed cutBound = .ok env.lcs)
    (hlen : env.body.loops.length = env.table.loops.length) {l g : ℕ} {o : Option Iteration}
    (ho : env.frameOf l g = .ok o) : o = env.frames.at (some l) g := by
  unfold Env.frameOf at ho
  obtain ⟨z, hz, ho⟩ := bind_ok.mp ho
  simp only [pure, Except.pure, Except.ok.injEq] at ho
  subst ho
  rw [pointOf_at h hlen hz, at_eq]

/-- Exit of the run of loop `c` in frame `q` of its parent's scope is
the last pass of that run, `none` where the loop does not run there. -/
theorem exitAt_eq {env : Env} {c : ℕ} (hc : c < env.lcs.size) (q : ℕ) :
    env.frames.exitAt c q =
      ((passList env.lcs env.table.loops.length env.lcs[c].parent)[q]?).bind fun z =>
        if runsOn env.lcs[c] z then some (env.lcs[c].global (z ++ [env.lcs[c].trip]))
        else none := by
  simp only [Env.frames, Frames.exitAt, Array.getElem?_map, Array.getElem?_eq_getElem hc,
    Option.map_some, Option.bind_some, List.getElem?_toArray, List.getElem?_map]
  cases (passList env.lcs env.table.loops.length env.lcs[c].parent)[q]? with
  | none => rfl
  | some z => simp only [Option.map_some, Option.join_some, Option.bind_some]

/-- Where `Env.exitOf` accepts, it gives the exit of
the loop's run in that frame of its parent's scope. -/
theorem exitOf_at {env : Env}
    (h : passClasses env.cx env.index env.table env.base env.body fixed cutBound = .ok env.lcs)
    (hlen : env.body.loops.length = env.table.loops.length) {c q : ℕ} {o : Option ℕ}
    (ho : env.exitOf c q = .ok o) : o = env.frames.exitAt c q := by
  unfold Env.exitOf at ho
  by_cases hc : c < env.lcs.size
  · rw [Array.getElem?_eq_getElem hc] at ho
    simp only at ho
    rw [exitAt_eq hc q]
    cases hp : env.lcs[c].parent with
    | none =>
      rw [hp] at ho
      simp only [pure, Except.pure, bind, Except.bind, Except.ok.injEq] at ho
      subst ho
      cases q <;> simp [passList]
    | some p =>
      rw [hp] at ho
      obtain ⟨z, hz, ho⟩ := bind_ok.mp ho
      simp only [pure, Except.pure, Except.ok.injEq] at ho
      subst ho
      rw [pointOf_at h hlen hz]
  · rw [Array.getElem?_eq_none_iff.mpr (by omega)] at ho
    simp only [pure, Except.pure, Except.ok.injEq] at ho
    subst ho
    simp [Env.frames, Frames.exitAt,
      Array.getElem?_eq_none_iff.mpr (show env.lcs.size ≤ c by omega)]

/-- Where `Env.scopeFrame` accepts, it gives the scope's frame at that index. -/
theorem scopeFrame_at {env : Env}
    (h : passClasses env.cx env.index env.table env.base env.body fixed cutBound = .ok env.lcs)
    (hlen : env.body.loops.length = env.table.loops.length) {scope : Option ℕ} {p : ℕ}
    {o : Option Iteration} (ho : env.scopeFrame scope p = .ok o) : o = env.frames.at scope p := by
  match scope, p with
  | none, 0 =>
    simp only [Env.scopeFrame, pure, Except.pure, Except.ok.injEq] at ho
    rw [← ho]
    rfl
  | none, _ + 1 =>
    simp only [Env.scopeFrame, pure, Except.pure, Except.ok.injEq] at ho
    rw [← ho]
    rfl
  | some l, p => exact frameOf_at h hlen ho

/-- Counter of the frame of a pass is its last coordinate:
0 on its run's first pass, its loop's `trip` on its exit. -/
theorem pass_counter {cx : Context} {index : ℕ} {table : Graph.Table} {base : Base}
    {b : Certificate.Body} {lcs : Array LoopClasses}
    (h : passClasses cx index table base b fixed cutBound = .ok lcs)
    (hlen : b.loops.length = table.loops.length) {l : ℕ} (hl : l < lcs.size)
    (hlt : l < table.loops.length) {D : List Progression} (hD : D ∈ frameBoxes lcs (some l))
    {y : List ℕ} (hy : y ∈ points D) :
    (passFrame lcs table.loops.length (some l) y).counter table.loops[l] =
      y.getD (D.length - 1) 0 := by
  obtain ⟨C, hC, hm, rfl⟩ := frameBoxes_mem hl D hD
  have hpass : IsPass lcs[l] y := ⟨C, hC, hm, hy⟩
  have hlenD := length_of_cutBox (classes_cut h hlen hl C hC)
  have hyl := pass_length h hlen hl hpass
  obtain ⟨-, htrip, -⟩ := loop_at h hlen hlt hl
  obtain ⟨E, -, w, -, j, hj, rfl⟩ := (pass_iff h hlen hl _).mp hpass
  rw [List.length_append, List.length_singleton] at hyl
  simp only [Iteration.counter, Iteration.index, passFrame,
    passInside_head hl _ (show 0 < table.loops.length by omega), Option.map_some,
    Option.getD_some]
  rw [global_snoc h hlen hl hyl, ← htrip, Nat.add_comm, Nat.add_mul_mod_self_right,
    Nat.mod_eq_of_lt hj,
    hlenD, ← hyl]
  simp

/-- Whether a pass is its run's first, and whether it comes before
its run's exit, takes one value on each pass class of its loop. -/
theorem ends_stable {cx : Context} {index : ℕ} {table : Graph.Table} {base : Base}
    {b : Certificate.Body} {lcs : Array LoopClasses}
    (h : passClasses cx index table base b fixed cutBound = .ok lcs)
    (hlen : b.loops.length = table.loops.length) {l : ℕ} (hl : l < lcs.size)
    {D : List Progression} (hD : D ∈ frameBoxes lcs (some l)) {y y' : List ℕ}
    (hy : y ∈ points D) (hy' : y' ∈ points D) :
    (y.getD (D.length - 1) 0 = 0 ↔ y'.getD (D.length - 1) 0 = 0) ∧
      (y.getD (D.length - 1) 0 < lcs[l].trip ↔ y'.getD (D.length - 1) 0 < lcs[l].trip) := by
  have hsize := (passClasses_at h hlen).1
  obtain ⟨C, hC, -, rfl⟩ := frameBoxes_mem hl D hD
  have hB := classes_cut h hlen hl C hC
  obtain ⟨-, -, -, -, -, -, -, -, -, -, ⟨_, _, hreads, -⟩, -⟩ :=
    loop_at h hlen (by omega) hl
  have hends : endsRead lcs[l] ∈ lcs[l].reads := by
    rw [hreads]
    exact List.mem_append_right _ (List.mem_append_left _ List.mem_cons_self)
  have hside := (cutBox_value hB hy hy' hends (by simp [endsRead])).1
  simp only [endsRead, BoxRead.eval, Nat.zero_add, sum_unit] at hside
  rw [length_of_cutBox hB]
  have h1 := hside 1 (mem_rising.mpr (by simp))
  have h2 := hside lcs[l].trip (mem_rising.mpr (by simp))
  constructor <;> omega

end Frames

end Heka.Sound
