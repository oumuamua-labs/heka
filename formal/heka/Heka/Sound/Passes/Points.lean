-- SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
-- SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
-- SPDX-License-Identifier: MIT OR Apache-2.0

module

public import Heka.Sound.Passes.Accepted

/-!
# Passes among the points of a box

Matching a loop's passes to the frames `iterations` builds, in order (`frames_passes`), needs
the passes found among the points of the cut's boxes and their global indices in order. Each
loop's cut splits the points of its counters into boxes, and a point is one of the loop's
passes only where the loop runs on the parent pass it extends. Two boxes of a cut that share
a point are one box (`box_unique`), and every box holds its first point (`first_mem`). A loop's
passes are the points of the boxes of its parent it runs in, each followed by a counter of its
run (`pass_iff`), and G's global index grows with the pass in lexicographic order (`global_mono`).
-/

@[expose] public section

namespace Heka.Sound

open Statement Hekate Heka.Check

variable {fixed : List FixedRead}
variable {cutBound : ℕ}

section Structure

/-- Point of box `Q :: B` is a value of `Q` followed by a point of `B`. -/
theorem mem_points_cons {Q : Progression} {B : List Progression} {x : List ℕ} :
    x ∈ points (Q :: B) ↔
      ∃ v ∈ List.range' Q.first Q.count Q.step, ∃ x' ∈ points B, x = v :: x' := by
  simp only [points, List.mem_flatMap, List.mem_map]
  constructor
  · rintro ⟨v, hv, x', hx', rfl⟩
    exact ⟨v, hv, x', hx', rfl⟩
  · rintro ⟨v, hv, x', hx', rfl⟩
    exact ⟨v, hv, x', hx', rfl⟩

/-- Points of two boxes joined are a point of the joined box. -/
theorem append_mem_points : ∀ {A B : List Progression} {a b : List ℕ}, a ∈ points A →
    b ∈ points B → a ++ b ∈ points (A ++ B)
  | [], _, a, _, ha, hb => by
    simp only [points, List.mem_singleton] at ha
    subst ha
    exact hb
  | _ :: _, _, _, _, ha, hb => by
    obtain ⟨v, hv, a', ha', rfl⟩ := mem_points_cons.mp ha
    exact mem_points_cons.mpr ⟨v, hv, a' ++ _, append_mem_points ha' hb, rfl⟩

/-- Point `vs` lies in the box of one-value progressions at its coordinates. -/
theorem singles_mem_points (vs : List ℕ) :
    vs ∈ points (vs.map fun v => (⟨v, 1, 1⟩ : Progression)) := by
  induction vs with
  | nil => simp [points]
  | cons v vs ih => exact mem_points_cons.mpr ⟨v, by simp, vs, ih, rfl⟩

/-- Index points of a box are distinct. -/
theorem nodup_ipoints : ∀ ns : List ℕ, (ipoints ns).Nodup
  | [] => by simp [ipoints]
  | n :: ns => by
    simp only [ipoints]
    rw [List.nodup_flatMap]
    refine ⟨fun i _ => (nodup_ipoints ns).map fun a b h => List.cons_injective h, ?_⟩
    refine List.Pairwise.imp (fun {i j} hij => ?_) (List.nodup_range (n := n))
    intro x hx hy
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx
    obtain ⟨_, _, h⟩ := List.mem_map.mp hy
    exact hij (List.cons.inj h).1.symm

/-- Two boxes of one cut that share a point are one box. -/
theorem box_unique {ns : List ℕ} {reads : List BoxRead} {B₁ B₂ : List Progression}
    (h₁ : B₁ ∈ cutBox ns reads) (h₂ : B₂ ∈ cutBox ns reads) {x : List ℕ}
    (hx₁ : x ∈ points B₁) (hx₂ : x ∈ points B₂) : B₁ = B₂ := by
  have hnd := (cutBox_perm ns reads).nodup_iff.mpr (nodup_ipoints ns)
  rw [List.nodup_flatMap] at hnd
  by_contra hne
  have : Std.Symm fun B₁ B₂ : List Progression => (points B₁).Disjoint (points B₂) :=
    ⟨fun _ _ h => List.Disjoint.symm h⟩
  exact hnd.2.forall h₁ h₂ hne hx₁ hx₂

/-- Box whose progressions all step forward holds exactly its points (`holds`). -/
theorem holds_iff : ∀ {D : List Progression} {x : List ℕ}, (∀ Q ∈ D, 0 < Q.step) →
    (holds D x = true ↔ x ∈ points D)
  | [], [], _ => by simp [holds, points]
  | [], _ :: _, _ => by simp [holds, points]
  | _ :: _, [], _ => by simp [holds, mem_points_cons]
  | Q :: D, v :: x, hs => by
    have ih := holds_iff (D := D) (x := x) (fun Q' hQ' => hs Q' (List.mem_cons_of_mem _ hQ'))
    have hc := contains_iff (Q := Q) (hs Q List.mem_cons_self) (v := v)
    simp only [holds, List.length_cons, List.zip_cons_cons, List.all_cons, Bool.and_eq_true,
      beq_iff_eq, Nat.add_right_cancel_iff] at ih ⊢
    rw [mem_points_cons]
    constructor
    · rintro ⟨hl, hv, hall⟩
      obtain ⟨t, ht, rfl⟩ := hc.mp hv
      exact ⟨_, List.mem_range'.mpr ⟨t, ht, by ring⟩, x, ih.mp ⟨hl, hall⟩, rfl⟩
    · rintro ⟨w, hw, x', hx', heq⟩
      obtain ⟨rfl, rfl⟩ := List.cons.inj heq
      obtain ⟨t, ht, rfl⟩ := List.mem_range'.mp hw
      have := ih.mpr hx'
      exact ⟨this.1, hc.mpr ⟨t, ht, by ring⟩, this.2⟩

/-- `boxInter` holds exactly the points boxes `B` and `D` share. -/
theorem mem_boxInter : ∀ {B D : List Progression} {x : List ℕ},
    (∃ I, boxInter B D = some I ∧ x ∈ points I) ↔ x ∈ points B ∧ x ∈ points D
  | [], [], x => by simp [boxInter]
  | [], _ :: _, x => by
    simp only [boxInter, reduceCtorEq, false_and, exists_false, false_iff, not_and]
    intro h h'
    obtain ⟨_, _, _, _, rfl⟩ := mem_points_cons.mp h'
    simp [points] at h
  | _ :: _, [], x => by
    simp only [boxInter, reduceCtorEq, false_and, exists_false, false_iff, not_and]
    intro h
    obtain ⟨_, _, _, _, rfl⟩ := mem_points_cons.mp h
    simp [points]
  | Q :: B, R :: D, x => by
    simp only [boxInter, Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff,
      Option.some.injEq]
    constructor
    · rintro ⟨J, ⟨I, hI, J', hJ', rfl⟩, hx⟩
      obtain ⟨v, hv, y, hy, rfl⟩ := mem_points_cons.mp hx
      obtain ⟨hvQ, hvR⟩ := mem_inter.mp ⟨I, hI, hv⟩
      obtain ⟨hyB, hyD⟩ := (mem_boxInter (B := B) (D := D)).mp ⟨J', hJ', hy⟩
      exact ⟨mem_points_cons.mpr ⟨v, hvQ, y, hyB, rfl⟩, mem_points_cons.mpr ⟨v, hvR, y, hyD, rfl⟩⟩
    · rintro ⟨hxB, hxD⟩
      obtain ⟨v, hvQ, y, hyB, rfl⟩ := mem_points_cons.mp hxB
      obtain ⟨v', hvR, y', hyD, heq⟩ := mem_points_cons.mp hxD
      obtain ⟨rfl, rfl⟩ := List.cons.inj heq
      obtain ⟨I, hI, hv⟩ := mem_inter.mpr ⟨hvQ, hvR⟩
      obtain ⟨J, hJ, hy⟩ := (mem_boxInter (B := B) (D := D)).mpr ⟨hyB, hyD⟩
      exact ⟨I :: J, ⟨I, hI, J, hJ, rfl⟩, mem_points_cons.mpr ⟨v, hv, y, hy, rfl⟩⟩

/-- Points of box `B` are points of box `C` where each
progression of `B` lies within `C`'s (`Within`). -/
theorem within_points : ∀ {B C : List Progression}, List.Forall₂ Within B C →
    ∀ x ∈ points B, x ∈ points C
  | [], [], _, x, hx => hx
  | [], _ :: _, h, _, _ => by cases h
  | _ :: _, [], h, _, _ => by cases h
  | _ :: _, _ :: _, h, x, hx => by
    obtain ⟨hw, h'⟩ := List.forall₂_cons.mp h
    obtain ⟨v, hv, x', hx', rfl⟩ := mem_points_cons.mp hx
    exact mem_points_cons.mpr ⟨v, hw v hv, x', within_points h' x' hx', rfl⟩

/-- First `n` coordinates of a point of a box are a point of the box's first `n` progressions. -/
theorem take_points : ∀ (n : ℕ) {B : List Progression} {x : List ℕ}, x ∈ points B →
    x.take n ∈ points (B.take n)
  | 0, _, _, _ => by simp [points]
  | _ + 1, [], x, hx => by
    simp only [points, List.mem_singleton] at hx
    subst hx
    simp [points]
  | n + 1, _ :: _, _, hx => by
    obtain ⟨v, hv, x', hx', rfl⟩ := mem_points_cons.mp hx
    simp only [List.take_succ_cons]
    exact mem_points_cons.mpr ⟨v, hv, _, take_points n hx', rfl⟩

/-- No point comes before itself in lexicographic order. -/
theorem lexLt_irrefl : ∀ x : List ℕ, lexLt x x = false
  | [] => rfl
  | _ :: x => by simp [lexLt, lexLt_irrefl x]

/-- Lexicographic order on points is transitive. -/
theorem lexLt_trans : ∀ {x y z : List ℕ}, lexLt x y = true → lexLt y z = true → lexLt x z = true
  | _ :: _, _ :: _, _ :: _, h₁, h₂ => by
    simp only [lexLt, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, beq_iff_eq]
      at h₁ h₂ ⊢
    rcases h₁ with h₁ | ⟨rfl, h₁⟩ <;> rcases h₂ with h₂ | ⟨rfl, h₂⟩
    · exact .inl (by omega)
    · exact .inl h₁
    · exact .inl h₂
    · exact .inr ⟨rfl, lexLt_trans h₁ h₂⟩
  | [], _, _, h, _ => by simp [lexLt] at h
  | _ :: _, [], _, h, _ => by simp [lexLt] at h
  | _ :: _, _ :: _, [], _, h => by simp [lexLt] at h

/-- Of two distinct points of one length, one comes before the other. -/
theorem lexLt_total : ∀ {x y : List ℕ}, x.length = y.length → x ≠ y →
    lexLt x y = true ∨ lexLt y x = true
  | [], [], _, h => absurd rfl h
  | a :: x, b :: y, hl, hne => by
    simp only [lexLt, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, beq_iff_eq]
    rcases Nat.lt_trichotomy a b with hab | rfl | hab
    · exact .inl (.inl hab)
    · have hne' : x ≠ y := fun h => hne (by rw [h])
      rcases lexLt_total (by simpa using hl) hne' with h | h
      · exact .inl (.inr ⟨rfl, h⟩)
      · exact .inr (.inr ⟨rfl, h⟩)
    · exact .inr (.inl hab)
  | [], _ :: _, hl, _ => by simp at hl
  | _ :: _, [], hl, _ => by simp at hl

/-- Points extended by one coordinate compare by their
prefixes, and on equal prefixes by the last coordinate. -/
theorem lexLt_snoc : ∀ {w w' : List ℕ} {j j' : ℕ}, w.length = w'.length →
    (lexLt (w ++ [j]) (w' ++ [j']) = true ↔ lexLt w w' = true ∨ (w = w' ∧ j < j'))
  | [], [], _, _, _ => by simp [lexLt]
  | a :: w, b :: w', j, j', hl => by
    simp only [List.cons_append, lexLt, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true,
      beq_iff_eq, List.cons.injEq]
    rw [lexLt_snoc (by simpa using hl)]
    constructor
    · rintro (h | ⟨rfl, h | ⟨rfl, h⟩⟩)
      · exact .inl (.inl h)
      · exact .inl (.inr ⟨rfl, h⟩)
      · exact .inr ⟨⟨rfl, rfl⟩, h⟩
    · rintro ((h | ⟨rfl, h⟩) | ⟨⟨rfl, rfl⟩, h⟩)
      · exact .inl h
      · exact .inr ⟨rfl, .inl h⟩
      · exact .inr ⟨rfl, .inr ⟨rfl, h⟩⟩
  | [], _ :: _, _, _, hl => by simp at hl
  | _ :: _, [], _, _, hl => by simp at hl

/-- Count of a box's points before a point grows with it, strictly past a point of the box. -/
theorem lexCount_mono {D : List Progression} (hs : ∀ Q ∈ D, 0 < Q.step) {w w' : List ℕ}
    (hl : w.length = D.length) (hl' : w'.length = D.length) (h : lexLt w w' = true) :
    lexCount D w ≤ lexCount D w' ∧ (w ∈ points D → lexCount D w < lexCount D w') := by
  rw [lexCount_count D w hs hl, lexCount_count D w' hs hl']
  have hsub := List.monotone_filter_right (points D) (p := (lexLt · w)) (q := (lexLt · w'))
    (fun y hy => lexLt_trans hy h)
  refine ⟨hsub.length_le, fun hw => ?_⟩
  rcases Nat.lt_or_ge ((points D).filter (lexLt · w)).length
      ((points D).filter (lexLt · w')).length with hlt | hge
  · exact hlt
  · have heq := hsub.eq_of_length (Nat.le_antisymm hsub.length_le hge)
    have hin : w ∈ (points D).filter (lexLt · w') := List.mem_filter.mpr ⟨hw, h⟩
    rw [← heq] at hin
    have hself := (List.mem_filter.mp hin).2
    rw [lexLt_irrefl] at hself
    cases hself

/-- Loop `a` is loop `k` or a loop it stands in, at most `fuel` steps out. -/
def Encloses (lcs : Array LoopClasses) (a : ℕ) : ℕ → ℕ → Prop
  | 0, _ => False
  | fuel + 1, k => a = k ∨ ∃ lc p, lcs[k]? = some lc ∧ lc.parent = some p ∧ Encloses lcs a fuel p

/-- Loop enclosing loop `p` within `fuel` steps out stands at or before it. -/
theorem encloses_le {lcs : Array LoopClasses} (hpb : ParentsBefore lcs) {a : ℕ} :
    ∀ fuel p, Encloses lcs a fuel p → a ≤ p
  | 0, _, he => he.elim
  | fuel + 1, p, he => by
    rcases he with rfl | ⟨lc, q, hlc, hq, he⟩
    · exact le_refl _
    · have := parent_lt hpb hlc hq
      have := encloses_le hpb fuel q he
      omega

/-- Loop `enclosing` names is loop `k` or a loop it stands in, of index `idx`. -/
theorem enclosing_spec (lcs : Array LoopClasses) (idx : ℕ) :
    ∀ fuel k o, enclosing lcs idx fuel (some k) = some o →
      ∃ a, Encloses lcs a fuel k ∧ lcs[a]? = some o ∧ o.index = idx
  | 0, _, _, h => by simp [enclosing] at h
  | fuel + 1, k, o, h => by
    cases hlc : lcs[k]? with
    | none => simp [enclosing, hlc] at h
    | some lc =>
      simp only [enclosing, hlc, Option.bind_eq_bind, Option.bind_some] at h
      split at h
      · rename_i hi
        cases h
        exact ⟨k, .inl rfl, hlc, beq_iff_eq.mp hi⟩
      · cases hq : lc.parent with
        | none =>
          rw [hq] at h
          cases fuel <;> simp [enclosing] at h
        | some p =>
          rw [hq] at h
          obtain ⟨a, ha, hla, hidx⟩ := enclosing_spec lcs idx fuel p o h
          exact ⟨a, .inr ⟨lc, p, hlc, hq, ha⟩, hla, hidx⟩

/-- Loop `a` that `k` stands in: its counters lead `k`'s, its reads are among `k`'s. -/
theorem chain_prefix {cx : Context} {index : ℕ} {table : Graph.Table} {base : Base}
    {b : Certificate.Body} {lcs : Array LoopClasses}
    (h : passClasses cx index table base b fixed cutBound = .ok lcs)
    (hlen : b.loops.length = table.loops.length) :
    ∀ fuel a k, Encloses lcs a fuel k → (hk : k < lcs.size) →
      ∃ ha : a < lcs.size, ∃ ms, lcs[k].dims = lcs[a].dims ++ ms ∧
        ∀ r ∈ lcs[a].reads, r ∈ lcs[k].reads
  | 0, _, _, hE, _ => hE.elim
  | fuel + 1, a, k, hE, hk => by
    rcases hE with rfl | ⟨lc, p, hlc, hp, hE⟩
    · exact ⟨hk, [], by simp, fun r hr => hr⟩
    · have hsize := (passClasses_at h hlen).1
      have hlck : lcs[k] = lc := Option.some.inj ((Array.getElem?_eq_getElem hk).symm.trans hlc)
      obtain ⟨-, -, -, -, -, -, -, hpar, -, -, ⟨_, _, hreads, -⟩, -⟩ :=
        loop_at h hlen (by omega) hk
      obtain ⟨hpk, hdims, houter⟩ := hpar p (by rw [hlck]; exact hp)
      obtain ⟨ha, ms, hdims', hreads'⟩ := chain_prefix h hlen fuel a p hE hpk
      refine ⟨ha, ms ++ [lcs[k].trip + 1], by rw [hdims, hdims', List.append_assoc], ?_⟩
      intro r hr
      rw [hreads, houter]
      exact List.mem_append_left _ (List.mem_append_left _ (hreads' r hr))

/-- `rowForm` gives the rows of a loop's passes one step per counter. -/
theorem rowForm_length {cx : Context} {index : ℕ} {table : Graph.Table} {base : Base}
    {b : Certificate.Body} {lcs : Array LoopClasses}
    (h : passClasses cx index table base b fixed cutBound = .ok lcs)
    (hlen : b.loops.length = table.loops.length) :
    ∀ k (hk : k < lcs.size),
      (rowForm lcs table.loops.length (some k)).2.length = lcs[k].dims.length := by
  have hsize := (passClasses_at h hlen).1
  have hpb := passClasses_parents h hlen
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hk
    obtain ⟨-, -, -, -, -, -, htop, hpar, -⟩ := loop_at h hlen (by omega) hk
    rw [rowForm_at hpb hk (by omega)]
    cases hq : lcs[k].parent with
    | none => simp [rowForm, (htop hq).1]
    | some p =>
      obtain ⟨hpk, hdims, -⟩ := hpar p hq
      rw [List.length_append, ih p (hpb k hk p hq) hpk, hdims]
      simp

/-- Every read of a loop's cut moves along that loop's counters alone. -/
theorem reads_steps {cx : Context} {index : ℕ} {table : Graph.Table} {base : Base}
    {b : Certificate.Body} {lcs : Array LoopClasses}
    (h : passClasses cx index table base b fixed cutBound = .ok lcs)
    (hlen : b.loops.length = table.loops.length) :
    ∀ k (hk : k < lcs.size), ∀ r ∈ lcs[k].reads, r.steps.length ≤ lcs[k].dims.length := by
  have hsize := (passClasses_at h hlen).1
  have hpb := passClasses_parents h hlen
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hk r hr
    obtain ⟨-, -, -, -, -, -, htop, hpar, -, -, ⟨rowsReads, nodeReads, hreads, -, -, hconv⟩, -⟩ :=
      loop_at h hlen (by omega) hk
    have hpos := dims_pos h hlen hk
    have hcol : ∀ rs ∈ rowsReads ++ nodeReads, r ∈ rs → r.steps.length ≤ lcs[k].dims.length := by
      intro rs hrs hrin
      rcases hconv rs hrs with rfl | ⟨idx, o, bs, p, ho, hcr⟩ | hst
      · cases hrin
      · have hbound := ((columnReads_ok hcr).2.2.2 r hrin).1
        obtain ⟨a, ha, hla, -⟩ := enclosing_spec lcs idx _ k o ho
        obtain ⟨hak, ms, hdims, -⟩ := chain_prefix h hlen _ a k ha hk
        rw [Option.some.inj ((Array.getElem?_eq_getElem hak).symm.trans hla)] at hdims
        rw [hdims, List.length_append] at hpos ⊢
        omega
      · exact hst r hrin
    rw [hreads] at hr
    rcases List.mem_append.mp hr with hr | hr
    · rcases List.mem_append.mp hr with hr | hr
      · cases hq : lcs[k].parent with
        | none =>
          rw [(htop hq).2] at hr
          cases hr
        | some p =>
          obtain ⟨hpk, hdims, houter⟩ := hpar p hq
          rw [houter] at hr
          have := ih p (hpb k hk p hq) hpk r hr
          rw [hdims, List.length_append]
          omega
      · obtain ⟨rs, hrs, hrin⟩ := List.mem_flatten.mp hr
        exact hcol rs (List.mem_append_left _ hrs) hrin
    · rcases List.mem_append.mp hr with hr | hr
      · rcases List.mem_cons.mp hr with rfl | hr
        · simp only [endsRead, List.length_append, List.length_replicate, List.length_singleton]
          omega
        · obtain ⟨rs, hrs, hrin⟩ := List.mem_flatten.mp hr
          exact hcol rs (List.mem_append_right _ hrs) hrin
      · unfold fixedReads at hr
        rcases List.mem_cons.mp hr with rfl | hr
        · dsimp only
          rw [rowForm_length h hlen k hk]
        · obtain ⟨fr, -, rfl⟩ := List.mem_map.mp (List.mem_filter.mp hr).1
          simp only [rowRead]
          rw [rowForm_length h hlen k hk]

end Structure

section Passes

/-- Point `y` lies in a class of `lc` whose points are passes. -/
def IsPass (lc : LoopClasses) (y : List ℕ) : Prop :=
  ∃ C ∈ lc.classes, C.member = true ∧ y ∈ points C.box

/-- Point of box `B` at an index point of its counts is a point of `B`. -/
theorem pointAt_mem : ∀ {B : List Progression} {t : List ℕ}, t ∈ ipoints (B.map (·.count)) →
    pointAt B t ∈ points B
  | [], t, ht => by
    simp only [List.map_nil, ipoints, List.mem_singleton] at ht
    subst ht
    simp [pointAt, points]
  | _ :: _, _, ht => by
    rw [List.map_cons] at ht
    obtain ⟨s, hs, t', ht', rfl⟩ := mem_ipoints_cons.mp ht
    rw [pointAt_cons]
    exact mem_points_cons.mpr ⟨_, List.mem_range'.mpr ⟨s, hs, by ring⟩, _, pointAt_mem ht', rfl⟩

/-- Zero tuple is an index point of each box whose progressions are nonempty. -/
theorem zeros_box : ∀ {B : List Progression}, (∀ Q ∈ B, 0 < Q.count) →
    (B.map fun _ => 0) ∈ ipoints (B.map (·.count))
  | [], _ => by simp [ipoints]
  | Q :: B, h => by
    simp only [List.map_cons]
    exact mem_ipoints_cons.mpr ⟨0, h Q List.mem_cons_self, _,
      zeros_box (fun Q' hQ' => h Q' (List.mem_cons_of_mem _ hQ')), rfl⟩

/-- Every progression of a box of `cutBox` holds at least one value. -/
theorem count_of_cutBox : ∀ {ns : List ℕ} {reads : List BoxRead} {B : List Progression},
    B ∈ cutBox ns reads → ∀ Q ∈ B, 0 < Q.count
  | [], _, B, hB, Q, hQ => by
    simp only [cutBox, List.mem_singleton] at hB
    subst hB
    cases hQ
  | _ :: _, _, _, hB, Q, hQ => by
    simp only [cutBox, List.mem_flatMap, List.mem_map] at hB
    obtain ⟨P, hP, B', hB', rfl⟩ := hB
    rcases List.mem_cons.mp hQ with rfl | hQ'
    · exact piece_pos hP
    · exact count_of_cutBox hB' Q hQ'

/-- First point of a box of `cutBox` is one of its points. -/
theorem first_mem {ns : List ℕ} {reads : List BoxRead} {B : List Progression}
    (hB : B ∈ cutBox ns reads) : pointAt B (B.map fun _ => 0) ∈ points B :=
  pointAt_mem (zeros_box (count_of_cutBox hB))

/-- Boxes `cutBox` makes are pairwise distinct. -/
theorem cutBox_nodup (ns : List ℕ) (reads : List BoxRead) : (cutBox ns reads).Nodup := by
  have hnd := ((cutBox_perm ns reads).nodup_iff).mpr (nodup_ipoints ns)
  rw [List.nodup_flatMap] at hnd
  refine hnd.2.imp_of_mem fun hA _ hdis heq => ?_
  subst heq
  exact hdis (first_mem hA) (first_mem hA)

/-- Index point of box `ns` has one coordinate per count. -/
theorem length_of_ipoints : ∀ {ns t : List ℕ}, t ∈ ipoints ns → t.length = ns.length
  | [], t, ht => by
    simp only [ipoints, List.mem_singleton] at ht
    subst ht
    rfl
  | _ :: _, _, ht => by
    obtain ⟨s, -, t', ht', rfl⟩ := mem_ipoints_cons.mp ht
    simp [length_of_ipoints ht']

/-- Index point of box `ns ++ [n]` is an index point of `ns` followed by an index below `n`. -/
theorem mem_ipoints_snoc : ∀ {ns : List ℕ} {n : ℕ} {y : List ℕ},
    y ∈ ipoints (ns ++ [n]) ↔ ∃ w ∈ ipoints ns, ∃ j < n, y = w ++ [j]
  | [], n, y => by
    simp only [List.nil_append, ipoints, List.mem_flatMap, List.mem_range, List.mem_map,
      List.mem_singleton]
    constructor
    · rintro ⟨j, hj, _, rfl, rfl⟩
      exact ⟨[], rfl, j, hj, rfl⟩
    · rintro ⟨_, rfl, j, hj, rfl⟩
      exact ⟨j, hj, [], rfl, rfl⟩
  | m :: ns, n, y => by
    rw [List.cons_append, mem_ipoints_cons]
    constructor
    · rintro ⟨s, hs, y', hy', rfl⟩
      obtain ⟨w, hw, j, hj, rfl⟩ := mem_ipoints_snoc.mp hy'
      exact ⟨s :: w, mem_ipoints_cons.mpr ⟨s, hs, w, hw, rfl⟩, j, hj, rfl⟩
    · rintro ⟨w, hw, j, hj, rfl⟩
      obtain ⟨s, hs, w', hw', rfl⟩ := mem_ipoints_cons.mp hw
      exact ⟨s, hs, w' ++ [j], mem_ipoints_snoc.mpr ⟨w', hw', j, hj, rfl⟩, rfl⟩

/-- Every index point of box `ns` lies in a box of `cutBox ns`. -/
theorem exists_box {ns : List ℕ} (reads : List BoxRead) {x : List ℕ} (hx : x ∈ ipoints ns) :
    ∃ B ∈ cutBox ns reads, x ∈ points B :=
  List.mem_flatMap.mp ((cutBox_perm ns reads).symm.subset hx)

/-- Reads `R₂` dominate any reads `R₁` they include. -/
theorem dominates_of_sub {R₁ R₂ : List BoxRead} (h : ∀ r ∈ R₁, r ∈ R₂) : Dominates R₂ R₁ :=
  fun r hr => ⟨r, h r hr, ⟨rfl, rfl, rfl, rfl⟩, .inr rfl, .inr ⟨rfl, fun _ hb => hb⟩⟩

/-- Boxes `frameBoxes` gives for loop `p` are those of its pass classes. -/
theorem frameBoxes_mem {lcs : Array LoopClasses} {p : ℕ} (hp : p < lcs.size) :
    ∀ D ∈ frameBoxes lcs (some p), ∃ C ∈ lcs[p].classes, C.member = true ∧ C.box = D := by
  intro D hD
  simp only [frameBoxes, Array.getElem?_eq_getElem hp, Option.map_some, Option.getD_some,
    List.mem_map, List.mem_filter] at hD
  obtain ⟨C, ⟨hC, hm⟩, rfl⟩ := hD
  exact ⟨C, hC, hm, rfl⟩

/-- Passes of loop `k`: the points of the boxes of its
parent it runs in, each followed by a counter of its run. -/
theorem pass_iff {cx : Context} {index : ℕ} {table : Graph.Table} {base : Base}
    {b : Certificate.Body} {lcs : Array LoopClasses}
    (h : passClasses cx index table base b fixed cutBound = .ok lcs)
    (hlen : b.loops.length = table.loops.length) {k : ℕ} (hk : k < lcs.size) (y : List ℕ) :
    IsPass lcs[k] y ↔
      ∃ D ∈ lcs[k].runsIn, ∃ w ∈ points D, ∃ j < lcs[k].trip + 1, y = w ++ [j] := by
  obtain ⟨-, -, -, -, -, -, htop, hpar, hruns, -, ⟨_, _, hreads, -⟩, hcls⟩ :=
    loop_at h hlen (by have := (passClasses_at h hlen).1; omega) hk
  have hrunsfb : ∀ D ∈ lcs[k].runsIn, D ∈ frameBoxes lcs lcs[k].parent := fun D hD => by
    rw [hruns] at hD
    exact (List.mem_filter.mp hD).1
  cases hq : lcs[k].parent with
  | none =>
    obtain ⟨hdims, -⟩ := htop hq
    have htopD : ∀ D ∈ lcs[k].runsIn, D = [] := fun D hD => by
      have := hrunsfb D hD
      rw [hq] at this
      simpa [frameBoxes] using this
    constructor
    · rintro ⟨C, hC, hmem, hy⟩
      rw [hcls] at hC
      obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hC
      simp only at hmem hy
      obtain ⟨D, hD, -⟩ := List.any_eq_true.mp hmem
      have hD0 := htopD D hD
      subst hD0
      have hyi := mem_of_cutBox hB hy
      rw [hdims, show [lcs[k].trip + 1] = [] ++ [lcs[k].trip + 1] from rfl] at hyi
      obtain ⟨w, hw, j, hj, rfl⟩ := mem_ipoints_snoc.mp hyi
      simp only [ipoints, List.mem_singleton] at hw
      subst hw
      exact ⟨[], hD, [], by simp [points], j, hj, rfl⟩
    · rintro ⟨D, hD, w, hw, j, hj, rfl⟩
      have hD0 := htopD D hD
      subst hD0
      simp only [points, List.mem_singleton] at hw
      subst hw
      have hyi : [] ++ [j] ∈ ipoints lcs[k].dims := by
        rw [hdims, show [lcs[k].trip + 1] = [] ++ [lcs[k].trip + 1] from rfl]
        exact mem_ipoints_snoc.mpr ⟨[], by simp [ipoints], j, hj, rfl⟩
      obtain ⟨B, hB, hy⟩ := exists_box lcs[k].reads hyi
      refine ⟨⟨B, _⟩, by rw [hcls]; exact List.mem_map_of_mem hB, ?_, hy⟩
      exact List.any_eq_true.mpr ⟨[], hD, by simp [holds, hdims]⟩
  | some p =>
    obtain ⟨hpk, hdims, houter⟩ := hpar p hq
    have hfb : ∀ D ∈ lcs[k].runsIn, D ∈ cutBox lcs[p].dims lcs[p].reads := fun D hD => by
      have hDf := hrunsfb D hD
      rw [hq] at hDf
      obtain ⟨C, hC, -, rfl⟩ := frameBoxes_mem hpk D hDf
      exact classes_cut h hlen hpk C hC
    have hdom : Dominates lcs[k].reads lcs[p].reads := dominates_of_sub fun r hr => by
      rw [hreads, houter]
      exact List.mem_append_left _ (List.mem_append_left _ hr)
    have hrefine : ∀ B ∈ cutBox lcs[k].dims lcs[k].reads, ∃ C₀ ∈ cutBox lcs[p].dims lcs[p].reads,
        List.Forall₂ Within (B.take lcs[p].dims.length) C₀ := by
      intro B hB
      rw [hdims] at hB
      exact cutBox_refines lcs[p].dims [lcs[k].trip + 1] lcs[p].reads lcs[k].reads
        (reads_steps h hlen p hpk) hdom B hB
    have hd : lcs[k].dims.length - 1 = lcs[p].dims.length := by
      rw [hdims]
      simp
    constructor
    · rintro ⟨C, hC, hmem, hy⟩
      rw [hcls] at hC
      obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hC
      simp only at hmem hy
      obtain ⟨D, hD, hhold⟩ := List.any_eq_true.mp hmem
      have hDc := hfb D hD
      obtain ⟨C₀, hC₀, hw⟩ := hrefine B hB
      rw [hd] at hhold
      have hfD := (holds_iff (step_of_cutBox hDc)).mp hhold
      have hfC₀ := within_points hw _ (take_points _ (first_mem hB))
      have hDC₀ := box_unique hDc hC₀ hfD hfC₀
      subst hDC₀
      have hyD := within_points hw _ (take_points lcs[p].dims.length hy)
      have hyi := mem_of_cutBox hB hy
      rw [hdims] at hyi
      obtain ⟨w, hwi, j, hj, rfl⟩ := mem_ipoints_snoc.mp hyi
      rw [List.take_left' (length_of_ipoints hwi)] at hyD
      exact ⟨D, hD, w, hyD, j, hj, rfl⟩
    · rintro ⟨D, hD, w, hw, j, hj, rfl⟩
      have hDc := hfb D hD
      have hwi := mem_of_cutBox hDc hw
      have hyi : w ++ [j] ∈ ipoints lcs[k].dims := by
        rw [hdims]
        exact mem_ipoints_snoc.mpr ⟨w, hwi, j, hj, rfl⟩
      obtain ⟨B, hB, hy⟩ := exists_box lcs[k].reads hyi
      obtain ⟨C₀, hC₀, hwB⟩ := hrefine B hB
      have hyC₀ := within_points hwB _ (take_points lcs[p].dims.length hy)
      rw [List.take_left' (length_of_ipoints hwi)] at hyC₀
      have hDC₀ := box_unique hDc hC₀ hw hyC₀
      subst hDC₀
      have hfD := within_points hwB _ (take_points _ (first_mem hB))
      refine ⟨⟨B, _⟩, by rw [hcls]; exact List.mem_map_of_mem hB, ?_, hy⟩
      refine List.any_eq_true.mpr ⟨D, hD, ?_⟩
      rw [hd]
      exact (holds_iff (step_of_cutBox hDc)).mpr hfD

/-- Point of a box of progressions has one coordinate per progression. -/
theorem length_of_points : ∀ {B : List Progression} {x : List ℕ}, x ∈ points B →
    x.length = B.length
  | [], x, hx => by
    simp only [points, List.mem_singleton] at hx
    subst hx
    rfl
  | _ :: _, _, hx => by
    obtain ⟨v, -, x', hx', rfl⟩ := mem_points_cons.mp hx
    simp [length_of_points hx']

/-- Point of a box with one more progression is a point
of the box followed by a value of that progression. -/
theorem mem_points_snoc {Q : Progression} :
    ∀ {B : List Progression} {y : List ℕ} {v : ℕ},
      y ++ [v] ∈ points (B ++ [Q]) ↔ y ∈ points B ∧ v ∈ List.range' Q.first Q.count Q.step
  | [], y, v => by
    constructor
    · intro hy
      have hl : (y ++ [v]).length = 1 := length_of_points hy
      rw [List.length_append, List.length_singleton] at hl
      obtain rfl : y = [] := List.eq_nil_of_length_eq_zero (by omega)
      obtain ⟨u, hu, x', -, heq⟩ := mem_points_cons.mp hy
      simp only [List.nil_append, List.cons.injEq] at heq
      obtain ⟨rfl, -⟩ := heq
      exact ⟨by simp [points], hu⟩
    · rintro ⟨hy, hv⟩
      simp only [points, List.mem_singleton] at hy
      subst hy
      exact mem_points_cons.mpr ⟨v, hv, [], by simp [points], rfl⟩
  | P :: B, y, v => by
    rw [List.cons_append, mem_points_cons]
    constructor
    · rintro ⟨u, hu, x', hx', heq⟩
      cases y with
      | nil =>
        simp only [List.nil_append, List.cons.injEq] at heq
        obtain ⟨rfl, rfl⟩ := heq
        have := length_of_points hx'
        simp at this
      | cons a y' =>
        simp only [List.cons_append, List.cons.injEq] at heq
        obtain ⟨rfl, rfl⟩ := heq
        obtain ⟨hy', hv⟩ := (mem_points_snoc (B := B)).mp hx'
        exact ⟨mem_points_cons.mpr ⟨a, hu, y', hy', rfl⟩, hv⟩
    · rintro ⟨hy, hv⟩
      obtain ⟨u, hu, y', hy', rfl⟩ := mem_points_cons.mp hy
      exact ⟨u, hu, y' ++ [v], (mem_points_snoc (B := B)).mpr ⟨hy', hv⟩, rfl⟩

/-- Every pass of loop `k` has one coordinate per counter of the loop. -/
theorem pass_length {cx : Context} {index : ℕ} {table : Graph.Table} {base : Base}
    {b : Certificate.Body} {lcs : Array LoopClasses}
    (h : passClasses cx index table base b fixed cutBound = .ok lcs)
    (hlen : b.loops.length = table.loops.length) {k : ℕ} (hk : k < lcs.size) {y : List ℕ}
    (hy : IsPass lcs[k] y) : y.length = lcs[k].dims.length := by
  obtain ⟨C, hC, -, hy⟩ := hy
  exact length_of_ipoints (mem_of_cutBox (classes_cut h hlen hk C hC) hy)

/-- Boxes of its parent loop `k` runs in: each of the parent's counters,
with positive steps and counts, its points passes of the parent. -/
theorem runsIn_boxes {cx : Context} {index : ℕ} {table : Graph.Table} {base : Base}
    {b : Certificate.Body} {lcs : Array LoopClasses}
    (h : passClasses cx index table base b fixed cutBound = .ok lcs)
    (hlen : b.loops.length = table.loops.length) {k : ℕ} (hk : k < lcs.size) :
    ∀ D ∈ lcs[k].runsIn, D.length + 1 = lcs[k].dims.length ∧ (∀ Q ∈ D, 0 < Q.step) ∧
      (∀ Q ∈ D, 0 < Q.count) ∧ ∀ p, lcs[k].parent = some p → ∃ hp : p < lcs.size,
        ∀ w ∈ points D, IsPass lcs[p] w := by
  obtain ⟨-, -, -, -, -, -, htop, hpar, hruns, -⟩ :=
    loop_at h hlen (by have := (passClasses_at h hlen).1; omega) hk
  intro D hD
  have hDf : D ∈ frameBoxes lcs lcs[k].parent := by
    rw [hruns] at hD
    exact (List.mem_filter.mp hD).1
  cases hq : lcs[k].parent with
  | none =>
    rw [hq] at hDf
    simp only [frameBoxes, List.mem_singleton] at hDf
    subst hDf
    refine ⟨by simp [(htop hq).1], fun Q hQ => absurd hQ List.not_mem_nil,
      fun Q hQ => absurd hQ List.not_mem_nil, fun p hp => by cases hp⟩
  | some p =>
    obtain ⟨hpk, hdims, -⟩ := hpar p hq
    rw [hq] at hDf
    obtain ⟨C, hC, hm, rfl⟩ := frameBoxes_mem hpk D hDf
    have hcut := classes_cut h hlen hpk C hC
    refine ⟨by rw [length_of_cutBox hcut, hdims]; simp, step_of_cutBox hcut,
      count_of_cutBox hcut, fun p' hp' => ?_⟩
    cases hp'
    exact ⟨hpk, fun w hw => ⟨C, hC, hm, hw⟩⟩

/-- Boxes each loop runs in are pairwise distinct. -/
theorem runsIn_nodup {cx : Context} {index : ℕ} {table : Graph.Table} {base : Base}
    {b : Certificate.Body} {lcs : Array LoopClasses}
    (h : passClasses cx index table base b fixed cutBound = .ok lcs)
    (hlen : b.loops.length = table.loops.length) {k : ℕ} (hk : k < lcs.size) :
    lcs[k].runsIn.Nodup := by
  obtain ⟨-, -, -, -, -, -, -, -, hruns, -⟩ :=
    loop_at h hlen (by have := (passClasses_at h hlen).1; omega) hk
  rw [hruns]
  refine List.Nodup.filter _ ?_
  cases lcs[k].parent with
  | none => simp [frameBoxes]
  | some p =>
    by_cases hp : p < lcs.size
    · simp only [frameBoxes, Array.getElem?_eq_getElem hp, Option.map_some, Option.getD_some]
      refine List.Sublist.nodup (List.filter_sublist.map _) ?_
      rw [classes_boxes h hlen hp]
      exact cutBox_nodup _ _
    · simp [frameBoxes, Array.getElem?_eq_none (show lcs.size ≤ p by omega)]

/-- Rank index of the boxes a loop runs in counts their points before point `y`. -/
theorem runs_rank {cx : Context} {index : ℕ} {table : Graph.Table} {base : Base}
    {b : Certificate.Body} {lcs : Array LoopClasses}
    (h : passClasses cx index table base b fixed cutBound = .ok lcs)
    (hlen : b.loops.length = table.loops.length) {k : ℕ} (hk : k < lcs.size) (y : List ℕ) :
    lcs[k].runs.rank y = (lcs[k].runsIn.map fun D => lexCount D y).sum := by
  obtain ⟨pd, -, hruns, hsub⟩ := runs_at h hlen hk
  rw [hruns]
  exact RankIndex.rank_of (runsIn_nodup h hlen hk) hsub (cutBox_nodup _ _) y

/-- Rank index of the boxes a loop runs in counts their points. -/
theorem runs_size {cx : Context} {index : ℕ} {table : Graph.Table} {base : Base}
    {b : Certificate.Body} {lcs : Array LoopClasses}
    (h : passClasses cx index table base b fixed cutBound = .ok lcs)
    (hlen : b.loops.length = table.loops.length) {k : ℕ} (hk : k < lcs.size) :
    lcs[k].runs.size = (lcs[k].runsIn.map fun D => (D.map (·.count)).prod).sum := by
  obtain ⟨pd, -, hruns, hsub⟩ := runs_at h hlen hk
  rw [hruns]
  exact RankIndex.size_of (runsIn_nodup h hlen hk) hsub (cutBox_nodup _ _)

/-- Global index of pass `w ++ [j]` counts `trip + 1`
passes for each run before `w`, then adds `j`. -/
theorem global_snoc {cx : Context} {index : ℕ} {table : Graph.Table} {base : Base}
    {b : Certificate.Body} {lcs : Array LoopClasses}
    (h : passClasses cx index table base b fixed cutBound = .ok lcs)
    (hlen : b.loops.length = table.loops.length) {k : ℕ} (hk : k < lcs.size) {w : List ℕ}
    (hw : w.length + 1 = lcs[k].dims.length) (j : ℕ) :
    lcs[k].global (w ++ [j]) =
      (lcs[k].runsIn.map fun D => lexCount D w).sum * (lcs[k].trip + 1) + j := by
  unfold LoopClasses.global
  have hd : lcs[k].dims.length - 1 = w.length := by omega
  rw [hd, List.take_left' rfl, runs_rank h hlen hk]
  simp

/-- Point `RankIndex.select` gives for the run of global index `g` of
loop `k`, its counter `g` modulo a run's passes appended, is the loop's
pass of global index `g`. The checks find a pass by its index this way. -/
theorem rank_pass {cx : Context} {index : ℕ} {table : Graph.Table} {base : Base}
    {b : Certificate.Body} {lcs : Array LoopClasses}
    (h : passClasses cx index table base b fixed cutBound = .ok lcs)
    (hlen : b.loops.length = table.loops.length) {k : ℕ} (hk : k < lcs.size) {g : ℕ}
    {p : List ℕ} (hp : lcs[k].runs.select (g / (lcs[k].trip + 1)) = some p) :
    IsPass lcs[k] (p ++ [g % (lcs[k].trip + 1)]) ∧
      lcs[k].global (p ++ [g % (lcs[k].trip + 1)]) = g := by
  obtain ⟨hhas, hrank⟩ := RankIndex.select_of hp
  rw [runs_has h hlen hk, List.any_eq_true] at hhas
  obtain ⟨D, hD, hholds⟩ := hhas
  have hpD : p ∈ points D := (holds_iff (runsIn_boxes h hlen hk D hD).2.1).mp hholds
  have hpass : IsPass lcs[k] (p ++ [g % (lcs[k].trip + 1)]) :=
    (pass_iff h hlen hk _).mpr ⟨D, hD, p, hpD, _, Nat.mod_lt _ (by omega), rfl⟩
  refine ⟨hpass, ?_⟩
  have hl := pass_length h hlen hk hpass
  rw [List.length_append, List.length_singleton] at hl
  rw [global_snoc h hlen hk hl, ← runs_rank h hlen hk, hrank]
  exact Nat.div_add_mod' g (lcs[k].trip + 1)

/-- Global index of a loop's pass grows with the pass in
lexicographic order and stays below the count of its passes. -/
theorem global_mono {cx : Context} {index : ℕ} {table : Graph.Table} {base : Base}
    {b : Certificate.Body} {lcs : Array LoopClasses}
    (h : passClasses cx index table base b fixed cutBound = .ok lcs)
    (hlen : b.loops.length = table.loops.length) {k : ℕ} (hk : k < lcs.size)
    {y y' : List ℕ} (hy : IsPass lcs[k] y) (hy' : IsPass lcs[k] y') :
    (lexLt y y' = true → lcs[k].global y < lcs[k].global y') ∧ lcs[k].global y < lcs[k].total := by
  have hbox := runsIn_boxes h hlen hk
  obtain ⟨D, hD, w, hw, j, hj, rfl⟩ := (pass_iff h hlen hk y).mp hy
  obtain ⟨D', hD', w', hw', j', hj', rfl⟩ := (pass_iff h hlen hk y').mp hy'
  obtain ⟨hDl, hDs, -, -⟩ := hbox D hD
  obtain ⟨hDl', -, -, -⟩ := hbox D' hD'
  have hwl := length_of_points hw
  have hwl' := length_of_points hw'
  rw [global_snoc h hlen hk (by omega) j]
  refine ⟨fun hlt => ?_, ?_⟩
  · rw [global_snoc h hlen hk (by omega) j']
    rcases (lexLt_snoc (by omega)).mp hlt with hww | ⟨rfl, hjj⟩
    · have hS := List.sum_lt_sum (fun E => lexCount E w) (fun E => lexCount E w')
        (l := lcs[k].runsIn)
        (fun E hE => by
          obtain ⟨hEl, hEs, -, -⟩ := hbox E hE
          exact (lexCount_mono hEs (by omega) (by omega) hww).1)
        ⟨D, hD, (lexCount_mono hDs (by omega) (by omega) hww).2 hw⟩
      have hmul := Nat.mul_le_mul_right (lcs[k].trip + 1) hS
      rw [Nat.succ_mul] at hmul
      omega
    · omega
  · have hS := List.sum_lt_sum (fun E => lexCount E w) (fun E => (E.map (·.count)).prod)
      (l := lcs[k].runsIn)
      (fun E hE => by
        obtain ⟨hEl, hEs, -, -⟩ := hbox E hE
        rw [lexCount_count E w hEs (by omega), ← length_points]
        exact List.length_filter_le _ _)
      ⟨D, hD, by
        rw [lexCount_count D w hDs (by omega), ← length_points]
        refine lt_of_le_of_ne (List.length_filter_le _ _) fun heq => ?_
        have hall := List.filter_eq_self.mp (List.filter_sublist.eq_of_length heq)
        have := hall w hw
        rw [lexLt_irrefl] at this
        cases this⟩
    rw [LoopClasses.total, runs_size h hlen hk]
    have hmul := Nat.mul_le_mul_right (lcs[k].trip + 1) hS
    rw [Nat.succ_mul] at hmul
    omega

/-- Pass of loop `k`, truncated to the counters of a loop it stands in, is a pass of that loop. -/
theorem pass_prefix {cx : Context} {index : ℕ} {table : Graph.Table} {base : Base}
    {b : Certificate.Body} {lcs : Array LoopClasses}
    (h : passClasses cx index table base b fixed cutBound = .ok lcs)
    (hlen : b.loops.length = table.loops.length) :
    ∀ fuel a k, Encloses lcs a fuel k → (hk : k < lcs.size) → ∀ y, IsPass lcs[k] y →
      ∃ ha : a < lcs.size, IsPass lcs[a] (y.take lcs[a].dims.length)
  | 0, _, _, hE, _, _, _ => hE.elim
  | fuel + 1, a, k, hE, hk, y, hy => by
    rcases hE with rfl | ⟨lc, p, hlc, hp, hE⟩
    · refine ⟨hk, ?_⟩
      rw [List.take_of_length_le (le_of_eq (pass_length h hlen hk hy))]
      exact hy
    · have hlck : lcs[k] = lc := Option.some.inj ((Array.getElem?_eq_getElem hk).symm.trans hlc)
      obtain ⟨D, hD, w, hw, j, hj, rfl⟩ := (pass_iff h hlen hk y).mp hy
      obtain ⟨-, -, -, hpass⟩ := runsIn_boxes h hlen hk D hD
      obtain ⟨hpk, hwp⟩ := hpass p (by rw [hlck]; exact hp)
      obtain ⟨ha, hAw⟩ := pass_prefix h hlen fuel a p hE hpk w (hwp w hw)
      obtain ⟨_, ms, hdims, -⟩ := chain_prefix h hlen fuel a p hE hpk
      have hle : lcs[a].dims.length ≤ w.length := by
        rw [pass_length h hlen hpk (hwp w hw), hdims, List.length_append]
        omega
      refine ⟨ha, ?_⟩
      rw [List.take_append_of_le_length hle]
      exact hAw

end Passes

end Heka.Sound
