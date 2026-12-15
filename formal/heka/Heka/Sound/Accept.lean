-- SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
-- SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
-- SPDX-License-Identifier: MIT OR Apache-2.0

module

public import Heka.Check

/-!
# Acceptance, part by part

Every proof about the checker starts from one fact, that a check accepted, and must take that fact
apart into what each step of the check requires. Every check is a `do` block in `Except Refusal`,
built from binds, `require`s and `for` loops over lists whose bodies yield on every success. Its
acceptance is the acceptance of each part in turn.

The decomposition is proved once for each kind of part. A bind accepts where its first part
accepts and the rest accepts on that result (`bind_ok`). A `require` accepts where its condition
holds (`require_ok`). A loop accepts where its body accepts every element from the state the
elements before it leave (`forIn_states`), and each element alike where the loop keeps no state
(`forIn_each`). A filter accepts where its step decides every element, keeping each value it gives
(`filterMapM_ok`). Every later file reads the checks through these lemmas.
-/

@[expose] public section

namespace Heka.Sound

open Statement Hekate Heka.Check

variable {ε α β σ : Type}

/-- Closes a loop body's `∀ a s s', f a s ≠ .ok (.done s')` where every success of the body
is a `yield`: each branch's success is an error or a `yield`, neither a `done`. -/
macro "yields" : tactic => `(tactic| (
  intro a s s' heq
  try simp only [require, bind, Except.bind, pure, Except.pure, throw, throwThe,
    MonadExceptOf.throw] at heq
  repeat (split at heq <;> try simp at heq)))

theorem bind_ok {x : Except ε α} {f : α → Except ε β} {b : β} :
    (x >>= f) = .ok b ↔ ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x <;> simp [bind, Except.bind]

theorem require_ok {ok : Bool} {r : Refusal} : require ok r = .ok () ↔ ok = true := by
  cases ok <;> simp [require, pure, Except.pure, throw, throwThe, MonadExceptOf.throw]

theorem require_false_bind (r : Refusal) (f : Unit → Except Refusal α) :
    (require false r >>= f) = .error r := rfl

theorem require_true_bind (r : Refusal) (f : Unit → Except Refusal α) :
    (require true r >>= f) = f () := rfl

/-- A loop whose body never stops it early, accepted: the states it passes through, the first the
initial one and the last its result, each the body's step from the one before on its element. -/
theorem forIn_states {l : List α} {init res : σ} {f : α → σ → Except ε (ForInStep σ)}
    (hy : ∀ a s s', f a s ≠ .ok (.done s')) (h : forIn l init f = .ok res) :
    ∃ ss : List σ, ss.length = l.length + 1 ∧ ss[0]? = some init ∧ ss[l.length]? = some res ∧
      ∀ i (hi : i < l.length), ∃ s s', ss[i]? = some s ∧ ss[i + 1]? = some s' ∧
        f l[i] s = .ok (.yield s') := by
  induction l generalizing init with
  | nil =>
    refine ⟨[init], rfl, rfl, ?_, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
    simp only [List.forIn_nil, pure, Except.pure, Except.ok.injEq] at h
    simp [h]
  | cons x xs ih =>
    rw [List.forIn_cons] at h
    rcases hfx : f x init with e | r
    · rw [hfx] at h
      cases h
    · rw [hfx] at h
      cases r with
      | done s' => exact absurd hfx (hy x init s')
      | yield s' =>
        obtain ⟨ss, hlen, h0, hl, hstep⟩ := ih (init := s') h
        refine ⟨init :: ss, by simp [hlen], rfl, by simpa using hl, fun i hi => ?_⟩
        cases i with
        | zero => exact ⟨init, s', rfl, by simpa using h0, by simpa using hfx⟩
        | succ i =>
          obtain ⟨s, t, hs, ht, hf⟩ := hstep i (by simpa using hi)
          exact ⟨s, t, by simpa using hs, by simpa using ht, by simpa using hf⟩

/-- Every value a `mapM` gives is the function's on some element. -/
theorem mapM_ok_mem {l : List α} {f : α → Except ε β} {ys : List β} (h : l.mapM f = .ok ys) :
    ∀ y ∈ ys, ∃ x ∈ l, f x = .ok y := by
  induction l generalizing ys with
  | nil =>
    simp only [List.mapM_nil, pure, Except.pure, Except.ok.injEq] at h
    subst h
    intro y hy
    cases hy
  | cons x xs ih =>
    rw [List.mapM_cons] at h
    obtain ⟨y₀, hx, h⟩ := bind_ok.mp h
    obtain ⟨ys', hxs, h⟩ := bind_ok.mp h
    simp only [pure, Except.pure, Except.ok.injEq] at h
    subst h
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact ⟨x, List.mem_cons_self .., hx⟩
    · obtain ⟨z, hz, hfz⟩ := ih hxs y hy
      exact ⟨z, List.mem_cons_of_mem _ hz, hfz⟩

/-- A `mapM` accepted: as many results as elements, each the function's on the element at its
index. -/
theorem mapM_ok_getElem {α β ε : Type} {f : α → Except ε β} :
    ∀ {xs : List α} {ys : List β}, xs.mapM f = .ok ys →
      ys.length = xs.length ∧ ∀ i (hx : i < xs.length) (hy : i < ys.length), f xs[i] = .ok ys[i]
  | [], ys, h => by
    simp only [List.mapM_nil, pure, Except.pure, Except.ok.injEq] at h
    subst h
    exact ⟨rfl, fun i hx => absurd hx (Nat.not_lt_zero _)⟩
  | x :: xs, ys, h => by
    rw [List.mapM_cons] at h
    obtain ⟨y, hy, h⟩ := bind_ok.mp h
    obtain ⟨ys', hys, h⟩ := bind_ok.mp h
    simp only [pure, Except.pure, Except.ok.injEq] at h
    subst h
    obtain ⟨hlen, hall⟩ := mapM_ok_getElem hys
    refine ⟨by simp [hlen], fun i hx hy' => ?_⟩
    cases i with
    | zero => simpa using hy
    | succ i => simpa using hall i (by simpa using hx) (by simpa using hy')

/-- A `flatMapM` accepted: each element's results among the whole. -/
theorem flatMapM_ok_mem {α β ε : Type} {f : α → Except ε (List β)} :
    ∀ {l : List α} {ys : List β}, l.flatMapM f = .ok ys →
      ∀ x ∈ l, ∃ zs, f x = .ok zs ∧ ∀ z ∈ zs, z ∈ ys
  | [], ys, h => fun x hx => by cases hx
  | a :: l, ys, h => by
    simp only [List.flatMapM_cons, bind, Except.bind] at h
    split at h
    · cases h
    · rename_i zs hzs
      split at h
      · cases h
      · rename_i rest hrest
        simp only [pure, Except.pure, Except.ok.injEq] at h
        subst h
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact ⟨zs, hzs, fun z hz => List.mem_append_left _ hz⟩
        · obtain ⟨ws, hws, hsub⟩ := flatMapM_ok_mem hrest x hx
          exact ⟨ws, hws, fun z hz => List.mem_append_right _ (hsub z hz)⟩

/-- States a loop passes through, each step keeping every element of the state before: every
element of a state is in every later one. -/
theorem states_grow {β σ : Type} {ss : List σ} {mem : β → σ → Prop}
    (hgrow : ∀ (i : ℕ) s s', ss[i]? = some s → ss[i + 1]? = some s' →
      ∀ x, mem x s → mem x s') :
    ∀ (i j : ℕ) s s', i ≤ j → ss[i]? = some s → ss[j]? = some s' → ∀ x, mem x s → mem x s' := by
  intro i j s s' hij hs hs' x hx
  induction j generalizing s' with
  | zero =>
    obtain rfl : i = 0 := by omega
    rw [hs] at hs'
    cases hs'
    exact hx
  | succ j ih =>
    rcases Nat.lt_or_ge i (j + 1) with hlt | hge
    · have hj : j < ss.length := by
        have := (List.getElem?_eq_some_iff.mp hs').1
        omega
      obtain ⟨t, ht⟩ : ∃ t, ss[j]? = some t := ⟨ss[j], List.getElem?_eq_getElem hj⟩
      exact hgrow j t s' ht hs' x (ih t (by omega) ht)
    · obtain rfl : i = j + 1 := by omega
      rw [hs] at hs'
      cases hs'
      exact hx

theorem mem_zipIdx_toList {A : Array α} {k : ℕ} (hk : k < A.size) :
    (A[k], k) ∈ A.toList.zipIdx := by
  rw [List.mem_iff_getElem]
  refine ⟨k, by rw [List.length_zipIdx, Array.length_toList]; exact hk, ?_⟩
  rw [List.getElem_zipIdx, Array.getElem_toList, zero_add]

theorem mem_zipIdx_of_getElem? {A : Array α} {k : ℕ} {a : α} (h : A[k]? = some a) :
    (a, k) ∈ A.toList.zipIdx := by
  obtain ⟨hk, rfl⟩ := Array.getElem?_eq_some_iff.mp h
  exact mem_zipIdx_toList hk

/-- The `j`-th element `P` picks out of `l` is some element of `l` with `j` picked before it. -/
theorem exists_filter_index {l : List α} {P : α → Bool} {j : ℕ}
    (hj : j < (l.filter P).length) :
    ∃ i, ∃ hi : i < l.length, P l[i] = true ∧ ((l.take i).filter P).length = j := by
  induction l generalizing j with
  | nil => simp at hj
  | cons a l ih =>
    by_cases ha : P a = true
    · cases j with
      | zero => exact ⟨0, by simp, by simpa using ha, by simp⟩
      | succ j =>
        have hj' : j < (l.filter P).length := by
          simp only [List.filter_cons, ha, ↓reduceIte, List.length_cons] at hj
          omega
        obtain ⟨i, hi, hPi, hcount⟩ := ih hj'
        exact ⟨i + 1, by simp only [List.length_cons]; omega, by simpa using hPi,
          by simp [ha, hcount]⟩
    · have hj' : j < (l.filter P).length := by simpa [List.filter_cons, ha] using hj
      obtain ⟨i, hi, hPi, hcount⟩ := ih hj'
      exact ⟨i + 1, by simp only [List.length_cons]; omega, by simpa using hPi,
        by simp [ha, hcount]⟩

/-- A `foldlM` accepted: the states it passes through, the first the initial one and the last its
result, each the function's step from the one before on its element. -/
theorem foldlM_states {f : σ → α → Except ε σ} :
    ∀ {l : List α} {init res : σ}, l.foldlM f init = .ok res →
      ∃ ss : List σ, ss.length = l.length + 1 ∧ ss[0]? = some init ∧ ss[l.length]? = some res ∧
        ∀ i (hi : i < l.length), ∃ s s', ss[i]? = some s ∧ ss[i + 1]? = some s' ∧
          f s l[i] = .ok s'
  | [], init, res, h => by
    simp only [List.foldlM_nil, pure, Except.pure, Except.ok.injEq] at h
    subst h
    exact ⟨[init], rfl, rfl, rfl, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
  | a :: l, init, res, h => by
    rw [List.foldlM_cons] at h
    obtain ⟨s', hs', h⟩ := bind_ok.mp h
    obtain ⟨ss, hlen, h0, hN, hstep⟩ := foldlM_states h
    refine ⟨init :: ss, by simp [hlen], rfl, by simpa using hN, fun i hi => ?_⟩
    cases i with
    | zero => exact ⟨init, s', rfl, by simpa using h0, by simpa using hs'⟩
    | succ i =>
      obtain ⟨s, t, h1, h2, h3⟩ := hstep i (by simpa using hi)
      exact ⟨s, t, by simpa using h1, by simpa using h2, by simpa using h3⟩

/-- A loop that keeps no state and never stops early, accepted: its body accepts each element. -/
theorem forIn_each {l : List α} {f : α → Unit → Except ε (ForInStep Unit)}
    (hy : ∀ a s s', f a s ≠ .ok (.done s')) (h : forIn l () f = .ok ()) :
    ∀ a ∈ l, f a () = .ok (.yield ()) := by
  obtain ⟨_, _, _, _, hstep⟩ := forIn_states hy h
  intro a ha
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
  obtain ⟨s, s', _, _, hf⟩ := hstep i hi
  exact hf

/-- A loop that ran to its end ran its body on each element, from some state. -/
theorem forIn_ran {l : List α} {init res : σ} {f : α → σ → Except ε (ForInStep σ)}
    (hy : ∀ a s s', f a s ≠ .ok (.done s')) (h : forIn l init f = .ok res) {a : α}
    (ha : a ∈ l) : ∃ s r, f a s = .ok r := by
  obtain ⟨ss, -, -, -, hstep⟩ := forIn_states hy h
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ha
  obtain ⟨s, s', -, -, hf⟩ := hstep i hi
  exact ⟨s, _, hf⟩

/-- A loop body that ends by yielding never stops the loop. -/
theorem then_yield {γ : Type} (x : Except ε β) (c d : γ) :
    (x >>= fun _ => (pure (ForInStep.yield c) : Except ε (ForInStep γ))) ≠ .ok (.done d) := by
  cases x <;> simp [bind, Except.bind, pure, Except.pure]

/-- A loop whose body only adds to its list, accepted: its result keeps every element it starts
with. -/
theorem forIn_keeps {f : α → List β → Except ε (ForInStep (List β))}
    (hf : ∀ a s r, f a s = .ok r → ∃ s', r = .yield s' ∧ ∀ x ∈ s, x ∈ s') :
    ∀ (l : List α) (init res : List β), forIn l init f = .ok res → ∀ x ∈ init, x ∈ res
  | [], init, res, h => by
    simp only [List.forIn_nil, pure, Except.pure, Except.ok.injEq] at h
    subst h
    exact fun x hx => hx
  | a :: l, init, res, h => by
    rw [List.forIn_cons] at h
    obtain ⟨r, hr, h⟩ := bind_ok.mp h
    obtain ⟨s', rfl, hsub⟩ := hf a init r hr
    simp only at h
    exact fun x hx => forIn_keeps hf l s' res h x (hsub x hx)

/-- A loop whose body only adds to its list, accepted: an element its step on `a` always adds is
in its result, where `a` is one of its elements. -/
theorem forIn_adds {f : α → List β → Except ε (ForInStep (List β))}
    (hf : ∀ a s r, f a s = .ok r → ∃ s', r = .yield s' ∧ ∀ x ∈ s, x ∈ s') {a : α} {x : β}
    (hx : ∀ s r, f a s = .ok r → ∃ s', r = .yield s' ∧ x ∈ s') :
    ∀ (l : List α) (init res : List β), a ∈ l → forIn l init f = .ok res → x ∈ res
  | [], _, _, ha, _ => absurd ha List.not_mem_nil
  | b :: l, init, res, ha, h => by
    rw [List.forIn_cons] at h
    obtain ⟨r, hr, hrest⟩ := bind_ok.mp h
    obtain ⟨s', rfl, hsub⟩ := hf b init r hr
    simp only at hrest
    by_cases hab : a = b
    · subst hab
      obtain ⟨s'', hs'', hxs⟩ := hx init (.yield s') hr
      rw [ForInStep.yield.injEq] at hs''
      rw [← hs''] at hxs
      exact forIn_keeps hf l s' res hrest x hxs
    · have ha' : a ∈ l := (List.mem_cons.mp ha).resolve_left hab
      exact forIn_adds hf hx l s' res ha' hrest

/-- A loop that ran to its end, with in its result an element its start lacks: some step, on
some element, added it. -/
theorem forIn_added {l : List α} {init res : σ} {f : α → σ → Except ε (ForInStep σ)}
    {mem : β → σ → Prop} (hy : ∀ a s s', f a s ≠ .ok (.done s')) {x : β}
    (h : forIn l init f = .ok res) (hx : mem x res) (hn : ¬ mem x init) :
    ∃ a ∈ l, ∃ s s', f a s = .ok (.yield s') ∧ ¬ mem x s ∧ mem x s' := by
  induction l generalizing init with
  | nil =>
    simp only [List.forIn_nil, pure, Except.pure, Except.ok.injEq] at h
    subst h
    exact absurd hx hn
  | cons b l ih =>
    rw [List.forIn_cons] at h
    obtain ⟨r, hr, h⟩ := bind_ok.mp h
    cases r with
    | done s' => exact absurd hr (hy b init s')
    | yield s' =>
      simp only at h
      by_cases hs' : mem x s'
      · exact ⟨b, List.mem_cons_self, init, s', hr, hn, hs'⟩
      · obtain ⟨a, ha, s, s'', hf, hns, hms⟩ := ih h hs'
        exact ⟨a, List.mem_cons_of_mem _ ha, s, s'', hf, hns, hms⟩

/-- A filter that ran to its end decided each element, and its result holds each value it kept. -/
theorem filterMapM_ok {f : α → Except ε (Option β)} :
    ∀ {l : List α} {res : List β}, l.filterMapM f = .ok res →
      ∀ a ∈ l, ∃ o, f a = .ok o ∧ ∀ b, o = some b → b ∈ res
  | [], _, _ => fun a ha => absurd ha List.not_mem_nil
  | x :: l, res, h => by
    rw [List.filterMapM_cons] at h
    obtain ⟨o, ho, h⟩ := bind_ok.mp h
    intro a ha
    cases o with
    | none =>
      rcases List.mem_cons.mp ha with rfl | ha
      · exact ⟨none, ho, fun b hb => by cases hb⟩
      · exact filterMapM_ok h a ha
    | some b =>
      obtain ⟨rest, hrest, h⟩ := bind_ok.mp h
      simp only [pure, Except.pure, Except.ok.injEq] at h
      subst h
      rcases List.mem_cons.mp ha with rfl | ha
      · exact ⟨some b, ho, fun b' hb' => by cases hb'; exact List.mem_cons_self⟩
      · obtain ⟨o', ho', hin⟩ := filterMapM_ok hrest a ha
        exact ⟨o', ho', fun b' hb' => List.mem_cons_of_mem _ (hin b' hb')⟩

end Heka.Sound
