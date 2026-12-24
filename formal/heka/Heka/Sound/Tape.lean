-- SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
-- SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
-- SPDX-License-Identifier: MIT OR Apache-2.0

module

public import Heka.Sound.Block
public import Heka.Sound.Endpoints

/-!
# A callee's tape

G runs a table function on the tape `bind` lays a call's arguments on, and proving that the
callee's trace holds that tape needs its shape. Where the table's inputs read distinct slots, as
`tape` accepted gives (`tape_slots`), the `ℓ`-th input in slot order holds the `ℓ`-th argument as
its type on its slot, and no other slot holds a value (`bind_tape`, through `bind_spec`). `bind`
takes as many arguments as the table has inputs (`bind_some`).

The inputs in slot order are the table's input nodes sorted by slot (`inputsBySlot_slotted`,
through `slottedFrom`). Each is an input node of the table (`inputsBySlot_node`), every input node
is among them (`input_mem`), and the callee's input types follow them (`calleeInputs_get`). `bind`
sets each input's slot of an empty tape in turn, and setting distinct places of a list leaves each
the value set there and every other place as it was (`foldl_set_at`, `foldl_set_other`).
-/

@[expose] public section

namespace Heka.Sound

open Statement Hekate Heka.Check

/-- Setting places of a list other than `s` leaves place `s` as it was. -/
theorem foldl_set_other {α : Type} :
    ∀ (L : List (ℕ × α)) (t : List α) (s : ℕ), s ∉ L.map (·.1) →
      (L.foldl (fun t p => t.set p.1 p.2) t)[s]? = t[s]?
  | [], _, _, _ => rfl
  | y :: L, t, s, hs => by
    rw [List.map_cons, List.mem_cons, not_or] at hs
    rw [List.foldl_cons, foldl_set_other L _ s hs.2, List.getElem?_set_ne (Ne.symm hs.1)]

/-- Setting distinct places of a list, each below its length, leaves at each place the value
set there. -/
theorem foldl_set_at {α : Type} :
    ∀ (L : List (ℕ × α)) (t : List α), (L.map (·.1)).Nodup → (∀ x ∈ L, x.1 < t.length) →
      ∀ x ∈ L, (L.foldl (fun t p => t.set p.1 p.2) t)[x.1]? = some x.2
  | [], _, _, _, x, hx => absurd hx (by simp)
  | y :: L, t, hnd, hlt, x, hx => by
    rw [List.map_cons, List.nodup_cons] at hnd
    rw [List.foldl_cons]
    rcases List.mem_cons.mp hx with rfl | hx
    · rw [foldl_set_other L _ x.1 hnd.1, List.getElem?_set_self (hlt x List.mem_cons_self)]
    · exact foldl_set_at L _ hnd.2 (fun z hz => by simpa using hlt z (List.mem_cons_of_mem _ hz))
        x hx

/-- The inputs among nodes `N`, the first of them node `first + j` of their table, each with its
slot. -/
def slottedFrom (N : List Graph.Node) (first j : ℕ) : List (ℕ × ℕ) :=
  (N.zipIdx j).filterMap fun (node, k) =>
    match node.op with
    | .input slot => some (slot, first + k)
    | _ => none

theorem inputsBySlot_slotted (table : Graph.Table) (first : ℕ) :
    inputsBySlot table first =
      ((slottedFrom table.nodes first 0).mergeSort fun a c => a.1 ≤ c.1).map (·.2) := rfl

theorem slottedFrom_mem {first : ℕ} :
    ∀ {N : List Graph.Node} {j : ℕ} {x : ℕ × ℕ}, x ∈ slottedFrom N first j →
      ∃ k, ∃ hk : k < N.length, N[k].op = .input x.1 ∧ x.2 = first + (j + k)
  | [], _, _, hx => absurd hx (by simp [slottedFrom])
  | node :: N, j, x, hx => by
    unfold slottedFrom at hx
    rw [List.zipIdx_cons, List.filterMap_cons] at hx
    cases hop : node.op <;> simp only [hop] at hx
    case input slot =>
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ⟨0, by simp, by simpa using hop, by simp⟩
      · obtain ⟨k, hk, hop', he⟩ := slottedFrom_mem hx
        exact ⟨k + 1, by simpa using hk, by simpa using hop', by rw [he]; omega⟩
    all_goals
      obtain ⟨k, hk, hop', he⟩ := slottedFrom_mem hx
      exact ⟨k + 1, by simpa using hk, by simpa using hop', by rw [he]; omega⟩

theorem slottedFrom_input {first : ℕ} :
    ∀ {N : List Graph.Node} {j k : ℕ} (hk : k < N.length) {slot : ℕ},
      N[k].op = .input slot → (slot, first + (j + k)) ∈ slottedFrom N first j
  | [], _, _, hk, _, _ => absurd hk (by simp)
  | node :: N, j, k, hk, slot, hop => by
    unfold slottedFrom
    rw [List.zipIdx_cons, List.filterMap_cons]
    cases k with
    | zero =>
      simp only [List.getElem_cons_zero] at hop
      simp [hop]
    | succ k =>
      have ih := slottedFrom_input (first := first) (N := N) (j := j + 1) (by simpa using hk)
        (slot := slot) (by simpa using hop)
      unfold slottedFrom at ih
      rw [show j + 1 + k = j + (k + 1) by omega] at ih
      cases hop' : node.op <;> simp only [hop'] <;> simp [ih]

theorem slotted_map (first : ℕ) (look : ℕ → Graph.Scalar) :
    ∀ (N : List Graph.Node) (j : ℕ), (∀ k (hk : k < N.length), look (first + (j + k)) = N[k].ty) →
      (slottedFrom N first j).map (fun x => (x.1, look x.2)) =
      N.filterMap fun node =>
        match node.op with
        | .input slot => some (slot, node.ty)
        | _ => none
  | [], _, _ => rfl
  | node :: N, j, hlook => by
    have h0 := hlook 0 (by simp)
    simp only [Nat.add_zero, List.getElem_cons_zero] at h0
    have ih := slotted_map first look N (j + 1) fun k hk => by
      have := hlook (k + 1) (by simpa using hk)
      simpa [Nat.add_assoc, Nat.add_comm 1 k] using this
    unfold slottedFrom at ih ⊢
    rw [List.zipIdx_cons, List.filterMap_cons, List.filterMap_cons]
    cases hop : node.op <;> simp [hop, ih, h0]

/-- The slots of a table's inputs, each first among the slots its reader takes. -/
theorem slotted_sublist {first : ℕ} {W : Graph.Node → List ℕ}
    (hW : ∀ node slot, node.op = .input slot → ∃ rest, W node = slot :: rest) :
    ∀ (N : List Graph.Node) (j : ℕ), ((slottedFrom N first j).map (·.1)).Sublist (N.flatMap W)
  | [], _ => by simp [slottedFrom]
  | node :: N, j => by
    have ih := slotted_sublist (first := first) hW N (j + 1)
    unfold slottedFrom at ih ⊢
    rw [List.zipIdx_cons, List.filterMap_cons, List.flatMap_cons]
    cases hop : node.op <;> simp only [hop]
    case input slot =>
      obtain ⟨rest, hr⟩ := hW node slot hop
      rw [hr, List.map_cons, List.cons_append]
      exact List.Sublist.cons_cons _ (ih.trans (List.sublist_append_right _ _))
    all_goals exact ih.trans (List.sublist_append_right _ _)

/-- Each entry of a table's inputs in slot order is one of its input nodes. -/
theorem inputsBySlot_node {table : Graph.Table} {first j : ℕ}
    (hj : j < (inputsBySlot table first).length) :
    ∃ k, ∃ hk : k < table.nodes.length, (inputsBySlot table first)[j] = first + k ∧
      ∃ slot, table.nodes[k].op = .input slot := by
  have hm : (inputsBySlot table first)[j] ∈
      ((slottedFrom table.nodes first 0).mergeSort fun a c => a.1 ≤ c.1).map (·.2) := by
    rw [← inputsBySlot_slotted]
    exact List.getElem_mem hj
  obtain ⟨x, hx, hxe⟩ := List.mem_map.mp hm
  obtain ⟨k, hk, hop, he⟩ := slottedFrom_mem ((List.mergeSort_perm _ _).subset hx)
  exact ⟨k, hk, by rw [← hxe, he, Nat.zero_add], _, hop⟩

/-- An input of a table sits among its inputs in slot order. -/
theorem input_mem {table : Graph.Table} {first k : ℕ} (hk : k < table.nodes.length) {slot : ℕ}
    (hop : table.nodes[k].op = .input slot) :
    ∃ ℓ, ∃ hℓ : ℓ < (inputsBySlot table first).length,
      (inputsBySlot table first)[ℓ] = first + k := by
  have hmem := slottedFrom_input (first := first) (j := 0) hk hop
  rw [Nat.zero_add] at hmem
  have hS := (List.mergeSort_perm (slottedFrom table.nodes first 0)
    (fun a c => decide (a.1 ≤ c.1))).symm.subset hmem
  have : first + k ∈ inputsBySlot table first := by
    rw [inputsBySlot_slotted]
    exact List.mem_map.mpr ⟨_, hS, rfl⟩
  obtain ⟨ℓ, hℓ, he⟩ := List.getElem_of_mem this
  exact ⟨ℓ, hℓ, he⟩

/-- `tape` accepted: a table's inputs read distinct slots. -/
theorem tape_slots {env : Env} (h : tape env = .ok ()) (first j : ℕ) :
    ((slottedFrom env.table.nodes first j).map (·.1)).Nodup := by
  unfold tape at h
  simp only at h
  obtain ⟨⟨⟩, h, -⟩ := bind_ok.mp h
  rw [require_ok, Option.isNone_iff_eq_none, Option.map_eq_none_iff] at h
  refine (slotted_sublist (first := first) ?_ env.table.nodes j).nodup (nodup_of_mergeSort h)
  intro node slot hop
  rw [hop]
  cases node.ty with
  | field t => cases t <;> exact ⟨_, rfl⟩
  | word w => exact ⟨_, rfl⟩
  | int i => exact ⟨_, rfl⟩

/-- `tape` accepted: a table's inputs sit at table top. -/
theorem tape_top {env : Env} (h : tape env = .ok ()) :
    ∀ m ∈ inputsBySlot env.table env.base.nodes,
      (env.scopes[m - env.base.nodes]?).getD none = none := by
  unfold tape at h
  simp only at h
  obtain ⟨⟨⟩, -, h⟩ := bind_ok.mp h
  obtain ⟨⟨⟩, -, h⟩ := bind_ok.mp h
  obtain ⟨⟨⟩, -, h⟩ := bind_ok.mp h
  obtain ⟨⟨⟩, -, h⟩ := bind_ok.mp h
  obtain ⟨⟨⟩, h, -⟩ := bind_ok.mp h
  rw [require_ok, List.all_eq_true] at h
  exact fun m hm => by simpa using h m hm

/-- `bind` accepted: its inputs are the table's in slot order, each with its type. -/
theorem bind_spec {p : Graph.Placed} {args : List Graph.Operand}
    {tape : List (Option Graph.Value)} (h : p.bind args = some tape) :
    ∃ I : List (ℕ × Graph.Scalar),
      I = ((slottedFrom p.table.nodes p.node 0).mergeSort fun a c => a.1 ≤ c.1).map
        (fun x => (x.1, ((p.table.nodes[x.2 - p.node]?).map (·.ty)).getD (.int 0))) ∧
      I.length = args.length ∧
      tape = (I.zip args).foldl (fun tape x => tape.set x.1.1 (x.2.typed x.1.2))
        (List.replicate ((I.map (·.1 + 1)).foldl max 0) none) := by
  unfold Graph.Placed.bind at h
  simp only at h
  generalize hI : List.mergeSort (List.filterMap _ p.table.nodes) _ = I at h
  split at h
  · rename_i hlen
    simp only [Option.some.injEq] at h
    refine ⟨I, ?_, hlen, h.symm⟩
    rw [← hI, List.map_mergeSort (r := fun (a c : ℕ × ℕ) => decide (a.1 ≤ c.1))
      (s := fun (a c : ℕ × Graph.Scalar) => decide (a.1 ≤ c.1)) (fun a _ b _ => rfl)]
    rw [slotted_map p.node (fun m => ((p.table.nodes[m - p.node]?).map (·.ty)).getD (.int 0))
      p.table.nodes 0 fun k hk => by simp [List.getElem?_eq_getElem hk]]
    rfl
  · cases h

/-- `bind` accepted on a table whose inputs read distinct slots: the `ℓ`-th input in slot order
holds the `ℓ`-th argument as its type on its slot, and no other slot holds a value. -/
theorem bind_tape {p : Graph.Placed} {args : List Graph.Operand}
    {tape : List (Option Graph.Value)} (h : p.bind args = some tape)
    (hnd : ((slottedFrom p.table.nodes p.node 0).map (·.1)).Nodup) :
    (inputsBySlot p.table p.node).length = args.length ∧
    (∀ ℓ (h1 : ℓ < (inputsBySlot p.table p.node).length) (h2 : ℓ < args.length),
      ∃ k slot, ∃ hk : k < p.table.nodes.length,
        (inputsBySlot p.table p.node)[ℓ] = p.node + k ∧ p.table.nodes[k].op = .input slot ∧
        tape[slot]? = some (args[ℓ].typed p.table.nodes[k].ty)) ∧
    ∀ s v, (tape[s]?).join = some v → ∃ ℓ, ∃ (h1 : ℓ < (inputsBySlot p.table p.node).length)
      (h2 : ℓ < args.length) (k : ℕ) (hk : k < p.table.nodes.length),
      (inputsBySlot p.table p.node)[ℓ] = p.node + k ∧ p.table.nodes[k].op = .input s ∧
        args[ℓ].typed p.table.nodes[k].ty = some v := by
  obtain ⟨I, hI, hlen, htape⟩ := bind_spec h
  set S := (slottedFrom p.table.nodes p.node 0).mergeSort fun a c => a.1 ≤ c.1 with hS
  have hperm : S.Perm (slottedFrom p.table.nodes p.node 0) := List.mergeSort_perm _ _
  have hinS : inputsBySlot p.table p.node = S.map (·.2) := inputsBySlot_slotted _ _
  have hSlen : S.length = I.length := by rw [hI, List.length_map]
  have hnodeS : ∀ ℓ (hℓ : ℓ < S.length), ∃ k, ∃ hk : k < p.table.nodes.length,
      p.table.nodes[k].op = .input S[ℓ].1 ∧ S[ℓ].2 = p.node + k := by
    intro ℓ hℓ
    obtain ⟨k, hk, hop, he⟩ := slottedFrom_mem (hperm.subset (List.getElem_mem hℓ))
    exact ⟨k, hk, hop, by rw [he, Nat.zero_add]⟩
  have hIℓ : ∀ ℓ (hℓ : ℓ < I.length) (hℓ' : ℓ < S.length), I[ℓ] =
      (S[ℓ].1, ((p.table.nodes[S[ℓ].2 - p.node]?).map (·.ty)).getD (.int 0)) := by
    intro ℓ hℓ hℓ'
    simp only [hI, List.getElem_map]
  have hnd' : (I.map (·.1)).Nodup := by
    have : I.map (·.1) = S.map (·.1) := by rw [hI, List.map_map]; rfl
    rw [this]
    exact (hperm.map _).nodup_iff.mpr hnd
  set pairs := (I.zip args).map fun x => (x.1.1, x.2.typed x.1.2) with hpairs
  have hpairs1 : pairs.map (·.1) = I.map (·.1) := by
    rw [hpairs, List.map_map]
    rw [show ((fun x : ℕ × Option Graph.Value => x.1) ∘
        fun x : (ℕ × Graph.Scalar) × Graph.Operand => (x.1.1, x.2.typed x.1.2)) =
        (fun y : ℕ × Graph.Scalar => y.1) ∘ Prod.fst from rfl, ← List.map_map,
      List.map_fst_zip (by omega)]
  have htape' : tape = pairs.foldl (fun t q => t.set q.1 q.2)
      (List.replicate ((I.map (·.1 + 1)).foldl max 0) none) := by
    rw [htape, hpairs]
    simp only [List.foldl_map]
  have hbound : ∀ x ∈ pairs, x.1 < (List.replicate ((I.map (·.1 + 1)).foldl max 0)
      (none : Option Graph.Value)).length := by
    intro x hx
    rw [List.length_replicate]
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    have hyI : y.1 ∈ I := (List.of_mem_zip hy).1
    have := le_foldl_max (fun x : ℕ × Graph.Scalar => x.1 + 1) I 0 y.1 hyI
    rw [List.foldl_map]
    simp only at this ⊢
    omega
  have hnd2 : (pairs.map (·.1)).Nodup := by rw [hpairs1]; exact hnd'
  have hplen : pairs.length = I.length := by
    rw [hpairs, List.length_map, List.length_zip]
    omega
  have hpair : ∀ ℓ (hℓ : ℓ < pairs.length) (hI' : ℓ < I.length) (ha : ℓ < args.length),
      pairs[ℓ] = (I[ℓ].1, args[ℓ].typed I[ℓ].2) := by
    intro ℓ hℓ hI' ha
    simp only [hpairs, List.getElem_map, List.getElem_zip]
  have hlook : ∀ ℓ (hℓ : ℓ < S.length) (hI' : ℓ < I.length) k (hk : k < p.table.nodes.length),
      S[ℓ].2 = p.node + k → I[ℓ] = (S[ℓ].1, p.table.nodes[k].ty) := by
    intro ℓ hℓ hI' k hk he
    rw [hIℓ ℓ hI' hℓ, he, Nat.add_sub_cancel_left, List.getElem?_eq_getElem hk]
    rfl
  have hinlen : (inputsBySlot p.table p.node).length = S.length := by
    rw [hinS, List.length_map]
  refine ⟨by omega, fun ℓ h1 h2 => ?_, fun s v hsv => ?_⟩
  · have hℓS : ℓ < S.length := by omega
    have hℓI : ℓ < I.length := by omega
    obtain ⟨k, hk, hop, he⟩ := hnodeS ℓ hℓS
    refine ⟨k, S[ℓ].1, hk, by simp only [hinS, List.getElem_map, he], hop, ?_⟩
    have hx := foldl_set_at pairs _ hnd2 hbound pairs[ℓ] (List.getElem_mem (by omega))
    rw [← htape', hpair ℓ (by omega) hℓI h2, hlook ℓ hℓS hℓI k hk he] at hx
    exact hx
  · rw [htape'] at hsv
    by_cases hs : s ∈ pairs.map (·.1)
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hs
      obtain ⟨ℓ, hℓ, rfl⟩ := List.getElem_of_mem hx
      have hℓI : ℓ < I.length := by omega
      have hℓS : ℓ < S.length := by omega
      have hℓa : ℓ < args.length := by omega
      obtain ⟨k, hk, hop, he⟩ := hnodeS ℓ hℓS
      have hset := foldl_set_at pairs _ hnd2 hbound pairs[ℓ] (List.getElem_mem hℓ)
      rw [hset] at hsv
      simp only [Option.join_some] at hsv
      rw [hpair ℓ hℓ hℓI hℓa, hlook ℓ hℓS hℓI k hk he] at hsv ⊢
      exact ⟨ℓ, by omega, hℓa, k, hk, by simp only [hinS, List.getElem_map, he], hop, hsv⟩
    · rw [foldl_set_other pairs _ s hs] at hsv
      rw [List.getElem?_replicate] at hsv
      split at hsv <;> simp at hsv

/-- `bind` takes as many arguments as the table has inputs. -/
theorem bind_some {p : Graph.Placed} {args : List Graph.Operand}
    (hlen : (inputsBySlot p.table p.node).length = args.length) :
    ∃ tape, p.bind args = some tape := by
  unfold Graph.Placed.bind
  simp only
  generalize hI : List.mergeSort (List.filterMap _ p.table.nodes) _ = I
  have hIeq : I = ((slottedFrom p.table.nodes p.node 0).mergeSort fun a c => a.1 ≤ c.1).map
      (fun x => (x.1, ((p.table.nodes[x.2 - p.node]?).map (·.ty)).getD (.int 0))) := by
    rw [← hI, List.map_mergeSort (r := fun (a c : ℕ × ℕ) => decide (a.1 ≤ c.1))
      (s := fun (a c : ℕ × Graph.Scalar) => decide (a.1 ≤ c.1)) (fun a _ b _ => rfl)]
    rw [slotted_map p.node (fun m => ((p.table.nodes[m - p.node]?).map (·.ty)).getD (.int 0))
      p.table.nodes 0 fun k hk => by simp [List.getElem?_eq_getElem hk]]
    rfl
  have hIlen : I.length = args.length := by
    rw [hIeq, List.length_map, ← hlen, inputsBySlot_slotted, List.length_map]
  split
  · exact ⟨_, rfl⟩
  · rename_i hne
    exact absurd hIlen hne

theorem filterMap_all_some {α β : Type} {f : α → Option β} :
    ∀ {l : List α}, (∀ x ∈ l, ∃ y, f x = some y) →
      (l.filterMap f).length = l.length ∧
        ∀ i (h1 : i < l.length) (h2 : i < (l.filterMap f).length), f l[i] = some (l.filterMap f)[i]
  | [], _ => ⟨rfl, fun i h1 => absurd h1 (Nat.not_lt_zero _)⟩
  | x :: l, h => by
    obtain ⟨y, hy⟩ := h x List.mem_cons_self
    obtain ⟨hlen, hall⟩ := filterMap_all_some (l := l) fun z hz => h z (List.mem_cons_of_mem _ hz)
    rw [List.filterMap_cons, hy]
    refine ⟨by simp [hlen], fun i h1 h2 => ?_⟩
    cases i with
    | zero => simpa using hy
    | succ i => simpa using hall i (by simpa using h1) (by simpa using h2)

/-- A callee's input types in slot order, read off its inputs. -/
theorem calleeInputs_get {g : Graph} {callee : Graph.Table} {u : ℕ} :
    (calleeInputs g callee u).length = (inputsBySlot callee (base g u).nodes).length ∧
    ∀ ℓ (h1 : ℓ < (inputsBySlot callee (base g u).nodes).length)
      (h2 : ℓ < (calleeInputs g callee u).length) k (hk : k < callee.nodes.length),
      (inputsBySlot callee (base g u).nodes)[ℓ] = (base g u).nodes + k →
      (calleeInputs g callee u)[ℓ] = callee.nodes[k].ty := by
  have hsome : ∀ m ∈ inputsBySlot callee (base g u).nodes,
      ∃ y, (callee.nodes[m - (base g u).nodes]?).map (·.ty) = some y := by
    intro m hm
    rw [inputsBySlot_slotted] at hm
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hm
    obtain ⟨k, hk, -, he⟩ := slottedFrom_mem ((List.mergeSort_perm _ _).subset hx)
    rw [he, Nat.zero_add, Nat.add_sub_cancel_left, List.getElem?_eq_getElem hk]
    exact ⟨_, rfl⟩
  obtain ⟨hlen, hall⟩ := filterMap_all_some hsome
  refine ⟨hlen, fun ℓ h1 h2 k hk he => ?_⟩
  have := hall ℓ h1 h2
  rw [he, Nat.add_sub_cancel_left, List.getElem?_eq_getElem hk, Option.map_some,
    Option.some.injEq] at this
  exact this.symm

end Heka.Sound
