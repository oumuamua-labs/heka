-- SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
-- SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
-- SPDX-License-Identifier: MIT OR Apache-2.0

module

public import Heka.Sound.Held.Callees
public import Heka.Sound.Publics
public import Heka.Sound.TapeBus

/-!
# One value for each tape slot

G's run reads the circuit's tape slot by slot, and the tape the proof builds for the main table must
hold at each slot one value that every reader of the slot holds on the trace. A slot has up to three
kinds of reader. An input of the circuit's body reads it, an element of a node's tape reads it, and
a stream a call passes by tape hands it to an input of the callee, in one block of the callee for
each run of the call. This module proves that each slot has one such value (`Held.Seat.slot_value`).

Each node states what it asks of a slot's value as `Held.NodeWant`. An input asks for the value
its own cells hold, or the value of the one stream row that reads it (`Held.InputWant`). A node
with a tape asks for a value of its type, the one its cells hold in the element's iteration
where it is a stream (`Held.ElementWant`). A stream passed by tape asks that the callee's
input hold the value in the block that answers the pass on the slot (`PassedWant`). The pass
is a frame its call runs in, ranked by its place among those frames (`Held.Seat.passed_call`).
Taken alone, each node has a value that meets its demand (`Held.Seat.node_solo`).

Two readers of one slot need the tape bus. `bindings` accepts them only bound, a follower
and a holder of one type whose keys open alike on the slot, and never three on one slot
(`BoundAt`, `bound_three`). The cells of two lanes bound in this way hold one value
(`TapeWalk.bound_values`), and the cell of a lane decides the demand of the lane's node or
the demand is free (`TapeWalk.Tied`, `Held.Seat.node_cell`). The value in one reader's cell
therefore meets the demand of the other (`TapeWalk.tied_bound`), and all the readers that
read a slot as the first slot of an element have a common value (`TapeWalk.claims_met`).

`Held.Seat.slot_value` reads this off the readers `bindings` checks on the circuit's body
(`Readers`). Every node with a demand on a slot has a reader that reads the slot as the first
slot of an element. One kind of reader stands outside `TapeWalk.claims_met`, the whole
tape of a stream passed by tape. Its demand is on its type alone, and `bindings` types it
like every reader it meets. The value of the slot is the one the main table's tape holds
there. A `gf256` value takes the next slot too, which no reader reads as the first slot of
an element, and the demand of a stream passed by tape is what hands each callee its inputs.
-/

@[expose] public section

namespace Heka.Sound

open Statement Hekate Heka.Check

variable {cutBound : ℕ}

namespace TapeWalk

variable {g : Graph} {π : Program} {c : Certificate}

/-- Emit `u` of lane `a` decides demand `D` on the values of type `ty`. The lane
is a seat's, the slots of its cell hold on the row of the emit the whole of
some value of the type that fits it, and `D` holds of every such value. -/
def Tied (W : TapeWalk g π c cutBound) (T : ℕ → ℕ → ℕ → GF256) (a : Lane) (u : ℕ)
    (ty : Graph.Scalar) (D : Graph.Value → Prop) : Prop :=
  ∃ (q i m : ℕ) (hi : i < (seated g c q).length) (t : Table) (n : ℕ) (lcs : Array LoopClasses)
    (cl : ClassLiveness) (sl : List Slot),
    W.Checked hi t n lcs cl ∧ (W.lanes q i)[m]? = some a ∧
    ownSlots (seatEnv (Context.of g) (seated g c q)[i] lcs) (seated g c q)[i].body
      (seated g c q)[i].offsets a.cell = .ok sl ∧
    (∃ w : Graph.Value, w.scalar = ty ∧ Fits w ∧
      wholeOf ty (sl.map (slotOn (t.virtualTrace (T q)) (a.row + a.rows * u))) = face w) ∧
    ∀ w : Graph.Value, w.scalar = ty → Fits w →
      wholeOf ty (sl.map (slotOn (t.virtualTrace (T q)) (a.row + a.rows * u))) = face w → D w

/-- Two lanes in different roles whose keys agree on two emits share the value of their
cells. Where the cell of one decides a demand on a type, and the cell of the other decides
a second or the second is free, one value of the type that fits it meets both demands. -/
theorem tied_bound (W : TapeWalk g π c cutBound) (hcheck : check g π c cutBound = .ok ())
    {hs : Heights} {pub : List GF256} {T : ℕ → ℕ → ℕ → GF256} (hsat : Sat π hs pub T)
    {a b : Lane} {u v : ℕ} {ty : Graph.Scalar} {Da Db : Graph.Value → Prop}
    (ha : W.Tied T a u ty Da)
    (hb : W.Tied T b v ty Db ∨ ∀ w : Graph.Value, w.scalar = ty → Fits w → Db w)
    (hr : a.role ≠ b.role) (hu : u < a.count) (hv : v < b.count)
    (hkey : a.keyAt u = b.keyAt v) :
    ∃ w : Graph.Value, w.scalar = ty ∧ Fits w ∧ Da w ∧ Db w := by
  obtain ⟨qa, ia, ma, hia, ta, na, lcsa, cla, sla, hCa, hLa, hsla, ⟨w, hws, hfit, hwa⟩, hDa⟩ := ha
  refine ⟨w, hws, hfit, hDa w hws hfit hwa, ?_⟩
  rcases hb with ⟨qb, ib, mb, hib, tb, nb, lcsb, clb, slb, hCb, hLb, hslb, -, hDb⟩ | hfree
  · refine hDb w hws hfit ?_
    cases hra : a.role with
    | holder =>
      cases hrb : b.role with
      | holder => exact absurd (hra.trans hrb.symm) hr
      | follower =>
        rw [W.bound_values hcheck hsat hCb hCa hLb hLa hrb hra hv hu hkey.symm hslb hsla]
        exact hwa
    | follower =>
      cases hrb : b.role with
      | follower => exact absurd (hra.trans hrb.symm) hr
      | holder =>
        rw [← W.bound_values hcheck hsat hCa hCb hLa hLb hra hrb hu hv hkey hsla hslb]
        exact hwa
  · exact hfree w hws hfit

/-- Readers that `C` picks among ones apart from each other, all reading slot `p` as
the first slot of an element, share a value. Where each has a value of its type that
meets its demand `D`, and its one lane on the slot decides the demand or leaves it
free, one value fits its level, meets every demand and has every reader's type. -/
theorem claims_met (W : TapeWalk g π c cutBound) (hcheck : check g π c cutBound = .ok ())
    {hs : Heights} {pub : List GF256} {T : ℕ → ℕ → ℕ → GF256} (hsat : Sat π hs pub T)
    {rs : List TapeReader} (hap : rs.Pairwise Apart) {p : ℕ} {C : TapeReader → Prop}
    {D : TapeReader → Graph.Value → Prop} (hlow : ∀ A, C A → A ∈ rs ∧ A.low p)
    (hsolo : ∀ A, C A → ∃ w : Graph.Value, w.scalar = A.ty ∧ Fits w ∧ D A w)
    (hcell : ∀ A, C A → ∀ a, A.lanes.filter (·.emits.contains p) = [a] →
      W.Tied T a (a.emitOf p) A.ty (D A) ∨ ∀ w : Graph.Value, w.scalar = A.ty → Fits w → D A w)
    {A₀ : TapeReader} (h₀ : C A₀) :
    ∃ w : Graph.Value, Fits w ∧ ∀ A, C A → D A w ∧ w.scalar = A.ty := by
  by_cases hall : ∀ A, C A → A = A₀
  · obtain ⟨w, hws, hfit, hD⟩ := hsolo A₀ h₀
    refine ⟨w, hfit, fun A h => ?_⟩
    obtain rfl := hall A h
    exact ⟨hD, hws⟩
  · obtain ⟨A₁, hall⟩ := not_forall.mp hall
    obtain ⟨h₁, hne⟩ := Classical.not_imp.mp hall
    obtain ⟨hm₀, hl₀⟩ := hlow A₀ h₀
    obtain ⟨hm₁, hl₁⟩ := hlow A₁ h₁
    have hb : BoundAt p A₀ A₁ := by
      rcases bound_of_pairwise hap hm₀ hm₁ hl₀ hl₁ with e | hb
      · exact absurd e.symm hne
      · exact hb
    have hb' := hb
    obtain ⟨hty, a, b, hfa, hfb, hrole, hkey⟩ := hb'
    have hemit : ∀ {ls : List Lane} {x : Lane}, ls.filter (·.emits.contains p) = [x] →
        x.emitOf p < x.count := by
      intro ls x hx
      have hmem : x ∈ ls.filter (·.emits.contains p) := by rw [hx]; exact List.mem_singleton_self x
      exact (emitOf_mem (contains_iff_mem.mp (List.mem_filter.mp hmem).2)).1
    have hfin : ∀ w : Graph.Value, w.scalar = A₀.ty → Fits w → D A₀ w → D A₁ w →
        ∃ w : Graph.Value, Fits w ∧ ∀ A, C A → D A w ∧ w.scalar = A.ty := by
      intro w hws hfit hD₀ hD₁
      refine ⟨w, hfit, fun A h => ?_⟩
      by_cases e₀ : A = A₀
      · subst e₀
        exact ⟨hD₀, hws⟩
      · by_cases e₁ : A = A₁
        · subst e₁
          exact ⟨hD₁, hws.trans hty⟩
        · obtain ⟨hm, hl⟩ := hlow A h
          have b₀ : BoundAt p A₀ A :=
            (bound_of_pairwise hap hm₀ hm hl₀ hl).resolve_left fun e => e₀ e.symm
          have b₁ : BoundAt p A₁ A :=
            (bound_of_pairwise hap hm₁ hm hl₁ hl).resolve_left fun e => e₁ e.symm
          exact (bound_three hb b₀ b₁).elim
    rcases hcell A₀ h₀ a hfa with ha | ha
    · have hb₁ := hcell A₁ h₁ b hfb
      rw [← hty] at hb₁
      obtain ⟨w, hws, hfit, hD₀, hD₁⟩ :=
        W.tied_bound hcheck hsat ha hb₁ hrole (hemit hfa) (hemit hfb) hkey
      exact hfin w hws hfit hD₀ hD₁
    · rcases hcell A₁ h₁ b hfb with hb₁ | hb₁
      · rw [← hty] at hb₁
        obtain ⟨w, hws, hfit, hD₁, hD₀⟩ := W.tied_bound hcheck hsat hb₁
          (.inr ha) (fun e => hrole e.symm) (hemit hfb) (hemit hfa) hkey.symm
        exact hfin w hws hfit hD₀ hD₁
      · obtain ⟨w, hws, hfit, -⟩ := hsolo A₀ h₀
        exact hfin w hws hfit (ha w hws hfit) (hb₁ w (hws.trans hty) hfit)

end TapeWalk

/-- Input `k` of the table reads tape slot `p`. -/
def inputAt (env : Env) (p k : ℕ) : Prop :=
  ∃ hk : k < env.table.nodes.length, env.table.nodes[k].op = .input p

/-- Element `j` of tape `x` of the table, a tape of one of its nodes, reads tape slot `p`. -/
def elementAt (env : Env) (p : ℕ) (x : ℕ × Graph.Tape) (j : ℕ) : Prop :=
  x ∈ env.table.tapes ∧ x.1 - env.base.nodes < env.table.nodes.length ∧ j < x.2.count ∧
    (p : ℤ) = (x.2.base : ℤ) + x.2.stride * j

/-- Value element `j` of tape `x` of a held seat may take. It fits its level and has
the type of the tape's node. Where the node is a stream whose tape is `x`, with a frame for
the element's iteration whose row lies on the trace, the stream's faces hold it on that row. -/
def Held.ElementWant (H : Held) (x : ℕ × Graph.Tape) (j : ℕ) (v : Graph.Value) : Prop :=
  Fits v ∧ ∀ node, H.env.table.nodes[x.1 - H.env.base.nodes]? = some node →
    v.scalar = node.ty ∧
    (node.op = .stream → H.env.table.tapes.find? (·.1 == x.1) = some x →
      (H.env.frames.at ((H.env.scopes[x.1 - H.env.base.nodes]?).getD none)
        (x.2.first + j)).isSome = true →
      H.row (x.1 - H.env.base.nodes) (x.2.first + j) < 2 ^ H.nv →
      Hold (H.view (H.row (x.1 - H.env.base.nodes) (x.2.first + j)))
        (H.faces.getD (x.1 - H.env.base.nodes) default) v)

/-- Held seat for each block of each seat of Π, on
traces Π satisfies, chosen once for a whole proof. -/
structure SeatBlocks (g : Graph) (π : Program) (c : Certificate) (cutBound : ℕ) (hs : Heights)
    (pub : List GF256) (T : ℕ → ℕ → ℕ → GF256) where
  held : ∀ (q i : ℕ) (hi : i < (seated g c q).length) (blk : ℕ),
    blk < (seated g c q)[i].height.blocks → Held
  seat : ∀ (q i : ℕ) (hi : i < (seated g c q).length) (blk : ℕ)
    (hblk : blk < (seated g c q)[i].height.blocks),
    (held q i hi blk hblk).Seat g π c cutBound hs pub T q i
  blk : ∀ (q i : ℕ) (hi : i < (seated g c q).length) (blk : ℕ)
    (hblk : blk < (seated g c q)[i].height.blocks), (held q i hi blk hblk).blk = blk

/-- On a program `check` accepts and traces Π satisfies, each block of each seat has a held seat. -/
theorem seat_blocks {g : Graph} {π : Program} {c : Certificate}
    (hcheck : check g π c cutBound = .ok ()) {hs : Heights} {pub : List GF256}
    {T : ℕ → ℕ → ℕ → GF256} (hsat : Sat π hs pub T) :
    Nonempty (SeatBlocks g π c cutBound hs pub T) :=
  ⟨⟨fun _ _ hi _ hblk => Classical.choose (Held.seat_exists hcheck hsat hi hblk),
    fun _ _ hi _ hblk => (Classical.choose_spec (Held.seat_exists hcheck hsat hi hblk)).1,
    fun _ _ hi _ hblk => (Classical.choose_spec (Held.seat_exists hcheck hsat hi hblk)).2⟩⟩

/-- What stream `n` of the circuit's body, where a call passes it by tape, asks of
the value `v` of tape slot `s`. For each pass of the stream that reads the slot,
the readers of the callee's input the stream feeds hold `v` (`Held.InputWant`) in
the block of the callee's seat that the pass's rank names past the call's first. -/
def PassedWant {g : Graph} {π : Program} {c : Certificate} {hs : Heights} {pub : List GF256}
    {T : ℕ → ℕ → ℕ → GF256} (W : TapeWalk g π c cutBound)
    (X : SeatBlocks g π c cutBound hs pub T) (n s : ℕ) (v : Graph.Value) : Prop :=
  ∀ (H' : PassedStream) (p rank qu iu blk k : ℕ) (hiu : iu < (seated g c qu).length)
    (hblk : blk < (seated g c qu)[iu].height.blocks),
    H' ∈ W.passed → H'.stream = n → runRank H'.runs p = some rank →
    (s : ℤ) = tapeSlot H'.tape p → (seated g c qu)[iu].index = H'.callee →
    blk = H'.first + rank → H'.input = (base g H'.callee).nodes + k →
    (X.held qu iu hiu blk hblk).InputWant k v

/-- What node `n` of the circuit's body asks of the value `v` of tape slot `p`, in each way it
reads the tape. As an input on the slot it asks `Held.InputWant`, as the node of a tape with
an element on the slot `Held.ElementWant`, and as a stream passed by tape `PassedWant`. -/
def Held.NodeWant {g : Graph} {π : Program} {c : Certificate} {hs : Heights} {pub : List GF256}
    {T : ℕ → ℕ → ℕ → GF256} (H : Held) (W : TapeWalk g π c cutBound)
    (X : SeatBlocks g π c cutBound hs pub T) (n p : ℕ) (v : Graph.Value) : Prop :=
  (inputAt H.env p n → H.InputWant n v) ∧
    (∀ x j, elementAt H.env p x j → x.1 = n → H.ElementWant x j v) ∧ PassedWant W X n p v

/-- Faces of a node C commits hold, on each row of
the trace, some value of the node's type that fits it. -/
theorem Held.committed_value {H : Held} (hf : H.Facts) {k : ℕ} {p : Certificate.Place}
    (hfo : faceOf H.env k = some p) (hk : k < H.env.table.nodes.length) {R : ℕ}
    (hR : R < 2 ^ H.nv) :
    ∃ v : Graph.Value, v.scalar = H.env.table.nodes[k].ty ∧ Fits v ∧
      Hold (H.view R) (H.faces.getD k default) v := by
  rw [faceOf_eq] at hfo
  have hp : p ∈ H.env.body.faces := List.mem_of_find?_eq_some hfo
  have hpidx : p.index = H.env.base.nodes + k := by simpa using List.find?_some hfo
  rw [faces_committed hf.pass hf.facesOk hk hp hpidx hfo]
  simp only [Held.view_through]
  exact hf.placedSome p hp _
    (by rw [hpidx, Nat.add_sub_cancel_left, List.getElem?_eq_getElem hk]) R hR

/-- Each node has a value of its type that fits it. -/
theorem Held.typed_value {H : Held} (hf : H.Facts) {k : ℕ} (hk : k < H.env.table.nodes.length) :
    ∃ v : Graph.Value, v.scalar = H.env.table.nodes[k].ty ∧ Fits v := by
  obtain ⟨v, hv, hfit, -, -⟩ :=
    ofNumber_fits (hf.arith _ (List.getElem_mem hk)) (n := 0) (Nat.two_pow_pos _)
  exact ⟨v, ofNumber_scalar hv, hfit⟩

/-- Slots of a node's own cell hold, on each row of the trace,
the whole of some value of the node's type that fits it. -/
theorem Held.own_value {H : Held} (hf : H.Facts) {k : ℕ} (hk : k < H.env.table.nodes.length)
    (hcol : ∀ c, H.env.table.nodes[k].op ≠ .column c) {sl : List Slot}
    (hsl : ownSlots H.env H.env.body H.o (H.env.base.nodes + k) = .ok sl) {R : ℕ}
    (hR : R < 2 ^ H.nv) :
    ∃ v : Graph.Value, v.scalar = H.env.table.nodes[k].ty ∧ Fits v ∧
      wholeOf H.env.table.nodes[k].ty (sl.map (slotOn (H.t.virtualTrace H.P) R)) = face v := by
  have hsl' := hsl
  unfold ownSlots at hsl'
  simp only [Nat.add_sub_cancel_left, Env.nodes_getElem?, List.getElem?_eq_getElem hk] at hsl'
  obtain ⟨-, cs, hkc, -⟩ := argSlots_node hsl'
  rw [Nat.add_sub_cancel_left] at hkc
  obtain ⟨pf, hfo, -⟩ := keyColumns_face hk hcol hkc
  obtain ⟨v, hvs, hfit, hh⟩ := Held.committed_value hf hfo hk hR
  exact ⟨v, hvs, hfit, Held.keyed_whole hf hk hcol hsl hvs hfit hh⟩

/-- Where `tape` accepts, two elements of one tape that read one slot are one element. -/
theorem element_unique {env : Env} (h : tape env = .ok ()) {p : ℕ} {x : ℕ × Graph.Tape}
    {j j' : ℕ} (hj : elementAt env p x j) (hj' : elementAt env p x j') : j = j' := by
  obtain ⟨hx, -, hc, hp⟩ := hj
  obtain ⟨-, -, hc', hp'⟩ := hj'
  by_contra hne
  have hst := tape_moves h hx (by omega)
  have hm : x.2.stride * (j : ℤ) = x.2.stride * (j' : ℤ) := by omega
  have := mul_left_cancel₀ hst hm
  omega

/-- Stream reading an input off its arguments is of the input's type. -/
theorem Held.stream_ty {H : Held} (hf : H.Facts) {s j k : ℕ}
    (hk : k < H.env.table.nodes.length) (hr : streamReads H.env s j (H.env.base.nodes + k)) :
    ∃ hs : s < H.env.table.nodes.length, H.env.table.nodes[s].op = .stream ∧
      H.env.table.nodes[s].ty = H.env.table.nodes[k].ty := by
  obtain ⟨hsop, hst, hsa⟩ := hr
  have hs : s < H.env.table.nodes.length := by
    cases hn : H.env.table.nodes[s]? with
    | none => rw [hn] at hsop; cases hsop
    | some _ => exact (List.getElem?_eq_some_iff.mp hn).1
  have hop : H.env.table.nodes[s].op = .stream := by
    simpa [List.getElem?_eq_getElem hs] using hsop
  refine ⟨hs, hop, ?_⟩
  have hreads := types_stream hf.typesOk hf.tableAt hs hop (by rw [← hf.baseOf]; exact hst)
  rw [← hf.context] at hreads
  have harg : Graph.Arg.node (H.env.base.nodes + k) ∈ H.env.table.nodes[s].args := by
    rw [List.getElem?_eq_getElem hs, Option.bind_some] at hsa
    exact List.mem_of_getElem? hsa
  have hr := hreads _ harg
  have hcx := context_nodes hf.tableAt hk
  rw [← hf.context, ← hf.baseOf] at hcx
  simp only [readsAs, hcx, Option.map_some, Option.getD_some, beq_iff_eq] at hr
  exact hr.symm

theorem slots_two {v : Graph.Value} (h : v.slots = 2) : v.scalar = .field .gf256 := by
  cases v with
  | word w x => simp [Graph.Value.slots] at h
  | field t c => cases t <;> simp_all [Graph.Value.slots, Graph.Value.scalar]

theorem fits_ofBool (b : Bool) : Fits (Graph.Value.ofBool b) := by
  cases b <;> simp [Fits, Graph.Value.ofBool, Graph.Value.number, Graph.Value.width]

/-- Some value of a node's type that fits it is one
every element of the node's tape on slot `p` may take. -/
theorem Held.elementWant_exists {H : Held} (hf : H.Facts) (htape : tape H.env = .ok ()) {k : ℕ}
    (hk : k < H.env.table.nodes.length) (p : ℕ) :
    ∃ v : Graph.Value, v.scalar = H.env.table.nodes[k].ty ∧ Fits v ∧
      ∀ x j, elementAt H.env p x j → x.1 = H.env.base.nodes + k → H.ElementWant x j v := by
  by_cases hex : ∃ x j pf, elementAt H.env p x j ∧ x.1 = H.env.base.nodes + k ∧
      H.env.table.tapes.find? (·.1 == x.1) = some x ∧ faceOf H.env k = some pf ∧
      H.row k (x.2.first + j) < 2 ^ H.nv
  · obtain ⟨x, j, pf, hel, hx, hfind, hfo, hR⟩ := hex
    obtain ⟨v, hs, hfit, hh⟩ := Held.committed_value hf hfo hk hR
    refine ⟨v, hs, hfit, fun x' j' hel' hx' => ⟨hfit, fun node hnode => ?_⟩⟩
    rw [hx', Nat.add_sub_cancel_left, List.getElem?_eq_getElem hk, Option.some.injEq] at hnode
    subst hnode
    refine ⟨hs, fun _ hfind' _ _ => ?_⟩
    have hxx : x' = x := by
      rw [hx'] at hfind'
      rw [hx] at hfind
      exact Option.some.inj (hfind'.symm.trans hfind)
    subst hxx
    obtain rfl := element_unique htape hel' hel
    rw [hx, Nat.add_sub_cancel_left]
    exact hh
  · obtain ⟨v, hs, hfit⟩ := Held.typed_value hf hk
    refine ⟨v, hs, hfit, fun x j hel hx => ⟨hfit, fun node hnode => ?_⟩⟩
    rw [hx, Nat.add_sub_cancel_left, List.getElem?_eq_getElem hk, Option.some.injEq] at hnode
    subst hnode
    refine ⟨hs, fun hop hfind _ hR => ?_⟩
    rw [hx, Nat.add_sub_cancel_left] at hR ⊢
    cases hfo : faceOf H.env k with
    | none => exact Held.faces_free hf hk (.inr hop) hfo _ _
    | some pf => exact absurd ⟨x, j, pf, hel, hx, hfind, hfo, hR⟩ hex

/-- Input that reads a tape slot has a value that its readers hold. -/
theorem Held.inputWant_exists {H : Held} (hf : H.Facts) (htape : tape H.env = .ok ()) {p k : ℕ}
    (hin : inputAt H.env p k) : ∃ v, H.InputWant k v := by
  obtain ⟨hk, hop⟩ := hin
  have hty : ∀ v : Graph.Value, v.scalar = H.env.table.nodes[k].ty →
      v.scalar = ((H.env.table.nodes[k]?).map (·.ty)).getD (.int 0) := fun v hs => by
    rw [List.getElem?_eq_getElem hk, Option.map_some, Option.getD_some, hs]
  cases hfo : faceOf H.env k with
  | some pf =>
    by_cases hR : H.row k 0 < 2 ^ H.nv
    · obtain ⟨v, hs, hfit, hh⟩ := Held.committed_value hf hfo hk hR
      exact ⟨v, hty v hs, hfit, fun _ _ => hh, fun h => absurd (hfo.symm.trans h) (by simp)⟩
    · obtain ⟨v, hs, hfit⟩ := Held.typed_value hf hk
      exact ⟨v, hty v hs, hfit, fun _ h => absurd h hR,
        fun h => absurd (hfo.symm.trans h) (by simp)⟩
  | none =>
    have hmem : H.env.base.nodes + k ∈ inputsBySlot H.env.table H.env.base.nodes := by
      obtain ⟨ℓ, hℓ, he⟩ := input_mem (first := H.env.base.nodes) hk hop
      rw [← he]
      exact List.getElem_mem hℓ
    have hfree : faceOf H.env (H.env.base.nodes + k - H.env.base.nodes) = none := by
      rwa [Nat.add_sub_cancel_left]
    by_cases hex : ∃ s j, streamReads H.env s j (H.env.base.nodes + k) ∧ H.row s j < 2 ^ H.nv
    · obtain ⟨s0, j0, hr0, hR0⟩ := hex
      obtain ⟨hs0, hop0, hty0⟩ := Held.stream_ty hf hk hr0
      obtain ⟨hs0op, hs0t, hs0a⟩ := hr0
      cases hfo0 : faceOf H.env s0 with
      | some ps =>
        obtain ⟨v, hs, hfit, hh⟩ := Held.committed_value hf hfo0 hs0 hR0
        refine ⟨v, hty v (hs.trans hty0), hfit, fun h => absurd hfo h, fun _ s j hr _ => ?_⟩
        obtain ⟨rfl, rfl⟩ := tape_once htape hmem hfree hs0op hs0t hs0a hr.1 hr.2.1 hr.2.2
        exact hh
      | none =>
        obtain ⟨v, hs, hfit⟩ := Held.typed_value hf hk
        refine ⟨v, hty v hs, hfit, fun h => absurd hfo h, fun _ s j hr _ => ?_⟩
        obtain ⟨rfl, rfl⟩ := tape_once htape hmem hfree hs0op hs0t hs0a hr.1 hr.2.1 hr.2.2
        exact Held.faces_free hf hs0 (.inr hop0) hfo0 _ _
    · obtain ⟨v, hs, hfit⟩ := Held.typed_value hf hk
      exact ⟨v, hty v hs, hfit, fun h => absurd hfo h,
        fun _ s j hr hR => absurd ⟨s, j, hr, hR⟩ hex⟩

namespace Held.Seat

variable {g : Graph} {π : Program} {c : Certificate} {hs : Heights} {pub : List GF256}
  {T : ℕ → ℕ → ℕ → GF256} {q i : ℕ} {H : Held}

/-- Held seat has the facts of `Checked` on its own table of Π and its own classes. -/
theorem checked (hS : H.Seat g π c cutBound hs pub T q i) (W : TapeWalk g π c cutBound) :
    ∃ n cl, W.Checked hS.hi H.t n H.env.lcs cl := by
  obtain ⟨t, n, lcs, cl, hC⟩ := W.checked hS.hi
  obtain rfl : lcs = H.env.lcs := hC.classes.eq hS.classes
  obtain ⟨hq1, htq1⟩ := List.getElem?_eq_some_iff.mp hC.table
  obtain ⟨h1, h2, htl⟩ := tableList_getElem π hs hS.hq
  have ht : H.t = t := by
    rw [hS.table, htl]
    exact htq1
  refine ⟨n, cl, ?_⟩
  rw [ht]
  exact hC

/-- Cell of a held seat's lane has slots, the same on the seat's environment as on
the one the walk checks, and the row of each of the lane's emits lies on the trace. -/
theorem lane_slots (hcheck : check g π c cutBound = .ok ()) (hsat : Sat π hs pub T)
    (hS : H.Seat g π c cutBound hs pub T q i) {W : TapeWalk g π c cutBound} {n : ℕ}
    {cl : ClassLiveness} (hC : W.Checked hS.hi H.t n H.env.lcs cl) {m : ℕ} {a : Lane}
    (hL : (W.lanes q i)[m]? = some a) :
    ∃ sl, ownSlots (seatEnv (Context.of g) ((seated g c q)[i]'hS.hi) H.env.lcs)
        ((seated g c q)[i]'hS.hi).body ((seated g c q)[i]'hS.hi).offsets a.cell = .ok sl ∧
      ownSlots H.env H.env.body H.o a.cell = .ok sl ∧
      ∀ u < a.count, a.row + a.rows * u < 2 ^ H.nv := by
  obtain ⟨sl, hq, hlt, hown, -, -, hnv, hmk, -⟩ := hC.endpoint hcheck hsat hL rfl
  refine ⟨sl, hown, ?_, fun u hu => ?_⟩
  · have h := hown
    rw [← hS.env, ← hS.body_eq, ← hS.offsets] at h
    exact h
  · have h := hmk.2.2 _ (List.mem_map.mpr ⟨u, List.mem_range.mpr hu, rfl⟩)
    rw [hnv, ← hS.vars] at h
    exact h

/-- Held seat of the circuit's body sits in the first table of Π at base zero, on G's
first table and in its one block, and the streams its calls pass by tape are the walk's. -/
theorem of_main (hS : H.Seat g π c cutBound hs pub T q i) (h0 : H.env.index = 0)
    (W : TapeWalk g π c cutBound) :
    q = 0 ∧ H.env.base = ⟨0, 0, 0, 0⟩ ∧ g.tables[0]? = some H.env.table ∧ H.blk = 0 ∧
      passedStreams H.env H.env.body = .ok W.passed := by
  have hf := hS.facts
  obtain ⟨i₀, hi₀, lcs, hidx₀, hcls, hps⟩ := W.main_passed
  have hidx : ((seated g c q)[i]'hS.hi).index = 0 := by rw [← hS.index_eq]; exact h0
  obtain ⟨rfl, rfl⟩ := seat_index_unique hS.hi hi₀ (hidx.trans hidx₀.symm)
  obtain rfl : lcs = H.env.lcs := hcls.eq hS.classes
  refine ⟨rfl, ?_, ?_, ?_, ?_⟩
  · rw [hS.base_eq, hidx]
    exact base_zero g
  · have := hf.tableAt
    rw [hS.cx_eq, h0] at this
    exact this
  · have := hf.inside
    rw [hf.main h0] at this
    omega
  · rw [← hS.env, ← hS.body_eq] at hps
    exact hps

/-- Lane of a held seat is of one of the three kinds of
`Checked.lane_kind`, read on the seat's own environment and height. -/
theorem lane_kind (hS : H.Seat g π c cutBound hs pub T q i) {W : TapeWalk g π c cutBound}
    {n : ℕ} {cl : ClassLiveness} (hC : W.Checked hS.hi H.t n H.env.lcs cl) {m : ℕ} {a : Lane}
    (hL : (W.lanes q i)[m]? = some a) :
    0 < a.count ∧
      ((H.env.index = 0 ∧ ∃ x l, ∃ hl : l < H.env.lcs.size,
          H.env.table.tapes.find? (·.1 == a.node) = some x ∧
          W.passed.any (·.stream == a.node) = false ∧
          (H.env.scopes[a.node]?).getD none = some l ∧ H.env.lcs[l].parent = none ∧
          0 < H.env.lcs[l].block ∧ a.cell = a.node ∧
          ∀ u < a.count, ∃ p, x.2.first ≤ p ∧ p < x.2.first + x.2.count ∧
            (a.slot : ℤ) + a.stride * u = tapeSlot x.2 p ∧
            a.row + a.rows * u =
              H.env.lcs[l].start + p * H.env.lcs[l].block + H.env.row a.node) ∨
        (H.env.index = 0 ∧ ∃ node, H.env.table.tapes.find? (·.1 == a.node) = none ∧
          H.env.table.nodes[a.node]? = some node ∧ node.op = .input a.slot ∧
          (H.env.scopes[a.node]?).getD none = none ∧ a.count = 1 ∧ a.cell = a.node ∧
          a.row = H.env.row a.node) ∨
        (H.env.index ≠ 0 ∧ ∃ H' ∈ W.passed, H'.stream = a.node ∧ H'.callee = H.env.index ∧
          a.cell = H'.input ∧ ∀ u < a.count, ∃ p rank, p ∈ H'.runs.flatMap passesOf ∧
            runRank H'.runs p = some rank ∧
            (a.slot : ℤ) + a.stride * u = tapeSlot H'.tape p ∧
            a.row + a.rows * u =
              (H'.first + rank) * H.h.block + H.env.row (H'.input - H.env.base.nodes))) := by
  have h := hC.lane_kind hL
  rw [← hS.env, ← hS.index_eq, ← hS.table_eq, ← hS.height] at h
  exact h

/-- Stream of the circuit's body that the walk lists as passed by
tape is a stream node C commits nowhere, with a tape record, and
the callee's input it feeds is an input node of the stream's type. -/
theorem passed_spec (hcheck : check g π c cutBound = .ok ()) (hsat : Sat π hs pub T)
    (hS : H.Seat g π c cutBound hs pub T q i) (h0 : H.env.index = 0)
    (W : TapeWalk g π c cutBound) {H' : PassedStream} (hH' : H' ∈ W.passed) :
    ∃ (hn : H'.stream < H.env.table.nodes.length) (x : ℕ × Graph.Tape) (callee : Graph.Table)
      (k slot : ℕ) (nd : Graph.Node),
      H.env.table.nodes[H'.stream].op = .stream ∧ faceOf H.env H'.stream = none ∧
      H.env.table.tapes.find? (·.1 == H'.stream) = some x ∧ H'.tape = x.2 ∧
      H'.callee ≠ 0 ∧ g.tables[H'.callee]? = some callee ∧
      H'.input = (base g H'.callee).nodes + k ∧
      callee.nodes[k]? = some nd ∧ nd.op = .input slot ∧
      nd.ty = H.env.table.nodes[H'.stream].ty := by
  have hf := hS.facts
  obtain ⟨rfl, hbase, hmain, -, hps⟩ := hS.of_main h0 W
  have hbn : H.env.base.nodes = 0 := by rw [hbase]
  have hcx := hS.cx_eq
  obtain ⟨a, j, hP⟩ := (passedStreams_ok hps).1 H' hH'
  obtain ⟨cl, boxes, classed, record, x, callee, hcall, harg, hpass, -, -, -, -, -, hx, htp,
    hcal, htab0, hin0, hface⟩ := hP
  have hpass' : (Context.of g).passes cl.table j = true := by rw [← hcx]; exact hpass
  have htab : g.tables[cl.table]? = some callee := by
    have := htab0
    rw [hcx] at this
    exact this
  have hin : (inputsBySlot callee (base g cl.table).nodes)[j]? = some H'.input := by
    have := hin0
    rw [hcx] at this
    exact this
  obtain ⟨main, rest, t, hg, hne, ht, hpr, hnat, -, hoff⟩ := passes_spec hpass'
  obtain rfl : callee = t := Option.some.inj (htab.symm.trans ht)
  have hmt : main = H.env.table := by
    rw [hg] at hmain
    simpa using hmain
  obtain ⟨a', m, ha', hoffer⟩ := hoff cl (by rw [hmt]; exact List.mem_of_getElem? hcall) rfl
  obtain ⟨l, -, rfl, -, -, hst, -, -⟩ := offered_spec hoffer
  obtain rfl : m = H'.stream := by
    have := ha'.symm.trans harg
    simpa using this
  rw [hmt] at hst
  have hn : H'.stream < H.env.table.nodes.length := by
    by_contra hge
    rw [List.getElem?_eq_none (by omega)] at hst
    simp at hst
  have hop : H.env.table.nodes[H'.stream].op = .stream := by
    rw [List.getElem?_eq_getElem hn, Option.any_some] at hst
    cases hopn : H.env.table.nodes[H'.stream].op <;> simp_all
  have hfo : faceOf H.env H'.stream = none := by
    show H.env.faceAt (H.env.base.nodes + H'.stream) = none
    rw [hbn, Nat.zero_add]
    exact Option.isNone_iff_eq_none.mp hface
  have hjl : j < (inputsBySlot callee (base g cl.table).nodes).length :=
    (List.getElem?_eq_some_iff.mp hin).1
  have hje : (inputsBySlot callee (base g cl.table).nodes)[j] = H'.input :=
    (List.getElem?_eq_some_iff.mp hin).2
  obtain ⟨k, hk, hjk, slot, hopk⟩ := inputsBySlot_node hjl
  have hlen : hs.chiplets.length = π.chiplets.length := hsat.1.1.2.1
  obtain ⟨-, -, -, reqs, -, -, -, hreqs, -, -⟩ := wanted_placed hcheck hlen hS.hi hS.classes
  rw [← hS.env, ← hS.body_eq, ← hS.offsets, ← hS.height] at hreqs
  obtain ⟨hrl, hreqi⟩ := mapM_ok_getElem hreqs
  have ha2 : a < H.env.table.calls.length := (List.getElem?_eq_some_iff.mp hcall).1
  have hcla : H.env.table.calls[a] = cl := (List.getElem?_eq_some_iff.mp hcall).2
  have hreq := hreqi a (by simpa using ha2) (by rw [hrl]; simpa using ha2)
  simp only [List.getElem_zipIdx, Nat.zero_add, hcla] at hreq
  obtain ⟨_, _, _, _, -, -, -, -, -, -, hcin0, hhand0, -, -, -⟩ :=
    requests_args hreq htab0 hnat hpr
  have hcin : (calleeInputs g callee cl.table).length = cl.args.length := by
    have := hcin0
    rw [hcx] at this
    exact this
  have hhand : ∀ y ∈ handedArgs (Context.of g) cl callee, typedAs H.env y.1.2 y.1.1 = true := by
    have := hhand0
    rw [hcx] at this
    exact this
  have hjlen : j < cl.args.length := (List.getElem?_eq_some_iff.mp harg).1
  have hjin : j < (calleeInputs g callee cl.table).length := by rw [hcin]; exact hjlen
  have hmemh : ((Graph.Arg.node H'.stream, (calleeInputs g callee cl.table)[j]), j) ∈
      handedArgs (Context.of g) cl callee := by
    unfold handedArgs
    refine List.mem_filter.mpr ⟨List.mem_zipIdx_iff_getElem?.mpr ?_, hpass'⟩
    rw [List.getElem?_zip_eq_some]
    exact ⟨harg, List.getElem?_eq_getElem hjin⟩
  have hty := hhand _ hmemh
  simp only [typedAs, hbn, Nat.sub_zero, Env.nodes_getElem?, List.getElem?_eq_getElem hn,
    Option.any_some, beq_iff_eq] at hty
  have hty2 := (calleeInputs_get (g := g) (callee := callee) (u := cl.table)).2 j hjl hjin k hk
    hjk
  refine ⟨hn, x, callee, k, slot, callee.nodes[k], hop, hfo, hx, htp, ?_, ?_, ?_,
    List.getElem?_eq_getElem hk, hopk, ?_⟩
  · rw [hcal]
    exact hne
  · rw [hcal]
    exact htab
  · rw [hcal, ← hje, hjk]
  · rw [hty, hty2]

/-- Two ranked passes of a stream passed by tape that read one tape slot are one pass. -/
theorem pass_unique (hcheck : check g π c cutBound = .ok ()) (hsat : Sat π hs pub T)
    (hS : H.Seat g π c cutBound hs pub T q i) (h0 : H.env.index = 0)
    (W : TapeWalk g π c cutBound) {H' : PassedStream} (hH' : H' ∈ W.passed) {p₁ p₂ r₁ r₂ : ℕ}
    (h₁ : runRank H'.runs p₁ = some r₁) (h₂ : runRank H'.runs p₂ = some r₂)
    (hsl : tapeSlot H'.tape p₁ = tapeSlot H'.tape p₂) : p₁ = p₂ := by
  obtain ⟨_, _, opens, -, hbd⟩ := hS.facts.boundariesOk
  have htape := boundaries_tape hbd
  obtain ⟨hn, x, callee, k, slot, nd, -, -, hx, htp, -⟩ := hS.passed_spec hcheck hsat h0 W hH'
  obtain ⟨hw₁, hw₁', -⟩ := W.passed_window hH' (runRank_mem h₁)
  obtain ⟨hw₂, hw₂', -⟩ := W.passed_window hH' (runRank_mem h₂)
  by_contra hne
  have hst := tape_moves htape (List.mem_of_find?_eq_some hx) (by rw [← htp]; omega)
  unfold tapeSlot at hsl
  rw [htp] at hsl hw₁ hw₂
  have hm : x.2.stride * ((p₁ : ℤ) - x.2.first) = x.2.stride * ((p₂ : ℤ) - x.2.first) := by
    omega
  have := mul_left_cancel₀ hst hm
  omega

/-- Call of the circuit's body that passes operand `ℓ` by tape passes a stream
the walk lists, one in the call's own loop. The stream feeds the callee's
input in that position, its first rank is the call record's, and its runs
rank each frame the call runs in by that frame's place among them. -/
theorem passed_call (hS : H.Seat g π c cutBound hs pub T q i) (h0 : H.env.index = 0)
    (W : TapeWalk g π c cutBound) {ci ℓ : ℕ} {cl : Graph.Call}
    (hcl : H.env.table.calls[ci]? = some cl) (hp : H.env.cx.passes cl.table ℓ = true) :
    ∃ H' ∈ W.passed, ∃ (l : ℕ) (callee : Graph.Table),
      cl.args[ℓ]? = some (.node H'.stream) ∧ H'.callee = cl.table ∧
      cl.owner.map (· - H.env.base.loops) = some l ∧
      (H.env.scopes[H'.stream]?).getD none = some l ∧ g.tables[cl.table]? = some callee ∧
      (inputsBySlot callee (base g cl.table).nodes)[ℓ]? = some H'.input ∧
      (∀ record, H.env.body.calls[ci]? = some record → H'.first = record.first) ∧
      ∀ what frames, H.env.runsOn (some l) cl.selector what = .ok frames →
        ∀ jq (hjq : jq < frames.length), runRank H'.runs frames[jq] = some jq := by
  have hf := hS.facts
  obtain ⟨-, hbase, hmain, -, hps⟩ := hS.of_main h0 W
  have hbn : H.env.base.nodes = 0 := by rw [hbase]
  have hbl : H.env.base.loops = 0 := by rw [hbase]
  have hcx := hS.cx_eq
  have hpass' : (Context.of g).passes cl.table ℓ = true := by rw [← hcx]; exact hp
  obtain ⟨main, rest, t, hg, -, -, -, -, -, hoff⟩ := passes_spec hpass'
  have hmt : main = H.env.table := by
    rw [hg] at hmain
    simpa using hmain
  obtain ⟨a', m, ha', hoffer⟩ := hoff cl (by rw [hmt]; exact List.mem_of_getElem? hcl) rfl
  obtain ⟨l, hown, rfl, hpar, hscope, hstream, -, -⟩ := offered_spec hoffer
  rw [hmt] at hpar hscope hstream
  obtain ⟨H', hH', hP⟩ := (passedStreams_ok hps).2 ci cl ℓ hcl
    (List.getElem?_eq_some_iff.mp ha').1 hp
  obtain ⟨c1, frames₁, hc1, harg, -, hcal, hframes, -, -, -, hranks⟩ :=
    hP.runs hf.context hf.classesOk hf.loopsLen (congrArg Env.classIndex hf.envOf) hf.orderedOk
  obtain rfl : cl = c1 := Option.some.inj (hcl.symm.trans hc1)
  obtain ⟨c2, -, -, record, x, callee, hc2, -, -, -, -, -, hrec, hfirst, -, -, -, htab0, hin0,
    -⟩ := id hP
  obtain rfl : cl = c2 := Option.some.inj (hcl.symm.trans hc2)
  obtain rfl : m = H'.stream := by
    have := ha'.symm.trans harg
    simpa using this
  have hn : H'.stream < H.env.table.nodes.length := by
    by_contra hge
    rw [List.getElem?_eq_none (by omega)] at hstream
    simp at hstream
  have hsc : (H.env.scopes[H'.stream]?).getD none = some l := by
    rw [Held.scopes hf hn, hbn, Nat.zero_add]
    exact hscope
  have hll : l < H.env.table.loops.length := by
    by_contra hge
    rw [List.getElem?_eq_none (by omega)] at hpar
    simp at hpar
  have hlk : l < H.env.lcs.size := by
    rw [(passClasses_at hf.classesOk hf.loopsLen).1]
    exact hll
  obtain ⟨-, -, -, -, hparK, -⟩ := loop_at hf.classesOk hf.loopsLen hll hlk
  have hparN : H.env.lcs[l].parent = none := by
    rw [List.getElem?_eq_getElem hll] at hpar
    simp only [Option.any_some, Option.isNone_iff_eq_none] at hpar
    rw [hparK, hpar]
    rfl
  have howner : cl.owner.map (· - H.env.base.loops) = some l := by
    rw [hown, Option.map_some, hbl]
    rfl
  rw [howner] at hframes hranks
  refine ⟨H', hH', l, callee, harg, hcal, howner, hsc, ?_, ?_, fun record' hrec' => ?_,
    fun what frames hruns jq hjq => ?_⟩
  · have := htab0
    rw [hcx] at this
    exact this
  · have := hin0
    rw [hcx] at this
    exact this
  · have hrk := hS.recordsOk
    rw [← hS.index_eq, ← hS.table_eq, ← hS.body_eq] at hrk
    have hb : (base (Context.of g).graph H.env.index).calls = H.env.base.calls := by
      rw [h0, hbase]
      show (base g 0).calls = 0
      rw [base_zero g]
    have := call_record hrk (List.getElem?_eq_some_iff.mp hcl).1 (record := record)
      (by rw [hb]; exact hrec)
    rw [hfirst, Option.some.inj (this.symm.trans hrec')]
  · obtain rfl : frames = frames₁ := (runsOn_eq hruns).trans hframes.symm
    obtain ⟨p, -, hpl, hrank⟩ := hranks jq hjq
    have hpq : [p] = [frames[jq]] := passList_top hf.classesOk hf.loopsLen hlk hparN hpl
    rw [← List.singleton_inj.mp hpq]
    exact hrank

/-- Each node of the circuit's body has, at each tape slot, a value of
its type that fits it and meets its demand there (`Held.NodeWant`). -/
theorem node_solo (hcheck : check g π c cutBound = .ok ()) (hsat : Sat π hs pub T)
    (hS : H.Seat g π c cutBound hs pub T q i) (h0 : H.env.index = 0)
    (W : TapeWalk g π c cutBound) (X : SeatBlocks g π c cutBound hs pub T) {n : ℕ}
    (hn : n < H.env.table.nodes.length) (p : ℕ) :
    ∃ w : Graph.Value, w.scalar = H.env.table.nodes[n].ty ∧ Fits w ∧ H.NodeWant W X n p w := by
  have hf := hS.facts
  obtain ⟨_, _, opens, -, hbd⟩ := hf.boundariesOk
  have htape := boundaries_tape hbd
  obtain ⟨-, hbase, -, -, -⟩ := hS.of_main h0 W
  have hbn : H.env.base.nodes = 0 := by rw [hbase]
  have hnode : ∀ x : ℕ × Graph.Tape, x.1 = n → ∀ node,
      H.env.table.nodes[x.1 - H.env.base.nodes]? = some node → node = H.env.table.nodes[n] := by
    intro x hx node hnd
    rw [hx, hbn, Nat.sub_zero, List.getElem?_eq_getElem hn, Option.some.injEq] at hnd
    exact hnd.symm
  by_cases hin : ∃ slot, H.env.table.nodes[n].op = .input slot
  · obtain ⟨slot, hop⟩ := hin
    obtain ⟨w, hw⟩ := Held.inputWant_exists hf htape (p := slot) ⟨hn, hop⟩
    have hws : w.scalar = H.env.table.nodes[n].ty := by
      have := hw.1
      rwa [List.getElem?_eq_getElem hn, Option.map_some, Option.getD_some] at this
    refine ⟨w, hws, hw.2.1, fun _ => hw, fun x j _ hx => ⟨hw.2.1, fun node hnd => ?_⟩,
      fun H' p' rank qu iu blk k hiu hblk hH' hst => ?_⟩
    · obtain rfl := hnode x hx node hnd
      exact ⟨hws, fun hst => absurd (hop.symm.trans hst) (by simp)⟩
    · obtain ⟨_, _, _, _, _, _, hop', -⟩ := hS.passed_spec hcheck hsat h0 W hH'
      subst hst
      exact absurd (hop.symm.trans hop') (by simp)
  · have hnotin : ¬ inputAt H.env p n := fun ⟨_, hop⟩ => hin ⟨p, hop⟩
    by_cases hpd : ∃ H' ∈ W.passed, H'.stream = n
    · obtain ⟨H', hH', rfl⟩ := hpd
      obtain ⟨_, x, callee, k, slot, nd, hop, hface, hx, htp, hc0, htab, hinp, hnd, hopk,
        htyk⟩ := hS.passed_spec hcheck hsat h0 W hH'
      have hel : ∀ w : Graph.Value, w.scalar = H.env.table.nodes[H'.stream].ty → Fits w →
          ∀ x' j, elementAt H.env p x' j → x'.1 = H'.stream → H.ElementWant x' j w := by
        intro w hws hfit x' j _ hx'
        refine ⟨hfit, fun node hndn => ?_⟩
        obtain rfl := hnode x' hx' node hndn
        refine ⟨hws, fun _ _ _ _ => ?_⟩
        rw [hx', hbn, Nat.sub_zero]
        exact Held.faces_free hf hn (.inr hop) hface _ _
      by_cases hex : ∃ (p' rank qu iu : ℕ) (hiu : iu < (seated g c qu).length),
          H'.first + rank < ((seated g c qu)[iu]'hiu).height.blocks ∧
          runRank H'.runs p' = some rank ∧ (p : ℤ) = tapeSlot H'.tape p' ∧
          ((seated g c qu)[iu]'hiu).index = H'.callee
      · obtain ⟨p', rank, qu, iu, hiu, hblk, hrank, hslot, hidx⟩ := hex
        obtain ⟨Hu, hHu⟩ : ∃ Hu, Hu = X.held qu iu hiu (H'.first + rank) hblk := ⟨_, rfl⟩
        have hSu : Hu.Seat g π c cutBound hs pub T qu iu := by
          rw [hHu]
          exact X.seat qu iu hiu _ hblk
        have hfu := hSu.facts
        obtain ⟨_, _, opensU, -, hbdU⟩ := hfu.boundariesOk
        have htapeU := boundaries_tape hbdU
        have htu : Hu.env.table = callee := by
          have := hfu.tableAt
          rw [hSu.cx_eq, hSu.index_eq, hidx] at this
          exact Option.some.inj (this.symm.trans htab)
        have hndU : Hu.env.table.nodes[k]? = some nd := by
          rw [htu]
          exact hnd
        obtain ⟨hkU, hkn⟩ := List.getElem?_eq_some_iff.mp hndU
        obtain ⟨w, hw⟩ := Held.inputWant_exists hfu htapeU (p := slot)
          ⟨hkU, by rw [hkn]; exact hopk⟩
        have hws : w.scalar = H.env.table.nodes[H'.stream].ty := by
          have := hw.1
          rw [hndU, Option.map_some, Option.getD_some, htyk] at this
          exact this
        refine ⟨w, hws, hw.2.1, fun h => absurd h hnotin, hel w hws hw.2.1,
          fun H'' p'' rank'' qu' iu' blk' k' hiu' hblk' hH'' hst hrank' hslot' hidx' hb'
            hinp' => ?_⟩
        obtain rfl := W.passed_unique hH'' hH' hst
        obtain rfl := hS.pass_unique hcheck hsat h0 W hH'' hrank' hrank
          (by rw [← hslot', ← hslot])
        obtain rfl : rank'' = rank := Option.some.inj (hrank'.symm.trans hrank)
        obtain ⟨rfl, rfl⟩ := seat_index_unique hiu' hiu (hidx'.trans hidx.symm)
        subst hb'
        obtain rfl : k' = k := by omega
        subst hHu
        exact hw
      · obtain ⟨w, hws, hfit⟩ := Held.typed_value hf hn
        refine ⟨w, hws, hfit, fun h => absurd h hnotin, hel w hws hfit,
          fun H'' p'' rank'' qu' iu' blk' k' hiu' hblk' hH'' hst hrank' hslot' hidx' hb' _ => ?_⟩
        obtain rfl := W.passed_unique hH'' hH' hst
        subst hb'
        exact absurd ⟨p'', rank'', qu', iu', hiu', hblk', hrank', hslot', hidx'⟩ hex
    · obtain ⟨w, hws, hfit, hel⟩ := Held.elementWant_exists hf htape hn p
      exact ⟨w, hws, hfit, fun h => absurd h hnotin,
        fun x j hxj hx => hel x j hxj (by rw [hbn, Nat.zero_add]; exact hx),
        fun H' _ _ _ _ _ _ _ _ hH' hst => absurd ⟨H', hH', hst⟩ hpd⟩

/-- Lane of a node of the circuit's body that emits on tape slot `p` decides
the node's demand there by its cell on that emit (`TapeWalk.Tied`), or
the demand is free, met by every value of the node's type that fits it. -/
theorem node_cell (hcheck : check g π c cutBound = .ok ()) (hsat : Sat π hs pub T)
    (hS : H.Seat g π c cutBound hs pub T q i) (h0 : H.env.index = 0)
    (W : TapeWalk g π c cutBound) (X : SeatBlocks g π c cutBound hs pub T) {n : ℕ}
    (hn : n < H.env.table.nodes.length) {p : ℕ} {a : Lane} (ha : a ∈ W.all) (han : a.node = n)
    (hp : a.emits.contains p = true) :
    W.Tied T a (a.emitOf p) H.env.table.nodes[n].ty (H.NodeWant W X n p) ∨
      ∀ w : Graph.Value, w.scalar = H.env.table.nodes[n].ty → Fits w → H.NodeWant W X n p w := by
  have hf := hS.facts
  obtain ⟨_, _, opens, -, hbd⟩ := hf.boundariesOk
  have htape := boundaries_tape hbd
  obtain ⟨rfl, hbase, -, hblk, -⟩ := hS.of_main h0 W
  have hbn : H.env.base.nodes = 0 := by rw [hbase]
  have hidxH : ((seated g c 0)[i]'hS.hi).index = 0 := by rw [← hS.index_eq]; exact h0
  obtain ⟨q', i', hi', hmem⟩ := W.mem_all.mp ha
  obtain ⟨m, hL⟩ := List.mem_iff_getElem?.mp hmem
  obtain ⟨hu, hslot⟩ := emitOf_mem (contains_iff_mem.mp hp)
  have hnode : ∀ x : ℕ × Graph.Tape, x.1 = n → ∀ node,
      H.env.table.nodes[x.1 - H.env.base.nodes]? = some node → node = H.env.table.nodes[n] := by
    intro x hx node hnd
    rw [hx, hbn, Nat.sub_zero, List.getElem?_eq_getElem hn, Option.some.injEq] at hnd
    exact hnd.symm
  have hpassed : ∀ H' ∈ W.passed, H'.stream = n → H.env.table.nodes[n].op = .stream := by
    intro H' hH' hst
    obtain ⟨_, _, _, _, _, _, hop', -⟩ := hS.passed_spec hcheck hsat h0 W hH'
    subst hst
    exact hop'
  by_cases hidx' : ((seated g c q')[i']'hi').index = 0
  · obtain ⟨rfl, rfl⟩ := seat_index_unique hi' hS.hi (hidx'.trans hidxH.symm)
    subst han
    obtain ⟨nC, clC, hC⟩ := hS.checked W
    obtain ⟨sl, hslS, hsl0, hrows⟩ := hS.lane_slots hcheck hsat hC hL
    obtain ⟨-, hkind⟩ := hS.lane_kind hC hL
    rcases hkind with ⟨-, x, l, hl, hfind, hany, hsc, hpar, -, hcell, hemit⟩ |
      ⟨-, node, hfind, hnd, hop, hsc, hcount, hcell, hrow⟩ | ⟨hne, -⟩
    · have hsl : ownSlots H.env H.env.body H.o (H.env.base.nodes + a.node) = .ok sl := by
        rw [hbn, Nat.zero_add, ← hcell]
        exact hsl0
      by_cases hstream : H.env.table.nodes[a.node].op = .stream
      · left
        have hcol : ∀ c', H.env.table.nodes[a.node].op ≠ .column c' := fun c' h => by
          rw [hstream] at h
          cases h
        obtain ⟨pass, hp1, hp2, hps, hprow⟩ := hemit _ hu
        obtain ⟨w₀, hws₀, hfit₀, hw₀⟩ := Held.own_value hf hn hcol hsl (hrows _ hu)
        rw [hS.trace] at hw₀
        unfold TapeWalk.Tied
        refine ⟨0, _, m, hS.hi, H.t, nC, H.env.lcs, clC, sl, hC, hL, hslS,
          ⟨w₀, hws₀, hfit₀, hw₀⟩, fun w hws hfit hw => ?_⟩
        refine ⟨fun ⟨_, hop⟩ => absurd (hstream.symm.trans hop) (by simp),
          fun x' j' hel' hx' => ⟨hfit, fun node hndn => ?_⟩,
          fun H' _ _ _ _ _ _ _ _ hH' hst => ?_⟩
        · obtain rfl := hnode x' hx' node hndn
          refine ⟨hws, fun _ hfind' hfr hR => ?_⟩
          obtain rfl : x' = x := by
            rw [hx'] at hfind'
            exact Option.some.inj (hfind'.symm.trans hfind)
          have help : elementAt H.env p x' (pass - x'.2.first) := by
            refine ⟨hel'.1, hel'.2.1, by omega, ?_⟩
            rw [hslot, hps]
            unfold tapeSlot
            have hc : ((pass - x'.2.first : ℕ) : ℤ) = (pass : ℤ) - x'.2.first := by omega
            rw [hc]
          have hj := element_unique htape hel' help
          have hpq : x'.2.first + j' = pass := by omega
          rw [hx', hbn, Nat.sub_zero, hpq] at hfr hR ⊢
          rw [hsc] at hfr
          obtain ⟨it, hit⟩ := Option.isSome_iff_exists.mp hfr
          have hitrow := at_row_top hf.classesOk hf.loopsLen hl hpar hit
          have hrowE : H.row a.node pass = a.row + a.rows * a.emitOf p := by
            unfold Held.row Env.frameRow
            rw [hsc, hit, Option.map_some, Option.getD_some, hblk, Nat.zero_mul, Nat.zero_add,
              hitrow, hprow]
          rw [hrowE] at hR ⊢
          rw [← hS.trace] at hw
          exact own_keyed_hold hf hn hcol hsl hR hws hfit hw
        · have := List.any_eq_false.mp hany H' hH'
          rw [hst] at this
          simp at this
      · right
        intro w hws hfit
        have hnin : ∀ slot, H.env.table.nodes[a.node].op ≠ .input slot := by
          intro slot hop
          obtain ⟨ℓ, hℓ, he⟩ := input_mem (first := H.env.base.nodes) hn hop
          have := tape_top htape (H.env.base.nodes + a.node)
            (by rw [← he]; exact List.getElem_mem hℓ)
          rw [Nat.add_sub_cancel_left, hsc] at this
          cases this
        exact ⟨fun ⟨_, hop⟩ => absurd hop (hnin p),
          fun x' j' _ hx' => ⟨hfit, fun node hndn => by
            obtain rfl := hnode x' hx' node hndn
            exact ⟨hws, fun hst => absurd hst hstream⟩⟩,
          fun H' _ _ _ _ _ _ _ _ hH' hst => absurd (hpassed H' hH' hst) hstream⟩
    · obtain ⟨_, rfl⟩ := List.getElem?_eq_some_iff.mp hnd
      have hsl : ownSlots H.env H.env.body H.o (H.env.base.nodes + a.node) = .ok sl := by
        rw [hbn, Nat.zero_add, ← hcell]
        exact hsl0
      have hcol : ∀ c', H.env.table.nodes[a.node].op ≠ .column c' := fun c' h => by
        rw [hop] at h
        cases h
      have hu0 : a.emitOf p = 0 := by omega
      have hRb := hrows _ hu
      rw [hu0, Nat.mul_zero, Nat.add_zero] at hRb
      left
      obtain ⟨w₀, hws₀, hfit₀, hw₀⟩ := Held.own_value hf hn hcol hsl hRb
      rw [hS.trace] at hw₀
      unfold TapeWalk.Tied
      refine ⟨0, _, m, hS.hi, H.t, nC, H.env.lcs, clC, sl, hC, hL, hslS,
        ⟨w₀, hws₀, hfit₀, ?_⟩, fun w hws hfit hw => ?_⟩
      · rw [hu0, Nat.mul_zero, Nat.add_zero]
        exact hw₀
      · rw [hu0, Nat.mul_zero, Nat.add_zero, ← hS.trace] at hw
        refine ⟨fun _ => ⟨?_, hfit, fun _ _ => ?_, fun hfo => ?_⟩,
          fun x' j' _ hx' => ⟨hfit, fun node hndn => ?_⟩,
          fun H' _ _ _ _ _ _ _ _ hH' hst => ?_⟩
        · rw [List.getElem?_eq_getElem hn, Option.map_some, Option.getD_some]
          exact hws
        · have hrow0 : H.row a.node 0 = a.row := by
            unfold Held.row
            rw [hsc, frameRow_top, hblk, Nat.zero_mul, Nat.zero_add, Nat.zero_add, hrow]
          rw [hrow0]
          exact own_keyed_hold hf hn hcol hsl hRb hws hfit hw
        · obtain ⟨pf, _, hpf, -⟩ := input_face hn hop hsl
          rw [hfo] at hpf
          cases hpf
        · obtain rfl := hnode x' hx' node hndn
          exact ⟨hws, fun hst => absurd (hop.symm.trans hst) (by simp)⟩
        · exact absurd (hop.symm.trans (hpassed H' hH' hst)) (by simp)
    · exact absurd h0 hne
  · obtain ⟨t', n', lcs', cl', hC'⟩ := W.checked hi'
    obtain ⟨-, hkind⟩ := hC'.lane_kind hL
    rcases hkind with ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, H', hH', hst, hcal, hcell, hemit⟩
    · exact absurd h hidx'
    · exact absurd h hidx'
    · obtain ⟨pass, rank, -, hrank, hps, hprow⟩ := hemit _ hu
      rw [han] at hst
      subst hst
      obtain ⟨_, x, callee, k, slot, nd, hop, hface, hx, htp, hc0, htab, hinp, hnd, hopk,
        htyk⟩ := hS.passed_spec hcheck hsat h0 W hH'
      have hfree : ∀ w : Graph.Value, w.scalar = H.env.table.nodes[H'.stream].ty → Fits w →
          (inputAt H.env p H'.stream → H.InputWant H'.stream w) ∧
            ∀ x' j, elementAt H.env p x' j → x'.1 = H'.stream → H.ElementWant x' j w := by
        intro w hws hfit
        refine ⟨fun ⟨_, hopi⟩ => absurd (hop.symm.trans hopi) (by simp),
          fun x' j _ hx' => ⟨hfit, fun node hndn => ?_⟩⟩
        obtain rfl := hnode x' hx' node hndn
        refine ⟨hws, fun _ _ _ _ => ?_⟩
        rw [hx', hbn, Nat.sub_zero]
        exact Held.faces_free hf hn (.inr hop) hface _ _
      have huniq : ∀ (H'' : PassedStream) (p'' rank'' qu iu : ℕ)
          (hiu : iu < (seated g c qu).length), H'' ∈ W.passed → H''.stream = H'.stream →
          runRank H''.runs p'' = some rank'' → (p : ℤ) = tapeSlot H''.tape p'' →
          ((seated g c qu)[iu]'hiu).index = H''.callee →
          H'' = H' ∧ rank'' = rank ∧ qu = q' ∧ iu = i' := by
        intro H'' p'' rank'' qu iu hiu hH'' hst' hrank' hslot' hidx''
        obtain rfl := W.passed_unique hH'' hH' hst'
        have hpp := hS.pass_unique hcheck hsat h0 W hH'' hrank' hrank
          (by rw [← hslot', hslot, hps])
        subst hpp
        obtain ⟨rfl, rfl⟩ := seat_index_unique hiu hi' (hidx''.trans hcal)
        exact ⟨rfl, Option.some.inj (hrank'.symm.trans hrank), rfl, rfl⟩
      by_cases hblk' : H'.first + rank < ((seated g c q')[i']'hi').height.blocks
      · left
        obtain ⟨Hu, hHu⟩ : ∃ Hu, Hu = X.held q' i' hi' (H'.first + rank) hblk' := ⟨_, rfl⟩
        have hSu : Hu.Seat g π c cutBound hs pub T q' i' := by
          rw [hHu]
          exact X.seat q' i' hi' _ hblk'
        have hbu : Hu.blk = H'.first + rank := by
          rw [hHu]
          exact X.blk q' i' hi' _ hblk'
        have hfu := hSu.facts
        obtain ⟨_, _, opensU, -, hbdU⟩ := hfu.boundariesOk
        have htapeU := boundaries_tape hbdU
        have hidxU : Hu.env.index = H'.callee := by rw [hSu.index_eq, hcal]
        have htu : Hu.env.table = callee := by
          have := hfu.tableAt
          rw [hSu.cx_eq, hidxU] at this
          exact Option.some.inj (this.symm.trans htab)
        have hbnU : Hu.env.base.nodes = (base g H'.callee).nodes := by rw [hSu.base_eq, ← hcal]
        have hndU : Hu.env.table.nodes[k]? = some nd := by
          rw [htu]
          exact hnd
        obtain ⟨hkU, hkn⟩ := List.getElem?_eq_some_iff.mp hndU
        have hopU : Hu.env.table.nodes[k].op = .input slot := by
          rw [hkn]
          exact hopk
        have htyU : Hu.env.table.nodes[k].ty = H.env.table.nodes[H'.stream].ty := by
          rw [hkn]
          exact htyk
        have hcol : ∀ c', Hu.env.table.nodes[k].op ≠ .column c' := fun c' h => by
          rw [hopU] at h
          cases h
        obtain ⟨nU, clU, hCu⟩ := hSu.checked W
        obtain ⟨sl, hslS, hsl0, hrows⟩ := hSu.lane_slots hcheck hsat hCu hL
        have hsl : ownSlots Hu.env Hu.env.body Hu.o (Hu.env.base.nodes + k) = .ok sl := by
          rw [hbnU, ← hinp, ← hcell]
          exact hsl0
        have hscU : (Hu.env.scopes[k]?).getD none = none := by
          obtain ⟨ℓ, hℓ, he⟩ := input_mem (first := Hu.env.base.nodes) hkU hopU
          have := tape_top htapeU (Hu.env.base.nodes + k)
            (by rw [← he]; exact List.getElem_mem hℓ)
          rwa [Nat.add_sub_cancel_left] at this
        obtain rfl : lcs' = Hu.env.lcs := hC'.classes.eq hSu.classes
        rw [← hSu.env, ← hSu.height] at hprow
        have hrowU : Hu.row k 0 = a.row + a.rows * a.emitOf p := by
          rw [hprow]
          unfold Held.row
          rw [hscU, frameRow_top, hbu, Nat.zero_add, hinp, hbnU, Nat.add_sub_cancel_left]
        have hRb := hrows _ hu
        obtain ⟨w₀, hws₀, hfit₀, hw₀⟩ := Held.own_value hfu hkU hcol hsl hRb
        rw [hSu.trace, htyU] at hw₀
        have hwant : ∀ w : Graph.Value, w.scalar = H.env.table.nodes[H'.stream].ty → Fits w →
            wholeOf H.env.table.nodes[H'.stream].ty (sl.map (slotOn (Hu.t.virtualTrace (T q'))
              (a.row + a.rows * a.emitOf p))) = face w → Hu.InputWant k w := by
          intro w hws hfit hw
          rw [← hSu.trace, ← htyU] at hw
          have hws' : w.scalar = Hu.env.table.nodes[k].ty := hws.trans htyU.symm
          refine ⟨?_, hfit, fun _ _ => ?_, fun hfo => ?_⟩
          · rw [List.getElem?_eq_getElem hkU, Option.map_some, Option.getD_some]
            exact hws'
          · rw [hrowU]
            exact own_keyed_hold hfu hkU hcol hsl hRb hws' hfit hw
          · obtain ⟨pf, _, hpf, -⟩ := input_face hkU hopU hsl
            rw [hfo] at hpf
            cases hpf
        unfold TapeWalk.Tied
        refine ⟨q', i', m, hSu.hi, Hu.t, nU, Hu.env.lcs, clU, sl, hCu, hL, hslS,
          ⟨w₀, hws₀.trans htyU, hfit₀, hw₀⟩, fun w hws hfit hw => ?_⟩
        have hW := hwant w hws hfit hw
        refine ⟨(hfree w hws hfit).1, (hfree w hws hfit).2,
          fun H'' p'' rank'' qu iu blk k' hiu hblk hH'' hst' hrank' hslot' hidx'' hb'
            hinp' => ?_⟩
        obtain ⟨rfl, rfl, rfl, rfl⟩ :=
          huniq H'' p'' rank'' qu iu hiu hH'' hst' hrank' hslot' hidx''
        subst hb'
        obtain rfl : k' = k := by omega
        subst hHu
        exact hW
      · right
        intro w hws hfit
        refine ⟨(hfree w hws hfit).1, (hfree w hws hfit).2,
          fun H'' p'' rank'' qu iu blk k' hiu hblk hH'' hst' hrank' hslot' hidx'' hb' _ => ?_⟩
        obtain ⟨rfl, rfl, rfl, rfl⟩ :=
          huniq H'' p'' rank'' qu iu hiu hH'' hst' hrank' hslot' hidx''
        subst hb'
        exact absurd hblk hblk'

/-- Tape slot `p` of the circuit's body has a wanted value, or no input and no
tape element reads it. The value fits its level, meets the demand of every node
on the slot (`Held.NodeWant`), and has the type of a reader that reads the slot
as the first slot of an element and reads no slot as both halves of elements. -/
theorem slot_value (hcheck : check g π c cutBound = .ok ()) (hsat : Sat π hs pub T)
    (hS : H.Seat g π c cutBound hs pub T q i) (h0 : H.env.index = 0)
    (W : TapeWalk g π c cutBound) (X : SeatBlocks g π c cutBound hs pub T)
    (R : Readers (Context.of g) W.passed W.all H.env.table)
    (hap : (R.inputs ++ R.streams).Pairwise Apart) (p : ℕ) :
    ∃ o : Option Graph.Value,
      (o = none → (∀ k, ¬ inputAt H.env p k) ∧ ∀ x j, ¬ elementAt H.env p x j) ∧
      ∀ v, o = some v → Fits v ∧ (∀ n, H.NodeWant W X n p v) ∧
        ∃ A ∈ R.inputs ++ R.streams ++ R.tapes, A.low p ∧ v.scalar = A.ty ∧
          ∀ s, A.high s → A.low s → False := by
  have hf := hS.facts
  obtain ⟨_, _, opens, -, hbd⟩ := hf.boundariesOk
  have htape := boundaries_tape hbd
  obtain ⟨-, hbase, hmain, -, -⟩ := hS.of_main h0 W
  have hbn : H.env.base.nodes = 0 := by rw [hbase]
  have hty : ∀ n (hn : n < H.env.table.nodes.length),
      nodeType (Context.of g) n = H.env.table.nodes[n].ty := by
    intro n hn
    have := context_nodes hmain hn
    rw [base_zero g, Nat.zero_add] at this
    unfold nodeType
    rw [this]
    rfl
  have hplain : ∀ x ∈ H.env.table.tapes, x.1 < H.env.table.nodes.length → ∀ (L : List Lane) s,
      (⟨x.1, nodeType (Context.of g) x.1, streamSlots (nodeType (Context.of g) x.1) x, L⟩ :
        TapeReader).high s →
      (⟨x.1, nodeType (Context.of g) x.1, streamSlots (nodeType (Context.of g) x.1) x, L⟩ :
        TapeReader).low s → False := by
    intro x hx hk L s hh hl
    refine stream_uncrossed (fun hg => tape_uncrossed htape hx ?_) hh hl
    rw [Env.nodes_getElem?, hbn, Nat.sub_zero, List.getElem?_eq_getElem hk, Option.map_some,
      Option.getD_some, ← hty x.1 hk]
    exact hg
  have htyC : ∀ A ∈ R.inputs ++ R.streams, A.node < H.env.table.nodes.length →
      ∃ node, H.env.table.nodes[A.node]? = some node ∧ A.ty = node.ty := by
    intro A hA hn
    rcases List.mem_append.mp hA with hi | hs
    · obtain ⟨k, node, slot, hk, -, rfl⟩ := (R.mem_inputs A).mp hi
      exact ⟨node, hk, rfl⟩
    · obtain ⟨x, -, ⟨-, rfl⟩ | ⟨_, -, _, -, rfl⟩⟩ := (R.mem_streams A).mp hs
      · exact ⟨_, List.getElem?_eq_getElem hn, hty _ hn⟩
      · exact ⟨_, List.getElem?_eq_getElem hn, hty _ hn⟩
  have hsolo : ∀ A ∈ R.inputs ++ R.streams, A.node < H.env.table.nodes.length →
      ∃ w : Graph.Value, w.scalar = A.ty ∧ Fits w ∧ H.NodeWant W X A.node p w := by
    intro A hA hn
    obtain ⟨node, hnd, htyA⟩ := htyC A hA hn
    obtain ⟨hn', rfl⟩ := List.getElem?_eq_some_iff.mp hnd
    obtain ⟨w, hws, hfit, hD⟩ := hS.node_solo hcheck hsat h0 W X hn' p
    exact ⟨w, hws.trans htyA.symm, hfit, hD⟩
  have hcell : ∀ A ∈ R.inputs ++ R.streams, A.node < H.env.table.nodes.length → ∀ a,
      A.lanes.filter (·.emits.contains p) = [a] →
      W.Tied T a (a.emitOf p) A.ty (H.NodeWant W X A.node p) ∨
        ∀ w : Graph.Value, w.scalar = A.ty → Fits w → H.NodeWant W X A.node p w := by
    intro A hA hn a hfa
    obtain ⟨node, hnd, htyA⟩ := htyC A hA hn
    obtain ⟨hn', rfl⟩ := List.getElem?_eq_some_iff.mp hnd
    have hmem : a ∈ A.lanes.filter (·.emits.contains p) := by
      rw [hfa]
      exact List.mem_singleton_self a
    obtain ⟨hal, hpc⟩ := List.mem_filter.mp hmem
    rw [R.lanes_eq hA] at hal
    obtain ⟨haW, han⟩ := List.mem_filter.mp hal
    have := hS.node_cell hcheck hsat h0 W X hn' haW (by simpa using han) hpc
    rw [htyA]
    exact this
  have hmet : ∀ A₀ ∈ R.inputs ++ R.streams, A₀.low p → A₀.node < H.env.table.nodes.length →
      (∀ s, A₀.high s → A₀.low s → False) →
      ∃ w : Graph.Value, Fits w ∧ ∀ A ∈ R.inputs ++ R.streams, A.low p →
        A.node < H.env.table.nodes.length → (∀ s, A.high s → A.low s → False) →
        H.NodeWant W X A.node p w ∧ w.scalar = A.ty := by
    intro A₀ hm₀ hl₀ hn₀ hx₀
    obtain ⟨w, hfit, hw⟩ := W.claims_met hcheck hsat hap (p := p)
      (C := fun A => A ∈ R.inputs ++ R.streams ∧ A.low p ∧
        A.node < H.env.table.nodes.length ∧ ∀ s, A.high s → A.low s → False)
      (D := fun A w => H.NodeWant W X A.node p w) (fun A h => ⟨h.1, h.2.1⟩)
      (fun A h => hsolo A h.1 h.2.2.1) (fun A h a hfa => hcell A h.1 h.2.2.1 a hfa)
      (A₀ := A₀) ⟨hm₀, hl₀, hn₀, hx₀⟩
    exact ⟨w, hfit, fun A h1 h2 h3 h4 => hw A ⟨h1, h2, h3, h4⟩⟩
  have hinC : ∀ k, inputAt H.env p k → ∃ A ∈ R.inputs ++ R.streams, A.low p ∧
      (∀ s, A.high s → A.low s → False) ∧ A.node = k := by
    intro k ⟨hk, hop⟩
    exact ⟨⟨k, H.env.table.nodes[k].ty,
      (tapeSlots H.env.table.nodes[k].ty p).map fun s => ⟨s, 1, 1⟩,
      W.all.filter (·.node == k)⟩,
      List.mem_append_left _
        ((R.mem_inputs _).mpr ⟨k, _, p, List.getElem?_eq_getElem hk, hop, rfl⟩),
      low_input.mpr rfl, fun s hh hl => input_uncrossed hh hl, rfl⟩
  have helC : ∀ x j, elementAt H.env p x j → W.passed.find? (·.stream == x.1) = none →
      ∃ A ∈ R.inputs ++ R.streams, A.low p ∧ (∀ s, A.high s → A.low s → False) ∧
        A.node = x.1 := by
    intro x j ⟨hx, hk, hj, hpj⟩ hfp
    rw [hbn, Nat.sub_zero] at hk
    exact ⟨⟨x.1, nodeType (Context.of g) x.1, streamSlots (nodeType (Context.of g) x.1) x,
      W.all.filter (·.node == x.1)⟩,
      List.mem_append_right _ ((R.mem_streams _).mpr ⟨x, hx, .inl ⟨hfp, rfl⟩⟩),
      low_stream.mpr ⟨j, hj, hpj⟩, hplain x hx hk _, rfl⟩
  have hpaC : ∀ H' ∈ W.passed, ∀ p' rank, runRank H'.runs p' = some rank →
      (p : ℤ) = tapeSlot H'.tape p' → H'.stream < H.env.table.nodes.length ∧
        ∃ A ∈ R.inputs ++ R.streams, A.low p ∧ (∀ s, A.high s → A.low s → False) ∧
          A.node = H'.stream := by
    intro H' hH' p' rank hrank hslot
    obtain ⟨hn, x, _, _, _, _, -, -, hx, htp, -⟩ := hS.passed_spec hcheck hsat h0 W hH'
    obtain ⟨r, hr, hpr⟩ := List.mem_flatMap.mp (runRank_mem hrank)
    obtain ⟨e, he, rfl⟩ := List.mem_range'.mp hpr
    have hx1 : x.1 = H'.stream := by simpa using List.find?_some hx
    have hfirst : r.1.first ∈ H'.runs.flatMap passesOf :=
      List.mem_flatMap.mpr ⟨r, hr, List.mem_range'.mpr ⟨0, by omega, by simp⟩⟩
    obtain ⟨-, -, h0s⟩ := W.passed_window hH' hfirst
    have hfp : W.passed.find? (·.stream == x.1) = some H' := by
      cases hf' : W.passed.find? (·.stream == x.1) with
      | none =>
        have := List.find?_eq_none.mp hf' H' hH'
        simp [hx1] at this
      | some H'' =>
        have h1 : H''.stream = x.1 := by simpa using List.find?_some hf'
        rw [W.passed_unique (List.mem_of_find?_eq_some hf') hH' (h1.trans hx1)]
    have hxm : x ∈ H.env.table.tapes := List.mem_of_find?_eq_some hx
    have hAs : (⟨x.1, nodeType (Context.of g) x.1, streamSlots (nodeType (Context.of g) x.1)
        (x.1, ⟨0, (tapeSlot x.2 r.1.first).toNat, x.2.stride * r.1.step, r.1.count⟩),
        W.all.filter (·.node == x.1)⟩ : TapeReader) ∈ R.streams :=
      (R.mem_streams _).mpr ⟨x, hxm, .inr ⟨H', hfp, r, hr, rfl⟩⟩
    have hnn : (0 : ℤ) ≤ tapeSlot x.2 r.1.first := by
      rw [← htp]
      exact h0s
    refine ⟨hn, _, List.mem_append_right _ hAs, low_stream.mpr ⟨e, he, ?_⟩,
      fun s hh hl => ?_, hx1⟩
    · show (p : ℤ) = (((tapeSlot x.2 r.1.first).toNat : ℕ) : ℤ) +
        x.2.stride * (r.1.step : ℤ) * (e : ℤ)
      rw [Int.toNat_of_nonneg hnn, hslot, htp]
      unfold tapeSlot
      push_cast
      ring
    · obtain ⟨e', he', hs'⟩ := low_stream.mp hl
      have hpm : r.1.first + r.1.step * e' ∈ H'.runs.flatMap passesOf :=
        List.mem_flatMap.mpr ⟨r, hr, List.mem_range'.mpr ⟨e', he', rfl⟩⟩
      obtain ⟨hw1, hw2, -⟩ := W.passed_window hH' hpm
      rw [htp] at hw1 hw2
      have hs'' : (s : ℤ) = tapeSlot x.2 r.1.first + x.2.stride * (r.1.step : ℤ) * (e' : ℤ) := by
        rw [← Int.toNat_of_nonneg hnn]
        exact hs'
      have hc : ((r.1.first + r.1.step * e' - x.2.first : ℕ) : ℤ) =
          ((r.1.first + r.1.step * e' : ℕ) : ℤ) - (x.2.first : ℤ) := by omega
      have hTl : (⟨x.1, nodeType (Context.of g) x.1,
          streamSlots (nodeType (Context.of g) x.1) x, []⟩ : TapeReader).low s := by
        refine low_stream.mpr ⟨r.1.first + r.1.step * e' - x.2.first, by omega, ?_⟩
        rw [hs'', hc]
        unfold tapeSlot
        push_cast
        ring
      exact (mistyped_none (R.typed _ ((R.mem_tapes _).mpr ⟨x, hxm, by rw [hfp]; rfl, rfl⟩) _
        (List.mem_append_left _ (List.mem_append_right _ hAs))) s).2.2 hh hTl
  have hT : ∀ x j, elementAt H.env p x j → ∀ H', W.passed.find? (·.stream == x.1) = some H' →
      ∃ A ∈ R.tapes, A.low p ∧ (∀ s, A.high s → A.low s → False) ∧
        (∃ w : Graph.Value, w.scalar = A.ty ∧ Fits w) ∧
        ∀ w : Graph.Value, w.scalar = A.ty → Fits w → H.ElementWant x j w := by
    intro x j ⟨hx, hk, hj, hpj⟩ H' hfp
    rw [hbn, Nat.sub_zero] at hk
    have hH' : H' ∈ W.passed := List.mem_of_find?_eq_some hfp
    have hst : H'.stream = x.1 := by simpa using List.find?_some hfp
    obtain ⟨hn, _, _, _, _, _, hop, hface, -⟩ := hS.passed_spec hcheck hsat h0 W hH'
    have hnx : H.env.table.nodes[x.1]? = some H.env.table.nodes[H'.stream] := by
      rw [← hst]
      exact List.getElem?_eq_getElem hn
    have hopx : H.env.table.nodes[x.1].op = .stream := by
      rw [(List.getElem?_eq_some_iff.mp hnx).2]
      exact hop
    refine ⟨⟨x.1, nodeType (Context.of g) x.1, streamSlots (nodeType (Context.of g) x.1) x, []⟩,
      (R.mem_tapes _).mpr ⟨x, hx, by rw [hfp]; rfl, rfl⟩, low_stream.mpr ⟨j, hj, hpj⟩,
      hplain x hx hk _, ?_, fun w hws hfit => ⟨hfit, fun node hnd => ?_⟩⟩
    · obtain ⟨w, hws, hfit⟩ := Held.typed_value hf hk
      exact ⟨w, hws.trans (hty x.1 hk).symm, hfit⟩
    · rw [hbn, Nat.sub_zero, List.getElem?_eq_getElem hk, Option.some.injEq] at hnd
      subst hnd
      refine ⟨hws.trans (hty x.1 hk), fun _ _ _ _ => ?_⟩
      rw [hbn, Nat.sub_zero]
      exact Held.faces_free hf hk (.inr hopx) (by rw [← hst]; exact hface) _ _
  by_cases hC : ∃ A ∈ R.inputs ++ R.streams, A.low p ∧ A.node < H.env.table.nodes.length ∧
      ∀ s, A.high s → A.low s → False
  · obtain ⟨A₀, hm₀, hl₀, hn₀, hx₀⟩ := hC
    obtain ⟨w, hfit, hw⟩ := hmet A₀ hm₀ hl₀ hn₀ hx₀
    refine ⟨some w, fun h => absurd h (by simp), fun v hv => ?_⟩
    obtain rfl : w = v := Option.some.inj hv
    refine ⟨hfit, fun n => ⟨fun hin => ?_, fun x j hel hx => ?_,
      fun H' p' rank qu iu blk k hiu hblk hH' hst hrank hslot => ?_⟩,
      A₀, List.mem_append_left _ hm₀, hl₀, (hw A₀ hm₀ hl₀ hn₀ hx₀).2, hx₀⟩
    · obtain ⟨A, hA, hlA, hxA, rfl⟩ := hinC n hin
      exact (hw A hA hlA hin.1 hxA).1.1 hin
    · cases hfp : W.passed.find? (·.stream == x.1) with
      | none =>
        obtain ⟨A, hA, hlA, hxA, hAn⟩ := helC x j hel hfp
        have hk : x.1 < H.env.table.nodes.length := by
          have := hel.2.1
          rwa [hbn, Nat.sub_zero] at this
        have := (hw A hA hlA (by rw [hAn]; exact hk) hxA).1
        rw [hAn] at this
        exact this.2.1 x j hel rfl
      | some H' =>
        obtain ⟨A, hA, hlA, -, -, hEW⟩ := hT x j hel H' hfp
        exact hEW w ((hw A₀ hm₀ hl₀ hn₀ hx₀).2.trans (R.one_type hap
          (List.mem_append_left _ hm₀) (List.mem_append_right _ hA) hl₀ hlA)) hfit
    · obtain ⟨hn', A, hA, hlA, hxA, hAn⟩ := hpaC H' hH' p' rank hrank hslot
      have := (hw A hA hlA (by rw [hAn]; exact hn') hxA).1
      rw [hAn] at this
      exact this.2.2 H' p' rank qu iu blk k hiu hblk hH' rfl hrank hslot
  · by_cases hE : ∃ x j, elementAt H.env p x j
    · obtain ⟨x₀, j₀, hel₀⟩ := hE
      have hpass : ∀ x j, elementAt H.env p x j →
          ∃ H', W.passed.find? (·.stream == x.1) = some H' := by
        intro x j hel
        cases hfp : W.passed.find? (·.stream == x.1) with
        | some H' => exact ⟨H', rfl⟩
        | none =>
          obtain ⟨A, hA, hlA, hxA, hAn⟩ := helC x j hel hfp
          have hk := hel.2.1
          rw [hbn, Nat.sub_zero] at hk
          exact absurd ⟨A, hA, hlA, by rw [hAn]; exact hk, hxA⟩ hC
      obtain ⟨H'₀, hfp₀⟩ := hpass x₀ j₀ hel₀
      obtain ⟨A₁, hA₁, hl₁, hx₁, ⟨w, hws, hfit⟩, -⟩ := hT x₀ j₀ hel₀ H'₀ hfp₀
      refine ⟨some w, fun h => absurd h (by simp), fun v hv => ?_⟩
      obtain rfl : w = v := Option.some.inj hv
      refine ⟨hfit, fun n => ⟨fun hin => ?_, fun x j hel _ => ?_,
        fun H' p' rank _ _ _ _ _ _ hH' _ hrank hslot => ?_⟩,
        A₁, List.mem_append_right _ hA₁, hl₁, hws, hx₁⟩
      · obtain ⟨A, hA, hlA, hxA, hAn⟩ := hinC n hin
        exact absurd ⟨A, hA, hlA, by rw [hAn]; exact hin.1, hxA⟩ hC
      · obtain ⟨H', hfp⟩ := hpass x j hel
        obtain ⟨A, hA, hlA, -, -, hEW⟩ := hT x j hel H' hfp
        exact hEW w (hws.trans (R.one_type hap (List.mem_append_right _ hA₁)
          (List.mem_append_right _ hA) hl₁ hlA)) hfit
      · obtain ⟨hn', A, hA, hlA, hxA, hAn⟩ := hpaC H' hH' p' rank hrank hslot
        exact absurd ⟨A, hA, hlA, by rw [hAn]; exact hn', hxA⟩ hC
    · refine ⟨none, fun _ => ⟨fun k hk => ?_, fun x j h => hE ⟨x, j, h⟩⟩,
        fun v h => absurd h (by simp)⟩
      obtain ⟨A, hA, hlA, hxA, hAn⟩ := hinC k hk
      exact hC ⟨A, hA, hlA, by rw [hAn]; exact hk.1, hxA⟩

end Held.Seat

end Heka.Sound
