-- SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
-- SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
-- SPDX-License-Identifier: MIT OR Apache-2.0

module

public import Heka.Sound.Held.Calls
public import Heka.Sound.PairLink

/-!
# A native call on Π's buses

The step of a call to the Keccak native needs the chiplet block that answers it, and the value
G's run gives the call. Such a call passes 25 lanes and takes 25 back on the chiplet's bus, with
two emits per run. We show that the two emits meet the first and last rows of one chiplet block
(`native_link`), and that G's run gives the call Keccak-f[1600] of its lanes (`native_keccak`).

Only a table that `natives` accepts answers on the chiplet's bus, and `sameTable` holds that table
to the chiplet's (`native_response`). Its linking endpoint emits the first and last rows of each
block, block by block (`keccak_emits`). The requests' ranks start even, as for a `:pair` call, and
a call's two emits therefore fall on one block (`native_link`, through `ranks_apart`).

On that block, the call's result slots read as the block's lanes, and each lane's cell is the face
of its 64-bit word (`keccak_lane_face`). The block's last row is Keccak-f[1600] of its first
(`keccak_permutes`). G's run gives the call the same permutation of its 25 words (`native_keccak`,
`permute_length`), and the checker holds a model of every native that a call it accepts reaches
(`requests_model`). The step of a native call takes these facts to read its results off the
block's last row.
-/

@[expose] public section

namespace Heka.Sound

open Statement Hekate Heka.Check

variable {cutBound : ℕ}

/-- The Keccak chiplet's lanes as its linking endpoint keys them, lane by lane. -/
def laneSlots : List Slot :=
  (List.range 25).map fun lane => .column (HekateKeccak.getLaneCol (lane % 5) (lane / 5))

theorem linkingSpec_slots : HekateKeccak.linkingSpec.slots = laneSlots ++ [.emitRank] := by
  simp only [BusSpec.slots, HekateKeccak.linkingSpec, laneSlots, List.flatMap_append,
    List.flatMap_map]
  rw [List.map_eq_flatMap]
  rfl

theorem laneSlots_flatten :
    laneSlots = ((List.range 25).map fun lane =>
      [Slot.column (HekateKeccak.getLaneCol (lane % 5) (lane / 5))]).flatten := by
  simp only [laneSlots]
  rw [List.map_eq_flatMap]
  rfl

/-- On a program `check` accepts, an endpoint of Π that answers on the Keccak chiplet's
bus is the linking endpoint of a table that `natives` accepts, which `sameTable` holds
to the chiplet's table at some count of blocks. No seat answers on that bus, because
a seat answers only on its own table's buses and binds its lanes on the tape bus. -/
theorem native_response {g : Graph} {π : Program} {c : Certificate}
    (hcheck : check g π c cutBound = .ok ()) (h : Heights) {p : Placed} (hp : p ∈ π.placed h)
    (hb : p.busId = HekateKeccak.busId) (hs : p.spec.rankSide = some .response) :
    ∃ blocks, sameTable p.index p.table (HekateKeccak.table blocks) = .ok () ∧
      p.spec = HekateKeccak.linkingSpec := by
  obtain ⟨-, -, -, -, taken, hnat, -, -, rs, -, hwalk, -, -, -⟩ := check_ok hcheck
  rw [placed_eq] at hp
  obtain ⟨x, hx, hpx⟩ := List.mem_flatMap.mp hp
  obtain ⟨q, hq, rfl⟩ := List.getElem_of_mem hx
  obtain ⟨h1, h2, he⟩ := tableList_getElem π h hq
  rw [he] at hpx
  unfold tableEndpoints at hpx
  obtain ⟨⟨busId, spec⟩, hmem, rfl⟩ := List.mem_map.mp hpx
  by_cases ht : q ∈ taken
  · obtain ⟨got, blocks, hgot, hsame⟩ := natives_taken hnat q ht
    rw [List.getElem?_eq_getElem h1, Option.some.injEq] at hgot
    subst hgot
    obtain ⟨-, -, -, -, -, hbuses, -⟩ := sameTable_ok hsame
    rw [hbuses] at hmem
    simp only [HekateKeccak.table, List.mem_singleton, Prod.mk.injEq] at hmem
    obtain ⟨-, rfl⟩ := hmem
    exact ⟨blocks, hsame, rfl⟩
  · exfalso
    obtain ⟨a, ha, before, -, -, hrun⟩ := hwalk.program h1 ht
    obtain ⟨e, he', hee⟩ := List.getElem_of_mem hmem
    obtain ⟨_, _, _, rsq, hrl, -, -, -, hseats⟩ := program_tiles hrun
    obtain ⟨i, hi, hlo, hhi⟩ := seat_cover hrun he'
    obtain ⟨seen, -, hc⟩ := hseats i hi (by rw [hrl]; exact hi)
    obtain ⟨links, -, -, -, -, hrec, -, -, -, -, nc, lcs, cl, opens, -, -, hadm, hord, hlcs, -, -,
      -, -, -, -, -, -, hbusOk, -⟩ := checkSeat_ok hc
    obtain ⟨reqs, ans, hreqs, hans, hnext, hall, hlane⟩ :=
      seat_endpoint hbusOk rfl hlcs (records_loops hrec) rfl hord hadm
    obtain ⟨k, rfl⟩ : ∃ k, e = (seated (Context.of g).graph c q)[i].offsets.endpoints + k :=
      ⟨e - (seated (Context.of g).graph c q)[i].offsets.endpoints, by omega⟩
    simp only at hee
    by_cases hk : k < (reqs.flatMap (·.1) ++ ans).length
    · obtain ⟨he'', hend⟩ := hall k hk
      obtain ⟨hbus₀, -, -, -, hside₀, -⟩ := endpoint_ok hend
      rw [hee] at hbus₀ hside₀
      simp only at hbus₀ hside₀ hb hs
      rw [hs, Option.some.injEq] at hside₀
      have hm : nativeOf "heka_std::keccak::F1600".toList = some keccak := by simp [nativeOf]
      rcases List.mem_append.mp (List.getElem_mem hk) with hw | hw
      · obtain ⟨r, hr, hwr⟩ := List.mem_flatMap.mp hw
        obtain ⟨x, -, hrq⟩ := mapM_ok_mem hreqs r hr
        obtain ⟨callee, -, hallr⟩ := requests_buses hrq
        rw [(hallr _ hwr).1] at hside₀
        cases hside₀
      · obtain ⟨-, -, hbw⟩ := answers_buses hans _ hw
        rw [← hbus₀, hb] at hbw
        have hapart := native_apart
          (y := (seatEnv (Context.of g) (seated (Context.of g).graph c q)[i] lcs).table.name)
          hm
        rcases hbw with hbw | hbw | hbw
        · exact hapart.1 hbw
        · exact hapart.2.1 hbw
        · exact hapart.2.2 hbw
    · obtain ⟨m, rfl⟩ : ∃ m, k = (reqs.flatMap (·.1) ++ ans).length + m :=
        ⟨k - (reqs.flatMap (·.1) ++ ans).length, by omega⟩
      obtain ⟨he'', hbd⟩ := hlane m (by omega)
      obtain ⟨hbus', -⟩ := bindDemand_ok hbd
      rw [hee] at hbus'
      exact (tape_apart (y := [])).2.2.2 (hbus'.symm.trans hb)

/-- On a table that `sameTable` holds to the chiplet's at `blocks` blocks, the Keccak chiplet's
linking endpoint emits the first and last rows of each block, block by block. -/
theorem keccak_emits {p : Placed} {blocks : ℕ}
    (hsame : sameTable p.index p.table (HekateKeccak.table blocks) = .ok ())
    (hspec : p.spec = HekateKeccak.linkingSpec) :
    emitRows p.numVars p.selectorShape =
      (List.range blocks).flatMap fun k => [k * HekateKeccak.blockRows,
        k * HekateKeccak.blockRows + 24] := by
  obtain ⟨-, -, -, -, hfixed, -⟩ := sameTable_ok hsame
  have hind : indicatorOffsets ((List.range HekateKeccak.blockRows).map fun off =>
      if off = 0 ∨ off = HekateKeccak.blockRows - 1 then (1 : GF256) else 0) = [0, 24] := by
    decide +kernel
  unfold Placed.selectorShape Table.pin
  rw [hspec, hfixed]
  simp only [HekateKeccak.linkingSpec, HekateKeccak.table, HekateKeccak.fixedColumns,
    Option.bind_some, List.find?_cons]
  simp only [HekateKeccak.sRound, HekateKeccak.sInOut, emitRows]
  simp [hind]

/-- On a program `check` accepts and traces Π satisfies, a call to the Keccak native meets one
block of a table of Π that `natives` accepts for it. On the call's row, the call's result slots
read as the block's lanes on its first row. On the row after, they read as its lanes on its last
row. -/
theorem native_link {g : Graph} {π : Program} {c : Certificate}
    (hcheck : check g π c cutBound = .ok ())
    {h : Heights} {pub : List GF256} {T : ℕ → ℕ → ℕ → GF256} (hsat : Sat π h pub T)
    {q i : ℕ} (hi : i < (seated g c q).length)
    {lcs : Array LoopClasses}
    (hlcs : SeatClasses (Context.of g) c π cutBound q i (seated g c q)[i] lcs)
    {reqs : List (List Wanted × ℕ)}
    (hreqs : (seatEnv (Context.of g) (seated g c q)[i] lcs).table.calls.zipIdx.mapM (fun x =>
      requests (seatEnv (Context.of g) (seated g c q)[i] lcs) (seated g c q)[i].body
        (seated g c q)[i].offsets (seated g c q)[i].height x.1
        ((seatEnv (Context.of g) (seated g c q)[i] lcs).base.calls + x.2)) = .ok reqs)
    {ci : ℕ} (hcr : ci < reqs.length) {resSl : List (List Slot)} {L : List ℕ} {a : ℕ}
    (hes : reqs[ci].1 = [⟨HekateKeccak.busId, .request, resSl.flatten, 0,
      everyBlock (seated g c q)[i].height (L.flatMap fun r => [r + a, r + a + 1])⟩])
    {blk jq : ℕ} (hblk : blk < (seated g c q)[i].height.blocks) (hjq : jq < L.length) :
    ∃ (hq : q < (tableList π h).length) (j : ℕ) (hj : j < (π.placed h).length) (blocks k : ℕ),
      sameTable (π.placed h)[j].index (π.placed h)[j].table (HekateKeccak.table blocks) =
        .ok () ∧
      (∃ pub', (π.placed h)[j].table.Holds (T (π.placed h)[j].index) (π.placed h)[j].numVars
        pub') ∧
      k < blocks ∧ blocks * HekateKeccak.blockRows ≤ 2 ^ (π.placed h)[j].numVars ∧
      resSl.flatten.map (slotOn ((tableList π h)[q].1.1.virtualTrace (T q))
          (blk * (seated g c q)[i].height.block + (L[jq] + a))) =
        laneSlots.map (slotOn ((π.placed h)[j].table.virtualTrace (T (π.placed h)[j].index))
          (k * HekateKeccak.blockRows)) ∧
      resSl.flatten.map (slotOn ((tableList π h)[q].1.1.virtualTrace (T q))
          (blk * (seated g c q)[i].height.block + (L[jq] + a + 1))) =
        laneSlots.map (slotOn ((π.placed h)[j].table.virtualTrace (T (π.placed h)[j].index))
          (k * HekateKeccak.blockRows + 24)) := by
  have hlen : h.chiplets.length = π.chiplets.length := hsat.1.1.2.1
  have hw := blockStart_getElem? (fun r : List Wanted × ℕ => r.1) reqs hcr (i := 0)
    (by simp [hes])
  simp only [hes, List.getElem_cons_zero, Nat.add_zero] at hw
  set pos := blockStart reqs (fun r : List Wanted × ℕ => r.1) ci with hposdef
  obtain ⟨hpos, hWpos⟩ := List.getElem?_eq_some_iff.mp hw
  obtain ⟨hq, n, opens, reqs', ans, -, -, hreqs', -, hW⟩ :=
    wanted_placed hcheck hlen hi hlcs
  rw [hreqs, Except.ok.injEq] at hreqs'
  subst hreqs'
  have hposW : pos < (reqs.flatMap (·.1) ++ ans).length := by
    rw [List.length_append]
    omega
  have hWpos' : (reqs.flatMap (·.1) ++ ans)[pos] = (reqs.flatMap (·.1) : List Wanted)[pos] :=
    List.getElem_append_left hpos
  obtain ⟨jk, hjk, -, htab, hidx, hnvk, hb, hsd, hsl, hrows⟩ := hW pos hposW
  rw [hWpos', hWpos] at hb hsd hsl hrows
  simp only at hb hsd hsl hrows
  have hm : nativeOf "heka_std::keccak::F1600".toList = some keccak := by simp [nativeOf]
  have hbusNot : ∀ U : List Char, HekateKeccak.busId ≠ String.ofList U ++ "::args" ∧
      HekateKeccak.busId ≠ String.ofList U ++ "::ret" :=
    fun U => ⟨(native_apart (y := U) hm).1, (native_apart (y := U) hm).2.1⟩
  have hreqEven : Even (rankBase (π.placed h) jk HekateKeccak.busId .request) :=
    rankBase_even
      (placed_even hcheck h hbusNot fun h' => (tape_apart (y := [])).2.2.2 h'.symm) jk
  have hrespEven : ∀ jj, Even (rankBase (π.placed h) jj HekateKeccak.busId .response) :=
    rankBase_even fun p hp hpb hps => by
      obtain ⟨bl, hs, hsp⟩ := native_response hcheck h hp hpb hps
      unfold Placed.emits
      rw [keccak_emits hs hsp, flatMap_two_length, List.length_range]
      exact even_two_mul _
  have hPlen : (L.flatMap fun r => [r + a, r + a + 1]).length = 2 * L.length :=
    flatMap_two_length L (· + a) (· + a + 1)
  have hemits : (π.placed h)[jk].emits = (seated g c q)[i].height.blocks * (2 * L.length) := by
    unfold Placed.emits
    rw [hrows, everyBlock_length, hPlen]
  have ht : blk * (2 * L.length) + 2 * jq < (π.placed h)[jk].emits := by
    rw [hemits]
    nlinarith
  have ht' : blk * (2 * L.length) + 2 * jq + 1 < (π.placed h)[jk].emits := by
    rw [hemits]
    nlinarith
  obtain ⟨j1, side1, t1, hj1, ht1, hbus1, hside1, hne1, hrank1, hkey1⟩ :=
    ordered_match hsat hjk hsd ht
  obtain ⟨j2, side2, t2, hj2, ht2, hbus2, hside2, hne2, hrank2, hkey2⟩ :=
    ordered_match hsat hjk hsd ht'
  have hresp : ∀ s : Side, s ≠ .request → s = .response := by
    intro s hs
    cases s with
    | request => exact absurd rfl hs
    | response => rfl
  rw [hresp side1 hne1] at hside1 hrank1
  rw [hresp side2 hne2] at hside2 hrank2
  rw [hb] at hbus1 hbus2 hrank1 hrank2
  obtain ⟨blocks, hsame, hspec1⟩ := native_response hcheck h (List.getElem_mem hj1) hbus1 hside1
  have hE1 := keccak_emits hsame hspec1
  have hemits1 : (π.placed h)[j1].emits = 2 * blocks := by
    unfold Placed.emits
    rw [hE1, flatMap_two_length, List.length_range]
  obtain ⟨r1, hr1⟩ := hreqEven
  obtain ⟨r2, hr2⟩ := hrespEven j1
  have hmul : blk * (2 * L.length) = 2 * (blk * L.length) := by ring
  have ht1s : t1 + 1 < (π.placed h)[j1].emits := by
    have := ht1
    rw [hemits1] at this ⊢
    omega
  obtain ⟨rfl, rfl⟩ : j1 = j2 ∧ t1 + 1 = t2 :=
    ranks_apart hj1 hj2 ⟨hbus1, hside1⟩ ⟨hbus2, hside2⟩ ht1s ht2 (by omega)
  obtain ⟨k, rfl⟩ : ∃ k, t1 = 2 * k := ⟨t1 / 2, by omega⟩
  have hk : k < blocks := by
    have := ht1
    rw [hemits1] at this
    omega
  obtain ⟨hE0, hE24⟩ := flatMap_two_getElem? (List.range blocks) (· * HekateKeccak.blockRows)
    (· * HekateKeccak.blockRows + 24) (j := k) (by simpa using hk)
  simp only [List.getElem_range] at hE0 hE24
  have hx1 : (emitRows (π.placed h)[j1].numVars (π.placed h)[j1].selectorShape)[2 * k]'ht1 =
      k * HekateKeccak.blockRows := by
    have h' : (emitRows (π.placed h)[j1].numVars (π.placed h)[j1].selectorShape)[2 * k]? =
        some (k * HekateKeccak.blockRows) := by rw [hE1]; exact hE0
    rw [List.getElem?_eq_getElem ht1, Option.some.injEq] at h'
    exact h'
  have hx1' : (emitRows (π.placed h)[j1].numVars (π.placed h)[j1].selectorShape)[2 * k + 1]'ht2 =
      k * HekateKeccak.blockRows + 24 := by
    have h' : (emitRows (π.placed h)[j1].numVars (π.placed h)[j1].selectorShape)[2 * k + 1]? =
        some (k * HekateKeccak.blockRows + 24) := by rw [hE1]; exact hE24
    rw [List.getElem?_eq_getElem ht2, Option.some.injEq] at h'
    exact h'
  have hj2' : 2 * jq < (L.flatMap fun r => [r + a, r + a + 1]).length := by
    rw [hPlen]
    omega
  have hj2'' : 2 * jq + 1 < (L.flatMap fun r => [r + a, r + a + 1]).length := by
    rw [hPlen]
    omega
  obtain ⟨hP0, hP1⟩ := flatMap_two_getElem? L (· + a) (· + a + 1) hjq
  have hx : (emitRows (π.placed h)[jk].numVars (π.placed h)[jk].selectorShape)[
      blk * (2 * L.length) + 2 * jq]'ht = blk * (seated g c q)[i].height.block + (L[jq] + a) := by
    have h' : (emitRows (π.placed h)[jk].numVars (π.placed h)[jk].selectorShape)[
        blk * (2 * L.length) + 2 * jq]? =
        some (blk * (seated g c q)[i].height.block + (L[jq] + a)) := by
      rw [hrows, ← hPlen, everyBlock_getElem? _ _ hblk hj2',
        (List.getElem?_eq_some_iff.mp hP0).2]
    rw [List.getElem?_eq_getElem ht, Option.some.injEq] at h'
    exact h'
  have hx' : (emitRows (π.placed h)[jk].numVars (π.placed h)[jk].selectorShape)[
      blk * (2 * L.length) + 2 * jq + 1]'ht' =
      blk * (seated g c q)[i].height.block + (L[jq] + a + 1) := by
    have h' : (emitRows (π.placed h)[jk].numVars (π.placed h)[jk].selectorShape)[
        blk * (2 * L.length) + 2 * jq + 1]? =
        some (blk * (seated g c q)[i].height.block + (L[jq] + a + 1)) := by
      rw [hrows, ← hPlen, Nat.add_assoc, everyBlock_getElem? _ _ hblk hj2'',
        (List.getElem?_eq_some_iff.mp hP1).2]
    rw [List.getElem?_eq_getElem ht', Option.some.injEq] at h'
    exact h'
  rw [hx1, hx] at hkey1
  rw [hx1', hx'] at hkey2
  obtain ⟨-, hsp1, hV1, -, -⟩ := endpoints_getElem π h T hj1
  obtain ⟨-, hspk, hVk, -, -⟩ := endpoints_getElem π h T hjk
  have hplainL : ∀ s ∈ laneSlots, plainSlot s := by
    intro s hs
    obtain ⟨lane, -, rfl⟩ := List.mem_map.mp hs
    trivial
  have hplainR : ∀ s ∈ resSl.flatten, plainSlot s := by
    obtain ⟨x, -, hrq⟩ := mapM_ok_mem hreqs reqs[ci] (List.getElem_mem hcr)
    have := requests_plain hrq ⟨HekateKeccak.busId, .request, resSl.flatten, 0,
      everyBlock (seated g c q)[i].height (L.flatMap fun r => [r + a, r + a + 1])⟩
      (by simp only [List.get_eq_getElem, hes]; exact List.mem_singleton_self _)
    exact this
  have hslots1 := slots_of_key (by rw [hsp1, hspec1]; exact linkingSpec_slots)
    (by rw [hspk]; exact hsl) hkey1
  have hslots2 := slots_of_key (by rw [hsp1, hspec1]; exact linkingSpec_slots)
    (by rw [hspk]; exact hsl) hkey2
  rw [List.map_congr_left (fun s hs => slotValue_plain (hplainL s hs) _),
    List.map_congr_left (fun s hs => slotValue_plain (hplainR s hs) _), hV1, hVk, htab,
    hidx] at hslots1 hslots2
  obtain ⟨-, -, -, -, -, hrecv, hsel, -⟩ := ordered_facts hsat.1.2.2.2.2 hj1 hside1 hj1 rfl
  obtain ⟨-, -, hlt⟩ := endpoint_marks hsat hj1 hrecv hsel
  have hlast : (blocks - 1) * HekateKeccak.blockRows + 24 ∈
      emitRows (π.placed h)[j1].numVars (π.placed h)[j1].selectorShape := by
    rw [hE1]
    exact List.mem_flatMap.mpr ⟨blocks - 1, List.mem_range.mpr (by omega), by simp⟩
  have hfit : blocks * HekateKeccak.blockRows ≤ 2 ^ (π.placed h)[j1].numVars := by
    have := hlt _ hlast
    simp only [HekateKeccak.blockRows] at this ⊢
    obtain ⟨b', rfl⟩ : ∃ b', blocks = b' + 1 := ⟨blocks - 1, by omega⟩
    simp only [Nat.add_sub_cancel] at this
    omega
  obtain ⟨⟨pub', hhold⟩, -⟩ := placed_table hsat (List.getElem_mem hj1)
  exact ⟨hq, j1, hj1, blocks, k, hsame, ⟨pub', hhold⟩, hk, hfit, hslots1.symm, hslots2.symm⟩

/-- `requests` accepted on a call to a native: the checker holds a model of it. -/
theorem requests_model {env : Env} {b : Certificate.Body} {o : Certificate.Offsets}
    {h : Certificate.Height} {c : Graph.Call} {i : ℕ} {es : List Wanted} {times : ℕ}
    (hr : requests env b o h c i = .ok (es, times)) {callee : Graph.Table}
    (hc : env.cx.graph.tables[c.table]? = some callee) {name : List Char}
    (hn : callee.native = some name) : ∃ n, nativeOf name = some n := by
  cases hm : nativeOf name with
  | some n => exact ⟨n, rfl⟩
  | none =>
    unfold requests at hr
    simp only at hr
    obtain ⟨frames, -, hr⟩ := bind_ok.mp hr
    obtain ⟨ends, hends, -⟩ := bind_ok.mp hr
    unfold callEnds at hends
    simp only [hc, hn, hm] at hends
    obtain ⟨native, hnat, -⟩ := bind_ok.mp hends
    cases hnat

theorem permute_length (a : List (BitVec 64)) : (Keccak.permute a).length = 25 := by
  have key : ∀ (rcs : List (BitVec 64)) (b : List (BitVec 64)), b.length = 25 →
      (rcs.foldl (fun a rc => Keccak.iota rc (Keccak.chi (Keccak.pi (Keccak.rho
        (Keccak.theta a))))) b).length = 25 := by
    intro rcs
    induction rcs with
    | nil =>
      intro b hb
      simpa using hb
    | cons rc rcs ih =>
      intro b _
      simp only [List.foldl_cons]
      exact ih _ (by simp [Keccak.iota])
  unfold Keccak.permute
  cases hrc : Keccak.roundConstants with
  | nil => simp [Keccak.roundConstants] at hrc
  | cons rc rcs =>
    simp only [List.foldl_cons]
    exact key rcs _ (by simp [Keccak.iota])

/-- Let `sameTable` hold a table to the Keccak chiplet's, and let a trace hold on that table. On
each row below the height, each lane's cell is the face of the 64-bit word the lane reads there. -/
theorem keccak_lane_face {i blocks n : ℕ} {t : Table} {P : ℕ → ℕ → GF256} {pub : List GF256}
    (h : sameTable i t (HekateKeccak.table blocks) = .ok ()) (ht : t.Holds P n pub)
    {r : ℕ} (hr : r < 2 ^ n) {ℓ : ℕ} (hℓ : ℓ < 25) :
    t.virtualTrace P (HekateKeccak.getLaneCol (ℓ % 5) (ℓ / 5)) r =
      face (.word 64 ((HekateKeccak.lanes (t.virtualTrace P) r).getD ℓ 0)) := by
  have href := (sameTable_holds h P n pub).mp ht
  obtain ⟨-, -, hx, -⟩ := sameTable_ok h
  have hvt : t.virtualTrace P = (HekateKeccak.table blocks).virtualTrace P := by
    unfold Table.virtualTrace
    rw [hx]
  have hl := HekateKeccak.lanes_toNat href hr (x := ℓ % 5) (y := ℓ / 5) (by omega) (by omega)
  rw [show ℓ % 5 + 5 * (ℓ / 5) = ℓ by omega] at hl
  rw [hvt, HekateKeccak.virtual_lane r (by omega) (by omega),
    show ℓ % 5 + 5 * (ℓ / 5) = ℓ by omega]
  simp only [face, Graph.Value.number]
  rw [hl, Coords.ofNat_toNat]

/-- G's meaning of a call to `heka_std::keccak::F1600` on 25 operands that read as 64-bit words:
Keccak-f[1600] of those words. -/
theorem native_keccak {args : List Graph.Operand} {lanes : List (BitVec 64)}
    (hlen : lanes.length = 25) (hargs : args.length = 25)
    (hall : ∀ ℓ (h1 : ℓ < args.length) (h2 : ℓ < lanes.length),
      args[ℓ].typed (.word 64) = some (.word 64 lanes[ℓ])) :
    Graph.native "heka_std::keccak::F1600".toList args =
      some ((Keccak.permute lanes).map (.word 64)) := by
  unfold Graph.native
  simp only [↓reduceIte]
  rw [mapM_option_of_getElem (bs := lanes) (by omega) ?_]
  · simp [hlen]
  · intro ℓ h1 h2
    simp [hall ℓ h1 h2]

end Heka.Sound
