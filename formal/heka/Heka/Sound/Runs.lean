-- SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
-- SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
-- SPDX-License-Identifier: MIT OR Apache-2.0

module

public import Heka.Sound.Held.Callees
public import Heka.Sound.Held.Effects
public import Heka.Sound.Held.NodeStep
public import Heka.Sound.Publics

/-!
# Table runs

The end theorems need G's run of the main table to succeed on a trace Π satisfies and to publish
the trace's public vector. That run calls table functions, which call others in turn. We first
prove the runs of the table functions by induction on fuel, and then the main table's run on top
of them.

A table's run is the run of its top block. `Sim.top_block` shows that the block runs and agrees
with the trace once each of its steps does, a step being G's evaluation of one node, effect, call,
or loop start or pass. The `Held` files prove every step on a seat the checker accepts, with one
condition: a call steps only where the table it calls runs (`Held.Seat.callStep`).

G's run bounds the depth of its calls with fuel. The run of a table spends one unit and its top
block another, a loop's block runs on one unit less than the block around it, and a called table
runs on one unit less than the block that calls it. The checker computes each table's need, the
most fuel its run spends, and `fueled` accepts only where each table needs at least two more than
its loops plus the need of every table it calls (`fueled_need`). A table that calls itself,
directly or through others, can meet no such bound, and the checker refuses it.

The table functions run by induction on a bound of their need (`Held.Seat.runs`). We say a table
runs at a fuel when, on every tape of inputs its trace holds, G's run of it succeeds and its key
slots hold each result whole on the row where the results are ready (`Held.Runs`). That row is
where the caller reads the results. The top block starts on the fresh run `runTable` makes, which
meets the premises of `Sim.top_block` (`Held.Seat.top_premises`). Each call steps by the induction
hypothesis, since the table it calls needs less than its caller, and it passes nothing by tape
(`Held.Seat.passedHeld_function`). A table function must also leave the publics as they were,
and it does, because the checker refuses a publish outside the main table (`boundaries_publish`).

The main table runs in the same way, on a tape that also gives the callees what its
calls pass by tape (`Held.PassedHeld`). G's run starts it with at least its need
(`fueled_main`), and its calls step by `Held.Seat.runs`. The values it publishes,
split into limbs, are the values of the cells `slots` reads each publish off, in
the order G's run makes the publishes (`Held.Seat.top_published`). The boundaries
bind these cells to the public vector, which the end theorems then read off this run.
-/

@[expose] public section

namespace Heka.Sound

open Statement Hekate Heka.Check

variable {cutBound : ℕ}

theorem runsAt_zero (env : Env) (d : ℕ) : runsAt env d 0 = 0 := by
  unfold runsAt
  split <;> simp [runsBefore]

/-- Down from frame 0 of any scope, every loop's frames start at its first run. -/
theorem firstFrames_zero (env : Env) (sc : Option ℕ) (d : ℕ) : firstFrames env sc 0 d = 0 := by
  unfold firstFrames
  generalize (((outward env.table env.base env.table.loops.length (some d)).takeWhile
    (· != sc)).drop 1).reverse = L
  induction L with
  | nil => rfl
  | cons x L ih =>
    rw [List.foldl_cons]
    have h0 : firstOf env 0 x = 0 := by
      cases x with
      | none => rfl
      | some k => simp [firstOf, runsAt_zero]
    rw [h0]
    exact ih

/-- `fueled` accepted: each table needs at least two more than its loops, plus the need of every
table it calls. -/
theorem fueled_need {g : Graph} (h : fueled g = .ok ()) {i : ℕ} {t : Graph.Table}
    (ht : g.tables[i]? = some t) :
    2 + t.loops.length ≤ ((needs g)[i]?).getD 0 ∧
      ∀ call ∈ t.calls,
        2 + t.loops.length + ((needs g)[call.table]?).getD 0 ≤ ((needs g)[i]?).getD 0 := by
  unfold fueled at h
  simp only at h
  obtain ⟨⟨⟩, hloop, -⟩ := bind_ok.mp h
  have hx := forIn_each (by yields) hloop (t, i) (List.mem_zipIdx_iff_getElem?.mpr ht)
  simp only at hx
  obtain ⟨⟨⟩, hreq, -⟩ := bind_ok.mp hx
  rw [require_ok, decide_eq_true_eq] at hreq
  refine ⟨by omega, fun call hc => ?_⟩
  have hle := le_foldl_max (fun c : Graph.Call => ((needs g)[c.table]?).getD 0) t.calls 0 call hc
  omega

/-- `fueled` accepted: the main table needs no more than the fuel G's run starts with. -/
theorem fueled_main {g : Graph} (h : fueled g = .ok ()) :
    ((needs g)[0]?).getD 0 ≤ 2 * (g.placed.size + Graph.loopCount g.placed) + 2 := by
  unfold fueled at h
  simp only at h
  obtain ⟨⟨⟩, -, h⟩ := bind_ok.mp h
  rw [require_ok, decide_eq_true_eq] at h
  exact h

/-- A table's loops, numbered after the loops of the tables before it, fit in G's count of
loops. -/
theorem loops_counted (g : Graph) {i : ℕ} (hi : i < g.tables.length) :
    (base g i).loops + g.tables[i].loops.length ≤ Graph.loopCount g.placed := by
  have hcount : Graph.loopCount g.placed = (g.tables.map (·.loops.length)).sum := by
    unfold Graph.loopCount
    rw [← Array.foldl_toList]
    have : g.placed.toList.map (·.table) = g.tables := by
      apply List.ext_getElem
      · simp [placed_size]
      · intro j h1 h2
        have := placed_getElem? g h2
        simp only [List.getElem_map, Array.getElem_toList]
        rw [Array.getElem?_eq_some_iff] at this
        obtain ⟨_, he⟩ := this
        rw [he]
    have hfold : ∀ (L : List Graph.Placed) (n : ℕ),
        L.foldl (fun n p => n + p.table.loops.length) n =
          n + (L.map (·.table.loops.length)).sum := by
      intro L
      induction L with
      | nil => simp
      | cons x L ih =>
        intro n
        simp [ih]
        omega
    rw [hfold, Nat.zero_add, ← this, List.map_map]
    rfl
  rw [hcount]
  unfold base
  simp only
  have hsplit : g.tables.map (·.loops.length) =
      (g.tables.take i).map (·.loops.length) ++
        (g.tables[i].loops.length :: (g.tables.drop (i + 1)).map (·.loops.length)) := by
    conv_lhs => rw [← List.take_append_drop i g.tables, List.drop_eq_getElem_cons hi]
    rw [List.map_append, List.map_cons]
  rw [hsplit, List.sum_append, List.sum_cons]
  omega

/-- `types` accepted: the main table returns nothing. -/
theorem types_main_results {g : Graph} (h : types g = .ok ()) {t : Graph.Table}
    (ht : g.tables[0]? = some t) : t.results = [] := by
  unfold types at h
  simp only at h
  obtain ⟨⟨⟩, -, h⟩ := bind_ok.mp h
  obtain ⟨⟨⟩, -, h⟩ := bind_ok.mp h
  obtain ⟨⟨⟩, hloop, -⟩ := bind_ok.mp h
  have hx := forIn_each (by yields) hloop (t, 0) (List.mem_zipIdx_iff_getElem?.mpr ht)
  simp only at hx
  obtain ⟨⟨⟩, -, hx⟩ := bind_ok.mp hx
  obtain ⟨⟨⟩, h2, -⟩ := bind_ok.mp hx
  rw [require_ok, Bool.or_eq_true, bne_iff_ne] at h2
  rcases h2 with h2 | h2
  · exact List.isEmpty_iff.mp h2
  · exact absurd rfl h2

/-- The fresh run on which `runTable` starts a held seat's top block meets the premises of
`Sim.top_block`. -/
theorem Held.Seat.top_premises {g : Graph} {π : Program} {c : Certificate} {hs : Heights}
    {pub : List GF256} {T : ℕ → ℕ → ℕ → GF256} {q i : ℕ} {H : Held}
    (hS : H.Seat g π c cutBound hs pub T q i) {pl : Graph.Placed}
    (hpl : g.placed[H.env.index]? = some pl) (tape : List (Option Graph.Value))
    (r : Graph.Run) :
    let r0 : Graph.Run := { r with
      values := Array.replicate pl.table.nodes.length none
      runs := Array.replicate (Graph.loopCount g.placed) 0 }
    (H.sim g pl tape).Agrees r0 none 0 ((H.sim g pl tape).lo none - H.env.base.nodes) ∧
      (H.sim g pl tape).Typed r0 ∧ (H.sim g pl tape).Sized r0 ∧
      (∀ x ∈ (H.sim g pl tape).statesOf none, (H.sim g pl tape).lo none ≤ x.node →
        (H.sim g pl tape).GoodAt r0 0 x.node) ∧
      (∀ e L, (H.sim g pl tape).loops[e]? = some L →
        parentOf H.env.table H.env.base e = none →
        ∀ d, (d = e ∨ (H.sim g pl tape).Below (some e) d) → (H.sim g pl tape).Reached d →
          (r0.runs[H.env.base.loops + d]?).getD 0 =
            runsAt H.env d (firstFrames H.env none 0 d)) ∧
      H.env.base.loops + (H.sim g pl tape).loops.length ≤ r0.runs.size := by
  intro r0
  have wf := hS.wf hpl tape
  have htab : pl.table = H.env.table := wf.table
  have hnone : ∀ m, r0.value pl m = none := by
    intro m
    simp only [r0, Graph.Run.value]
    split
    · rw [Array.getElem?_replicate]
      split <;> rfl
    · rfl
  refine ⟨?_, fun k v hv => ?_, ?_, fun x hx => ?_, fun e L hL hpe d hd hreach => ?_, ?_⟩
  · intro k hk
    simp [Sim.lo, Held.sim] at hk
  · rw [show (H.sim g pl tape).pl = pl from rfl, hnone] at hv
    cases hv
  · show (Array.replicate pl.table.nodes.length none).size = H.env.table.nodes.length
    rw [Array.size_replicate, htab]
  · simp [Sim.statesOf] at hx
  · rw [firstFrames_zero, runsAt_zero]
    simp only [r0, Array.getElem?_replicate]
    split <;> rfl
  · have hf := hS.facts
    have htabg : g.tables[H.env.index]? = some H.env.table := by
      have := hf.tableAt
      rw [hS.cx_eq] at this
      exact this
    have hil : H.env.index < g.tables.length := (List.getElem?_eq_some_iff.mp htabg).1
    have hgt : g.tables[H.env.index] = H.env.table :=
      Option.some.inj ((List.getElem?_eq_getElem hil).symm.trans htabg)
    have hbase : base g H.env.index = H.env.base := by rw [hS.base_eq, hS.index_eq]
    have hcount := loops_counted g hil
    rw [hgt, hbase] at hcount
    show H.env.base.loops + H.env.table.loops.length ≤
      (Array.replicate (Graph.loopCount g.placed) 0).size
    rw [Array.size_replicate]
    exact hcount

/-- `boundaries` accepted on a table function: none of its effects publishes. -/
theorem boundaries_publish {env : Env} {cl : ClassLiveness} {t : Table}
    {o next : Certificate.Offsets} {declared : ℕ} {b : Certificate.Body} {opens : List ℕ}
    (h : boundaries env cl t o next declared b opens = .ok ()) (h0 : env.index ≠ 0) :
    ∀ e ∈ env.table.effects, e.kind ≠ .publish := by
  unfold boundaries at h
  simp only at h
  obtain ⟨⟨⟩, -, h⟩ := bind_ok.mp h
  obtain ⟨⟨⟩, -, h⟩ := bind_ok.mp h
  have hne : (env.index != 0) = true := by simpa using h0
  simp only [hne, ↓reduceIte] at h
  obtain ⟨⟨⟩, hreq, -⟩ := bind_ok.mp h
  rw [require_ok, List.all_eq_true] at hreq
  intro e he hk
  have := hreq e he
  rw [hk] at this
  simp at this

/-- `pairOpened` accepted on a `:pair` table function: every result is a node. -/
theorem pairOpened_nodes {env : Env} {opens : List ℕ} (h : pairOpened env = .ok opens)
    (h0 : env.index ≠ 0) (hp : env.table.protocol = .pair) :
    ∀ a ∈ env.table.results, ∃ m, a = .node m := by
  unfold pairOpened at h
  simp only [hp] at h
  have hc : (env.index == 0 || !true) = false := by simp [h0]
  simp only [hc, Bool.false_eq_true, ↓reduceIte] at h
  obtain ⟨⟨⟩, hlen, h⟩ := bind_ok.mp h
  rw [require_ok, beq_iff_eq] at hlen
  obtain ⟨st, hloop, -⟩ := bind_ok.mp h
  intro a ha
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ha
  have hj' : j < (inputsBySlot env.table env.base.nodes).length := by omega
  have hmem : (env.table.results[j], (inputsBySlot env.table env.base.nodes)[j]) ∈
      env.table.results.zip (inputsBySlot env.table env.base.nodes) := by
    apply List.mem_of_getElem? (i := j)
    rw [List.getElem?_zip_eq_some]
    exact ⟨List.getElem?_eq_getElem hj, List.getElem?_eq_getElem hj'⟩
  obtain ⟨s0, r0, hrun⟩ := forIn_ran (by yields) hloop hmem
  cases hres : env.table.results[j] with
  | node m => exact ⟨m, rfl⟩
  | const cc =>
    simp only at hrun
    rw [hres] at hrun
    simp [throw, throwThe, MonadExceptOf.throw] at hrun

/-- On a program `check` accepts and traces Π satisfies, a constant a seated table function
returns is a value of some type. -/
theorem Held.Seat.result_const {g : Graph} {π : Program} {c : Certificate} {hs : Heights}
    {pub : List GF256} {T : ℕ → ℕ → ℕ → GF256} (hcheck : check g π c cutBound = .ok ())
    (hsat : Sat π hs pub T) {q i : ℕ} {H : Held} (hS : H.Seat g π c cutBound hs pub T q i)
    (h0 : H.env.index ≠ 0) {cc : ℕ} (hc : Graph.Arg.const cc ∈ H.env.table.results) :
    ∃ ty v, constAs H.env ty cc = some v := by
  have hlen : hs.chiplets.length = π.chiplets.length := hsat.1.1.2.1
  obtain ⟨-, -, opens, -, ans, -, hpo, -, hans, -⟩ :=
    wanted_placed hcheck hlen hS.hi hS.classes
  rw [← hS.env, ← hS.body_eq, ← hS.offsets, ← hS.height] at hans
  rw [← hS.env] at hpo
  cases hp : H.env.table.protocol with
  | args =>
    obtain ⟨-, givenSl, -, hglen, hgiven, -⟩ := answers_args hans h0 hp
    obtain ⟨k, hk, hkc⟩ := List.getElem_of_mem hc
    obtain ⟨-, hconst⟩ := hgiven k hk (by omega)
    obtain ⟨ty, hsl, -⟩ := hconst cc hkc
    simp only [argSlots] at hsl
    split at hsl
    · rename_i v hv
      exact ⟨ty, v, hv⟩
    · simp [throw, throwThe, MonadExceptOf.throw] at hsl
  | pair =>
    obtain ⟨m, hm⟩ := pairOpened_nodes hpo h0 hp _ hc
    cases hm

theorem Listed.empty : ∀ {ws : List Walk} {X : Array Graph.Value},
    Listed (fun _ _ _ Y => Y = #[]) ws X → X = #[]
  | _, _, .nil => rfl
  | _, _, .cons h t => by rw [h, Listed.empty t]; rfl

/-- On a program `check` accepts and a trace Π satisfies, a seated table function whose need is at
most `N` runs at every fuel that covers its need. The proof is by induction on `N`. -/
theorem Held.Seat.runs {g : Graph} {π : Program} {c : Certificate} {hs : Heights}
    {pub : List GF256} {T : ℕ → ℕ → ℕ → GF256} (hcheck : check g π c cutBound = .ok ())
    (hsat : Sat π hs pub T) :
    ∀ N q i (H : Held), H.Seat g π c cutBound hs pub T q i → H.env.index ≠ 0 →
      ((needs g)[H.env.index]?).getD 0 ≤ N →
      ∀ pl, g.placed[H.env.index]? = some pl → ∀ f, ((needs g)[H.env.index]?).getD 0 ≤ f →
        H.Runs g pl f := by
  intro N
  induction N with
  | zero =>
    intro q i H hS h0 hN pl hpl f hf
    obtain ⟨hfuel, -⟩ := check_ok hcheck
    have htabg : g.tables[H.env.index]? = some H.env.table := by
      have := hS.facts.tableAt
      rw [hS.cx_eq] at this
      exact this
    have := (fueled_need hfuel htabg).1
    omega
  | succ N ih =>
    intro q i H hS h0 hN pl hpl f hf tape htape r
    have hf' := hS.facts
    have wf := hS.wf hpl tape
    obtain ⟨hfuel, -⟩ := check_ok hcheck
    have htabg : g.tables[H.env.index]? = some H.env.table := by
      have := hf'.tableAt
      rw [hS.cx_eq] at this
      exact this
    obtain ⟨hneed, hcalls⟩ := fueled_need hfuel htabg
    obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
    set C := ((needs g)[H.env.index]?).getD 0 - 2 - H.env.table.loops.length with hC
    have hcall : ∀ f'', C ≤ f'' → ∀ sc q0 it, H.env.frames.at sc q0 = some it →
        (H.sim g pl tape).CallStep f'' sc q0 it := by
      intro f'' hCf sc q0 it hit
      refine hS.callStep hcheck hsat hpl tape (hS.passedHeld_function hcheck hsat h0 tape)
        (fun cl hcl qu iu Hu hSu hidx hne plu hplu => ?_) hit
      have hn := hcalls cl hcl
      exact ih qu iu Hu hSu hne (by rw [hidx]; omega) plu hplu f'' (by rw [hidx]; omega)
    have htabpl : pl.table = H.env.table := wf.table
    have hpn : pl.node = H.env.base.nodes := wf.node
    obtain ⟨_, _, opens, hpo, hbd⟩ := hf'.boundariesOk
    have hnopub := boundaries_publish hbd h0
    have heff : ∀ sc q0 it, H.env.frames.at sc q0 = some it →
        (H.sim g pl tape).EffectStep (fun _ _ _ Y => Y = #[]) sc q0 it := by
      intro sc q0 it hit
      refine Held.effectStep hf' wf hit (fun e he hk => ?_)
      have he' := he
      simp only [Sim.effectsOf, Held.sim, List.mem_filter] at he'
      rw [htabpl] at he'
      exact absurd hk (hnopub e he'.1)
    have hblock := Sim.top_block wf (Held.nodeStep hf' wf htape) heff hcall
      (fun sc q0 it hit => Held.startStep hf' wf htape hit) (Held.passStep hf' wf)
      (F := f') (by show C + 1 + H.env.table.loops.length ≤ f'; omega)
    obtain ⟨ha0, ht0, hs0, hst0, hc0, hbig0⟩ := hS.top_premises hpl tape r
    obtain ⟨cs, r', hrun, ha', -, -, -, -, -, -, X, ws, hX, -, hlist⟩ :=
      hblock _ ha0 ht0 hs0 hst0 hc0 hbig0
    rw [Listed.empty hlist, Array.append_empty] at hX
    obtain ⟨seeds, hseeds, -, hseed, -⟩ := Held.closed hf'
    have hres := (seeds_answer hseeds h0).1
    have hops : ∀ a ∈ H.env.table.results, ∃ o, Graph.operand g.consts pl r' a = some o := by
      intro a ha
      cases a with
      | node m =>
        obtain ⟨t, ht, hall⟩ := hseed _ (hres _ ha)
        obtain ⟨k, p, rfl⟩ := target_some rfl ht
        obtain ⟨mm, hmm, hkm, hlo, hhi, hloc, -⟩ := target_spec ht
        simp only [Graph.Arg.node.injEq] at hmm
        subst mm
        obtain ⟨hlive, -⟩ := hall k p rfl
        obtain ⟨v, hv, -⟩ := ha' k (by simp only [Sim.hi, Held.sim]; omega) p hloc hlive
        have hbk : H.env.base.nodes + k = m := by omega
        refine ⟨.value v, ?_⟩
        have hv' : r'.value pl (H.env.base.nodes + k) = some v := hv
        rw [hbk] at hv'
        simp [Graph.operand, hv']
      | const cc =>
        obtain ⟨ty, v, hv⟩ := hS.result_const hcheck hsat h0 ha
        have hgr : H.env.cx.graph = g := wf.graph
        have hargOf : Graph.argOf g.consts pl r' ty (.const cc) = some v := by
          rw [← hv]
          unfold constAs
          rw [hgr]
          rfl
        obtain ⟨o, ho, -⟩ := argOf_operand hargOf
        exact ⟨o, ho⟩
    obtain ⟨results, hresults⟩ := mapM_of_forall hops
    obtain ⟨hrlen, hrget⟩ := mapM_option_getElem hresults
    refine ⟨cs, results, fun rest => ?_, hrlen, fun k hk hk' ty sl harith hsl => ?_⟩
    · have hrest' : Graph.block f' ⟨g, g.placed, pl, tape⟩ [] none pl.node
          (pl.node + pl.table.nodes.length)
          { values := Array.replicate pl.table.nodes.length none,
            runs := Array.replicate (Graph.loopCount g.placed) 0,
            publics := r.publics, hints := cs ++ rest } = some { r' with hints := rest } := by
        have h := hrun rest
        simp only [Held.sim, Sim.scope, Sim.owner, Sim.lo, Sim.hi, Iteration.top,
          Option.map_none] at h
        rw [← hpn, ← htabpl] at h
        exact h
      have hmap : pl.table.results.mapM (Graph.operand g.consts pl { r' with hints := rest }) =
          some results := by
        rw [htabpl]
        exact hresults
      have hpub : r'.publics = r.publics := hX
      rw [Graph.runTable]
      simp only [Option.bind_eq_bind]
      rw [hrest', Option.bind_some, hmap, Option.bind_some, hpub]
      rfl
    · obtain ⟨v, hv, hfit, hwhole⟩ := arg_keyed hf' wf ha' harith hsl (row := readyRow H.env)
        fun m hm => by
          obtain ⟨t, ht, hall⟩ := hseed _ (hres _ (List.getElem_mem hk))
          obtain ⟨k', p, rfl⟩ := target_some hm ht
          obtain ⟨mm, -, hkm, hlo, hhi, -, -⟩ := target_spec ht
          obtain ⟨hlive, hrec⟩ := hall k' p rfl
          exact ⟨k', p, ht, by simp only [Sim.hi, Held.sim]; omega, hlive, hrec⟩
      obtain ⟨o, ho, hot⟩ := argOf_operand hv
      rw [hrget k hk hk', Option.some.injEq] at ho
      subst ho
      exact ⟨v, hot, hfit, hwhole⟩

/-- On a program `check` accepts and a trace Π satisfies, the main table's seat runs at every
fuel that covers its need, on a tape its trace holds that gives the callees what its calls pass by
tape (`Held.PassedHeld`). The values it appends to the publics, split into limbs, are the values
of the cells `slots` reads each publish off, in the order `walk` lists the publishes. -/
theorem Held.Seat.top_published {g : Graph} {π : Program} {c : Certificate} {hs : Heights}
    {pub : List GF256} {T : ℕ → ℕ → ℕ → GF256} (hcheck : check g π c cutBound = .ok ())
    (hsat : Sat π hs pub T) {q i : ℕ} {H : Held} (hS : H.Seat g π c cutBound hs pub T q i)
    (h0 : H.env.index = 0) {pl : Graph.Placed} (hpl : g.placed[0]? = some pl)
    {tape : List (Option Graph.Value)} (htape : H.TapeHeld tape)
    (hpassed : Held.PassedHeld g π c cutBound hs pub T H tape) {f : ℕ}
    (hf : ((needs g)[0]?).getD 0 ≤ f) (r : Graph.Run) {entries : List Walk}
    (hwalk : walk H.env (H.env.table.loops.length + 1) none 0 H.env.base.nodes
      (H.env.base.nodes + H.env.table.nodes.length) = .ok entries) :
    ∃ (cs : List Graph.Value) (X : Array Graph.Value),
      (∀ rest, ∃ results, Graph.runTable f g g.placed pl tape { r with hints := cs ++ rest } =
        some (results, { r with publics := r.publics ++ X, hints := rest })) ∧
      ∀ pubParts, List.Forall₂ (EffectCells H.env) entries pubParts →
        X.toList.flatMap publicLimbs = H.cellValues pubParts.flatten := by
  have hf' := hS.facts
  have hpl' : g.placed[H.env.index]? = some pl := by rw [h0]; exact hpl
  have wf := hS.wf hpl' tape
  obtain ⟨hfuel, htypes, -⟩ := check_ok hcheck
  have htabg : g.tables[H.env.index]? = some H.env.table := by
    have := hf'.tableAt
    rw [hS.cx_eq] at this
    exact this
  obtain ⟨hneed, hcalls⟩ := fueled_need hfuel htabg
  rw [h0] at hneed hcalls
  obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
  set C := ((needs g)[0]?).getD 0 - 2 - H.env.table.loops.length with hC
  have hcall : ∀ f'', C ≤ f'' → ∀ sc q0 it, H.env.frames.at sc q0 = some it →
      (H.sim g pl tape).CallStep f'' sc q0 it := by
    intro f'' hCf sc q0 it hit
    refine hS.callStep hcheck hsat hpl' tape hpassed
      (fun cl hcl qu iu Hu hSu hidx hne plu hplu => ?_) hit
    have hn := hcalls cl hcl
    exact Held.Seat.runs hcheck hsat _ qu iu Hu hSu hne le_rfl plu hplu f''
      (by rw [hidx]; omega)
  have htabpl : pl.table = H.env.table := wf.table
  have hpn : pl.node = H.env.base.nodes := wf.node
  have heff : ∀ sc q0 it, H.env.frames.at sc q0 = some it →
      (H.sim g pl tape).EffectStep H.pubSpec sc q0 it :=
    fun sc q0 it hit => Held.effectStep hf' wf hit fun _ _ _ _ _ hrel => Held.pubSpec_holds hf' hrel
  have hblock := Sim.top_block wf (Held.nodeStep hf' wf htape) heff hcall
    (fun sc q0 it hit => Held.startStep hf' wf htape hit) (Held.passStep hf' wf)
    (F := f') (by show C + 1 + H.env.table.loops.length ≤ f'; omega)
  obtain ⟨ha0, ht0, hs0, hst0, hc0, hbig0⟩ := hS.top_premises hpl' tape r
  obtain ⟨cs, r', hrun, -, -, -, -, -, -, -, X, ws, hX, hws, hlist⟩ :=
    hblock _ ha0 ht0 hs0 hst0 hc0 hbig0
  have hws1 : walk H.env f' none 0 H.env.base.nodes
      (H.env.base.nodes + H.env.table.nodes.length) = .ok ws := hws
  have hws2 := walk_mono H.env _ f' none 0 _ _ entries (by omega) hwalk
  rw [hws1] at hws2
  obtain rfl : ws = entries := Except.ok.inj hws2
  have hres0 : H.env.table.results = [] := types_main_results htypes (by rw [← h0]; exact htabg)
  refine ⟨cs, X, fun rest => ⟨[], ?_⟩, fun pubParts hcells => ?_⟩
  · have hrest' : Graph.block f' ⟨g, g.placed, pl, tape⟩ [] none pl.node
        (pl.node + pl.table.nodes.length)
        { values := Array.replicate pl.table.nodes.length none,
          runs := Array.replicate (Graph.loopCount g.placed) 0,
          publics := r.publics, hints := cs ++ rest } = some { r' with hints := rest } := by
      have h := hrun rest
      simp only [Held.sim, Sim.scope, Sim.owner, Sim.lo, Sim.hi, Iteration.top,
        Option.map_none] at h
      rw [← hpn, ← htabpl] at h
      exact h
    have hpub : r'.publics = r.publics ++ X := hX
    rw [Graph.runTable]
    simp only [Option.bind_eq_bind]
    rw [hrest', Option.bind_some, htabpl, hres0]
    simp only [List.mapM_nil, pure, Option.bind_some]
    rw [hpub]
  · clear hrun hX hws hws1 hws2 hwalk
    induction hlist generalizing pubParts with
    | nil =>
      cases hcells
      rfl
    | cons hx _ ih =>
      cases hcells with
      | cons hc t =>
        rw [Array.toList_append, List.flatMap_append, hx _ hc, ih _ t, List.flatten_cons]
        simp [Held.cellValues]

end Heka.Sound
