-- SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
-- SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
-- SPDX-License-Identifier: MIT OR Apache-2.0

module

public import Heka.Sound.Loop

/-!
# A table's blocks

A table runs as its blocks, nested through its loops, and each block must run within the fuel G's
run gives it. G's `block` spends one unit of fuel per level: a loop's block runs at one less than
its parent's, and a call's table at one less than the block that calls it. Every block of a table
holds (`BlockSpec`) at a fuel that covers the loops nested below it and, by `C`, the calls:

- loop `e`'s block at `C + (loops - e)` (`loop_blocks`);
- the top block at `C + 1 + loops` (`top_block`).

A loop's children come after it (`Earlier`), and the induction runs from the last loop to the
first. `Runs.lean` supplies `C` from the fuel each table needs.
-/

@[expose] public section

namespace Heka.Sound

open Statement Hekate Heka.Check

namespace Sim

variable {sim : Sim}

/-- Every block of loop `e` at a fuel covering the loops nested below it, `C` covering the
calls. -/
theorem loop_blocks (wf : sim.WF) {spec : PublishSpec} {C : ℕ} (hnode : sim.NodeStep)
    (heff : ∀ sc q it, sim.env.frames.at sc q = some it → sim.EffectStep spec sc q it)
    (hcall : ∀ f, C ≤ f → ∀ sc q it, sim.env.frames.at sc q = some it → sim.CallStep f sc q it)
    (hstart : ∀ sc q it, sim.env.frames.at sc q = some it → sim.StartStep sc q it)
    (hpass : sim.PassStep) :
    ∀ k e, e < sim.loops.length → sim.loops.length - e ≤ k →
      ∀ F, C + (sim.loops.length - e) ≤ F →
        ∀ p it, sim.env.frames.at (some e) p = some it → sim.BlockSpec spec F (some e) p it
  | 0, e, he, hk, _, _, _, _, _ => absurd hk (by omega)
  | k + 1, e, he, hk, F, hF, p, it, hit => by
    obtain ⟨f, rfl⟩ : ∃ f, F = f + 1 := ⟨F - 1, by omega⟩
    obtain ⟨L, hL⟩ : ∃ L, sim.loops[e]? = some L := ⟨_, List.getElem?_eq_getElem he⟩
    have hin := wf.loopsIn e L hL
    exact block_sim wf hit hnode (heff _ _ _ hit) (hcall f (by omega) _ _ _ hit)
      (loop_sim wf hit
        (fun e' L' hL' hpe' p' it' hit' => by
          have hee' := wf.forest.earlier e' e hpe'
          have he' : e' < sim.loops.length := (List.getElem?_eq_some_iff.mp hL').1
          exact loop_blocks wf hnode heff hcall hstart hpass k e' he' (by omega) f (by omega)
            p' it' hit')
        (hstart _ _ _ hit) hpass)
      (by rw [lo_some hL]; exact hin.1) (by rw [lo_some hL, hi_some hL]; omega)

/-- The table's top block at a fuel covering every loop and, by `C`, the calls. -/
theorem top_block (wf : sim.WF) {spec : PublishSpec} {C : ℕ} (hnode : sim.NodeStep)
    (heff : ∀ sc q it, sim.env.frames.at sc q = some it → sim.EffectStep spec sc q it)
    (hcall : ∀ f, C ≤ f → ∀ sc q it, sim.env.frames.at sc q = some it → sim.CallStep f sc q it)
    (hstart : ∀ sc q it, sim.env.frames.at sc q = some it → sim.StartStep sc q it)
    (hpass : sim.PassStep) {F : ℕ} (hF : C + 1 + sim.loops.length ≤ F) :
    sim.BlockSpec spec F none 0 .top := by
  obtain ⟨f, rfl⟩ : ∃ f, F = f + 1 := ⟨F - 1, by omega⟩
  exact block_sim wf rfl hnode (heff _ _ _ rfl) (hcall f (by omega) _ _ _ rfl)
    (loop_sim wf rfl
      (fun e' L' hL' _ p' it' hit' => by
        have he' : e' < sim.loops.length := (List.getElem?_eq_some_iff.mp hL').1
        exact loop_blocks wf hnode heff hcall hstart hpass _ e' he' le_rfl f (by omega)
          p' it' hit')
      (hstart _ _ _ rfl) hpass)
    (by simp [lo]) (by simp [lo, hi])

end Sim

end Heka.Sound
