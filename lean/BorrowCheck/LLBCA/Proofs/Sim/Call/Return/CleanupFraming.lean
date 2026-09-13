module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Framing.Reorganization.RuntimeCleanupFrame
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Framing.Refinement.MetadataFraming

@[expose] public section

namespace BorrowCheck.LLBCA.Call

/-- The selected complete runtime cleanup retains both the actual caller
environment and original opaque-payload provenance. The caller's closed roots
come from the simulation invariant before beginning the real cleanup. -/
theorem cleanup_run_caller_framed {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ₀ Γ : BC.LftCtx} {Alpha : Finset Lifetime} {Ω : Env} {Ω_r : BC.Env}
    (hf : Γ₀.frozen ⊆ Γ.frozen)
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω_r Ω)
    (hclosed : Ω.ClosedCycles)
    (hvars : ∀ b ∈ Ω.bindings, ∀ {P name w},
      Read b.2 P (.var name w) → w.Frozen Γ₀) :
    ∃ Ω', ReorgEnd D Δ (Γ.killSet Alpha) Ω Ω' ∧
      Env.ReorgInvariant D Δ Γ Alpha Ω_r Ω' ∧
      Ω'.noLifetimeFor (Γ.killSet Alpha) ∧ Ω'.ClosedCycles ∧
      (∀ b ∈ Ω'.bindings, ∀ {P name w},
        Read b.2 P (.var name w) → w.Frozen Γ₀) ∧ Ω'.outFrames = Ω.outFrames := by
  have hkeep : ∀ a ∈ Γ₀.frozen, BC.LftLive (Γ.killSet Alpha) a :=
    fun _ ha => hinv.group.frozen_live (hf ha)
  obtain ⟨hbatch, hibatch, hsbatch, hvbatch⟩ := endHardShrBorrows_framed hf hinv hvars
  have hbatchFrame := batch_outer_eq (ending_outer_allValid hinv.group hinv.outerFrozen)
  have hbatchClosed :
      ∀ b ∈ (Ω.endHardShrBorrows (Γ.killSet Alpha)).outFrames.bindings,
        b.2.ClosedCycles := by
    rw [hbatchFrame]
    exact closedCycles_outer_bindings hclosed
  obtain ⟨Ω_h, hhard, hihard, hshard, hnohard⟩ := hibatch.runHard_checked hsbatch
  have hvhard := checked_cleanup_var_frozen hkeep hvbatch hhard
  obtain ⟨Ω_e, hsimple, hie, hse, hhe, hne, hve⟩ :=
    simpleEndRun_framed hf hihard hshard hnohard hvhard
  obtain ⟨Ω_c, hcyclic, hic, hsc, hhc, hclosedc⟩ :=
    Env.dissolveRun_checked hie hse hhe
  have hvc := checked_cleanup_var_frozen hkeep hve hcyclic
  obtain ⟨Ω_f, hsimple₂, hif, hsf, hhf, hnf, hvf⟩ :=
    simpleEndRun_framed hf hic hsc hhc hvc
  have hclosedf : Ω_f.ClosedCycles := SimpleReorgEnd.closedCycles hclosedc hsimple₂
  have hchecked := hhard.trans
    ((hsimple.checked hihard hshard).trans
      (hcyclic.trans (hsimple₂.checked hic hsc)))
  have hframe := (checked_cleanup_outer hibatch.cyclicPairsSameFrame
    (ending_outer_allValid hibatch.group hibatch.outerFrozen) hbatchClosed
    hchecked hif.wellFormed).1
  exact ⟨Ω_f, hbatch.trans hchecked.toReorgEnd, hif, hnf, hclosedf, hvf,
    hframe.trans hbatchFrame⟩

end BorrowCheck.LLBCA.Call
