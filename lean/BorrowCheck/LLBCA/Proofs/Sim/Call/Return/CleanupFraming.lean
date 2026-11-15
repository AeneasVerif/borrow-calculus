module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Framing.Reorganization.RuntimeCleanupFrame
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Framing.Refinement.MetadataFraming

@[expose] public section

namespace BorrowCheck.LLBCA.Call

/-- The selected complete runtime cleanup transports the caller frames (`FrameTransport`) and
retains the original opaque-payload provenance. -/
theorem cleanup_run_caller_framed {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ₀ Γ : LftCtx} {Alpha : Finset Lifetime} {Ω : Env} {Ω_r : BC.Env}
    (hf : Γ₀.frozen ⊆ Γ.frozen)
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω_r Ω)
    (hclosed : Ω.ClosedCycles)
    (hvars : ∀ b ∈ Ω.bindings, ∀ {P name w},
      Read b.2 P (.var name w) → w.FrozenValue Γ₀) :
    ∃ Ω', ReorgEnd D Δ (Γ.killSet Alpha) Ω Ω' ∧
      Env.ReorgInvariant D Δ Γ Alpha Ω_r Ω' ∧
      Ω'.noLifetimeFor (Γ.killSet Alpha) ∧ Ω'.ClosedCycles ∧
      (∀ b ∈ Ω'.bindings, ∀ {P name w},
        Read b.2 P (.var name w) → w.FrozenValue Γ₀) ∧
      FrameTransport Ω.outFrames Ω'.outFrames := by
  obtain ⟨hbatch, hibatch, hsbatch, hvbatch⟩ := endHardShrBorrows_framed hf hinv hvars
  have hcBatch : ∀ {π name payload},
      EnvRead (Ω.endHardShrBorrows (Γ.killSet Alpha)) π (.var name payload) → payload.ClosedCycles :=
    endHardShrBorrows_payload_property hinv.wellFormed Finset.inter_subset_right
      (fun hr => hr.var_payload_closed hinv.wellFormed hclosed)
  have hbatchFrame := endHardShrBorrows_frameTransport hinv.group hinv.outerView
  obtain ⟨Ω_h, hhard, hihard, hshard, hnohard⟩ := hibatch.runHard_checked hsbatch
  have hardProps := checked_cleanup_payload_property Finset.inter_subset_right hcBatch (binding_var_frozen_iff.mp hvbatch)
    Value.FrozenValue.hiddenShrLoanEnd Value.FrozenValue.stableErase hhard
  have hvhard := binding_var_frozen_iff.mpr hardProps.2
  obtain ⟨Ω_e, hsimple, hie, hse, hhe, hne, hve⟩ :=
    simpleEndRun_framed hihard hshard hnohard hvhard
  have simpleProps := checked_cleanup_payload_property Finset.inter_subset_right hardProps.1 hardProps.2
    Value.FrozenValue.hiddenShrLoanEnd Value.FrozenValue.stableErase (hsimple.checked hihard hshard)
  obtain ⟨Ω_c, hcyclic, hic, hsc, hhc, hclosedc⟩ :=
    Env.dissolveRun_checked hie hse hhe simpleProps.1
  have hvc := checked_cleanup_var_frozen Finset.inter_subset_right simpleProps.1 hve hcyclic
  obtain ⟨Ω_f, hsimple₂, hif, hsf, hhf, hnf, hvf⟩ :=
    simpleEndRun_framed hic hsc hhc hvc
  have hclosedf : Ω_f.ClosedCycles := SimpleReorgEnd.closedCycles hclosedc hsimple₂
  have hchecked := hhard.trans
    ((hsimple.checked hihard hshard).trans
      (hcyclic.trans (hsimple₂.checked hic hsc)))
  exact ⟨Ω_f, hbatch.trans hchecked.toReorgEnd, hif, hnf, hclosedf, hvf,
    hbatchFrame.trans (checked_cleanup_frameTransport hchecked)⟩

end BorrowCheck.LLBCA.Call
