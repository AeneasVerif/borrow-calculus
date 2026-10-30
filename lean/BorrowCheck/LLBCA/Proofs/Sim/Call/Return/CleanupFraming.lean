module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Framing.Reorganization.RuntimeCleanupFrame
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Framing.Refinement.MetadataFraming
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Preservation.HiddenValidSteps

@[expose] public section

namespace BorrowCheck.LLBCA.Call

/-- The selected complete runtime cleanup retains both the actual caller
environment, up to hidden-loan lifetimes and stored cyclic sets (`HiddenEq`), and original
opaque-payload provenance. The caller's closed roots
come from the simulation invariant before beginning the real cleanup. -/
theorem cleanup_run_caller_framed {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ₀ : BC.LftCtx} {Γ : LftCtx} {Alpha : Finset Lifetime} {Ω : Env} {Ω_r : BC.Env}
    (hf : Γ₀.frozen ⊆ Γ.frozen) (hhid : Alpha ∩ Γ.hidden = ∅)
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω_r Ω)
    (hclosed : Ω.ClosedCycles)
    (hvars : ∀ b ∈ Ω.bindings, ∀ {P name w},
      Read b.2 P (.var name w) → w.Frozen (payloadBase Γ₀ Γ.hidden)) :
    ∃ Ω', ReorgEnd D Δ (Γ.killSet Alpha) Ω Ω' ∧
      Env.ReorgInvariant D Δ Γ Alpha Ω_r Ω' ∧
      Ω'.noLifetimeFor (Γ.killSet Alpha) ∧ Ω'.ClosedCycles ∧
      (∀ b ∈ Ω'.bindings, ∀ {P name w},
        Read b.2 P (.var name w) → w.Frozen (payloadBase Γ₀ Γ.hidden)) ∧
      HiddenEq Ω.outFrames Ω'.outFrames ∧
      (HiddenConstraintsValid (Γ.killSet Alpha) Ω →
        HiddenConstraintsValid (Γ.killSet Alpha) Ω') := by
  obtain ⟨hbatch, hibatch, hsbatch, hvbatch⟩ := endHardShrBorrows_framed hf hhid hinv hvars
  have hcBatch : ∀ {π name payload},
      EnvRead (Ω.endHardShrBorrows (Γ.killSet Alpha)) π (.var name payload) → payload.ClosedCycles :=
    endHardShrBorrows_payload_property hinv.wellFormed
      (fun hr => hr.var_payload_closed hinv.wellFormed hclosed)
  have hbatchFrame := batch_outer_eq (ending_outer_erasedValid hinv.group hhid hinv.outerFrozen)
  have hbatchClosed :
      ∀ b ∈ (Ω.endHardShrBorrows (Γ.killSet Alpha)).outFrames.bindings,
        b.2.eraseHiddenLoanLifetimes.eraseCyclicSets.ClosedCycles := by
    rw [hbatchFrame]
    exact fun b hb => (closedCycles_outer_bindings hclosed b hb).erased
  obtain ⟨Ω_h, hhard, hihard, hshard, hnohard⟩ := hibatch.runHard_checked hhid hsbatch
  have hardProps := checked_cleanup_payload_property hcBatch (binding_var_frozen_iff.mp hvbatch)
    Value.Frozen.hiddenShrLoanEnd Value.Frozen.stableErase hhard
  have hvhard := binding_var_frozen_iff.mpr hardProps.2
  obtain ⟨Ω_e, hsimple, hie, hse, hhe, hne, hve⟩ :=
    simpleEndRun_framed hihard hhid hshard hnohard hvhard
  have simpleProps := checked_cleanup_payload_property hardProps.1 hardProps.2
    Value.Frozen.hiddenShrLoanEnd Value.Frozen.stableErase (hsimple.checked hihard hhid hshard)
  obtain ⟨Ω_c, hcyclic, hic, hsc, hhc, hclosedc⟩ :=
    Env.dissolveRun_checked hie hhid hse hhe simpleProps.1
  have hvc := checked_cleanup_var_frozen simpleProps.1 hve hcyclic
  obtain ⟨Ω_f, hsimple₂, hif, hsf, hhf, hnf, hvf⟩ :=
    simpleEndRun_framed hic hhid hsc hhc hvc
  have hclosedf : Ω_f.ClosedCycles := SimpleReorgEnd.closedCycles hclosedc hsimple₂
  have hchecked := hhard.trans
    ((hsimple.checked hihard hhid hshard).trans
      (hcyclic.trans (hsimple₂.checked hic hhid hsc)))
  have hframe := (checked_cleanup_outer hibatch.cyclicPairsSameFrame
    (ending_outer_erasedValid hibatch.group hhid hibatch.outerFrozen) hbatchClosed
    hchecked hif.wellFormed).1
  have hhcv : HiddenConstraintsValid (Γ.killSet Alpha) Ω →
      HiddenConstraintsValid (Γ.killSet Alpha) Ω_f := fun h₀ =>
    (hsimple₂.checked hic hhid hsc).hiddenConstraintsValid
      (hcyclic.hiddenConstraintsValid
        ((hsimple.checked hihard hhid hshard).hiddenConstraintsValid
          (hhard.hiddenConstraintsValid
            (h₀.of_hcvPositions (Env.hcvPositions_endHardShrBorrows (Ξ := Γ.killSet Alpha) Ω)))))
  exact ⟨Ω_f, hbatch.trans hchecked.toReorgEnd, hif, hnf, hclosedf, hvf,
    hbatchFrame ▸ hframe, hhcv⟩

end BorrowCheck.LLBCA.Call
