module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Framing.Reorganization.RuntimeCleanupFrame
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Framing.Refinement.MetadataFraming

@[expose] public section

namespace BorrowCheck.LLBCA.Call

/-- The selected complete runtime cleanup retains both the actual caller
environment, up to hidden-loan lifetimes and stored cyclic sets (`HiddenEq`), and original
opaque-payload provenance. The caller's closed roots
come from the simulation invariant before beginning the real cleanup. -/
theorem cleanup_run_caller_framed {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ₀ Γ : BC.LftCtx} {Alpha : Finset Lifetime} {Ω : Env} {Ω_r : BC.Env}
    (hf : Γ₀.frozen ⊆ Γ.frozen)
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω_r Ω)
    (hclosed : Ω.ClosedCycles)
    (hvars : ∀ b ∈ Ω.bindings, ∀ {P name w},
      Read b.2 P (.var name w) → w.Frozen Γ₀) :
    ∃ Ω', ReorgEnd D Δ ((Γ.killSet Alpha).extend Ω.hidden []) Ω Ω' ∧
      Env.ReorgInvariant D Δ Γ Alpha Ω_r Ω' ∧
      Ω'.noLifetimeFor (Γ.killSet Alpha) ∧ Ω'.ClosedCycles ∧
      (∀ b ∈ Ω'.bindings, ∀ {P name w},
        Read b.2 P (.var name w) → w.Frozen Γ₀) ∧ HiddenEq Ω.outFrames Ω'.outFrames := by
  have hX := Env.HiddenWfEnd.not_live_killSet hinv.hiddenWf Alpha
  have hwfΞ : Env.WellFormed D Δ ((Γ.killSet Alpha).extend Ω.hidden []) Ω true :=
    (Env.WellFormed.extend_hidden_iff hX).mpr hinv.wellFormed
  obtain ⟨hbatch, hibatch, hsbatch, hvbatch⟩ := endHardShrBorrows_framed hf hinv hvars
  have hctxB : (Γ.killSet Alpha).extend
        (Ω.endHardShrBorrows ((Γ.killSet Alpha).extend Ω.hidden [])).hidden [] =
      (Γ.killSet Alpha).extend Ω.hidden [] :=
    BC.LftCtx.extend_nil_congr _ (Env.HiddenWfEnd.reorgEnd_selfref hbatch hinv.hiddenWf).1
  have hcBatch : ∀ {π name payload},
      EnvRead (Ω.endHardShrBorrows ((Γ.killSet Alpha).extend Ω.hidden [])) π
        (.var name payload) → payload.ClosedCycles :=
    endHardShrBorrows_payload_property hwfΞ
      (fun hr => hr.var_payload_closed hinv.wellFormed hclosed)
  have hbatchFrame := batch_outer_eq (ending_outer_erasedValid hinv)
  have hbatchClosed :
      ∀ b ∈ (Ω.endHardShrBorrows ((Γ.killSet Alpha).extend Ω.hidden [])).outFrames.bindings,
        b.2.eraseHiddenLoanLifetimes.eraseCyclicSets.ClosedCycles := by
    rw [hbatchFrame]
    exact fun b hb => (closedCycles_outer_bindings hclosed b hb).erased
  obtain ⟨Ω_h, hhard, hihard, hshard, hnohard⟩ :=
    hibatch.runHard_checked (by rw [hctxB]; exact hsbatch)
  have hctxH : (Γ.killSet Alpha).extend Ω_h.hidden [] = (Γ.killSet Alpha).extend Ω.hidden [] :=
    (BC.LftCtx.extend_nil_congr _
      (Env.HiddenWfEnd.reorgEnd_selfref hhard.toReorgEnd hibatch.hiddenWf).1).trans hctxB
  rw [hctxB] at hhard hnohard
  rw [← hctxH] at hnohard
  have hardProps := checked_cleanup_payload_property hcBatch (binding_var_frozen_iff.mp hvbatch)
    Value.Frozen.hiddenShrLoanEnd Value.Frozen.stableErase hhard
  have hvhard := binding_var_frozen_iff.mpr hardProps.2
  obtain ⟨Ω_e, hsimple, hie, hse, hhe, -, hve⟩ :=
    simpleEndRun_framed hihard hshard hnohard hvhard
  have simpleProps := checked_cleanup_payload_property hardProps.1 hardProps.2
    Value.Frozen.hiddenShrLoanEnd Value.Frozen.stableErase (hsimple.checked hihard hshard)
  have hhidE := SimpleReorgEnd.hidden_eq hsimple
  obtain ⟨Ω_c, hcyclic, hic, hsc, hhc, hclosedc⟩ :=
    Env.dissolveRun_checked hie hse hhe simpleProps.1
  have hctxC : (Γ.killSet Alpha).extend Ω_c.hidden [] =
      (Γ.killSet Alpha).extend Ω_e.hidden [] :=
    BC.LftCtx.extend_nil_congr _
      (Env.HiddenWfEnd.reorgEnd_selfref hcyclic.toReorgEnd hie.hiddenWf).1
  rw [← hctxC] at hhc
  have hvc := checked_cleanup_var_frozen simpleProps.1 hve hcyclic
  obtain ⟨Ω_f, hsimple₂, hif, -, -, hnf, hvf⟩ :=
    simpleEndRun_framed hic hsc hhc hvc
  have hclosedf : Ω_f.ClosedCycles := SimpleReorgEnd.closedCycles hclosedc hsimple₂
  have hsimpleC : ReorgEnd.Checked D Δ ((Γ.killSet Alpha).extend Ω.hidden []) Ω_h Ω_e := by
    have h := hsimple.checked hihard hshard
    rwa [hctxH] at h
  have hcyclicC : ReorgEnd.Checked D Δ ((Γ.killSet Alpha).extend Ω.hidden []) Ω_e Ω_c := by
    have h := hcyclic
    rwa [hhidE, hctxH] at h
  have hsimpleC₂ : ReorgEnd.Checked D Δ ((Γ.killSet Alpha).extend Ω.hidden []) Ω_c Ω_f := by
    have h := hsimple₂.checked hic hsc
    rwa [hctxC, hhidE, hctxH] at h
  have hchecked := hhard.trans (hsimpleC.trans (hcyclicC.trans hsimpleC₂))
  have hctxF : (Γ.killSet Alpha).extend Ω_f.hidden [] =
      (Γ.killSet Alpha).extend Ω.hidden [] := by
    rw [SimpleReorgEnd.hidden_eq hsimple₂, hctxC, hhidE, hctxH]
  have hwfF : Env.WellFormed D Δ ((Γ.killSet Alpha).extend Ω.hidden []) Ω_f true := by
    rw [← hctxF]
    exact (Env.WellFormed.extend_hidden_iff
      (Env.HiddenWfEnd.not_live_killSet hif.hiddenWf Alpha)).mpr hif.wellFormed
  have hvalidB : ∀ b ∈ (Ω.endHardShrBorrows
      ((Γ.killSet Alpha).extend Ω.hidden [])).outFrames.bindings,
      b.2.eraseHiddenLoanLifetimes.eraseCyclicSets.AllValidLifetimes
        ((Γ.killSet Alpha).extend Ω.hidden []) := by
    have h := ending_outer_erasedValid hibatch
    rwa [hctxB] at h
  have hframe := (checked_cleanup_outer
    (Env.CyclicPairsSameFrame.of_closedCycles hinv.wellFormed hclosed).endHardShrBorrows hvalidB hbatchClosed
    hchecked hwfF).1
  exact ⟨Ω_f, hbatch.trans hchecked.toReorgEnd, hif, Env.pendingCount_eq_zero.mp hnf, hclosedf,
    hvf, hbatchFrame ▸ hframe⟩

end BorrowCheck.LLBCA.Call
