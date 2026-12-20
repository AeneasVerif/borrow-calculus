module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Return.CleanupProvenance
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Framing.Reorganization.EndingFraming
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Run
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.VariantsValid

@[expose] public section

namespace BorrowCheck.LLBCA.Call

theorem checked_cleanup_payload_property {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω Ω' : Env} {P : Value → Prop}
    (hclosed : ∀ {π name payload}, EnvRead Ω π (.var name payload) → payload.ClosedCycles)
    (hvf : Env.VarPayloadsFrozen Γ Ω)
    (hp : ∀ {π name payload}, EnvRead Ω π (.var name payload) → P payload)
    (hstable : ∀ {v v' : Value} {Q : PathElems} {ℓ : LoanId} {α : Option Lifetime}
      {w : Value}, P v → Read v Q (.shrLoan false ℓ α w) →
      Write v Q (.shrLoan false ℓ none w) v' → P v')
    (hstableErase : ∀ {v v' : Value}, P v → v'.eraseCyclicSets = v.eraseCyclicSets →
      v'.ClosedCycles → P v')
    (h : ReorgEnd.Checked D Δ Γ Ω Ω') :
    (∀ {π name payload}, EnvRead Ω' π (.var name payload) → payload.ClosedCycles) ∧
      (∀ {π name payload}, EnvRead Ω' π (.var name payload) → P payload) :=
  h.var_payload_property hvf hclosed hp hstable hstableErase

theorem checked_cleanup_var_frozen {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ₀ Γ : BC.LftCtx} {Ω Ω' : Env}
    (hclosed : ∀ {π name payload}, EnvRead Ω π (.var name payload) → payload.ClosedCycles)
    (hvars : ∀ b ∈ Ω.bindings, ∀ {P name w},
      Read b.2 P (.var name w) → w.Frozen Γ₀)
    (hΓ : Γ₀.frozen ⊆ Γ.frozen)
    (h : ReorgEnd.Checked D Δ Γ Ω Ω') :
    ∀ b ∈ Ω'.bindings, ∀ {P name w},
      Read b.2 P (.var name w) → w.Frozen Γ₀ :=
  binding_var_frozen_iff.mpr
    (checked_cleanup_payload_property hclosed (Env.VarPayloadsFrozen.mono hvars hΓ)
      (binding_var_frozen_iff.mp hvars) Value.Frozen.hiddenShrLoanEnd Value.Frozen.stableErase h).2

/-- The complete actual runtime-cleanup pipeline, including hard give-back
and broken-cycle dissolution, with original opaque provenance at its exit. -/
theorem cleanup_run_framed {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ₀ Γ : BC.LftCtx} {Alpha : Finset Lifetime} {Ω : Env} {Ω_r : BC.Env}
    (hf : Γ₀.frozen ⊆ Γ.frozen)
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω_r Ω)
    (hsim : Env.SimInvariant D Δ Γ [] Ω)
    (hclosed : Ω.ClosedCycles)
    (hvars : ∀ b ∈ Ω.bindings, ∀ {P name w},
      Read b.2 P (.var name w) → w.Frozen Γ₀)
    (hG19 : ReorgEnd.G19RunIfHard_m384A D Δ Γ Alpha Ω) :
    ∃ Ω', ReorgEnd D Δ (Env.hctx (Γ.kill Alpha) Ω) Ω Ω' ∧
      ReorgEnd.Checked D Δ (Env.hctx (Γ.kill Alpha) Ω)
        (Ω.endHardShrBorrows (Env.hctx (Γ.kill Alpha) Ω)) Ω' ∧
      Env.ReorgInvariant D Δ Γ Alpha Ω_r Ω' ∧
      Ω'.noLifetimeFor (Γ.kill Alpha) ∧ Ω'.ClosedCycles ∧
      (∀ b ∈ Ω'.bindings, ∀ {P name w},
        Read b.2 P (.var name w) → w.Frozen Γ₀) := by
  obtain ⟨hbatch, hibatch, hsbatch, hvbatch⟩ := endHardShrBorrows_framed hf hinv hvars
  have hK : ∀ Ω₁ : Env, Γ₀.frozen ⊆ (Env.hctx (Γ.kill Alpha) Ω₁).frozen := fun Ω₁ =>
    hf.trans (hinv.group.killSet_frozen.symm.subset.trans (Env.frozen_subset_hctx _ Ω₁))
  have hctxB : Env.hctx (Γ.kill Alpha)
        (Ω.endHardShrBorrows (Env.hctx (Γ.kill Alpha) Ω)) =
      Env.hctx (Γ.kill Alpha) Ω :=
    id (ReorgEnd.hctx_eq hbatch)
  have hcBatch : ∀ {π name payload},
      EnvRead (Ω.endHardShrBorrows (Env.hctx (Γ.kill Alpha) Ω)) π
        (.var name payload) → payload.ClosedCycles :=
    endHardShrBorrows_payload_property
      hinv.varFrozen_hctx
      (fun hr => hr.var_payload_closed hinv.wellFormed hclosed)
  obtain ⟨Ω_h, hhard, hihard, hshard, hnohard⟩ :=
    hibatch.runHard_checked (by simp only [hctxB]; exact hsbatch)
      (by simp only [hctxB]; exact hsim.phaseOuterFacts_batch hinv.group hinv hG19)
  simp only [hctxB] at hhard hnohard
  have hctxH : Env.hctx (Γ.kill Alpha) Ω_h = Env.hctx (Γ.kill Alpha) Ω :=
    (id hhard.toReorgEnd.hctx_eq).trans hctxB
  rw [← hctxH] at hnohard
  have hardProps := checked_cleanup_payload_property hcBatch
    (Env.VarPayloadsFrozen.mono hvbatch (hK Ω)) (binding_var_frozen_iff.mp hvbatch)
    Value.Frozen.hiddenShrLoanEnd Value.Frozen.stableErase hhard
  have hvhard := binding_var_frozen_iff.mpr hardProps.2
  obtain ⟨Ω_e, hsimple, hie, hse, hhe, -, hve⟩ :=
    simpleEndRun_framed hihard hshard hnohard hvhard
  have simpleProps := checked_cleanup_payload_property hardProps.1
    (Env.VarPayloadsFrozen.mono hvhard (hK _)) hardProps.2
    Value.Frozen.hiddenShrLoanEnd Value.Frozen.stableErase (hsimple.checked hihard hshard)
  have hhidE : Env.hctx (Γ.kill Alpha) Ω_e = Env.hctx (Γ.kill Alpha) Ω_h :=
    id (hsimple.toReorgEnd (D := D) (Δ := Δ)).hctx_eq
  obtain ⟨Ω_c, hcyclic, hic, hsc, hhc, hclosed⟩ :=
    Env.dissolveRun_checked hie hse hhe simpleProps.1
  have hctxC : Env.hctx (Γ.kill Alpha) Ω_c = Env.hctx (Γ.kill Alpha) Ω_e :=
    id hcyclic.toReorgEnd.hctx_eq
  simp only [← hctxC] at hhc
  have hvc := checked_cleanup_var_frozen simpleProps.1 hve (hK _) hcyclic
  obtain ⟨Ω_f, hsimple₂, hif, -, -, hnf, hvf⟩ :=
    simpleEndRun_framed hic hsc hhc hvc
  have hclosedf : Ω_f.ClosedCycles := SimpleReorgEnd.closedCycles hclosed hsimple₂
  have hsimpleE : ReorgEnd D Δ (Env.hctx (Γ.kill Alpha) Ω) Ω_h Ω_e := by
    simpa only [hctxH] using hsimple.toReorgEnd (D := D) (Δ := Δ)
  have hcyclicE : ReorgEnd D Δ (Env.hctx (Γ.kill Alpha) Ω) Ω_e Ω_c := by
    simpa only [hhidE, hctxH] using hcyclic.toReorgEnd
  have hsimpleE₂ : ReorgEnd D Δ (Env.hctx (Γ.kill Alpha) Ω) Ω_c Ω_f := by
    simpa only [hctxC, hhidE, hctxH] using hsimple₂.toReorgEnd (D := D) (Δ := Δ)
  have hsteps : ReorgEnd D Δ (Env.hctx (Γ.kill Alpha) Ω) Ω Ω_f :=
    hbatch.trans (hhard.toReorgEnd.trans (hsimpleE.trans (hcyclicE.trans hsimpleE₂)))
  have hchecked : ReorgEnd.Checked D Δ (Env.hctx (Γ.kill Alpha) Ω)
      (Ω.endHardShrBorrows (Env.hctx (Γ.kill Alpha) Ω)) Ω_f := by
    have hsimpleC := hsimple.checked hihard hshard
    have hsimpleC₂ := hsimple₂.checked hic hsc
    simp only [hctxH] at hsimpleC
    simp only [hctxC, hhidE, hctxH] at hsimpleC₂
    have hcyclicC := hcyclic
    simp only [hhidE, hctxH] at hcyclicC
    exact hhard.trans (hsimpleC.trans (hcyclicC.trans hsimpleC₂))
  exact ⟨Ω_f, hsteps, hchecked, hif, fun p hp => Value.noLifetimeFor.hctx_iff_hctx.mpr
    (Env.pendingCount_eq_zero_bindings.mp hnf p hp), hclosedf, hvf⟩

/-- The real closing subtype drops dead hidden loans without losing original
opaque provenance. Its literal functional target is retained in the proof. It re-establishes
`sim_inv` up to policy P's pins (CE-A2-MB, `reports/bc3-cea2mb.md`), which the End exit
performs (`Env.EndPinsExitCarry.of_stepCarry`). -/
theorem dropDeadHidden_framed {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ₀ Γ : BC.LftCtx} {Ω : Env}
    (hw : Env.WellFormedAndLive D Δ Γ Ω true)
    (hd : Env.AnonDroppable D Δ (Env.hctx Γ Ω) Ω) (hc : Ω.ClosedCycles)
    (hacyc : Ω.BorrowDepAcyclic) (hhw : Env.HiddenWf Γ Ω)
    (hf : Env.OuterFrozen Γ Ω) (hanch : Env.OuterAnchStoredP_m155I Γ Ω)
    (hp : Env.OuterPinned Γ Ω)
    (hpl : Env.PinnedLinks D Δ Γ Ω)
    (hfks : Env.FrozenKillStepsV2 D Δ Γ Ω.dropDeadHidden)
    (hvars : ∀ b ∈ Ω.bindings, ∀ {P name w},
      Read b.2 P (.var name w) → w.Frozen Γ₀) (hΓ₀ : Γ₀.frozen ⊆ Γ.frozen)
    (horc : Env.OuterRevealedCovered D Δ Γ Ω.dropDeadHidden)
    (hac : Env.AnchorsContained Γ Ω) (haa : Env.AnchorsAcyclicW Ω)
    (hup : Env.UpWf Γ Ω) :
    Reorg D Δ Γ Ω Γ Ω.dropDeadHidden ∧
      Env.SimInvariantPending D Δ Γ Ω.dropDeadHidden ∧
      Ω.dropDeadHidden.toBC = Ω.toBC ∧
      (∀ b ∈ Ω.dropDeadHidden.bindings, ∀ {P name w},
        Read b.2 P (.var name w) → w.Frozen Γ₀) := by
  have hretarget := Env.dropDeadHidden_retargets hw
  have hsub := hretarget.envSubtype (Env.frames_dropDeadHidden Ω).symm
  have hval := Env.AllValidLifetimes.dropDeadHidden hw.allLive
  exact ⟨Reorg.single (.subtype rfl hsub hval
      (Env.VariantsValid.of_hidden hval hhw.dropDeadHidden.2.2.1)),
    hretarget.simInvariantPending_of_permissiveV2 hw.declsWf hw hd hc hacyc
      (fun a => by rw [Env.hidden_dropDeadHidden]) hhw.dropDeadHidden hf.dropDeadHidden
      hanch.dropDeadHidden_m151D hp.dropDeadHidden hpl hfks horc hhw.2.2.2 hac
      (Env.VarPayloadsFrozen.mono hvars hΓ₀) haa.real hup.dropDeadHidden
      (Env.upConstraints_dropDeadHidden Ω),
    Env.toBC_dropDeadHidden Ω, envSubtype_preserves_var_frozen hsub hvars⟩

end BorrowCheck.LLBCA.Call

end
