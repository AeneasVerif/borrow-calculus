module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Return.CleanupProvenance
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Framing.Reorganization.EndingFraming
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Run

@[expose] public section

namespace BorrowCheck.LLBCA.Call

theorem checked_cleanup_payload_property {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω Ω' : Env} {P : Value → Prop}
    (hclosed : ∀ {π name payload}, EnvRead Ω π (.var name payload) → payload.ClosedCycles)
    (hp : ∀ {π name payload}, EnvRead Ω π (.var name payload) → P payload)
    (hstable : ∀ {v v' : Value} {Q : PathElems} {ℓ : LoanId} {α : Option Lifetime}
      {w : Value}, P v → Read v Q (.shrLoan false ℓ α w) →
      Write v Q (.shrLoan false ℓ none w) v' → P v')
    (hstableErase : ∀ {v v' : Value}, P v → v'.eraseCyclicSets = v.eraseCyclicSets →
      v'.ClosedCycles → P v')
    (h : ReorgEnd.Checked D Δ Γ Ω Ω') :
    (∀ {π name payload}, EnvRead Ω' π (.var name payload) → payload.ClosedCycles) ∧
      (∀ {π name payload}, EnvRead Ω' π (.var name payload) → P payload) :=
  h.var_payload_property hclosed hp hstable hstableErase

theorem checked_cleanup_var_frozen {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ₀ Γ : BC.LftCtx} {Ω Ω' : Env}
    (hclosed : ∀ {π name payload}, EnvRead Ω π (.var name payload) → payload.ClosedCycles)
    (hvars : ∀ b ∈ Ω.bindings, ∀ {P name w},
      Read b.2 P (.var name w) → w.Frozen Γ₀)
    (h : ReorgEnd.Checked D Δ Γ Ω Ω') :
    ∀ b ∈ Ω'.bindings, ∀ {P name w},
      Read b.2 P (.var name w) → w.Frozen Γ₀ :=
  binding_var_frozen_iff.mpr
    (checked_cleanup_payload_property hclosed (binding_var_frozen_iff.mp hvars)
      Value.Frozen.hiddenShrLoanEnd Value.Frozen.stableErase h).2

/-- The complete actual runtime-cleanup pipeline, including hard give-back
and broken-cycle dissolution, with original opaque provenance at its exit. -/
theorem cleanup_run_framed {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ₀ Γ : BC.LftCtx} {Alpha : Finset Lifetime} {Ω : Env} {Ω_r : BC.Env}
    (hf : Γ₀.frozen ⊆ Γ.frozen)
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω_r Ω)
    (hsim : Env.SimInvariant D Δ Γ [] Ω)
    (hclosed : Ω.ClosedCycles)
    (hvars : ∀ b ∈ Ω.bindings, ∀ {P name w},
      Read b.2 P (.var name w) → w.Frozen Γ₀) :
    ∃ Ω', ReorgEnd D Δ ((Γ.killSet Alpha).extend Ω.hidden []) Ω Ω' ∧
      Env.ReorgInvariant D Δ Γ Alpha Ω_r Ω' ∧
      Ω'.noLifetimeFor (Γ.killSet Alpha) ∧ Ω'.ClosedCycles ∧
      (∀ b ∈ Ω'.bindings, ∀ {P name w},
        Read b.2 P (.var name w) → w.Frozen Γ₀) := by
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
  obtain ⟨Ω_h, hhard, hihard, hshard, hnohard⟩ :=
    hibatch.runHard_checked (by rw [hctxB]; exact hsbatch)
      (by rw [hctxB]; exact hsim.phaseOuterFacts_batch hinv.group)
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
  obtain ⟨Ω_c, hcyclic, hic, hsc, hhc, hclosed⟩ :=
    Env.dissolveRun_checked hie hse hhe simpleProps.1
  have hctxC : (Γ.killSet Alpha).extend Ω_c.hidden [] =
      (Γ.killSet Alpha).extend Ω_e.hidden [] :=
    BC.LftCtx.extend_nil_congr _
      (Env.HiddenWfEnd.reorgEnd_selfref hcyclic.toReorgEnd hie.hiddenWf).1
  rw [← hctxC] at hhc
  have hvc := checked_cleanup_var_frozen simpleProps.1 hve hcyclic
  obtain ⟨Ω_f, hsimple₂, hif, -, -, hnf, hvf⟩ :=
    simpleEndRun_framed hic hsc hhc hvc
  have hclosedf : Ω_f.ClosedCycles := SimpleReorgEnd.closedCycles hclosed hsimple₂
  have hsimpleE : ReorgEnd D Δ ((Γ.killSet Alpha).extend Ω.hidden []) Ω_h Ω_e := by
    have h := hsimple.toReorgEnd (D := D) (Δ := Δ)
    rwa [hctxH] at h
  have hcyclicE : ReorgEnd D Δ ((Γ.killSet Alpha).extend Ω.hidden []) Ω_e Ω_c := by
    have h := hcyclic.toReorgEnd
    rwa [hhidE, hctxH] at h
  have hsimpleE₂ : ReorgEnd D Δ ((Γ.killSet Alpha).extend Ω.hidden []) Ω_c Ω_f := by
    have h := hsimple₂.toReorgEnd (D := D) (Δ := Δ)
    rwa [hctxC, hhidE, hctxH] at h
  have hsteps : ReorgEnd D Δ ((Γ.killSet Alpha).extend Ω.hidden []) Ω Ω_f :=
    hbatch.trans (hhard.toReorgEnd.trans (hsimpleE.trans (hcyclicE.trans hsimpleE₂)))
  exact ⟨Ω_f, hsteps, hif, Env.pendingCount_eq_zero.mp hnf, hclosedf, hvf⟩

/-- The real closing subtype drops dead hidden loans without losing original
opaque provenance. Its literal functional target is retained in the proof. -/
theorem dropDeadHidden_framed {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ₀ Γ : BC.LftCtx} {Ω : Env}
    (hw : Env.WellFormedAndLive D Δ Γ Ω true)
    (hd : Env.AnonDroppable D Δ (Γ.extend Ω.hidden []) Ω) (hc : Ω.ClosedCycles)
    (hacyc : Ω.BorrowDepAcyclic) (hhw : Env.HiddenWf Γ Ω)
    (hf : Env.OuterFramesFrozen Γ Ω)
    (hvars : ∀ b ∈ Ω.bindings, ∀ {P name w},
      Read b.2 P (.var name w) → w.Frozen Γ₀) :
    Reorg D Δ Γ Ω Γ Ω.dropDeadHidden ∧
      Env.SimInvariant D Δ Γ [] Ω.dropDeadHidden ∧
      Ω.dropDeadHidden.toBC = Ω.toBC ∧
      (∀ b ∈ Ω.dropDeadHidden.bindings, ∀ {P name w},
        Read b.2 P (.var name w) → w.Frozen Γ₀) := by
  have hretarget := Env.dropDeadHidden_retargets hw
  have hsub := hretarget.envSubtype (Env.frames_dropDeadHidden Ω).symm
  exact ⟨Reorg.single (.subtype rfl hsub (Env.AllValidLifetimes.dropDeadHidden hw.allLive)),
    hretarget.simInvariant_of_permissive hw.declsWf hw hd hc hacyc
      (fun a => by rw [Env.hidden_dropDeadHidden]) hhw.dropDeadHidden hf.dropDeadHidden,
    Env.toBC_dropDeadHidden Ω, envSubtype_preserves_var_frozen hsub hvars⟩

/-- Actual Reorg-EndLifetimes realization with original opaque provenance.
All runtime cleanup, metadata ending and closing subtype witnesses are
constructed here; the existing public reorganization contract is unchanged. -/
theorem reorganization_endLifetimes_var_framed {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ₀ Γ : BC.LftCtx} {Alpha : Finset Lifetime} {Ω : Env} {Ω_r : BC.Env}
    (hf : Γ₀.frozen ⊆ Γ.frozen)
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hgroup : BC.NoOutliveFrozen Γ Alpha)
    (hall : BC.Endable D Δ.toBC (Γ.killSet Alpha) Ω.toBC)
    (hend : BC.Env.EndLifetimes D (Γ.killSet Alpha) Ω.toBC Ω_r)
    (hvars : ∀ b ∈ Ω.bindings, ∀ {P name w},
      Read b.2 P (.var name w) → w.Frozen Γ₀) :
    ∃ Ω', Reorg D Δ Γ Ω (Γ.endLifetimes Alpha) Ω' ∧
      Env.SimInvariant D Δ (Γ.endLifetimes Alpha) [] Ω' ∧ Ω'.toBC = Ω_r ∧
      (∀ b ∈ Ω'.bindings, ∀ {P name w},
        Read b.2 P (.var name w) → w.Frozen Γ₀) := by
  have hi := hinv.toReorgInvariant hgroup hall hend
  obtain ⟨Ω_f, hsteps, hif, hnone, hclosed, hvf⟩ :=
    cleanup_run_framed hf hi hinv (by simpa only [Env.consAnonList_nil] using hinv.closedCycles) hvars
  obtain ⟨Ω', hmetadata, hw', hd', hc', hhw', hto⟩ := hif.finish hnone hclosed
  have hv' := envEnding_preserves_var_frozen
    (fun _ ha => hgroup.frozen_live (hf ha)) hmetadata hvf
  have hf' := (Env.OuterFramesFrozen.reorgEnd_exit hgroup
      (by simpa only [Env.consAnonList_nil] using hinv.core.outerFrozen)
      (by simpa only [Env.consAnonList_nil] using hinv.closedCycles) hsteps).endLifetimes
    hif.group hnone hmetadata
  obtain ⟨hdrop, hout, hbc, hvout⟩ :=
    dropDeadHidden_framed hw' hd' hc'
      (hmetadata.borrowDepAcyclic hif.borrowDepAcyclic) hhw' hf' hv'
  have hrun : Reorg D Δ Γ Ω (Γ.endLifetimes Alpha) Ω' :=
    Reorg.single (.endLifetimes hgroup (hi.endableDying (hinv.phaseOuterFacts_entry hgroup)) rfl
      hsteps hnone hclosed hmetadata)
  exact ⟨Ω'.dropDeadHidden, hrun.trans hdrop, hout, hbc.trans hto, hvout⟩

end BorrowCheck.LLBCA.Call

end
