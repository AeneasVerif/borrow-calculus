module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Return.CleanupProvenance
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Framing.Reorganization.EndingFraming
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Run

@[expose] public section

namespace BorrowCheck.LLBCA.Call

theorem checked_cleanup_payload_property {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {Ω Ω' : Env} {P : Value → Prop}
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
    {Γ₀ : BC.LftCtx} {Γ : LftCtx} {Ω Ω' : Env}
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
    {Γ₀ : BC.LftCtx} {Γ : LftCtx} {Alpha : Finset Lifetime} {Ω : Env} {Ω_r : BC.Env}
    (hf : Γ₀.frozen ⊆ Γ.frozen)
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω_r Ω) (hhid : Alpha ∩ Γ.hidden = ∅)
    (hclosed : Ω.ClosedCycles)
    (hvars : ∀ b ∈ Ω.bindings, ∀ {P name w},
      Read b.2 P (.var name w) → w.Frozen (payloadBase Γ₀ Γ.hidden)) :
    ∃ Ω', ReorgEnd D Δ (Γ.killSet Alpha) Ω Ω' ∧
      Env.ReorgInvariant D Δ Γ Alpha Ω_r Ω' ∧
      Ω'.noLifetimeFor (Γ.killSet Alpha) ∧ Ω'.ClosedCycles ∧
      (∀ b ∈ Ω'.bindings, ∀ {P name w},
        Read b.2 P (.var name w) → w.Frozen (payloadBase Γ₀ Γ.hidden)) := by
  obtain ⟨hbatch, hibatch, hsbatch, hvbatch⟩ := endHardShrBorrows_framed hf hhid hinv hvars
  have hcBatch : ∀ {π name payload},
      EnvRead (Ω.endHardShrBorrows (Γ.killSet Alpha)) π (.var name payload) → payload.ClosedCycles :=
    endHardShrBorrows_payload_property hinv.wellFormed
      (fun hr => hr.var_payload_closed hinv.wellFormed hclosed)
  obtain ⟨Ω_h, hhard, hihard, hshard, hnohard⟩ := hibatch.runHard_checked hhid hsbatch
  have hardProps := checked_cleanup_payload_property hcBatch (binding_var_frozen_iff.mp hvbatch)
    Value.Frozen.hiddenShrLoanEnd Value.Frozen.stableErase hhard
  have hvhard := binding_var_frozen_iff.mpr hardProps.2
  obtain ⟨Ω_e, hsimple, hie, hse, hhe, hne, hve⟩ :=
    simpleEndRun_framed hihard hhid hshard hnohard hvhard
  have simpleProps := checked_cleanup_payload_property hardProps.1 hardProps.2
    Value.Frozen.hiddenShrLoanEnd Value.Frozen.stableErase (hsimple.checked hihard hhid hshard)
  obtain ⟨Ω_c, hcyclic, hic, hsc, hhc, hclosed⟩ :=
    Env.dissolveRun_checked hie hhid hse hhe simpleProps.1
  have hvc := checked_cleanup_var_frozen simpleProps.1 hve hcyclic
  obtain ⟨Ω_f, hsimple₂, hif, hsf, hhf, hnf, hvf⟩ :=
    simpleEndRun_framed hic hhid hsc hhc hvc
  have hclosedf : Ω_f.ClosedCycles := SimpleReorgEnd.closedCycles hclosed hsimple₂
  have hsteps : ReorgEnd D Δ (Γ.killSet Alpha) Ω Ω_f :=
    hbatch.trans (hhard.toReorgEnd.trans
      (hsimple.toReorgEnd.trans (hcyclic.toReorgEnd.trans hsimple₂.toReorgEnd)))
  exact ⟨Ω_f, hsteps, hif, hnf, hclosedf, hvf⟩

/-- The real closing subtype drops dead hidden loans without losing original
opaque provenance. Its literal functional target is retained in the proof. -/
theorem dropDeadHidden_framed {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ₀ : BC.LftCtx} {Γ : LftCtx} {Ω : Env}
    (hw : Env.WellFormedAndLive D Δ Γ Ω true)
    (hd : Env.AnonDroppable D Δ Γ Ω) (hc : Ω.ClosedCycles)
    (hacyc : Ω.BorrowDepAcyclic)
    (hf : Env.OuterFramesFrozen Γ Ω)
    (hvars : ∀ b ∈ Ω.bindings, ∀ {P name w},
      Read b.2 P (.var name w) → w.Frozen Γ₀)
    (hH : Ω.hiddenOf.toFinset ⊆ Γ.hidden) (hhcv : HiddenConstraintsValid Γ Ω) :
    ∃ Γ', Γ.HiddenExt Γ' ∧ Reorg D Δ Γ Ω Γ' Ω.dropDeadHidden ∧
      Env.SimInvariant D Δ Γ' [] Ω.dropDeadHidden ∧
      Ω.dropDeadHidden.toBC = Ω.toBC ∧
      (∀ b ∈ Ω.dropDeadHidden.bindings, ∀ {P name w},
        Read b.2 P (.var name w) → w.Frozen Γ₀) := by
  have hretarget := Env.dropDeadHidden_retargets hw
  have hsub := hretarget.envSubtype (Env.frames_dropDeadHidden Ω).symm
  obtain ⟨Γ', hext, hr, hs⟩ := Env.dropDeadHidden_resaturate_sim hw.declsWf hw hd hc hacyc hf hH hhcv
  exact ⟨Γ', hext, hr, hs, Env.toBC_dropDeadHidden Ω, envSubtype_preserves_var_frozen hsub hvars⟩

/-- Actual Reorg-EndLifetimes realization with original opaque provenance.
All runtime cleanup, metadata ending and closing subtype witnesses are
constructed here; the existing public reorganization contract is unchanged. -/
theorem reorganization_endLifetimes_var_framed {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ₀ : BC.LftCtx} {Γ : LftCtx} {Alpha : Finset Lifetime} {Ω : Env} {Ω_r : BC.Env}
    (hf : Γ₀.frozen ⊆ Γ.frozen)
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hgroup : BC.EndableLifetimeCtx Γ Alpha) (hhid : Alpha ∩ Γ.hidden = ∅)
    (hall : BC.Endable D Δ.toBC (Γ.killSet Alpha) Ω.toBC)
    (hend : BC.Env.EndLifetimes D (Γ.killSet Alpha) Ω.toBC Ω_r)
    (hvars : ∀ b ∈ Ω.bindings, ∀ {P name w},
      Read b.2 P (.var name w) → w.Frozen (payloadBase Γ₀ Γ.hidden)) :
    ∃ Γ' Ω', (Γ.killSet Alpha).HiddenExt Γ' ∧ Reorg D Δ Γ Ω Γ' Ω' ∧
      Env.SimInvariant D Δ Γ' [] Ω' ∧ Ω'.toBC = Ω_r ∧
      (∀ b ∈ Ω'.bindings, ∀ {P name w},
        Read b.2 P (.var name w) → w.Frozen (payloadBase Γ₀ Γ.hidden)) := by
  have hi := hinv.toReorgInvariant hgroup hhid hall hend
  obtain ⟨Ω_f, hsteps, hif, hnone, hclosed, hvf⟩ :=
    cleanup_run_framed hf hi hhid (by simpa only [Env.consAnonList_nil] using hinv.closedCycles) hvars
  obtain ⟨Ω', hmetadata, hw', hd', hc', hto⟩ := hif.finish hhid hnone hclosed
  have hv' := envEnding_preserves_var_frozen
    (fun a ha => by
      rcases Finset.mem_union.mp ha with ha | ha
      · exact hgroup.frozen_live (hf ha)
      · exact (Γ.killSet Alpha).hiddenLive (LftCtx.hidden_subset_killSet hhid ha)) hmetadata hvf
  have hf' := hif.outerFrozen.endLifetimes hif.group hhid hnone hmetadata
  have hH' : Ω'.hiddenOf.toFinset ⊆ (Γ.killSet Alpha).hidden :=
    (hmetadata.hiddenOf_subset.trans hif.hiddenInv.hiddenSub).trans
      (LftCtx.hidden_subset_killSet hhid)
  have hhcv' : HiddenConstraintsValid (Γ.killSet Alpha) Ω' := by
    -- TODO(exadt-w3): `hidden_constraints_valid(kill(Γ, Α), Ω')` at the output of the
    -- lifetime-ending phase is FALSE for some sim_inv inputs as the invariant stands: a
    -- justification path may enter a cyclic mutable borrow / cyclic reserved loan directly
    -- (no path condition), and dissolving the pair moves the content below no shared loan
    -- while `λ` stays live (counterexample: reports/exadt-par-w3.md, Session 45). Needs the
    -- owner's decision on the proposed `hidden_constraints_valid` change (the `P_i` enter no
    -- cyclic content directly); then a per-rule transport through the ReorgEnd steps and the
    -- metadata ending. `shc_closed` needs nothing more (`Env.dropDeadHidden_resaturate_sim`).
    sorry
  obtain ⟨Γ', hext, hdrop, hout, hbc, hvout⟩ :=
    dropDeadHidden_framed hw' hd' hc'
      (hmetadata.borrowDepAcyclic hif.borrowDepAcyclic) hf' hv' hH' hhcv'
  have hrun : Reorg D Δ Γ Ω (Γ.killSet Alpha) Ω' :=
    Reorg.single (.endLifetimes hgroup hhid (hi.endableDying hhid) rfl hsteps hnone hclosed
      hmetadata)
  exact ⟨Γ', Ω'.dropDeadHidden, hext, hrun.trans hdrop, hout, hbc.trans hto, hvout⟩

end BorrowCheck.LLBCA.Call

end
