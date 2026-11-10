module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Return.CleanupProvenance
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Framing.Reorganization.EndingFraming
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Run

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
      Read b.2 P (.var name w) → w.Frozen Γ₀) :
    ∃ Ω', ReorgEnd D Δ (Env.hctx (Γ.killSet Alpha) Ω) Ω Ω' ∧
      ReorgEnd.Checked D Δ (Env.hctx (Γ.killSet Alpha) Ω)
        (Ω.endHardShrBorrows (Env.hctx (Γ.killSet Alpha) Ω)) Ω' ∧
      Env.ReorgInvariant D Δ Γ Alpha Ω_r Ω' ∧
      Ω'.noLifetimeFor (Γ.killSet Alpha) ∧ Ω'.ClosedCycles ∧
      (∀ b ∈ Ω'.bindings, ∀ {P name w},
        Read b.2 P (.var name w) → w.Frozen Γ₀) := by
  obtain ⟨hbatch, hibatch, hsbatch, hvbatch⟩ := endHardShrBorrows_framed hf hinv hvars
  have hK : ∀ Ω₁ : Env, Γ₀.frozen ⊆ (Env.hctx (Γ.killSet Alpha) Ω₁).frozen := fun Ω₁ =>
    hf.trans (hinv.group.killSet_frozen.symm.subset.trans (Env.frozen_subset_hctx _ Ω₁))
  have hctxB : Env.hctx (Γ.killSet Alpha)
        (Ω.endHardShrBorrows (Env.hctx (Γ.killSet Alpha) Ω)) =
      Env.hctx (Γ.killSet Alpha) Ω :=
    id (ReorgEnd.hctx_eq hbatch)
  have hcBatch : ∀ {π name payload},
      EnvRead (Ω.endHardShrBorrows (Env.hctx (Γ.killSet Alpha) Ω)) π
        (.var name payload) → payload.ClosedCycles :=
    endHardShrBorrows_payload_property
      hinv.varFrozen_hctx
      (fun hr => hr.var_payload_closed hinv.wellFormed hclosed)
  obtain ⟨Ω_h, hhard, hihard, hshard, hnohard⟩ :=
    hibatch.runHard_checked (by simp only [hctxB]; exact hsbatch)
      (by simp only [hctxB]; exact hsim.phaseOuterFacts_batch hinv.group)
  simp only [hctxB] at hhard hnohard
  have hctxH : Env.hctx (Γ.killSet Alpha) Ω_h = Env.hctx (Γ.killSet Alpha) Ω :=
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
  have hhidE : Env.hctx (Γ.killSet Alpha) Ω_e = Env.hctx (Γ.killSet Alpha) Ω_h :=
    id (hsimple.toReorgEnd (D := D) (Δ := Δ)).hctx_eq
  obtain ⟨Ω_c, hcyclic, hic, hsc, hhc, hclosed⟩ :=
    Env.dissolveRun_checked hie hse hhe simpleProps.1
  have hctxC : Env.hctx (Γ.killSet Alpha) Ω_c = Env.hctx (Γ.killSet Alpha) Ω_e :=
    id hcyclic.toReorgEnd.hctx_eq
  simp only [← hctxC] at hhc
  have hvc := checked_cleanup_var_frozen simpleProps.1 hve (hK _) hcyclic
  obtain ⟨Ω_f, hsimple₂, hif, -, -, hnf, hvf⟩ :=
    simpleEndRun_framed hic hsc hhc hvc
  have hclosedf : Ω_f.ClosedCycles := SimpleReorgEnd.closedCycles hclosed hsimple₂
  have hsimpleE : ReorgEnd D Δ (Env.hctx (Γ.killSet Alpha) Ω) Ω_h Ω_e := by
    simpa only [hctxH] using hsimple.toReorgEnd (D := D) (Δ := Δ)
  have hcyclicE : ReorgEnd D Δ (Env.hctx (Γ.killSet Alpha) Ω) Ω_e Ω_c := by
    simpa only [hhidE, hctxH] using hcyclic.toReorgEnd
  have hsimpleE₂ : ReorgEnd D Δ (Env.hctx (Γ.killSet Alpha) Ω) Ω_c Ω_f := by
    simpa only [hctxC, hhidE, hctxH] using hsimple₂.toReorgEnd (D := D) (Δ := Δ)
  have hsteps : ReorgEnd D Δ (Env.hctx (Γ.killSet Alpha) Ω) Ω Ω_f :=
    hbatch.trans (hhard.toReorgEnd.trans (hsimpleE.trans (hcyclicE.trans hsimpleE₂)))
  have hchecked : ReorgEnd.Checked D Δ (Env.hctx (Γ.killSet Alpha) Ω)
      (Ω.endHardShrBorrows (Env.hctx (Γ.killSet Alpha) Ω)) Ω_f := by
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
`sim_inv` up to policy P's pins (CE-A2-MB, `reports/bc3-cea2mb.md`), which `end_pins_framed`
performs. -/
theorem dropDeadHidden_framed {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ₀ Γ : BC.LftCtx} {Ω : Env}
    (hw : Env.WellFormedAndLive D Δ Γ Ω true)
    (hd : Env.AnonDroppable D Δ (Env.hctx Γ Ω) Ω) (hc : Ω.ClosedCycles)
    (hacyc : Ω.BorrowDepAcyclic) (hhw : Env.HiddenWf Γ Ω)
    (hf : Env.OuterFrozen Γ Ω) (hp : Env.OuterPinned Γ Ω)
    (hpl : Env.PinnedLinks D Δ Γ Ω)
    (hfks : Env.FrozenKillStepsV2 D Δ Γ Ω.dropDeadHidden)
    (hvars : ∀ b ∈ Ω.bindings, ∀ {P name w},
      Read b.2 P (.var name w) → w.Frozen Γ₀) (hΓ₀ : Γ₀.frozen ⊆ Γ.frozen)
    (horc : Env.OuterRevealedCovered D Δ Γ Ω.dropDeadHidden)
    (hac : Env.AnchorsContained Γ Ω) (haa : Env.AnchorsAcyclicW Ω) :
    Reorg D Δ Γ Ω Γ Ω.dropDeadHidden ∧
      Env.SimInvariantPending D Δ Γ Ω.dropDeadHidden ∧
      Ω.dropDeadHidden.toBC = Ω.toBC ∧
      (∀ b ∈ Ω.dropDeadHidden.bindings, ∀ {P name w},
        Read b.2 P (.var name w) → w.Frozen Γ₀) := by
  have hretarget := Env.dropDeadHidden_retargets hw
  have hsub := hretarget.envSubtype (Env.frames_dropDeadHidden Ω).symm
  exact ⟨Reorg.single (.subtype rfl hsub (Env.AllValidLifetimes.dropDeadHidden hw.allLive)),
    hretarget.simInvariantPending_of_permissiveV2 hw.declsWf hw hd hc hacyc
      (fun a => by rw [Env.hidden_dropDeadHidden]) hhw.dropDeadHidden hf.dropDeadHidden
      hp.dropDeadHidden hpl hfks horc hhw.2.2.2 hac (Env.VarPayloadsFrozen.mono hvars hΓ₀)
      haa.real,
    Env.toBC_dropDeadHidden Ω, envSubtype_preserves_var_frozen hsub hvars⟩

/-- Policy P's pins after the closing drop (`end_pins_exit`) keep the original opaque
provenance, the outer frames up to `Call.FrameTransport` and the hidden lifetimes. -/
theorem end_pins_framed {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ Γ : BC.LftCtx} {Ω : Env}
    (hpend : Env.SimInvariantPending D Δ Γ Ω) (hpre : Env.EndPinPremises D Δ Γ Ω)
    (hvars : ∀ b ∈ Ω.bindings, ∀ {P name w},
      Read b.2 P (.var name w) → w.Frozen Γ₀) :
    ∃ Ω₁, Reorg D Δ Γ Ω Γ Ω₁ ∧ Env.SimInvariant D Δ Γ [] Ω₁ ∧ Ω₁.toBC = Ω.toBC ∧
      Call.FrameTransport Ω.outFrames Ω₁.outFrames ∧ Ω₁.hidden = Ω.hidden ∧
      Ω₁.anchors.Perm Ω.anchors ∧
      (∀ b ∈ Ω₁.bindings, ∀ {P name w},
        Read b.2 P (.var name w) → w.Frozen Γ₀) := by
  obtain ⟨Ω₁, hr, hs, hto, hout, hhid, hanc, hvar⟩ := end_pins_exit _ Ω rfl hpend hpre
  exact ⟨Ω₁, hr, hs, hto, hout, hhid, hanc,
    binding_var_frozen_iff.mpr fun hx => binding_var_frozen_iff.mp hvars (hvar hx)⟩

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
  obtain ⟨Ω_f, hsteps, hchecked, hif, hnone, hclosed, hvf⟩ :=
    cleanup_run_framed hf hi hinv (by simpa only [Env.consAnonList_nil] using hinv.closedCycles) hvars
  obtain ⟨Ω', hmetadata, hw', hd', hc', hhw', hto⟩ := hif.finish hnone hclosed
  have hv' := envEnding_preserves_var_frozen
    (fun _ ha => hgroup.frozen_live (hf ha)) hmetadata hvf
  obtain ⟨hf', hp'⟩ := hinv.outerFrozenPinned_exit hgroup hsteps hnone hmetadata
  have hdeadΞ : ∀ α, ¬ BC.LftLive (Env.hctx (Γ.killSet Alpha) Ω) α →
      BC.LftDead (Env.hctx (Γ.killSet Alpha) Ω) (some α) :=
    fun _ hα => BC.LftDead.mem hα
  obtain ⟨Ω_w, hdrop, hpend, hbc, hvw, -⟩ :=
    Env.postPhaseWrap hinv (Env.endHardShrBorrows_shr hdeadΞ Ω) hchecked hif hmetadata hw' hd' hc'
      (hmetadata.borrowDepAcyclic hif.borrowDepAcyclic) hhw' hf' hp'
      (hif.pinnedLinks_endLifetimes hmetadata)
      ((hinv.outerRevealed_endLifetimes hgroup).2 Ω_f Ω' _ hchecked hif hnone hclosed hmetadata)
      (hif.anchorsContained_finish hmetadata)
      (Env.VarPayloadsFrozen.mono hv' (fun a ha => by
          change a ∈ (Γ.killSet Alpha).frozen
          rw [hgroup.killSet_frozen]
          exact hf ha))
  have hvout := hvw Γ₀ hv'
  have hD : D.WellFormed := hinv.core.wellFormedAndLive.declsWf
  have hwfBC : ∀ p ∈ Ω.toBC.bindings, p.2.WellFormed D Δ.toBC := by
    intro p hp
    obtain ⟨⟨b, v⟩, hm, he⟩ := List.mem_filterMap.mp hp
    have hv := ((hinv.core.wellFormedAndLive.bindingsWf (b, v)
      (Env.mem_bindings_of_mem_curFrame hm)).weak hD).toBCWF
    cases b with
    | anon => simp at he
    | named x =>
        simp only [Option.some.injEq] at he
        exact he ▸ hv
  have hallEnd : BC.Endable D Δ.toBC (Γ.endLifetimes Alpha) Ω_w.toBC := by
    rw [hbc, hto]
    exact BC.Endable.endLifetimes hD hall hwfBC hend
  obtain ⟨Ω₁, hpins, hsim, hto₁, -, -, -, hv₁⟩ :=
    end_pins_framed hpend (hpend.endPinPremises hallEnd) hvout
  have hrun : Reorg D Δ Γ Ω (Γ.endLifetimes Alpha) Ω' :=
    Reorg.single (.endLifetimes hgroup (hi.endableDying (hinv.phaseOuterFacts_entry hgroup)) rfl
      hsteps hnone hclosed hmetadata)
  exact ⟨Ω₁, (hrun.trans hdrop).trans hpins, hsim, hto₁.trans (hbc.trans hto), hv₁⟩

end BorrowCheck.LLBCA.Call

end
