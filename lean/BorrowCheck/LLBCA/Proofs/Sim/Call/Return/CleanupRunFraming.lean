module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Return.CleanupProvenance
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Framing.Reorganization.EndingFraming
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Run

@[expose] public section

namespace BorrowCheck.LLBCA.Call

theorem checked_cleanup_var_frozen {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ₀ Γ : BC.LftCtx} {Ω Ω' : Env}
    (hkeep : ∀ a ∈ Γ₀.frozen, BC.LftLive Γ a)
    (hvars : ∀ b ∈ Ω.bindings, ∀ {P name w},
      Read b.2 P (.var name w) → w.Frozen Γ₀)
    (h : ReorgEnd.Checked D Δ Γ Ω Ω') :
    ∀ b ∈ Ω'.bindings, ∀ {P name w},
      Read b.2 P (.var name w) → w.Frozen Γ₀ := by
  induction h with
  | refl => exact hvars
  | tail hprefix hlast ih =>
      exact directReorgEnd_var_frozen hkeep hlast.1 ih hlast.2

/-- The complete actual runtime-cleanup pipeline, including hard give-back
and broken-cycle dissolution, with original opaque provenance at its exit. -/
theorem cleanup_run_framed {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ₀ Γ : BC.LftCtx} {Alpha : Finset Lifetime} {Ω : Env} {Ω_r : BC.Env}
    (hf : Γ₀.frozen ⊆ Γ.frozen)
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω_r Ω)
    (hvars : ∀ b ∈ Ω.bindings, ∀ {P name w},
      Read b.2 P (.var name w) → w.Frozen Γ₀) :
    ∃ Ω', ReorgEnd D Δ (Γ.killSet Alpha) Ω Ω' ∧
      Env.ReorgInvariant D Δ Γ Alpha Ω_r Ω' ∧
      Ω'.noLifetimeFor (Γ.killSet Alpha) ∧ Ω'.ClosedCycles ∧
      (∀ b ∈ Ω'.bindings, ∀ {P name w},
        Read b.2 P (.var name w) → w.Frozen Γ₀) := by
  have hkeep : ∀ a ∈ Γ₀.frozen, BC.LftLive (Γ.killSet Alpha) a :=
    fun _ ha => hinv.group.frozen_live (hf ha)
  obtain ⟨hbatch, hibatch, hsbatch, hvbatch⟩ := endHardShrBorrows_framed hf hinv hvars
  obtain ⟨Ω_h, hhard, hihard, hshard, hnohard⟩ := hibatch.runHard_checked hsbatch
  have hvhard := checked_cleanup_var_frozen hkeep hvbatch hhard
  obtain ⟨Ω_e, hsimple, hie, hse, hhe, hne, hve⟩ :=
    simpleEndRun_framed hf hihard hshard hnohard hvhard
  obtain ⟨Ω_c, hcyclic, hic, hsc, hhc, hclosed⟩ :=
    Env.dissolveRun_checked hie hse hhe
  have hvc := checked_cleanup_var_frozen hkeep hve hcyclic
  obtain ⟨Ω_f, hsimple₂, hif, hsf, hhf, hnf, hvf⟩ :=
    simpleEndRun_framed hf hic hsc hhc hvc
  have hclosedf : Ω_f.ClosedCycles := SimpleReorgEnd.closedCycles hclosed hsimple₂
  have hsteps : ReorgEnd D Δ (Γ.killSet Alpha) Ω Ω_f :=
    hbatch.trans (hhard.toReorgEnd.trans
      (hsimple.toReorgEnd.trans (hcyclic.toReorgEnd.trans hsimple₂.toReorgEnd)))
  exact ⟨Ω_f, hsteps, hif, hnf, hclosedf, hvf⟩

/-- The real closing subtype drops dead hidden loans without losing original
opaque provenance. Its literal functional target is retained in the proof. -/
theorem dropDeadHidden_framed {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ₀ Γ : BC.LftCtx} {Ω : Env}
    (hw : Env.WellFormedAndLive D Δ Γ Ω true)
    (hd : Env.AnonDroppable D Δ Γ Ω) (hc : Ω.ClosedCycles)
    (hacyc : Ω.BorrowDepAcyclic)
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
  have houter : Env.OuterFramesFrozen Γ Ω.dropDeadHidden := by
    intro p hp
    rw [Env.outFrames_bindings_dropDeadHidden] at hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    exact Value.AllValidLifetimes.dropDeadHidden (hf q hq)
  exact ⟨Reorg.single (.subtype rfl hsub (Env.AllValidLifetimes.dropDeadHidden hw.allLive)),
    hretarget.simInvariant_of_permissive hw.declsWf hw hd hc hacyc houter,
    Env.toBC_dropDeadHidden Ω, envSubtype_preserves_var_frozen hsub hvars⟩

/-- Actual Reorg-EndLifetimes realization with original opaque provenance.
All runtime cleanup, metadata ending and closing subtype witnesses are
constructed here; the existing public reorganization contract is unchanged. -/
theorem reorganization_endLifetimes_var_framed {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ₀ Γ : BC.LftCtx} {Alpha : Finset Lifetime} {Ω : Env} {Ω_r : BC.Env}
    (hf : Γ₀.frozen ⊆ Γ.frozen)
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hgroup : BC.EndableLifetimeCtx Γ Alpha)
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
    cleanup_run_framed hf hi hvars
  obtain ⟨Ω', hmetadata, hw', hd', hc', hto⟩ := hif.finish hnone hclosed
  have hv' := envEnding_preserves_var_frozen
    (fun _ ha => hgroup.frozen_live (hf ha)) hmetadata hvf
  have hf' := hif.outerFrozen.endLifetimes hif.group hnone hmetadata
  obtain ⟨hdrop, hout, hbc, hvout⟩ :=
    dropDeadHidden_framed hw' hd' hc'
      (hmetadata.borrowDepAcyclic hif.borrowDepAcyclic) hf' hv'
  have hrun : Reorg D Δ Γ Ω (Γ.endLifetimes Alpha) Ω' :=
    Reorg.single (.endLifetimes hgroup hi.endable rfl hsteps hnone hclosed hmetadata)
  exact ⟨Ω'.dropDeadHidden, hrun.trans hdrop, hout, hbc.trans hto, hvout⟩

end BorrowCheck.LLBCA.Call

end
