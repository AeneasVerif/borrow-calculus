module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Return.CleanupFraming

@[expose] public section

namespace BorrowCheck.LLBCA.Call

/-- Keep an actual current-frame metadata result and construct identity
metadata ending on every caller frame. Frame-free environments are included. -/
theorem select_metadata_outer {D : BC.DeclCtx} {Γ : BC.LftCtx} {Ω Ω₁ : Env}
    (h : Env.EndLifetimes D Γ Ω Ω₁)
    (hv : ∀ b ∈ Ω.outFrames.bindings, b.2.AllValidLifetimes Γ) :
    ∃ Ω', Env.EndLifetimes D Γ Ω Ω' ∧
      Ω'.curFrame.bindings = Ω₁.curFrame.bindings ∧ Ω'.outFrames = Ω.outFrames := by
  cases Ω with
  | mk es =>
      induction es generalizing Ω₁ with
      | nil =>
          cases Ω₁ with
          | mk es₁ =>
              cases es₁ with
              | nil => exact ⟨⟨[]⟩, h, rfl, rfl⟩
              | cons e es =>
                  have hf := h.1
                  simp [Env.frames] at hf
      | cons e es ih =>
          cases e with
          | frame =>
              cases Ω₁ with
              | mk es₁ =>
                  cases es₁ with
                  | nil =>
                      have hf := h.1
                      simp [Env.frames] at hf
                  | cons e₁ es₁ =>
                      cases e₁ with
                      | frame =>
                          have hall : Env.AllValidLifetimes Γ ⟨.frame :: es⟩ := by
                            simpa [Env.AllValidLifetimes, Env.outFrames] using hv
                          exact ⟨⟨.frame :: es⟩, env_ending_refl_of_valid hall h, rfl, rfl⟩
                      | binding b₁ v₁ =>
                          have hf := h.1
                          simp [Env.frames] at hf
          | binding b v =>
              cases Ω₁ with
              | mk es₁ =>
                  cases es₁ with
                  | nil =>
                      have hf := h.1
                      simp [Env.frames] at hf
                  | cons e₁ es₁ =>
                      cases e₁ with
                      | frame =>
                          have hf := h.1
                          simp [Env.frames] at hf
                      | binding b₁ v₁ =>
                          have hf : (Env.mk es).frames = (Env.mk es₁).frames := by
                            simpa [Env.frames] using h.1
                          cases h.2 with
                          | cons hhead htail =>
                              obtain ⟨Ω', hend, hcur, hout⟩ :=
                                ih (Ω₁ := ⟨es₁⟩) ⟨hf, htail⟩ hv
                              refine ⟨Env.consBinding (b₁, v₁) Ω', ⟨?_, ?_⟩, ?_, ?_⟩
                              · simpa [Env.frames, Env.consBinding] using
                                  congrArg (List.cons false) hend.1
                              · exact List.Forall₂.cons hhead hend.2
                              · simpa [Env.consBinding, Env.curFrame, Env.bindings] using
                                  congrArg (List.cons (b₁, v₁)) hcur
                              · exact hout

theorem dropDeadHidden_outFrames (Ω : Env) :
    Ω.dropDeadHidden.outFrames = Ω.outFrames.dropDeadHidden := by
  cases Ω with
  | mk es =>
      induction es with
      | nil => rfl
      | cons e es ih =>
          cases e with
          | frame => rfl
          | binding b v => exact ih

theorem dropDeadHidden_outer_frozen {Γ : BC.LftCtx} {Ω : Env}
    (h : Env.OuterFramesFrozen Γ Ω) : Env.OuterFramesFrozen Γ Ω.dropDeadHidden := by
  intro p hp
  rw [Env.outFrames_bindings_dropDeadHidden] at hp
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
  exact Value.AllValidLifetimes.dropDeadHidden (h q hq)

theorem cleanup_caller_provenance {Ω Ω' : Env}
    (h : Ω'.outFrames = Ω.outFrames.dropDeadHidden) :
    Ω'.outFrames.toBC = Ω.outFrames.toBC ∧
      ∀ Γ₀, Env.OuterFramesFrozen Γ₀ Ω.outFrames →
        Env.OuterFramesFrozen Γ₀ Ω'.outFrames := by
  rw [h]
  exact ⟨Env.toBC_dropDeadHidden _, fun _ hf => dropDeadHidden_outer_frozen hf⟩

/-- Actual lifetime-ending realization with exact caller-image preservation.
The only caller representation change is the existing functional dead-hidden
cleanup, after identity caller metadata has been selected legally. -/
theorem reorganization_endLifetimes_caller_framed
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ Γ : BC.LftCtx}
    {Alpha : Finset Lifetime} {Ω : Env} {Ω_r : BC.Env}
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
        Read b.2 P (.var name w) → w.Frozen Γ₀) ∧
      Ω'.outFrames = Ω.outFrames.dropDeadHidden := by
  have hi := hinv.toReorgInvariant hgroup hall hend
  have hclosed : Ω.ClosedCycles := by
    intro π vis ℓ α τf τs hr
    exact hinv.closedCycles hr
  obtain ⟨Ω_f, hsteps, hif, hnone, hclosedf, hvf, hframe⟩ :=
    cleanup_run_caller_framed hf hi hclosed hvars
  obtain ⟨Ω_m, hmetadata₀, hwm, hdm, hcm, htom⟩ := hif.finish hnone hclosedf
  obtain ⟨Ω', hmetadata, hcur, hmetaFrame⟩ := select_metadata_outer hmetadata₀
    (ending_outer_allValid hif.group hif.outerFrozen)
  have hto' : Ω'.toBC = Ω_r := by
    simpa only [Env.toBC, hcur] using htom
  obtain ⟨hw', hd', hc'⟩ := hif.finish_chosen hnone hclosedf hmetadata
  have hv' := envEnding_preserves_var_frozen
    (fun _ ha => hgroup.frozen_live (hf ha)) hmetadata hvf
  have hf' := hif.outerFrozen.endLifetimes hif.group hnone hmetadata
  obtain ⟨hdrop, hout, hbc, hvout⟩ :=
    dropDeadHidden_framed hw' hd' hc'
      (hmetadata.borrowDepAcyclic hif.borrowDepAcyclic) hf' hv'
  have hrun : Reorg D Δ Γ Ω (Γ.endLifetimes Alpha) Ω' :=
    Reorg.single (.endLifetimes hgroup hi.endable rfl hsteps hnone hclosedf hmetadata)
  have hcaller : Ω'.dropDeadHidden.outFrames = Ω.outFrames.dropDeadHidden := by
    rw [dropDeadHidden_outFrames, hmetaFrame, hframe]
  exact ⟨Ω'.dropDeadHidden, hrun.trans hdrop, hout, hbc.trans hto', hvout, hcaller⟩

end BorrowCheck.LLBCA.Call
