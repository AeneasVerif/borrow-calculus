module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Return.CleanupFraming

@[expose] public section

namespace BorrowCheck.LLBCA.Call

/-- Proof-only: `Value.restrictCyclicSets` on every binding of `Ω`. -/
noncomputable def envRestrictCyclicSets (Γ : BC.LftCtx) (Ω : Env) : Env :=
  ⟨Ω.elems.map fun e =>
    match e with
    | .binding b v => .binding b (v.restrictCyclicSets Γ)
    | .frame => .frame⟩

theorem envRestrictCyclicSets_frames (Γ : BC.LftCtx) (Ω : Env) :
    (envRestrictCyclicSets Γ Ω).frames = Ω.frames := by
  cases Ω with
  | mk es =>
      induction es with
      | nil => rfl
      | cons e es ih =>
          cases e with
          | binding b v =>
              simp only [envRestrictCyclicSets, Env.frames, List.map_cons] at ih ⊢
              rw [ih]
          | frame =>
              simp only [envRestrictCyclicSets, Env.frames, List.map_cons] at ih ⊢
              rw [ih]

theorem envRestrictCyclicSets_bindings (Γ : BC.LftCtx) (Ω : Env) :
    (envRestrictCyclicSets Γ Ω).bindings =
      Ω.bindings.map fun p => (p.1, p.2.restrictCyclicSets Γ) := by
  cases Ω with
  | mk es =>
      induction es with
      | nil => rfl
      | cons e es ih =>
          cases e with
          | binding b v =>
              simp only [envRestrictCyclicSets, Env.bindings, List.map_cons,
                List.filterMap_cons] at ih ⊢
              rw [ih]
          | frame =>
              simp only [envRestrictCyclicSets, Env.bindings, List.map_cons,
                List.filterMap_cons] at ih ⊢
              exact ih

/-- Restricting the stored cyclic sets is a legal lifetime-ending choice on
    an environment whose erased view is valid. The bindings end in a fixed context `Ξ`
    (`Env.EndLifetimes` uses `Ξ = Γ ∪ {hidden(Ω), ∅}`). -/
theorem env_ending_restrict {D : BC.DeclCtx} {Ξ : BC.LftCtx} {Ω Ω₁ : Env}
    (hD : D.WellFormed)
    (hv : ∀ b ∈ Ω.bindings, b.2.eraseHiddenLoanLifetimes.eraseCyclicSets.AllValidLifetimes Ξ)
    (hw : ∀ b ∈ Ω.bindings, b.2.WeakWellFormed D Δ)
    (he : Ω.frames = Ω₁.frames ∧ List.Forall₂
      (fun p p' => p.1 = p'.1 ∧ Value.EndLifetimes D Ξ p.2 p'.2) Ω.bindings Ω₁.bindings) :
    (Ω.frames = (envRestrictCyclicSets Ξ Ω).frames ∧ List.Forall₂
      (fun p p' => p.1 = p'.1 ∧ Value.EndLifetimes D Ξ p.2 p'.2)
      Ω.bindings (envRestrictCyclicSets Ξ Ω).bindings) ∧
      HiddenEq Ω (envRestrictCyclicSets Ξ Ω) := by
  refine ⟨⟨(envRestrictCyclicSets_frames Ξ Ω).symm, ?_⟩,
    ⟨(envRestrictCyclicSets_frames Ξ Ω).symm, ?_⟩⟩
  case refine_1 =>
    rw [envRestrictCyclicSets_bindings]
    have hh := he.2
    generalize Ω.bindings = bs at hv hw hh ⊢
    generalize Ω₁.bindings = bs' at hh
    induction hh with
    | nil => exact .nil
    | @cons p q ps qs hp _ ih =>
        exact .cons ⟨rfl, runtime_ending_restrict_of_erasedValid hD p.2
            (hv p (List.mem_cons_self ..)) (hw p (List.mem_cons_self ..)) hp.2⟩
          (ih (fun p hp => hv p (List.mem_cons_of_mem _ hp))
            (fun p hp => hw p (List.mem_cons_of_mem _ hp)))
  case refine_2 =>
    rw [envRestrictCyclicSets_bindings]
    generalize Ω.bindings = bs
    induction bs with
    | nil => exact .nil
    | cons p ps ih =>
        exact .cons ⟨rfl, (Value.restrictCyclicSets_erased Ξ p.2).symm⟩ ih

/-- Keep an actual current-frame metadata result and restrict the stored
    cyclic sets of every caller frame, which is a legal metadata ending of the
    callers equal to them up to `HiddenEq`. Frame-free environments are
    included. The bindings end in a fixed context `Ξ`, as in `env_ending_restrict`. -/
theorem select_metadata_outer {D : BC.DeclCtx} {Ξ : BC.LftCtx} {Ω Ω₁ : Env}
    (h : Ω.frames = Ω₁.frames ∧ List.Forall₂
      (fun p p' => p.1 = p'.1 ∧ Value.EndLifetimes D Ξ p.2 p'.2) Ω.bindings Ω₁.bindings)
    (hv : ∀ b ∈ Ω.outFrames.bindings,
      b.2.eraseHiddenLoanLifetimes.eraseCyclicSets.AllValidLifetimes Ξ)
    (hD : D.WellFormed) (hw : ∀ b ∈ Ω.outFrames.bindings, b.2.WeakWellFormed D Δ) :
    ∃ Ω' : Env, (Ω.frames = Ω'.frames ∧ List.Forall₂
      (fun p p' => p.1 = p'.1 ∧ Value.EndLifetimes D Ξ p.2 p'.2) Ω.bindings Ω'.bindings) ∧
      Ω'.curFrame.bindings = Ω₁.curFrame.bindings ∧
      HiddenEq Ω.outFrames Ω'.outFrames := by
  cases Ω with
  | mk es =>
      induction es generalizing Ω₁ with
      | nil =>
          cases Ω₁ with
          | mk es₁ =>
              cases es₁ with
              | nil => exact ⟨⟨[]⟩, h, rfl, HiddenEq.of_eq rfl⟩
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
                          obtain ⟨hend, hhid⟩ := env_ending_restrict
                            (Ω := ⟨.frame :: es⟩) hD (fun b hb => hv b hb) (fun b hb => hw b hb) h
                          exact ⟨_, hend, rfl, hhid.outFrames⟩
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
                                ih (Ω₁ := ⟨es₁⟩) ⟨hf, htail⟩ hv hw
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
    (h : Env.OuterFramesFrozen Γ Ω) : Env.OuterFramesFrozen Γ Ω.dropDeadHidden :=
  h.dropDeadHidden

theorem cleanup_caller_provenance {Ω Ω' : Env}
    (h : Ω'.outFrames = Ω.outFrames.dropDeadHidden) :
    Ω'.outFrames.toBC = Ω.outFrames.toBC ∧
      ∀ Γ₀, Env.OuterFramesFrozen Γ₀ Ω.outFrames →
        Env.OuterFramesFrozen Γ₀ Ω'.outFrames := by
  rw [h]
  exact ⟨Env.toBC_dropDeadHidden _, fun _ hf => dropDeadHidden_outer_frozen hf⟩

/-- Actual lifetime-ending realization with caller-image preservation. The
caller representation changes only in hidden-loan lifetimes and stored cyclic
sets (runtime cleanup and metadata ending, `HiddenEq`) and by the existing
functional dead-hidden cleanup, after the caller metadata has been selected
legally. -/
theorem reorganization_endLifetimes_caller_framed_of
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ Γ : BC.LftCtx}
    {Alpha : Finset Lifetime} {Ω : Env} {Ω_r : BC.Env}
    (hf : Γ₀.frozen ⊆ Γ.frozen)
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hgroup : BC.NoOutliveFrozen Γ Alpha)
    (hendable : Env.EndableOrNoHard D Δ (Γ.killSet Alpha)
      ((Γ.killSet Alpha).extend Ω.hidden []) Ω)
    (hend : BC.Env.EndLifetimes D (Γ.killSet Alpha) Ω.toBC Ω_r)
    (hvars : ∀ b ∈ Ω.bindings, ∀ {P name w},
      Read b.2 P (.var name w) → w.Frozen Γ₀) :
    ∃ Ω', Reorg D Δ Γ Ω (Γ.endLifetimes Alpha) Ω' ∧
      Env.SimInvariant D Δ (Γ.endLifetimes Alpha) [] Ω' ∧ Ω'.toBC = Ω_r ∧
      (∀ b ∈ Ω'.bindings, ∀ {P name w},
        Read b.2 P (.var name w) → w.Frozen Γ₀) ∧
      ∃ Ω₁, HiddenEq Ω.outFrames Ω₁ ∧ Ω'.outFrames = Ω₁.dropDeadHidden := by
  have hi := hinv.toReorgInvariantOf hgroup hendable hend
  have hclosed : Ω.ClosedCycles := hinv.closedCycles
  obtain ⟨Ω_f, hsteps, hif, hnone, hclosedf, hvf, hframe⟩ :=
    cleanup_run_caller_framed hf hi hclosed hvars
  obtain ⟨Ω_m, hmetadata₀, hwm, hdm, hcm, -, htom⟩ := hif.finish hnone hclosedf
  obtain ⟨Ω', hmetadata', hcur, hmetaFrame⟩ := select_metadata_outer hmetadata₀
    (ending_outer_erasedValid hif) hif.wellFormed.declsWf
    (fun b hb => (hif.wellFormed.bindingsWf b (by
      rw [Env.bindings_eq_curFrame_append]
      exact List.mem_append_right _ (by rwa [← Env.outFrames_bindings]))).weak
        hif.wellFormed.declsWf)
  have hmetadata : Env.EndLifetimes D (Γ.killSet Alpha) Ω_f Ω' := hmetadata'
  have hto' : Ω'.toBC = Ω_r := by
    simpa only [Env.toBC, hcur] using htom
  obtain ⟨hw', hd', hc', hhw'⟩ := hif.finish_chosen hnone hclosedf hmetadata
  have hv' := envEnding_preserves_var_frozen
    (fun _ ha => hgroup.frozen_live (hf ha)) hmetadata hvf
  have hf' := (Env.OuterFramesFrozen.reorgEnd_exit hgroup
      (by simpa only [Env.consAnonList_nil] using hinv.core.outerFrozen) hclosed
      hsteps).endLifetimes hif.group hnone hmetadata
  obtain ⟨hdrop, hout, hbc, hvout⟩ :=
    dropDeadHidden_framed hw' hd' hc'
      (hmetadata.borrowDepAcyclic hif.borrowDepAcyclic) hhw' hf' hv'
  have hrun : Reorg D Δ Γ Ω (Γ.endLifetimes Alpha) Ω' :=
    Reorg.single (.endLifetimes hgroup hi.endableDying rfl hsteps hnone hclosedf hmetadata)
  exact ⟨Ω'.dropDeadHidden, hrun.trans hdrop, hout, hbc.trans hto', hvout,
    Ω'.outFrames, hframe.trans hmetaFrame, dropDeadHidden_outFrames Ω'⟩

end BorrowCheck.LLBCA.Call
