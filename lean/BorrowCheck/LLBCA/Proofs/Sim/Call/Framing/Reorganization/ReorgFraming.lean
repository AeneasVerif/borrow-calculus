module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Framing.Reorganization.RenamingFrame
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Framing.Refinement.RuntimeFraming
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.OpaquePayloads
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.Step

@[expose] public section

namespace BorrowCheck.LLBCA.Call

/-- Additional evidence for a selected real reorganization endpoint. -/
def ReorgFrameResult (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ₀ Γ : BC.LftCtx)
    (Ω : Env) (Γ' : BC.LftCtx) (Ω_r' : BC.Env) : Prop :=
  ∃ Ω', Reorg D Δ Γ Ω Γ' Ω' ∧ Env.SimInvariant D Δ Γ' [] Ω' ∧
    (∃ σ' : SymbolicId → SymbolicId, Function.Injective σ' ∧
      Ω'.toBCWithSymbolicIds σ' = Ω_r') ∧
    (∀ b ∈ Ω'.bindings, ∀ {P name w}, Read b.2 P (.var name w) → w.Frozen Γ₀) ∧
    FrameTransportOn Γ.frozen Ω.outFrames Ω'.outFrames

theorem reorganization_subtype_frameTransport
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ Γ : BC.LftCtx} {Ω : Env} {Ω_r' : BC.Env}
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hvars : ∀ b ∈ Ω.bindings, ∀ {P name w}, Read b.2 P (.var name w) → w.Frozen Γ₀)
    (hsub : BC.Env.Subtype D Δ.toBC Γ Ω.toBC Ω_r')
    (hvalid : BC.Env.ValidLifetimes Γ Ω_r') :
    ReorgFrameResult D Δ Γ₀ Γ Ω Γ Ω_r' := by
  obtain ⟨bs, hr, hs, hi, hb⟩ :=
    Env.exists_retargeted_subtype_withCurFrame hinv hsub hvalid
      hinv.core.wellFormedAndLive.declsWf
  have hout : (Ω.withCurFrame bs).outFrames = Ω.outFrames :=
    congrArg (fun E : Env => Env.mk (E.elems.drop 1)) (Env.afterCurFrame_withCurFrame Ω bs)
  have hf : FrameTransport Ω.outFrames (Ω.withCurFrame bs).outFrames := by
    rw [hout]
    exact FrameTransport.refl _
  exact ⟨Ω.withCurFrame bs, Reorg.single (.subtype rfl hs hi.core.wellFormedAndLive.allLive
      (Env.VariantsValid.of_hidden hi.core.wellFormedAndLive.allLive hi.hiddenWf.2.2.1)),
    hi, ⟨id, Function.injective_id, (Env.toBCWithSymbolicIds_id _).trans hb⟩,
    envSubtype_preserves_var_frozen hs hvars, hf.toOn _⟩

theorem reorganization_equiv_frameTransport
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ Γ Γ' : BC.LftCtx} {Ω : Env}
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hvars : ∀ b ∈ Ω.bindings, ∀ {P name w}, Read b.2 P (.var name w) → w.Frozen Γ₀)
    (hle : Γ.Le Γ') (hge : Γ'.Le Γ) :
    ReorgFrameResult D Δ Γ₀ Γ Ω Γ' Ω.toBC :=
  ⟨Ω, Reorg.single (.equiv hle hge rfl), hinv.equiv hle hge,
    ⟨id, Function.injective_id, Env.toBCWithSymbolicIds_id _⟩, hvars, FrameTransportOn.refl _⟩

theorem reorganization_freshLifetime_frameTransport
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ Γ : BC.LftCtx} {Ω : Env} {α : Lifetime}
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hvars : ∀ b ∈ Ω.bindings, ∀ {P name w}, Read b.2 P (.var name w) → w.Frozen Γ₀)
    (hfresh : Γ.fresh α) (hαX : α ∉ Ω.hidden) :
    ReorgFrameResult D Δ Γ₀ Γ Ω (Γ.addLive α) Ω.toBC :=
  ⟨Ω, Reorg.single (.freshLifetime hfresh rfl rfl), hinv.addLive hfresh hαX,
    ⟨id, Function.injective_id, Env.toBCWithSymbolicIds_id _⟩, hvars, FrameTransportOn.refl _⟩

theorem reorganization_addConstraint_frameTransport
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ Γ : BC.LftCtx} {Ω : Env} {α β : Lifetime}
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hvars : ∀ b ∈ Ω.bindings, ∀ {P name w}, Read b.2 P (.var name w) → w.Frozen Γ₀)
    (hα : BC.LftLive Γ α) (hβ : BC.LftLive Γ β) :
    ReorgFrameResult D Δ Γ₀ Γ Ω (Γ.addConstraint ⟨α, β⟩) Ω.toBC := by
  let Γ' := Γ.addConstraint ⟨α, β⟩
  have hctx : BC.Ctx.Le Γ Γ' := BC.Ctx.Le.addConstraint ⟨α, β⟩
  have hfrozenCtx : BC.Ctx.Le Γ.frozenOnly Γ'.frozenOnly := by
    constructor
    · intro c hc
      obtain ⟨hs, hl, ho⟩ := BC.LftCtx.mem_constraints_frozenOnly.mp hc
      exact .assum (BC.LftCtx.mem_constraints_frozenOnly.mpr ⟨hs, hl, hctx.lftLe ho⟩)
    · intro γ hn
      exact .dead rfl hn
  have hdead : ∀ γ, BC.LftDead Γ' γ → BC.LftDead Γ γ := by
    intro γ hd
    cases hd with
    | emptyDead h => exact .emptyDead h
    | dead h hn => exact .dead h hn
  have hi : Env.SimInvariant D Δ Γ' [] Ω :=
    hinv.mono hctx (fun _ hf => hf) (fun _ hd => hdead _ hd) (fun _ hl => hl)
      (fun ht => BC.Ty.AllFrozen.mono (Γ := Γ) (fun _ hf => hf)
        (hinv.core.wellFormedAndLive.tyVarsWf.frozen ht))
      (fun hc => by
        obtain ⟨τ, ht, hf⟩ := hinv.core.wellFormedAndLive.tyVarsWf.forget hc
        exact ⟨τ, ht, hf.mono hfrozenCtx⟩)
      (hinv.hiddenWf.of_live (fun _ ha => ha))
  exact ⟨Ω, Reorg.single (.addConstraint hα hβ rfl rfl), hi,
    ⟨id, Function.injective_id, Env.toBCWithSymbolicIds_id _⟩, hvars, FrameTransportOn.refl _⟩

theorem reorganization_rename_frameTransport
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ Γ : BC.LftCtx}
    {Ω : Env} {σ : Lifetime → Lifetime}
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hvars : ∀ b ∈ Ω.bindings, ∀ {P name w}, Read b.2 P (.var name w) → w.Frozen Γ₀)
    (hf : Γ₀.frozen ⊆ Γ.frozen)
    (hinj : Function.Injective σ) (hfixed : ∀ α ∈ Γ.frozen, σ α = α) :
    ReorgFrameResult D Δ Γ₀ Γ Ω (Γ.substLifetimes σ) (Ω.toBC.substLifetimes σ) := by
  have hi := hinv.substLifetimes_of_injective σ hinj hfixed Env.exposedSubstBack_m258B (hp3f := fun _ =>
    Env.SimInvariant.outerSubstLoans_m98I σ (.of_injective hinj) hinv (.of_injective hinj _))
    (hplf := fun _ =>
      Env.SimInvariant.outerSubstPromise_m98I σ (.of_injective hinj) hinv (.of_injective hinj _))
    (hnff := fun _ => Env.SimInvariant.outerNFSynSubst_m354A σ (.of_injective hinj) hinv)
    (hmbf := fun _ => Env.SimInvariant.outerMbSynSubst_m367B σ (.of_injective hinj) hinv)
  have hb := Env.toBC_substLifetimes σ Ω
  exact ⟨Ω.substLifetimes σ, Reorg.single (.substLifetimes hinj hfixed rfl rfl), hi,
    ⟨id, Function.injective_id, (Env.toBCWithSymbolicIds_id _).trans hb⟩,
    rename_env_var_frozen (fun α ha => hfixed α (hf ha)) hvars,
    rename_caller_frameTransportOn hinv hinj hfixed⟩

theorem reorganization_collapse_frameTransport
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ Γ : BC.LftCtx}
    {Ω : Env} {σ : Lifetime → Lifetime} {α β : Lifetime}
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hvars : ∀ b ∈ Ω.bindings, ∀ {P name w}, Read b.2 P (.var name w) → w.Frozen Γ₀)
    (hf : Γ₀.frozen ⊆ Γ.frozen)
    (hσ : σ α = β) (heq : BC.LftEq Γ (some α) (some β))
    (hn : α ∉ Γ.frozen) (hfix : ∀ γ ≠ α, σ γ = γ)
    (hαH : α ∉ Ω.hidden) (hβH : β ∉ Ω.hidden) :
    ReorgFrameResult D Δ Γ₀ Γ Ω (Γ.substLifetimes σ) (Ω.toBC.substLifetimes σ) := by
  have hfixed : ∀ γ ∈ Γ.frozen, σ γ = γ :=
    fun γ hγ => hfix γ (fun he => hn (he ▸ hγ))
  have hH := collapse_fixesHidden (Ω := Ω) hσ hfix hαH hβH
  have hi := hinv.substLifetimes_of_collapse σ hσ heq hfix hfixed hαH hβH Env.exposedSubstBack_m258B (hp3f := fun _ =>
    Env.SimInvariant.outerSubstLoans_m98I σ (.of_collapse hσ heq hfix) hinv
      fun η hη y he => hH.2 η hη y (he.trans (hH.1 η hη)))
    (hplf := fun _ => Env.SimInvariant.outerSubstPromise_m98I σ (.of_collapse hσ heq hfix) hinv
      fun η hη y he => hH.2 η hη y (he.trans (hH.1 η hη)))
    (hnff := fun _ => Env.SimInvariant.outerNFSynSubst_m354A σ (.of_collapse hσ heq hfix) hinv)
    (hmbf := fun _ => Env.SimInvariant.outerMbSynSubst_m367B σ (.of_collapse hσ heq hfix) hinv)
  have hb := Env.toBC_substLifetimes σ Ω
  exact ⟨Ω.substLifetimes σ,
    Reorg.single (.collapseLifetimes hσ heq hn hfix hαH hβH rfl rfl), hi,
    ⟨id, Function.injective_id, (Env.toBCWithSymbolicIds_id _).trans hb⟩,
    rename_env_var_frozen (fun γ hγ => hfixed γ (hf hγ)) hvars,
    rename_outFrames_frameTransportOn hinv hfixed
      (hinv.hidden_image_not_frozen_of_collapse hfix hαH)⟩

end BorrowCheck.LLBCA.Call
