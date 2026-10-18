module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Body.Context.BodyValidity

@[expose] public section

namespace BorrowCheck.LLBCA.Call

private theorem fresh_of_not_live {Γ : BC.LftCtx} {α : Lifetime}
    (h : ¬ BC.LftLive Γ α) : Γ.fresh α := by
  refine ⟨h, fun hf => h (Γ.frozenLive hf), ?_⟩
  intro c hc
  exact ⟨fun he => h (he ▸ (Γ.liveValid c hc).1),
    fun he => h (he ▸ (Γ.liveValid c hc).2)⟩

theorem callee_reorg_fresh {D : BC.DeclCtx} {Δ : BC.TyVarCtx}
    {Γ : LLBCA.LftCtx} {Ξ : BC.LftCtx} {f_d : BC.FunDecl} {σ : BC.Subst}
    {αs : List Lifetime} {τs : List BC.Value} {Ω_r : Env} {Ω : BC.Env} {α : Lifetime}
    (hσ : ∀ (i : Nat) β, f_d.lifetimes[i]? = some β → αs[i]? = some (σ.applyLft β))
    (hfresh : SubstFresh σ f_d Γ αs τs Ω_r)
    (hsig : ∀ β ∈ f_d.lifetimes, BC.LftLive Ξ β) (ha : Ξ.fresh α) :
    BC.DirectReorg D Δ (liftContext Γ Ξ σ.applyLft) (substEnv σ Ω)
      (liftContext Γ (Ξ.addLive α) σ.applyLft) (substEnv σ Ω) := by
  have hf : (liftContext Γ Ξ σ.applyLft).fresh (σ.applyLft α) :=
    fresh_of_not_live (fun hl => ha.1 ((liftContext_source_live_iff hσ hfresh hsig α).mp hl))
  exact .freshLifetime hf (congrArg LftCtx.toLftCtx (liftContext_addLive Γ Ξ σ.applyLft α)) rfl

theorem callee_reorg_addConstraint {D : BC.DeclCtx} {Δ : BC.TyVarCtx}
    {Γ : LLBCA.LftCtx} {Ξ : BC.LftCtx} {σ : BC.Subst} {Ω : BC.Env} {α β : Lifetime}
    (ha : BC.LftLive Ξ α) (hb : BC.LftLive Ξ β) :
    BC.DirectReorg D Δ (liftContext Γ Ξ σ.applyLft) (substEnv σ Ω)
      (liftContext Γ (Ξ.addConstraint ⟨α, β⟩ ha hb) σ.applyLft) (substEnv σ Ω) := by
  have ha' : BC.LftLive (liftContext Γ Ξ σ.applyLft) (σ.applyLft α) :=
    (liftContext_live _ _ _ _).mpr (Or.inr ⟨α, ha, rfl⟩)
  have hb' : BC.LftLive (liftContext Γ Ξ σ.applyLft) (σ.applyLft β) :=
    (liftContext_live _ _ _ _).mpr (Or.inr ⟨β, hb, rfl⟩)
  refine .addConstraint ha' hb' ?_ rfl
  apply BC.LftCtx.ext
  · rfl
  · rfl
  · simp [liftContext, BC.LftCtx.substLifetimes, BC.LftCtx.addConstraint,
      BC.LftConstraint.substLifetimes]

theorem callee_reorg_equiv {D : BC.DeclCtx} {Δ : BC.TyVarCtx}
    {Γ : LLBCA.LftCtx} {Ξ Ξ' : BC.LftCtx} {f_d : BC.FunDecl} {σ : BC.Subst}
    {αs : List Lifetime} {τs : List BC.Value} {Ω_r : Env} {Ω : BC.Env}
    (hσ : ∀ (i : Nat) α, f_d.lifetimes[i]? = some α → αs[i]? = some (σ.applyLft α))
    (hfresh : SubstFresh σ f_d Γ αs τs Ω_r)
    (hsig : ∀ α ∈ f_d.lifetimes, BC.LftLive Ξ α) (hle : Ξ.Le Ξ') (hge : Ξ'.Le Ξ) :
    BC.DirectReorg D Δ (liftContext Γ Ξ σ.applyLft) (substEnv σ Ω)
      (liftContext Γ Ξ' σ.applyLft) (substEnv σ Ω) :=
  .equiv (liftContext_le hσ hfresh (fun α ha => hle.1 α (hsig α ha)) hle).1
    (liftContext_le hσ hfresh hsig hge).1 rfl

end BorrowCheck.LLBCA.Call

end
