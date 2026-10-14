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
    {Γ Ξ : BC.LftCtx} {f_d : BC.FunDecl} {σ : BC.Subst}
    {αs : List Lifetime} {τs : List BC.Value} {Ω_r : Env} {Ω : BC.Env} {α : Lifetime}
    (hσ : ∀ (i : Nat) β, f_d.lifetimes[i]? = some β → αs[i]? = some (σ.applyLft β))
    (hfresh : SubstFresh σ f_d Γ αs τs Ω_r)
    (hsig : ∀ β ∈ f_d.lifetimes, BC.LftLive Ξ β) (ha : Ξ.fresh α) :
    BC.DirectReorg D Δ (liftContext Γ Ξ σ.applyLft) (substEnv σ Ω)
      (liftContext Γ (Ξ.addLive α) σ.applyLft) (substEnv σ Ω) := by
  have hf : (liftContext Γ Ξ σ.applyLft).fresh (σ.applyLft α) :=
    fresh_of_not_live (fun hl => ha.1 ((liftContext_source_live_iff hσ hfresh hsig α).mp hl))
  exact .freshLifetime hf (liftContext_addLive Γ Ξ σ.applyLft α) rfl

theorem callee_reorg_addConstraint {D : BC.DeclCtx} {Δ : BC.TyVarCtx}
    {Γ Ξ : BC.LftCtx} {σ : BC.Subst} {Ω : BC.Env} {α β : Lifetime}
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
    {Γ Ξ Ξ' : BC.LftCtx} {f_d : BC.FunDecl} {σ : BC.Subst}
    {αs : List Lifetime} {τs : List BC.Value} {Ω_r : Env} {Ω : BC.Env}
    (hσ : ∀ (i : Nat) α, f_d.lifetimes[i]? = some α → αs[i]? = some (σ.applyLft α))
    (hfresh : SubstFresh σ f_d Γ αs τs Ω_r)
    (hsig : ∀ α ∈ f_d.lifetimes, BC.LftLive Ξ α) (hle : Ξ.Le Ξ') (hge : Ξ'.Le Ξ) :
    BC.DirectReorg D Δ (liftContext Γ Ξ σ.applyLft) (substEnv σ Ω)
      (liftContext Γ Ξ' σ.applyLft) (substEnv σ Ω) :=
  .equiv (liftContext_le hσ hfresh (fun α ha => hle.1 α (hsig α ha)) hle)
    (liftContext_le hσ hfresh hsig hge) rfl

theorem callee_reorg_subtype {D : BC.DeclCtx} {Δ : BC.TyVarCtx}
    {Γ Ξ : BC.LftCtx} {f_d : BC.FunDecl} {σ : BC.Subst}
    {αs : List Lifetime} {τs : List BC.Value} {Ω_r : Env} {Ω Ω' : BC.Env}
    (hD : D.WellFormed)
    (hσlft : ∀ (i : Nat) α, f_d.lifetimes[i]? = some α → αs[i]? = some (σ.applyLft α))
    (hσty : ∀ (j : Nat) a, f_d.typeVars[j]? = some a → τs[j]? = some (σ.applyTy a))
    (hfallback : ∀ a, a ∉ f_d.typeVars → σ.applyTy a = .var a)
    (hfresh : SubstFresh σ f_d Γ αs τs Ω_r)
    (hsig : ∀ α ∈ f_d.lifetimes, BC.LftLive Ξ α)
    (hw : ∀ τ ∈ τs, τ.WellFormed D Δ)
    (hl : ∀ τ ∈ τs, τ.AllValidLifetimes Γ)
    (hf : ∀ j τ, τs[j]? = some τ → f_d.forgetClause j = true →
      BC.Forgettable D Δ Γ ∅ false τ)
    (ha : ∀ p ∈ Ω.bindings, p.2.ArityOk D)
    (h : BC.EnvSubtype D f_d.tyVarCtx Ξ Ω Ω')
    (hvalid : BC.Env.AllValidLifetimes Ξ Ω') :
    BC.DirectReorg D Δ (liftContext Γ Ξ σ.applyLft) (substEnv σ Ω)
      (liftContext Γ Ξ σ.applyLft) (substEnv σ Ω') := by
  refine .subtype rfl ?_ ?_
  · exact envSubtype_subst hD f_d.typeVars.toFinset
      (liftContext_source_morphism hσlft hfresh hsig) (type_variable_forget_support f_d)
      (callee_type_variable_forgettable hD hσty hw hl hf
        (fun _ hc => liftContext_caller_constraint hc))
      (callee_type_variable_wellFormed hσty hw) ha h
  · intro p hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    exact callee_allValid_subst hσty hfallback hl (hvalid q hq)

end BorrowCheck.LLBCA.Call

end
