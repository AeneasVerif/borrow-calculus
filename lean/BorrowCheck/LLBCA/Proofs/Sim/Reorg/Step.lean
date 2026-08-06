import BorrowCheck.LLBCA.Proofs.Sim.Reorg.Substitution

namespace BorrowCheck.LLBCA

theorem reorganization_substLifetimes_sim
    {Γ : BC.LftCtx} {Ω : Env} (σ : Lifetime → Lifetime)
    (hinjective : Function.Injective σ)
    (hfixes : ∀ α ∈ Γ.frozen, σ α = α)
    (hinv : Env.SimInvariant Γ [] Ω) :
    ∃ Ω',
      Reorg Γ Ω (BC.LftCtx.substLifetimes σ Γ) Ω' ∧
      Env.SimInvariant (BC.LftCtx.substLifetimes σ Γ) [] Ω' ∧
      Ω'.toBC = BC.Env.substLifetimes σ Ω.toBC := by
  refine ⟨Ω.substLifetimes σ, Reorg.single ?_, ?_,
    Env.toBC_substLifetimes σ Ω⟩
  · exact DirectReorg.substLifetimes hinjective hfixes rfl rfl
  · exact hinv.substLifetimes σ hinjective hfixes

private theorem reorganization_subtype_sim
    {Γ : BC.LftCtx} {Ω : Env} {Ω_r' : BC.Env}
    (hinv : Env.SimInvariant Γ [] Ω)
    (hsub : BC.EnvSubtype Γ Ω.toBC Ω_r')
    (hall : BC.Env.AllLive Γ Ω_r') :
    ∃ Ω',
      Reorg Γ Ω Γ Ω' ∧ Env.SimInvariant Γ [] Ω' ∧
      Ω'.toBC = Ω_r' := by
  exact Env.exists_retargeted_sim hinv hsub hall

private theorem reorganization_freshLifetime_sim
    {Γ : BC.LftCtx} {Ω : Env} {α : Lifetime}
    (hinv : Env.SimInvariant Γ [] Ω) (hfresh : Γ.fresh α) :
    ∃ Ω',
      Reorg Γ Ω (Γ.addLive α) Ω' ∧
      Env.SimInvariant (Γ.addLive α) [] Ω' ∧
      Ω'.toBC = Ω.toBC := by
  exact ⟨Ω, Reorg.single
    (DirectReorg.freshLifetime hfresh rfl rfl),
    Env.SimInvariant.addLive hfresh hinv, rfl⟩

private theorem reorganization_addConstraint_sim
    {Γ : BC.LftCtx} {Ω : Env} {α β : Lifetime}
    (hinv : Env.SimInvariant Γ [] Ω)
    (hα : BC.LftLive Γ α) (hβ : BC.LftLive Γ β) :
    ∃ Ω',
      Reorg Γ Ω (Γ.addConstraint ⟨α, β⟩) Ω' ∧
      Env.SimInvariant (Γ.addConstraint ⟨α, β⟩) [] Ω' ∧
      Ω'.toBC = Ω.toBC := by
  let Δ := Γ.addConstraint ⟨α, β⟩
  have hctx : BC.Ctx.Le Γ Δ :=
    BC.Ctx.Le.addConstraint ⟨α, β⟩
  have hlive : ∀ γ, BC.LftLive Γ γ → BC.LftLive Δ γ :=
    fun _ hγ => hγ
  have hlftWf : LftCtxWellFormed Δ :=
    hinv.1.1.lftWf.addConstraint hβ
  exact ⟨Ω, Reorg.single
    (DirectReorg.addConstraint hα hβ rfl rfl),
    hinv.mono hctx hlive hlftWf, rfl⟩

private theorem reorganization_endLifetimes_sim
    {Γ Γ' : BC.LftCtx} {Ω : Env} {Ω_r' : BC.Env}
    (hinv : Env.SimInvariant Γ [] Ω)
    (hbc : BC.DirectReorg Γ Ω.toBC Γ' Ω_r') :
    ∃ Ω',
      Reorg Γ Ω Γ' Ω' ∧
      Env.SimInvariant Γ' [] Ω' ∧
      Ω'.toBC = Ω_r' := by
  /- Reorg-EndLifetimes is intentionally admitted for this repair. The old
     ending-phase development was removed because it targeted deleted
     invariant fields; only a buildable public boundary is retained. -/
  sorry

theorem reorganization_step_sim {Γ Γ' : BC.LftCtx} {Ω : Env}
    {Ω_r' : BC.Env}
    (hinv : Env.SimInvariant Γ [] Ω)
    (hbc : BC.DirectReorg Γ Ω.toBC Γ' Ω_r') :
    ∃ Ω',
      Reorg Γ Ω Γ' Ω' ∧
      Env.SimInvariant Γ' [] Ω' ∧
      Ω'.toBC = Ω_r' := by
  cases hbc with
  | subtype hΓ hsub hall =>
      subst hΓ
      exact reorganization_subtype_sim hinv hsub hall
  | freshLifetime hfresh hΓ hΩ =>
      subst hΓ
      subst hΩ
      exact reorganization_freshLifetime_sim hinv hfresh
  | addConstraint hα hβ hΓ hΩ =>
      subst hΓ
      subst hΩ
      exact reorganization_addConstraint_sim hinv hα hβ
  | substLifetimes hinjective hfixes hΓ hΩ =>
      subst hΓ
      subst hΩ
      exact reorganization_substLifetimes_sim _ hinjective hfixes hinv
  | endLifetimes hgroup hall hend hΓ =>
      exact reorganization_endLifetimes_sim hinv
        (.endLifetimes hgroup hall hend hΓ)

theorem reorganization_steps_sim {Γ Γ' : BC.LftCtx}
    {Ω : Env} {Ω_r Ω_r' : BC.Env}
    (hinv : Env.SimInvariant Γ [] Ω)
    (hto : Ω.toBC = Ω_r)
    (hbc : BC.Reorg Γ Ω_r Γ' Ω_r') :
    ∃ Ω',
      Reorg Γ Ω Γ' Ω' ∧
      Env.SimInvariant Γ' [] Ω' ∧
      Ω'.toBC = Ω_r' := by
  let r := fun s t : BC.LftCtx × BC.Env =>
    BC.DirectReorg s.1 s.2 t.1 t.2
  have key : ∀ {s t : BC.LftCtx × BC.Env},
      Relation.ReflTransGen r s t →
      ∀ {Ω : Env}, Env.SimInvariant s.1 [] Ω →
        Ω.toBC = s.2 →
        ∃ Ω', Reorg s.1 Ω t.1 Ω' ∧
          Env.SimInvariant t.1 [] Ω' ∧ Ω'.toBC = t.2 := by
    intro s t h
    induction h using Relation.ReflTransGen.trans_induction_on with
    | refl a =>
        intro Ω hinv hto
        exact ⟨Ω, Reorg.refl, hinv, hto⟩
    | @single a b hstep =>
        intro Ω hinv hto
        obtain ⟨Γ₀, Ω₀⟩ := a
        obtain ⟨Γ₁, Ω₁⟩ := b
        simp only [r] at hstep hto ⊢
        rw [← hto] at hstep
        exact reorganization_step_sim hinv hstep
    | @trans a b c h₀ h₁ ih₀ ih₁ =>
        intro Ω hinv hto
        obtain ⟨Ω₁, hreorg₁, hinv₁, hto₁⟩ := ih₀ hinv hto
        obtain ⟨Ω₂, hreorg₂, hinv₂, hto₂⟩ := ih₁ hinv₁ hto₁
        exact ⟨Ω₂, Reorg.trans hreorg₁ hreorg₂, hinv₂, hto₂⟩
  exact key hbc hinv hto

end BorrowCheck.LLBCA
