module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Framing.Reorganization.ReorgFraming

@[expose] public section

namespace BorrowCheck.LLBCA.Call

/-- Realize an actual source-body rename, choosing its lifted map and
discharging saved-caller identity from the actual CALL freshness witness. -/
theorem callee_rename_realization
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ Γ Ξ : BC.LftCtx} {Γc : LftCtx}
    {f_d : BC.FunDecl} {σ : BC.Subst} {αs : List Lifetime} {τs : List BC.Value}
    {saved Ω : Env} {Ω_s : BC.Env} {ρ : Lifetime → Lifetime}
    (hσlft : ∀ (i : Nat) α, f_d.lifetimes[i]? = some α → αs[i]? = some (σ.applyLft α))
    (hσty : ∀ (j : Nat) a, f_d.typeVars[j]? = some a → τs[j]? = some (σ.applyTy a))
    (hfallback : ∀ a, a ∉ f_d.typeVars → σ.applyTy a = .var a)
    (hfresh : SubstFresh σ f_d (.ofBC Γ) αs τs saved)
    (hsig : ∀ α ∈ f_d.lifetimes, α ∈ Ξ.frozen)
    (hΓ₀ : Γ₀.frozen ⊆ Γ.live)
    (hΓc : Γc.toBC = liftContext Γ Ξ σ.applyLft)
    (hinv : Env.SimInvariant D Δ Γc [] Ω)
    (himage : Ω.toBC = substEnv σ Ω_s)
    (hvars : ∀ b ∈ Ω.bindings, ∀ {P name w}, Read b.2 P (.var name w) →
      w.Frozen (payloadBase Γ₀ Γc.hidden))
    {Hs : Finset Lifetime} (hsaved : HFrameTransport Hs Γc.hidden saved Ω.outFrames)
    (hinj : Function.Injective ρ) (hfixed : ∀ α ∈ Ξ.frozen, ρ α = α) :
    ReorgFrameResult D Δ Γ₀ Γc Ω
      (liftContext Γ (Ξ.substLifetimes ρ) σ.applyLft)
      (substEnv σ (Ω_s.substLifetimes ρ)) := by
  obtain ⟨ρ', hinj', hcomm, hcaller, hargs, hretained⟩ :=
    exists_renaming_lift_framed hσlft hfresh hinj (fun α ha => hfixed α (hsig α ha))
  have hfixLift : ∀ α ∈ Γc.frozen, ρ' α = α := by
    intro α ha
    change α ∈ Γc.toBC.frozen at ha
    rw [hΓc] at ha
    rcases Finset.mem_union.mp ha with ha | ha
    · exact hcaller α ha
    · obtain ⟨β, hb, rfl⟩ := Finset.mem_image.mp ha
      rw [hcomm β, hfixed β hb]
  have hf₀ : Γ₀.frozen ⊆ Γc.frozen := by
    intro α ha
    change α ∈ Γc.toBC.frozen
    rw [hΓc]
    exact liftContext_caller_frozen Γ Ξ σ.applyLft (hΓ₀ ha)
  have hresult := reorganization_rename_frameTransport hinv hvars hf₀ hinj' hfixLift
    hsaved hretained
  have hcontext := liftContext_substLifetimes Γ Ξ σ.applyLft ρ ρ' hcomm hcaller
  have himages := substEnv_substLifetimes_comm hcomm
    (typeVariables_rename_fixed hσty hfallback hargs) Ω_s
  rw [hΓc, hcontext, himage, himages] at hresult
  exact hresult

/-- Source collapse may identify an off-signature name with a signature
image. Its real lift still fixes every saved caller lifetime and layout. -/
theorem callee_collapse_realization
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ Γ Ξ : BC.LftCtx} {Γc : LftCtx}
    {f_d : BC.FunDecl} {σ : BC.Subst} {αs : List Lifetime} {τs : List BC.Value}
    {saved Ω : Env} {Ω_s : BC.Env} {ρ : Lifetime → Lifetime} {α β : Lifetime}
    (hσlft : ∀ (i : Nat) γ, f_d.lifetimes[i]? = some γ → αs[i]? = some (σ.applyLft γ))
    (hσty : ∀ (j : Nat) a, f_d.typeVars[j]? = some a → τs[j]? = some (σ.applyTy a))
    (hfallback : ∀ a, a ∉ f_d.typeVars → σ.applyTy a = .var a)
    (hfresh : SubstFresh σ f_d (.ofBC Γ) αs τs saved)
    (hsig : ∀ γ ∈ f_d.lifetimes, γ ∈ Ξ.frozen)
    (hΓ₀ : Γ₀.frozen ⊆ Γ.live)
    (hΓc : Γc.toBC = liftContext Γ Ξ σ.applyLft)
    (hinv : Env.SimInvariant D Δ Γc [] Ω)
    (himage : Ω.toBC = substEnv σ Ω_s)
    (hvars : ∀ b ∈ Ω.bindings, ∀ {P name w}, Read b.2 P (.var name w) →
      w.Frozen (payloadBase Γ₀ Γc.hidden))
    {Hs : Finset Lifetime} (hsaved : HFrameTransport Hs Γc.hidden saved Ω.outFrames)
    (hmap : ρ α = β) (heq : BC.LftEq Ξ (some α) (some β))
    (hnot : α ∉ Ξ.frozen) (hfixed : ∀ γ ≠ α, ρ γ = γ) :
    ReorgFrameResult D Δ Γ₀ Γc Ω
      (liftContext Γ (Ξ.substLifetimes ρ) σ.applyLft)
      (substEnv σ (Ω_s.substLifetimes ρ)) := by
  have ha : α ∉ f_d.lifetimes := fun h => hnot (hsig α h)
  let ρ' : Lifetime → Lifetime := fun γ => if γ = σ.applyLft α then σ.applyLft β else γ
  have hcomm : ∀ γ, ρ' (σ.applyLft γ) = σ.applyLft (ρ γ) := by
    intro γ
    by_cases hg : γ = α
    · subst γ
      simp only [ρ', if_pos rfl, hmap]
    · have hne : σ.applyLft γ ≠ σ.applyLft α :=
        fun he => hg (off_signature_subst_unique hσlft hfresh ha he)
      simp only [ρ', if_neg hne, hfixed γ hg]
  have hcaller : ∀ γ ∈ Γ.live, ρ' γ = γ := by
    intro γ hg
    have hne : γ ≠ σ.applyLft α := fun he => (hfresh.2 α ha).1 (he ▸ hg)
    simp only [ρ', if_neg hne]
  have hargs : ∀ τ ∈ τs, ∀ γ ∈ τ.allLifetimes, ρ' γ = γ := by
    intro τ hτ γ hg
    have hne : γ ≠ σ.applyLft α := fun he => (hfresh.2 α ha).2.2.1 τ hτ (he ▸ hg)
    simp only [ρ', if_neg hne]
  have hnot' : σ.applyLft α ∉ Γc.frozen := by
    intro hf
    change σ.applyLft α ∈ Γc.toBC.frozen at hf
    rw [hΓc] at hf
    rcases Finset.mem_union.mp hf with hf | hf
    · exact (hfresh.2 α ha).1 hf
    · obtain ⟨γ, hg, he⟩ := Finset.mem_image.mp hf
      exact hnot ((off_signature_subst_unique hσlft hfresh ha he) ▸ hg)
  have hm := liftContext_source_morphism hσlft hfresh
    (fun γ hg => Ξ.frozenLive (hsig γ hg))
  have hf₀ : Γ₀.frozen ⊆ Γc.frozen := by
    intro γ hγ
    change γ ∈ Γc.toBC.frozen
    rw [hΓc]
    exact liftContext_caller_frozen Γ Ξ σ.applyLft (hΓ₀ hγ)
  have hmap' : ρ' (σ.applyLft α) = σ.applyLft β := by simp only [ρ', if_pos rfl]
  have hfix' : ∀ γ ≠ σ.applyLft α, ρ' γ = γ :=
    fun γ hg => if_neg hg
  have hretained : saved.substLifetimes ρ' = saved := collapse_lift_fixes_caller hfresh ha
  have hresult := reorganization_collapse_frameTransport hinv hvars hf₀ hmap'
    (by rw [hΓc]; exact ⟨hm.le heq.1, hm.le heq.2⟩) hnot' hfix' hsaved hretained
  have hcontext := liftContext_substLifetimes Γ Ξ σ.applyLft ρ ρ' hcomm hcaller
  have himages := substEnv_substLifetimes_comm hcomm
    (typeVariables_rename_fixed hσty hfallback hargs) Ω_s
  rw [hΓc, hcontext, himage, himages] at hresult
  exact hresult

end BorrowCheck.LLBCA.Call
