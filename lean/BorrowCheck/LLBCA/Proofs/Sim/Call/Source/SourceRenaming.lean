module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Framing.Reorganization.ReorgFraming

@[expose] public section

namespace BorrowCheck.LLBCA.Call

/-- TODO(selfref): P3/P7, cross-frame (parked with `reveal_selfref` and the B-fold sites,
    after the closable sorries; `reports/dbsl-design.md` § 2.7–2.8 and Addendum 2). The lifted
    renaming of a source-body Reorg-SubstLifetimes or Reorg-CollapseLifetimes must fix the hidden
    lifetimes of the callee environment, so that the outer frames stay frozen up to `hidden(Ω)`,
    and the lifetimes `X` that a lifted Reorg-CollapseLifetimes collapses, or that a lifted
    Reorg-FreshLifetime adds, must not be hidden (`Env.SimInvariant.addLive`). False as stated
    for an arbitrary renaming: the simulation must first move the hidden names out of the
    renaming's support and out of `X` (`reports/bc3-llbca-design.md` § 4), as
    `reorganization_renameHiddenAway_sim` does at the top level. The blocker is a hidden name of
    the current frame that also occurs in a caller frame, at a BC-invisible position (a
    `⊥(some …)` content, an anonymous leftover, a pinned view): moving it renames that
    occurrence too, while `FrameTransport` requires the caller frames unchanged (same BC views,
    same validity, same hidden lists). Closing it needs the cross-frame framing exception for
    BC-invisible positions (`reports/dbsl-design.md` § 2.7), not a local argument. -/
private theorem renaming_fixesHidden_selfref {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} {ρ : Lifetime → Lifetime} (_hinv : Env.SimInvariant D Δ Γ [] Ω)
    (X : Finset Lifetime) :
    (∀ α ∈ Ω.hidden, ρ α = α) ∧ ∀ x ∈ X, x ∉ Ω.hidden := by
  sorry

/-- Realize an actual source-body rename, choosing its lifted map and
discharging saved-caller identity from the actual CALL freshness witness. -/
theorem callee_rename_realization
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ Γ Ξ : BC.LftCtx}
    {f_d : BC.FunDecl} {σ : BC.Subst} {αs : List Lifetime} {τs : List BC.Value}
    {saved Ω : Env} {Ω_s : BC.Env} {ρ : Lifetime → Lifetime}
    (hσlft : ∀ (i : Nat) α, f_d.lifetimes[i]? = some α → αs[i]? = some (σ.applyLft α))
    (hσty : ∀ (j : Nat) a, f_d.typeVars[j]? = some a → τs[j]? = some (σ.applyTy a))
    (hfallback : ∀ a, a ∉ f_d.typeVars → σ.applyTy a = .var a)
    (hfresh : SubstFresh σ f_d Γ αs τs saved)
    (hsig : ∀ α ∈ f_d.lifetimes, α ∈ Ξ.frozen)
    (hΓ₀ : Γ₀.frozen ⊆ Γ.live)
    (hinv : Env.SimInvariant D Δ (liftContext Γ Ξ σ.applyLft) [] Ω)
    (himage : Ω.toBC = substEnv σ Ω_s)
    (hvars : ∀ b ∈ Ω.bindings, ∀ {P name w}, Read b.2 P (.var name w) → w.Frozen Γ₀)
    (hsaved : FrameTransport saved Ω.outFrames)
    (hinj : Function.Injective ρ) (hfixed : ∀ α ∈ Ξ.frozen, ρ α = α) :
    ReorgFrameResult D Δ Γ₀ (liftContext Γ Ξ σ.applyLft) Ω
      (liftContext Γ (Ξ.substLifetimes ρ) σ.applyLft)
      (substEnv σ (Ω_s.substLifetimes ρ)) := by
  obtain ⟨ρ', hinj', hcomm, hcaller, hargs, hretained⟩ :=
    exists_renaming_lift_framed hσlft hfresh hinj (fun α ha => hfixed α (hsig α ha))
  have hfixLift : ∀ α ∈ (liftContext Γ Ξ σ.applyLft).frozen, ρ' α = α := by
    intro α ha
    rcases Finset.mem_union.mp ha with ha | ha
    · exact hcaller α ha
    · obtain ⟨β, hb, rfl⟩ := Finset.mem_image.mp ha
      rw [hcomm β, hfixed β hb]
  have hf₀ : Γ₀.frozen ⊆ (liftContext Γ Ξ σ.applyLft).frozen :=
    fun α ha => liftContext_caller_frozen Γ Ξ σ.applyLft (hΓ₀ ha)
  have hresult := reorganization_rename_frameTransport hinv hvars hf₀ hinj' hfixLift
    (renaming_fixesHidden_selfref hinv ∅).1 hsaved hretained
  have hcontext := liftContext_substLifetimes Γ Ξ σ.applyLft ρ ρ' hcomm hcaller
  have himages := substEnv_substLifetimes_comm hcomm
    (typeVariables_rename_fixed hσty hfallback hargs) Ω_s
  rw [hcontext, himage, himages] at hresult
  exact hresult

/-- Source collapse may identify an off-signature name with a signature
image. Its real lift still fixes every saved caller lifetime and layout. -/
theorem callee_collapse_realization
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ Γ Ξ : BC.LftCtx}
    {f_d : BC.FunDecl} {σ : BC.Subst} {αs : List Lifetime} {τs : List BC.Value}
    {saved Ω : Env} {Ω_s : BC.Env} {ρ : Lifetime → Lifetime} {α β : Lifetime}
    (hσlft : ∀ (i : Nat) γ, f_d.lifetimes[i]? = some γ → αs[i]? = some (σ.applyLft γ))
    (hσty : ∀ (j : Nat) a, f_d.typeVars[j]? = some a → τs[j]? = some (σ.applyTy a))
    (hfallback : ∀ a, a ∉ f_d.typeVars → σ.applyTy a = .var a)
    (hfresh : SubstFresh σ f_d Γ αs τs saved)
    (hsig : ∀ γ ∈ f_d.lifetimes, γ ∈ Ξ.frozen)
    (hΓ₀ : Γ₀.frozen ⊆ Γ.live)
    (hinv : Env.SimInvariant D Δ (liftContext Γ Ξ σ.applyLft) [] Ω)
    (himage : Ω.toBC = substEnv σ Ω_s)
    (hvars : ∀ b ∈ Ω.bindings, ∀ {P name w}, Read b.2 P (.var name w) → w.Frozen Γ₀)
    (hsaved : FrameTransport saved Ω.outFrames)
    (hmap : ρ α = β) (heq : BC.LftEq Ξ (some α) (some β))
    (hnot : α ∉ Ξ.frozen) (hfixed : ∀ γ ≠ α, ρ γ = γ) :
    ReorgFrameResult D Δ Γ₀ (liftContext Γ Ξ σ.applyLft) Ω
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
  have hnot' : σ.applyLft α ∉ (liftContext Γ Ξ σ.applyLft).frozen := by
    intro hf
    rcases Finset.mem_union.mp hf with hf | hf
    · exact (hfresh.2 α ha).1 hf
    · obtain ⟨γ, hg, he⟩ := Finset.mem_image.mp hf
      exact hnot ((off_signature_subst_unique hσlft hfresh ha he) ▸ hg)
  have hm := liftContext_source_morphism hσlft hfresh
    (fun γ hg => Ξ.frozenLive (hsig γ hg))
  have hf₀ : Γ₀.frozen ⊆ (liftContext Γ Ξ σ.applyLft).frozen :=
    fun γ hγ => liftContext_caller_frozen Γ Ξ σ.applyLft (hΓ₀ hγ)
  have hmap' : ρ' (σ.applyLft α) = σ.applyLft β := by simp only [ρ', if_pos rfl]
  have hfix' : ∀ γ ≠ σ.applyLft α, ρ' γ = γ :=
    fun γ hg => if_neg hg
  have hretained : saved.substLifetimes ρ' = saved := collapse_lift_fixes_caller hfresh ha
  have hH := (renaming_fixesHidden_selfref (ρ := ρ') hinv {σ.applyLft α, σ.applyLft β}).2
  have hresult := reorganization_collapse_frameTransport hinv hvars hf₀ hmap'
    ⟨hm.le heq.1, hm.le heq.2⟩ hnot' hfix' (hH _ (by simp)) (hH _ (by simp)) hsaved hretained
  have hcontext := liftContext_substLifetimes Γ Ξ σ.applyLft ρ ρ' hcomm hcaller
  have himages := substEnv_substLifetimes_comm hcomm
    (typeVariables_rename_fixed hσty hfallback hargs) Ω_s
  rw [hcontext, himage, himages] at hresult
  exact hresult

end BorrowCheck.LLBCA.Call
