module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Framing.Reorganization.ReorgFraming

@[expose] public section

namespace BorrowCheck.LLBCA.Call

/-- The base frozen-or-hidden lifetimes are frozen or hidden in the callee context. -/
theorem lift_hiddenFrozen {Γ₀ Γ : LftCtx} {Ξ : BC.LftCtx} {σ : Lifetime → Lifetime}
    (hΓ₀ : Γ₀.frozen ⊆ Γ.live) (hΓ₀h : Γ₀.hidden ⊆ Γ.live) :
    Γ₀.hiddenFrozen.frozen ⊆ (Γ.lift Ξ σ).hiddenFrozen.frozen := by
  intro α ha
  apply LftCtx.lift_caller_hiddenFrozen
  rcases Finset.mem_union.mp ha with ha | ha
  · exact hΓ₀ ha
  · exact hΓ₀h ha

/-- Renaming the callee context by a lift of a source renaming which fixes the caller. -/
theorem lift_substLifetimes {Γ : LftCtx} {Ξ : BC.LftCtx} {σ ρ ρ' : Lifetime → Lifetime}
    (hcomm : ∀ α, ρ' (σ α) = σ (ρ α)) (hfixed : ∀ α ∈ Γ.live, ρ' α = α)
    (hΓh : Γ.hidden ⊆ Γ.live) :
    LftCtx.substLifetimes ρ' (Γ.lift Ξ σ) = Γ.lift (BC.LftCtx.substLifetimes ρ Ξ) σ := by
  have hfix : ∀ s : Finset Lifetime, s ⊆ Γ.live → s.image ρ' = s := by
    intro s hs
    calc
      _ = s.image id := Finset.image_congr (fun α ha => hfixed α (hs ha))
      _ = s := by simp
  have hc : Γ.constraints.image (BC.LftConstraint.substLifetimes ρ') = Γ.constraints := by
    calc
      _ = Γ.constraints.image id := by
        apply Finset.image_congr
        intro c hc
        obtain ⟨α, β⟩ := c
        have hab := Γ.liveValid ⟨α, β⟩ hc
        simp only [BC.LftConstraint.substLifetimes, hfixed α hab.1, hfixed β hab.2, id_eq]
      _ = Γ.constraints := by simp
  have hcc : ∀ c : BC.LftConstraint,
      BC.LftConstraint.substLifetimes ρ' (BC.LftConstraint.substLifetimes σ c) =
        BC.LftConstraint.substLifetimes σ (BC.LftConstraint.substLifetimes ρ c) := by
    intro ⟨α, β⟩
    simp only [BC.LftConstraint.substLifetimes, hcomm]
  have hl := hfix Γ.live subset_rfl
  have hf := hfix Γ.freeze.frozen Γ.freeze.frozenLive
  have hh := hfix Γ.hidden hΓh
  have hb : BC.LftCtx.substLifetimes ρ' (Γ.lift Ξ σ).toLftCtx =
      (Γ.lift (BC.LftCtx.substLifetimes ρ Ξ) σ).toLftCtx := by
    apply BC.LftCtx.ext
    · change (Γ.live ∪ Ξ.live.image σ).image ρ' = Γ.live ∪ (Ξ.live.image ρ).image σ
      simp only [Finset.image_union, hl, Finset.image_image, Function.comp_def, hcomm]
    · change (Γ.freeze.frozen ∪ Ξ.frozen.image σ).image ρ' =
        Γ.freeze.frozen ∪ (Ξ.frozen.image ρ).image σ
      simp only [Finset.image_union, hf, Finset.image_image, Function.comp_def, hcomm]
    · change (Γ.constraints ∪ Ξ.constraints.image (BC.LftConstraint.substLifetimes σ)).image
          (BC.LftConstraint.substLifetimes ρ') =
        Γ.constraints ∪ (Ξ.constraints.image (BC.LftConstraint.substLifetimes ρ)).image
          (BC.LftConstraint.substLifetimes σ)
      simp only [Finset.image_union, hc, Finset.image_image, Function.comp_def, hcc]
  change LftCtx.mk (BC.LftCtx.substLifetimes ρ' (Γ.lift Ξ σ).toLftCtx) (Γ.hidden.image ρ')
      false = _
  rw [hb, hh]
  rfl

/-- Realize an actual source-body rename, choosing its lifted map and
discharging saved-caller identity from the actual CALL freshness witness. -/
theorem callee_rename_realization
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ Γ : LftCtx} {Ξ : BC.LftCtx}
    {f_d : BC.FunDecl} {σ : BC.Subst} {αs : List Lifetime} {τs : List BC.Value}
    {saved Ω : Env} {Ω_s : BC.Env} {ρ : Lifetime → Lifetime}
    (hσlft : ∀ (i : Nat) α, f_d.lifetimes[i]? = some α → αs[i]? = some (σ.applyLft α))
    (hσty : ∀ (j : Nat) a, f_d.typeVars[j]? = some a → τs[j]? = some (σ.applyTy a))
    (hfallback : ∀ a, a ∉ f_d.typeVars → σ.applyTy a = .var a)
    (hfresh : SubstFresh σ f_d Γ αs τs saved)
    (hsig : ∀ α ∈ f_d.lifetimes, α ∈ Ξ.frozen)
    (hΓ₀ : Γ₀.frozen ⊆ Γ.live) (hΓ₀h : Γ₀.hidden ⊆ Γ.live) (hΓh : Γ.hidden ⊆ Γ.live)
    (hinv : Env.SimInvariant D Δ (Γ.lift Ξ σ.applyLft) [] Ω)
    (himage : Ω.toBC = substEnv σ Ω_s)
    (hvars : ∀ b ∈ Ω.bindings, ∀ {P name w}, Read b.2 P (.var name w) → w.Frozen Γ₀)
    (hsaved : FrameTransport saved Ω.outFrames)
    (hinj : Function.Injective ρ) (hfixed : ∀ α ∈ Ξ.frozen, ρ α = α) :
    ReorgFrameResult D Δ Γ₀ (Γ.lift Ξ σ.applyLft) Ω
      (Γ.lift (Ξ.substLifetimes ρ) σ.applyLft)
      (substEnv σ (Ω_s.substLifetimes ρ)) := by
  obtain ⟨ρ', hinj', hcomm, hcaller, hargs, hretained⟩ :=
    exists_renaming_lift_framed hσlft hfresh hinj (fun α ha => hfixed α (hsig α ha))
  have hfixLift : ∀ α ∈ (Γ.lift Ξ σ.applyLft).frozen, ρ' α = α := by
    intro α ha
    rcases Finset.mem_union.mp ha with ha | ha
    · exact hcaller α (Γ.freeze.frozenLive ha)
    · obtain ⟨β, hb, rfl⟩ := Finset.mem_image.mp ha
      rw [hcomm β, hfixed β hb]
  have hf₀ : Γ₀.hiddenFrozen.frozen ⊆ (Γ.lift Ξ σ.applyLft).hiddenFrozen.frozen :=
    lift_hiddenFrozen hΓ₀ hΓ₀h
  have hresult := reorganization_rename_frameTransport hinv hvars hf₀ hinj' hfixLift
    (fun α ha => hcaller α (hΓh ha)) hsaved hretained
  have hcontext := lift_substLifetimes (Ξ := Ξ) hcomm hcaller hΓh
  have himages := substEnv_substLifetimes_comm hcomm
    (typeVariables_rename_fixed hσty hfallback hargs) Ω_s
  rw [hcontext, himage, himages] at hresult
  exact hresult

/-- Source collapse may identify an off-signature name with a signature
image. Its real lift still fixes every saved caller lifetime and layout. -/
theorem callee_collapse_realization
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ Γ : LftCtx} {Ξ : BC.LftCtx}
    {f_d : BC.FunDecl} {σ : BC.Subst} {αs : List Lifetime} {τs : List BC.Value}
    {saved Ω : Env} {Ω_s : BC.Env} {ρ : Lifetime → Lifetime} {α β : Lifetime}
    (hσlft : ∀ (i : Nat) γ, f_d.lifetimes[i]? = some γ → αs[i]? = some (σ.applyLft γ))
    (hσty : ∀ (j : Nat) a, f_d.typeVars[j]? = some a → τs[j]? = some (σ.applyTy a))
    (hfallback : ∀ a, a ∉ f_d.typeVars → σ.applyTy a = .var a)
    (hfresh : SubstFresh σ f_d Γ αs τs saved)
    (hsig : ∀ γ ∈ f_d.lifetimes, γ ∈ Ξ.frozen)
    (hΓ₀ : Γ₀.frozen ⊆ Γ.live) (hΓ₀h : Γ₀.hidden ⊆ Γ.live) (hΓh : Γ.hidden ⊆ Γ.live)
    (hinv : Env.SimInvariant D Δ (Γ.lift Ξ σ.applyLft) [] Ω)
    (himage : Ω.toBC = substEnv σ Ω_s)
    (hvars : ∀ b ∈ Ω.bindings, ∀ {P name w}, Read b.2 P (.var name w) → w.Frozen Γ₀)
    (hsaved : FrameTransport saved Ω.outFrames)
    (hmap : ρ α = β) (heq : BC.LftEq Ξ (some α) (some β))
    (hnot : α ∉ Ξ.frozen) (hfixed : ∀ γ ≠ α, ρ γ = γ) :
    ReorgFrameResult D Δ Γ₀ (Γ.lift Ξ σ.applyLft) Ω
      (Γ.lift (Ξ.substLifetimes ρ) σ.applyLft)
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
  have hnot' : σ.applyLft α ∉ (Γ.lift Ξ σ.applyLft).frozen := by
    intro hf
    rcases Finset.mem_union.mp hf with hf | hf
    · exact (hfresh.2 α ha).1 (Γ.freeze.frozenLive hf)
    · obtain ⟨γ, hg, he⟩ := Finset.mem_image.mp hf
      exact hnot ((off_signature_subst_unique hσlft hfresh ha he) ▸ hg)
  have hm := LftCtx.lift_morphism (liftContext_source_morphism hσlft hfresh
    (fun γ hg => Ξ.frozenLive (hsig γ hg)))
  have hf₀ : Γ₀.hiddenFrozen.frozen ⊆ (Γ.lift Ξ σ.applyLft).hiddenFrozen.frozen :=
    lift_hiddenFrozen hΓ₀ hΓ₀h
  have hmap' : ρ' (σ.applyLft α) = σ.applyLft β := by simp only [ρ', if_pos rfl]
  have hfix' : ∀ γ ≠ σ.applyLft α, ρ' γ = γ :=
    fun γ hg => if_neg hg
  have hretained : saved.substLifetimes ρ' = saved := collapse_lift_fixes_caller hfresh ha
  have hresult := reorganization_collapse_frameTransport hinv hvars hf₀ hmap'
    ⟨hm.le heq.1, hm.le heq.2⟩ hnot' hfix' hsaved hretained
  have hcontext := lift_substLifetimes (Ξ := Ξ) hcomm hcaller hΓh
  have himages := substEnv_substLifetimes_comm hcomm
    (typeVariables_rename_fixed hσty hfallback hargs) Ω_s
  rw [hcontext, himage, himages] at hresult
  exact hresult

end BorrowCheck.LLBCA.Call
