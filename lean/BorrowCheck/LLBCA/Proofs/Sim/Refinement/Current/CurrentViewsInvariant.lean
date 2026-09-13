module

public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Current.CurrentViewsEnv
public import BorrowCheck.LLBCA.Proofs.RetargetSharedUnique

@[expose] public section

namespace BorrowCheck.LLBCA

/-- Current refinement preserves global linkage from checked output bindings.
    Cyclic retained values are equal, so their ordinary typing contracts are
    reused unchanged, rather than inferred from compatible BC views. -/
theorem Env.CurrentViews.wellFormed
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Γ_s : BC.LftCtx} {Ω Ω' : Env}
    (hΩ : Env.CurrentViews D Γ_s Ω Ω') (hwf : Env.WellFormed D Δ Γ Ω)
    (hbindings : ∀ p ∈ Ω'.bindings, p.2.WellFormed D Δ Γ ∅ false)
    (hmb : ∀ p ∈ Ω'.bindings, p.2.MutBorrowLinked D Δ Γ Ω)
    (hsb : ∀ p ∈ Ω'.bindings, p.2.SharedBorrowLinked D Δ Γ Ω) :
    Env.WellFormed D Δ Γ Ω' := by
  refine {
    declsWf := hwf.declsWf
    tyVarsWf := hwf.tyVarsWf
    bindingsWf := hbindings
    mlToMb := ?_
    mbToMl := ?_
    cmlToCmb := ?_
    cmbToCml := ?_
    loanUnique := hΩ.loanUnique hwf
    borrowUnique := hΩ.borrowUnique hwf
    sbToSl := ?_ }
  · intro π vis ℓ α₀ α τ_f τs hl
    obtain ⟨old, hl₀, hrel⟩ := hΩ.read_back hl
    have heq := hrel.symm.invert
    rw [heq] at hl₀
    obtain ⟨π_b, β₀, β, τ_p, c, hb, hpair⟩ := hwf.mlToMb hl₀
    obtain ⟨borrow, hb', hborrow⟩ := hΩ.read hb
    obtain ⟨d, rfl, hd⟩ := hborrow.invert
    exact ⟨π_b, β₀, β, τ_p, d, hb', hpair⟩
  · intro π ℓ α₀ α τ_p c hb
    cases hb with
    | base hlook hr =>
        obtain ⟨b, hmem⟩ := Env.mem_bindings_of_lookup hlook
        obtain ⟨π_l, vis, β₀, β, τ_f, τs, hl, hpair⟩ := hmb (b, _) hmem hr
        obtain ⟨loan, hl', hloan⟩ := hΩ.read hl
        have heq := hloan.invert
        subst loan
        exact ⟨π_l, vis, β₀, β, τ_f, τs, hl', hpair⟩
  · intro π vis ℓ α τ_f τs hl
    obtain ⟨old, hl₀, hrel⟩ := hΩ.read_back hl
    have heq := hrel.symm.invert
    rw [heq] at hl₀
    obtain ⟨π_b, β, τ_p, τ_c, c, hb, ht⟩ := hwf.cmlToCmb hl₀
    obtain ⟨borrow, hb', hborrow⟩ := hΩ.read hb
    have heq := hborrow.invert
    subst borrow
    exact ⟨π_b, β, τ_p, τ_c, c, hb', ht⟩
  · intro π ℓ β τ_p τ_c c hb
    obtain ⟨old, hb₀, hrel⟩ := hΩ.read_back hb
    have heq := hrel.symm.invert
    rw [heq] at hb₀
    obtain ⟨π_l, vis, α, τ_f, τs, hl, ht⟩ := hwf.cmbToCml hb₀
    obtain ⟨loan, hl', hloan⟩ := hΩ.read hl
    have heq := hloan.invert
    subst loan
    exact ⟨π_l, vis, α, τ_f, τs, hl', ht⟩
  · intro π ℓ P α₀ τ₀ α τ hb
    cases hb with
    | base hlook hr =>
        obtain ⟨b, hmem⟩ := Env.mem_bindings_of_lookup hlook
        obtain ⟨π_l, π', vis, β, c, out, hl, hle, hp, ht⟩ := hsb (b, _) hmem hr
        obtain ⟨loan, hl', hloan⟩ := hΩ.read hl
        obtain ⟨d, rfl, hd⟩ := hloan.invert
        obtain ⟨out', hp', hout⟩ := hΩ.placeEval hd hp
        obtain ⟨ρ₀, hread₀⟩ :=
          hp.outputEnvRead (hl.append (.shrLoan rfl rfl (.base rfl rfl)))
        obtain ⟨ρ₁, hread₁⟩ :=
          hp'.outputEnvRead (hl'.append (.shrLoan rfl rfl (.base rfl rfl)))
        have hwout₀ := Env.wellFormed_read_at hwf.bindingsWf hread₀
        have hwout₁ := Env.wellFormed_read_at hbindings hread₁
        exact ⟨π_l, π', vis, β, d, out', hl', hle, hp',
          hout.sharedSubtype hwf.declsWf hwout₀ hwout₁ ht⟩

theorem Env.CurrentViews.closedCycles
    {D : BC.DeclCtx} {Γ_s : BC.LftCtx} {Ω Ω' : Env}
    (hΩ : Env.CurrentViews D Γ_s Ω Ω') (hc : Env.ClosedCycles Ω) :
    Env.ClosedCycles Ω' := by
  intro π vis ℓ α τ_f τs hl
  obtain ⟨old, hl₀, hrel⟩ := hΩ.read_back hl
  have heq := hrel.symm.invert
  rw [heq] at hl₀
  obtain ⟨π_b, β, τ_p, τ_c, c, hb, hprefix⟩ := hc hl₀
  obtain ⟨borrow, hb', hborrow⟩ := hΩ.read hb
  have heq := hborrow.invert
  subst borrow
  exact ⟨π_b, β, τ_p, τ_c, c, hb', hprefix⟩

end BorrowCheck.LLBCA

end
