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
    (hhid : Ω'.hidden = Ω.hidden)
    (hbindings : ∀ p ∈ Ω'.bindings, p.2.WellFormed D Δ (Γ.extend Ω'.hidden []) ∅ false)
    (hmb : ∀ p ∈ Ω'.bindings, p.2.MutBorrowLinked D Δ (Γ.extend Ω.hidden []) Ω)
    (hsb : ∀ p ∈ Ω'.bindings, p.2.SharedBorrowLinked D Δ (Γ.extend Ω.hidden []) Ω) :
    Env.WellFormed D Δ Γ Ω' := by
  rw [hhid] at hbindings
  refine {
    declsWf := hwf.declsWf
    tyVarsWf := hwf.tyVarsWf
    bindingsWf := by rw [hhid]; exact hbindings
    mlToMbH := ?_
    mbToMlH := ?_
    cmlToCmbH := ?_
    cmbToCmlH := ?_
    rlToRbH := ?_
    rbToRlH := ?_
    crlToCrbH := ?_
    crbToCrlH := ?_
    loanUnique := hΩ.loanUnique hwf
    borrowUnique := hΩ.borrowUnique hwf
    symbolicAgreement := fun hr hr' => by
      obtain ⟨old, ho, hrel⟩ := hΩ.read_back hr
      obtain ⟨old', ho', hrel'⟩ := hΩ.read_back hr'
      rw [hrel.symm.invert] at ho
      rw [hrel'.symm.invert] at ho'
      exact hwf.symbolicAgreement ho ho'
    symbolicConditionalAgreement := fun hr hr' => by
      obtain ⟨old, ho, hrel⟩ := hΩ.read_back hr
      obtain ⟨old', ho', hrel'⟩ := hΩ.read_back hr'
      rw [hrel.symm.invert] at ho
      rw [hrel'.symm.invert] at ho'
      exact hwf.symbolicConditionalAgreement ho ho'
    conditionalAgreement := fun hr hr' => by
      obtain ⟨old, ho, hrel⟩ := hΩ.read_back hr
      obtain ⟨old', ho', hrel'⟩ := hΩ.read_back hr'
      rw [hrel.symm.invert] at ho
      rw [hrel'.symm.invert] at ho'
      exact hwf.conditionalAgreement ho ho'
    sbToSlH := ?_ }
  · rw [hhid]
    intro π vis ℓ α₀ α τ_f τs hl
    obtain ⟨old, hl₀, hrel⟩ := hΩ.read_back hl
    have heq := hrel.symm.invert
    rw [heq] at hl₀
    obtain ⟨π_b, β₀, β, τ_p_0, τ_p, c, hb, hpair⟩ := hwf.mlToMbH hl₀
    rcases hb with hb | ⟨τ_c, hβ, hb⟩
    · obtain ⟨borrow, hb', hborrow⟩ := hΩ.read hb
      obtain ⟨d, rfl, hd⟩ := hborrow.invert
      exact ⟨π_b, β₀, β, τ_p_0, τ_p, d, .inl hb', hpair⟩
    · obtain ⟨borrow, hb', hborrow⟩ := hΩ.read hb
      have heq := hborrow.invert
      subst borrow
      exact ⟨π_b, β₀, β, τ_p_0, τ_p, c, .inr ⟨τ_c, hβ, hb'⟩, hpair⟩
  · rw [hhid]
    intro π ℓ α₀ α τ_p_0 τ_p c hb
    cases hb with
    | base hlook hr =>
        obtain ⟨b, hmem⟩ := Env.mem_bindings_of_lookup hlook
        obtain ⟨π_l, vis, β₀, β, τ_f, τs, hl, hpair⟩ := hmb (b, _) hmem hr
        obtain ⟨loan, hl', hloan⟩ := hΩ.read hl
        have heq := hloan.invert
        subst loan
        exact ⟨π_l, vis, β₀, β, τ_f, τs, hl', hpair⟩
  · rw [hhid]
    intro π vis ℓ Α_c α τ_f τs hl
    obtain ⟨old, hl₀, hrel⟩ := hΩ.read_back hl
    have heq := hrel.symm.invert
    rw [heq] at hl₀
    obtain ⟨π_b, β, τ_p_0, τ_p, τ_c_0, τ_c, c, hb, ht⟩ := hwf.cmlToCmbH hl₀
    obtain ⟨borrow, hb', hborrow⟩ := hΩ.read hb
    have heq := hborrow.invert
    subst borrow
    exact ⟨π_b, β, τ_p_0, τ_p, τ_c_0, τ_c, c, hb', ht⟩
  · rw [hhid]
    intro π ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c c hb
    obtain ⟨old, hb₀, hrel⟩ := hΩ.read_back hb
    have heq := hrel.symm.invert
    rw [heq] at hb₀
    obtain ⟨π_l, vis, α, τ_f, τs, hl, ht⟩ := hwf.cmbToCmlH hb₀
    obtain ⟨loan, hl', hloan⟩ := hΩ.read hl
    have heq := hloan.invert
    subst loan
    exact ⟨π_l, vis, α, τ_f, τs, hl', ht⟩
  · rw [hhid]
    intro π res vis ℓ a₀ b₀ β α p f ts c hl
    obtain ⟨old, hl₀, hrel⟩ := hΩ.read_back hl
    rw [hrel.symm.invert] at hl₀
    obtain ⟨π_b, res_b, α_b, β_b, p_b, f_b_0, f_b, ts_b, hb, hp, hf⟩ := hwf.rlToRbH hl₀
    obtain ⟨borrow, hb', hborrow⟩ := hΩ.read hb
    rw [hborrow.invert] at hb'
    exact ⟨π_b, res_b, α_b, β_b, p_b, f_b_0, f_b, ts_b, hb', hp, hf⟩
  · rw [hhid]
    intro π res_b ℓ a₀ α b₀ β p f₀ f ts hb
    obtain ⟨old, hb₀, hrel⟩ := hΩ.read_back hb
    rw [hrel.symm.invert] at hb₀
    obtain ⟨π_l, res, vis, α_l, β_l, p_l, f_l, ts_l, c, hl, hp, hf⟩ := hwf.rbToRlH hb₀
    obtain ⟨loan, hl', hloan⟩ := hΩ.read hl
    rw [hloan.invert] at hl'
    exact ⟨π_l, res, vis, α_l, β_l, p_l, f_l, ts_l, c, hl', hp, hf⟩
  · rw [hhid]
    intro π vis ℓ Α_c b₀ β f ts c hl
    obtain ⟨old, hl₀, hrel⟩ := hΩ.read_back hl
    rw [hrel.symm.invert] at hl₀
    obtain ⟨π_b, β_b, f_b_0, f_b, p, ts_b, hb, ht, hf⟩ := hwf.crlToCrbH hl₀
    obtain ⟨borrow, hb', hborrow⟩ := hΩ.read hb
    rw [hborrow.invert] at hb'
    exact ⟨π_b, β_b, f_b_0, f_b, p, ts_b, hb', ht, hf⟩
  · rw [hhid]
    intro π ℓ Α_c b₀ β f₀ f p ts hb
    obtain ⟨old, hb₀, hrel⟩ := hΩ.read_back hb
    rw [hrel.symm.invert] at hb₀
    obtain ⟨π_l, vis, β_l, f_l, ts_l, c, hl, ht, hf⟩ := hwf.crbToCrlH hb₀
    obtain ⟨loan, hl', hloan⟩ := hΩ.read hl
    rw [hloan.invert] at hl'
    exact ⟨π_l, vis, β_l, f_l, ts_l, c, hl', ht, hf⟩
  · rw [hhid]
    intro π ℓ α₀ τ₀ α τ hb
    cases hb with
    | base hlook hr =>
        obtain ⟨b, hmem⟩ := Env.mem_bindings_of_lookup hlook
        obtain ⟨π_l, vis, β, c, hl, hle, ht⟩ := hsb (b, _) hmem hr
        obtain ⟨loan, hl', hloan⟩ := hΩ.read hl
        obtain ⟨d, rfl, hd⟩ := hloan.invert
        have hwout₀ := Env.wellFormed_read_at (hD := hwf.declsWf) hwf.bindingsWf
          (hl.append (.shrLoan rfl rfl (.base rfl rfl)))
        have hwout₁ := Env.wellFormed_read_at (hD := hwf.declsWf) hbindings
          (hl'.append (.shrLoan rfl rfl (.base rfl rfl)))
        exact ⟨π_l, vis, β, d, hl', hle,
          hd.sharedSubtype hwf.declsWf hwout₀ hwout₁ ht⟩

theorem Env.CurrentViews.closedCycles
    {D : BC.DeclCtx} {Γ_s : BC.LftCtx} {Ω Ω' : Env}
    (hΩ : Env.CurrentViews D Γ_s Ω Ω') (hc : Env.ClosedCycles Ω) :
    Env.ClosedCycles Ω' := by
  constructor
  · intro π vis ℓ Α_c α τ_f τs hl
    obtain ⟨old, hl₀, hrel⟩ := hΩ.read_back hl
    rw [hrel.symm.invert] at hl₀
    obtain ⟨π_b, β, τ_p_0, τ_p, τ_c_0, τ_c, c, hb, hprefix⟩ := hc.1 hl₀
    obtain ⟨borrow, hb', hborrow⟩ := hΩ.read hb
    rw [hborrow.invert] at hb'
    exact ⟨π_b, β, τ_p_0, τ_p, τ_c_0, τ_c, c, hb', hprefix⟩
  · intro π ℓ Α_c b₀ β f₀ f p ts hb
    obtain ⟨old, hb₀, hrel⟩ := hΩ.read_back hb
    rw [hrel.symm.invert] at hb₀
    obtain ⟨π_l, vis, β_l, f_l, ts_l, c, hl, hprefix⟩ := hc.2 hb₀
    obtain ⟨loan, hl', hloan⟩ := hΩ.read hl
    rw [hloan.invert] at hl'
    exact ⟨π_l, vis, β_l, f_l, ts_l, c, hl', hprefix⟩

end BorrowCheck.LLBCA

end
