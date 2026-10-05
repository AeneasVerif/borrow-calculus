module

public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Current.CurrentViewsEnv
public import BorrowCheck.LLBCA.Proofs.RetargetSharedUnique

@[expose] public section

namespace BorrowCheck.LLBCA

/-- Current refinement preserves the justification of the cyclic sets: the cycle
    anchors are kept verbatim, shared loans keep their header, and place
    evaluation follows the refined contents to the same endpoint. -/
theorem Env.CurrentViews.cyclicSetJustified
    {D : BC.DeclCtx} {Γ Γ_s : BC.LftCtx} {Ω Ω' : Env}
    (hΩ : Env.CurrentViews D Γ_s Ω Ω') (h : Env.CyclicSetJustified Γ Ω) :
    Env.CyclicSetJustified Γ Ω' := by
  have hshared : ∀ {π' : Path} {ℓ' : LoanId} {g' : Lifetime} {v' : Value}
      {P : Projs} {g : Lifetime} {w : Value} {π_a : Path},
      EnvRead Ω π' (.shrLoan true ℓ' (some g') v') →
      PlaceEval Γ Ω (π' ++ [PathElem.loan]) v' P (.deref g) w π_a →
      ∃ (v'' : Value) (w' : Value),
        EnvRead Ω' π' (.shrLoan true ℓ' (some g') v'') ∧
        PlaceEval Γ Ω' (π' ++ [PathElem.loan]) v'' P (.deref g) w' π_a := by
    intro π' ℓ' g' v' P g w π_a hl hp
    obtain ⟨loan, hl', hloan⟩ := hΩ.read hl
    obtain ⟨d, rfl, hd⟩ := hloan.invert
    obtain ⟨w', hp', -⟩ := hΩ.placeEval hd hp
    exact ⟨d, w', hl', hp'⟩
  constructor
  · intro π vis ℓ Α_c α τ_f τs g hr hg hlive
    obtain ⟨old, hr₀, hrel⟩ := hΩ.read_back hr
    rw [hrel.symm.invert] at hr₀
    obtain ⟨π', ℓ', g', v', P, w, hl, hle, hlive', hp⟩ := h.1 hr₀ hg hlive
    obtain ⟨v'', w', hl', hp'⟩ := hshared hl hp
    exact ⟨π', ℓ', g', v'', P, w', hl', hle, hlive', hp'⟩
  · intro π ℓ Α_c β₀ β τ_f τ_p τs g hr hg hlive
    obtain ⟨old, hr₀, hrel⟩ := hΩ.read_back hr
    rw [hrel.symm.invert] at hr₀
    obtain ⟨π', ℓ', g', v', P, w, hl, hle, hlive', hp⟩ := h.2 hr₀ hg hlive
    obtain ⟨v'', w', hl', hp'⟩ := hshared hl hp
    exact ⟨π', ℓ', g', v'', P, w', hl', hle, hlive', hp'⟩

/-- Current refinement preserves the completeness of the cyclic sets: it is
    symmetric, so walks and anchors of the refined environment come back to the
    original one. -/
theorem Env.CurrentViews.cyclicSetComplete
    {D : BC.DeclCtx} {Γ Γ_s : BC.LftCtx} {Ω Ω' : Env}
    (hΩ : Env.CurrentViews D Γ_s Ω Ω') (h : Env.CyclicSetComplete Γ Ω) :
    Env.CyclicSetComplete Γ Ω' := by
  have hshared : ∀ {π' : Path} {ℓ' : LoanId} {g' : Lifetime} {v' : Value}
      {P : Projs} {g : Lifetime} {w : Value} {π_a : Path},
      EnvRead Ω' π' (.shrLoan true ℓ' (some g') v') →
      PlaceEval Γ Ω' (π' ++ [PathElem.loan]) v' P (.deref g) w π_a →
      ∃ (v'' : Value) (w' : Value),
        EnvRead Ω π' (.shrLoan true ℓ' (some g') v'') ∧
        PlaceEval Γ Ω (π' ++ [PathElem.loan]) v'' P (.deref g) w' π_a := by
    intro π' ℓ' g' v' P g w π_a hl hp
    obtain ⟨loan, hl', hloan⟩ := hΩ.symm.read hl
    obtain ⟨d, rfl, hd⟩ := hloan.invert
    obtain ⟨w', hp', -⟩ := hΩ.symm.placeEval hd hp
    exact ⟨d, w', hl', hp'⟩
  constructor
  · intro π vis ℓ Α_c α τ_f τs π' ℓ' g g' v' P w hr hl hlive hle hp
    obtain ⟨old, hr₀, hrel⟩ := hΩ.read_back hr
    rw [hrel.symm.invert] at hr₀
    obtain ⟨v'', w', hl', hp'⟩ := hshared hl hp
    exact h.1 hr₀ hl' hlive hle hp'
  · intro π ℓ Α_c β₀ β τ_f τ_p τs π' ℓ' g g' v' P w hr hl hlive hle hp
    obtain ⟨old, hr₀, hrel⟩ := hΩ.read_back hr
    rw [hrel.symm.invert] at hr₀
    obtain ⟨v'', w', hl', hp'⟩ := hshared hl hp
    exact h.2 hr₀ hl' hlive hle hp'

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
    rlToRb := ?_
    rbToRl := ?_
    crlToCrb := ?_
    crbToCrl := ?_
    cyclicSetJustified := hΩ.cyclicSetJustified hwf.cyclicSetJustified'
    cyclicSetComplete := hΩ.cyclicSetComplete hwf.cyclicSetComplete'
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
  · intro π vis ℓ Α_c α τ_f τs hl
    obtain ⟨old, hl₀, hrel⟩ := hΩ.read_back hl
    have heq := hrel.symm.invert
    rw [heq] at hl₀
    obtain ⟨π_b, β, τ_p, τ_c, c, hb, ht⟩ := hwf.cmlToCmb hl₀
    obtain ⟨borrow, hb', hborrow⟩ := hΩ.read hb
    have heq := hborrow.invert
    subst borrow
    exact ⟨π_b, β, τ_p, τ_c, c, hb', ht⟩
  · intro π ℓ Α_c β τ_p τ_c c hb
    obtain ⟨old, hb₀, hrel⟩ := hΩ.read_back hb
    have heq := hrel.symm.invert
    rw [heq] at hb₀
    obtain ⟨π_l, vis, α, τ_f, τs, hl, ht⟩ := hwf.cmbToCml hb₀
    obtain ⟨loan, hl', hloan⟩ := hΩ.read hl
    have heq := hloan.invert
    subst loan
    exact ⟨π_l, vis, α, τ_f, τs, hl', ht⟩
  · intro π res vis ℓ a₀ b₀ β α p f ts c hl
    obtain ⟨old, hl₀, hrel⟩ := hΩ.read_back hl
    rw [hrel.symm.invert] at hl₀
    obtain ⟨π_b, res_b, α_b, β_b, p_b, f_b, ts_b, hb, hp, hf⟩ := hwf.rlToRb hl₀
    obtain ⟨borrow, hb', hborrow⟩ := hΩ.read hb
    rw [hborrow.invert] at hb'
    exact ⟨π_b, res_b, α_b, β_b, p_b, f_b, ts_b, hb', hp, hf⟩
  · intro π res_b ℓ a₀ α b₀ β p f ts hb
    obtain ⟨old, hb₀, hrel⟩ := hΩ.read_back hb
    rw [hrel.symm.invert] at hb₀
    obtain ⟨π_l, res, vis, α_l, β_l, p_l, f_l, ts_l, c, hl, hp, hf⟩ := hwf.rbToRl hb₀
    obtain ⟨loan, hl', hloan⟩ := hΩ.read hl
    rw [hloan.invert] at hl'
    exact ⟨π_l, res, vis, α_l, β_l, p_l, f_l, ts_l, c, hl', hp, hf⟩
  · intro π vis ℓ Α_c b₀ β f ts c hl
    obtain ⟨old, hl₀, hrel⟩ := hΩ.read_back hl
    rw [hrel.symm.invert] at hl₀
    obtain ⟨π_b, β_b, f_b, p, ts_b, hb, ht, hf⟩ := hwf.crlToCrb hl₀
    obtain ⟨borrow, hb', hborrow⟩ := hΩ.read hb
    rw [hborrow.invert] at hb'
    exact ⟨π_b, β_b, f_b, p, ts_b, hb', ht, hf⟩
  · intro π ℓ Α_c b₀ β f p ts hb
    obtain ⟨old, hb₀, hrel⟩ := hΩ.read_back hb
    rw [hrel.symm.invert] at hb₀
    obtain ⟨π_l, vis, β_l, f_l, ts_l, c, hl, ht, hf⟩ := hwf.crbToCrl hb₀
    obtain ⟨loan, hl', hloan⟩ := hΩ.read hl
    rw [hloan.invert] at hl'
    exact ⟨π_l, vis, β_l, f_l, ts_l, c, hl', ht, hf⟩
  · intro π ℓ α₀ τ₀ α τ hb
    cases hb with
    | base hlook hr =>
        obtain ⟨b, hmem⟩ := Env.mem_bindings_of_lookup hlook
        obtain ⟨π_l, vis, β, c, hl, hle, ht⟩ := hsb (b, _) hmem hr
        obtain ⟨loan, hl', hloan⟩ := hΩ.read hl
        obtain ⟨d, rfl, hd⟩ := hloan.invert
        have hwout₀ := Env.wellFormed_read_at hwf.bindingsWf
          (hl.append (.shrLoan rfl rfl (.base rfl rfl)))
        have hwout₁ := Env.wellFormed_read_at hbindings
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
    obtain ⟨π_b, β, τ_p, τ_c, c, hb, hprefix⟩ := hc.1 hl₀
    obtain ⟨borrow, hb', hborrow⟩ := hΩ.read hb
    rw [hborrow.invert] at hb'
    exact ⟨π_b, β, τ_p, τ_c, c, hb', hprefix⟩
  · intro π ℓ Α_c b₀ β f p ts hb
    obtain ⟨old, hb₀, hrel⟩ := hΩ.read_back hb
    rw [hrel.symm.invert] at hb₀
    obtain ⟨π_l, vis, β_l, f_l, ts_l, c, hl, hprefix⟩ := hc.2 hb₀
    obtain ⟨loan, hl', hloan⟩ := hΩ.read hl
    rw [hloan.invert] at hl'
    exact ⟨π_l, vis, β_l, f_l, ts_l, c, hl', hprefix⟩

end BorrowCheck.LLBCA

end
