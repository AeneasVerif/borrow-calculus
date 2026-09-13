module

public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Initial.InitialViewsPlace
public import BorrowCheck.LLBCA.Proofs.RetargetSharedUnique

@[expose] public section

namespace BorrowCheck.LLBCA

theorem InitialViews.loan_eq
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {v w : Value} {ℓ : LoanId}
    (h : InitialViews D Δ Γ v w) (hl : w.toMutOrCyclicLoan = some ℓ) : v = w := by
  unfold InitialViews at h
  split at h
  case h_14 => exact h
  case h_1 | h_2 | h_3 | h_4 | h_5 | h_6 | h_7 | h_8 | h_9 | h_10 | h_11 | h_12 | h_13 =>
      cases hl

theorem InitialViews.cyclicBorrow_back
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {v w : Value} {ℓ : LoanId} {β : Option Lifetime} {τ_p τ_c : BC.Value}
    (h : InitialViews D Δ Γ v (.cyclicMutBorrow ℓ β τ_p τ_c w)) :
    ∃ c, v = .cyclicMutBorrow ℓ β τ_p τ_c c ∧ InitialViews D Δ Γ c w := by
  unfold InitialViews at h
  split at h
  case h_6 =>
      rename_i heq
      cases heq
      obtain ⟨hh, hc⟩ := h
      cases hh
      exact ⟨_, rfl, hc⟩
  case h_14 =>
      cases h
      exact ⟨w, rfl, InitialViews.refl w⟩
  case h_1 | h_2 | h_3 | h_4 | h_5 | h_7 | h_8 | h_9 | h_10 | h_11 | h_12 | h_13 =>
      rename_i heq
      cases heq

theorem InitialViews.hasType
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Γwf : BC.LftCtx}
    {Α Αwf : BC.LftSet} {allowDead : Bool} {v w : Value} {τ : BC.Value}
    (h : InitialViews D Δ Γ v w) (hw : w.WellFormed D Δ Γwf Αwf allowDead)
    (ht : HasType D Δ Γ Α v τ) : HasType D Δ Γ Α w τ := by
  obtain ⟨σ, hto, hs⟩ := ht
  refine ⟨w.toBC, ToBC.total (Value.WellFormed.consIndexed _ hw), ?_⟩
  rw [h.toBC_eq, hto.toBC_eq]
  exact hs

/-- Source-environment checks for each target binding suffice for global
    linkage after initial refinements. Only local target WF is assumed. -/
theorem Env.InitialViews.wellFormed
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    (hΩ : Env.InitialViews D Δ Γ Ω Ω') (hwf : Env.WellFormed D Δ Γ Ω)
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
    have heq := hrel.loan_eq rfl
    subst old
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
    have heq := hrel.loan_eq rfl
    subst old
    obtain ⟨π_b, β, τ_p, τ_c, c, hb, ht⟩ := hwf.cmlToCmb hl₀
    obtain ⟨borrow, hb', hborrow⟩ := hΩ.read hb
    obtain ⟨d, rfl, hd⟩ := hborrow.invert
    have hwb := Env.wellFormed_read_at hbindings hb'
    exact ⟨π_b, β, τ_p, τ_c, d, hb', hd.hasType hwb.2.2.2.1 ht⟩
  · intro π ℓ β τ_p τ_c c hb
    obtain ⟨old, hb₀, hrel⟩ := hΩ.read_back hb
    obtain ⟨d, rfl, hd⟩ := hrel.cyclicBorrow_back
    obtain ⟨π_l, vis, α, τ_f, τs, hl, ht⟩ := hwf.cmbToCml hb₀
    obtain ⟨loan, hl', hloan⟩ := hΩ.read hl
    have heq := hloan.invert
    subst loan
    have hwb := Env.wellFormed_read_at hbindings hb
    exact ⟨π_l, vis, α, τ_f, τs, hl', hd.hasType hwb.2.2.2.1 ht⟩
  · intro π ℓ P α₀ τ₀ α τ hb
    cases hb with
    | base hlook hr =>
        obtain ⟨b, hmem⟩ := Env.mem_bindings_of_lookup hlook
        obtain ⟨π_l, π', vis, β, c, out, hl, hle, hp, ht⟩ := hsb (b, _) hmem hr
        obtain ⟨loan, hl', hloan⟩ := hΩ.read hl
        obtain ⟨d, rfl, hd⟩ := hloan.invert
        obtain ⟨out', hp', hout⟩ := hΩ.placeEval hd hp
        obtain ⟨ρ, hread⟩ :=
          hp'.outputEnvRead (hl'.append (.shrLoan rfl rfl (.base rfl rfl)))
        have hwout := Env.wellFormed_read_at hbindings hread
        exact ⟨π_l, π', vis, β, d, out', hl', hle, hp',
          hout.sharedSubtype hwf.declsWf hwout ht⟩

theorem Env.InitialViews.closedCycles
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    (hΩ : Env.InitialViews D Δ Γ Ω Ω') (hc : Env.ClosedCycles Ω) :
    Env.ClosedCycles Ω' := by
  intro π vis ℓ α τ_f τs hl
  obtain ⟨old, hl₀, hrel⟩ := hΩ.read_back hl
  have heq := hrel.loan_eq rfl
  subst old
  obtain ⟨π_b, β, τ_p, τ_c, c, hb, hprefix⟩ := hc hl₀
  obtain ⟨borrow, hb', hborrow⟩ := hΩ.read hb
  obtain ⟨d, rfl, hd⟩ := hborrow.invert
  exact ⟨π_b, β, τ_p, τ_c, d, hb', hprefix⟩

end BorrowCheck.LLBCA

end
