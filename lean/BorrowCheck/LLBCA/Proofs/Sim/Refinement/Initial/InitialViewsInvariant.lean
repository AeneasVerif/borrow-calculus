module

public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Initial.InitialViewsPlace
public import BorrowCheck.LLBCA.Proofs.RetargetSharedUnique
public import BorrowCheck.LLBCA.Proofs.Typing.ForgettableToBC

@[expose] public section

namespace BorrowCheck.LLBCA

theorem InitialViews.loan_eq
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {v w : Value} {ℓ : LoanId}
    (h : InitialViews D Δ Γ S v w) (hl : w.toMutOrCyclicLoan = some ℓ)
    (hleaf : ∀ e, w.childAt e = none) : v = w := by
  unfold InitialViews at h
  split at h
  case h_19 => exact h
  case h_14 | h_17 => have he := hleaf .loan; cases he
  case h_15 | h_16 | h_18 => cases hl
  case h_1 | h_2 | h_3 | h_4 | h_5 | h_6 | h_7 | h_8 | h_9 | h_10 | h_11 | h_12 | h_13 =>
      cases hl

theorem InitialViews.cyclicBorrow_back
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {v w : Value} {ℓ : LoanId} {β : Option Lifetime} {τ_p τ_c : BC.Value}
    (h : InitialViews D Δ Γ S v (.cyclicMutBorrow ℓ β τ_p τ_c w)) :
    ∃ c, v = .cyclicMutBorrow ℓ β τ_p τ_c c ∧ InitialViews D Δ Γ S c w :=
  h.invert_back

theorem InitialViews.hasType
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Α : BC.LftSet} {v w : Value} {τ : BC.Value}
    (h : InitialViews D Δ Γ S v w)
    (ht : HasType D Δ Γ Α v τ) : HasType D Δ Γ Α w τ := by
  simpa only [HasType, h.toBC_eq] using ht

/-- Source-environment checks for each target binding suffice for global
    linkage after initial refinements. Only local target WF is assumed. -/
theorem Env.InitialViews.wellFormed
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {S : SymbolFacts} {Ω Ω' : Env}
    (hΩ : Env.InitialViews D Δ Γ S Ω Ω') (hwf : Env.WellFormed D Δ Γ S Ω)
    (hbindings : ∀ p ∈ Ω'.bindings, p.2.WellFormed D Δ Γ S ∅ false)
    (hmb : ∀ p ∈ Ω'.bindings, p.2.MutBorrowLinked D Δ Γ Ω)
    (hsb : ∀ p ∈ Ω'.bindings, p.2.SharedBorrowLinked D Δ Γ S Ω) :
    Env.WellFormed D Δ Γ S Ω' := by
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
    loanUnique := hΩ.loanUnique hwf
    borrowUnique := hΩ.borrowUnique hwf
    sbToSl := ?_
    symbolicAgreement := fun hr hr' => by
      obtain ⟨old, ho, hrel⟩ := hΩ.read_back hr
      rw [hrel.invert_back] at ho
      obtain ⟨old', ho', hrel'⟩ := hΩ.read_back hr'
      rw [hrel'.invert_back] at ho'
      exact hwf.symbolicAgreement ho ho'
    symbolicConditionalAgreement := fun hr hr' => by
      obtain ⟨old, ho, hrel⟩ := hΩ.read_back hr
      rw [hrel.invert_back] at ho
      obtain ⟨old', ho', hrel'⟩ := hΩ.read_back hr'
      obtain ⟨child, he, hc⟩ := hrel'.invert_back
      rw [he] at ho'
      exact hwf.symbolicConditionalAgreement ho ho'
    conditionalAgreement := fun hr hr' => by
      obtain ⟨old, ho, hrel⟩ := hΩ.read_back hr
      obtain ⟨child, he, hc⟩ := hrel.invert_back
      rw [he] at ho
      obtain ⟨old', ho', hrel'⟩ := hΩ.read_back hr'
      obtain ⟨child', he', hc'⟩ := hrel'.invert_back
      rw [he'] at ho'
      exact hwf.conditionalAgreement ho ho'
    symbolFacts := fun hr => by
      obtain ⟨old, ho, hrel⟩ := hΩ.read_back hr
      rw [hrel.invert_back] at ho
      exact hwf.symbolFacts ho
    guardFacts := fun hr => by
      obtain ⟨old, ho, hrel⟩ := hΩ.read_back hr
      obtain ⟨child, he, hc⟩ := hrel.invert_back
      rw [he] at ho
      exact hwf.guardFacts ho }
  · intro π vis ℓ α₀ α τ_f τs hl
    obtain ⟨old, hl₀, hrel⟩ := hΩ.read_back hl
    have heq := hrel.loan_eq rfl (fun _ => rfl)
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
    have heq := hrel.loan_eq rfl (fun _ => rfl)
    subst old
    obtain ⟨π_b, β, τ_p, τ_c, c, hb, ht⟩ := hwf.cmlToCmb hl₀
    obtain ⟨borrow, hb', hborrow⟩ := hΩ.read hb
    obtain ⟨d, rfl, hd⟩ := hborrow.invert
    exact ⟨π_b, β, τ_p, τ_c, d, hb', hd.hasType ht⟩
  · intro π ℓ β τ_p τ_c c hb
    obtain ⟨old, hb₀, hrel⟩ := hΩ.read_back hb
    obtain ⟨d, rfl, hd⟩ := hrel.cyclicBorrow_back
    obtain ⟨π_l, vis, α, τ_f, τs, hl, ht⟩ := hwf.cmbToCml hb₀
    obtain ⟨loan, hl', hloan⟩ := hΩ.read hl
    have heq := hloan.invert
    subst loan
    exact ⟨π_l, vis, α, τ_f, τs, hl', hd.hasType ht⟩
  · intro π res vis ℓ a₀ b₀ β α p f ts c hl
    obtain ⟨old, hl₀, hrel⟩ := hΩ.read_back hl
    obtain ⟨c₀, rfl, hc⟩ := hrel.invert_back
    obtain ⟨π_b, res_b, α_b, β_b, p_b, f_b, ts_b, hb, hp, hf⟩ := hwf.rlToRb hl₀
    obtain ⟨borrow, hb', hborrow⟩ := hΩ.read hb
    have heq := hborrow.invert
    subst borrow
    exact ⟨π_b, res_b, α_b, β_b, p_b, f_b, ts_b, hb', hp, hf⟩
  · intro π res_b ℓ a₀ α b₀ β p f ts hb
    obtain ⟨old, hb₀, hrel⟩ := hΩ.read_back hb
    have heq : old = .resBorrow res_b ℓ a₀ α p ts b₀ β f := hrel.invert_back
    subst old
    obtain ⟨π_l, res, vis, α_l, β_l, p_l, f_l, ts_l, c, hl, hp, hf⟩ := hwf.rbToRl hb₀
    obtain ⟨loan, hl', hloan⟩ := hΩ.read hl
    obtain ⟨c', rfl, hc⟩ := hloan.invert
    exact ⟨π_l, res, vis, α_l, β_l, p_l, f_l, ts_l, c', hl', hp, hf⟩
  · intro π vis ℓ b₀ β f ts c hl
    obtain ⟨old, hl₀, hrel⟩ := hΩ.read_back hl
    obtain ⟨c₀, rfl, hc⟩ := hrel.invert_back
    obtain ⟨π_b, β_b, f_b, p, ts_b, hb, ht, hf⟩ := hwf.crlToCrb hl₀
    obtain ⟨borrow, hb', hborrow⟩ := hΩ.read hb
    have heq := hborrow.invert
    subst borrow
    exact ⟨π_b, β_b, f_b, p, ts_b, hb', hc.hasType ht, hf⟩
  · intro π ℓ b₀ β f p ts hb
    obtain ⟨old, hb₀, hrel⟩ := hΩ.read_back hb
    have heq : old = .cyclicResBorrow ℓ b₀ β f p ts := hrel.invert_back
    subst old
    obtain ⟨π_l, vis, β_l, f_l, ts_l, c, hl, ht, hf⟩ := hwf.crbToCrl hb₀
    obtain ⟨loan, hl', hloan⟩ := hΩ.read hl
    obtain ⟨c', rfl, hc⟩ := hloan.invert
    exact ⟨π_l, vis, β_l, f_l, ts_l, c', hl', hc.hasType ht, hf⟩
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
          hout.sharedSubtype hwout ht⟩

theorem Env.InitialViews.closedCycles
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    (hΩ : Env.InitialViews D Δ Γ S Ω Ω') (hc : Env.ClosedCycles Ω) :
    Env.ClosedCycles Ω' := by
  constructor
  · intro π vis ℓ α τ_f τs hl
    obtain ⟨old, hl₀, hrel⟩ := hΩ.read_back hl
    have heq := hrel.loan_eq rfl (fun _ => rfl)
    subst old
    obtain ⟨π_b, β, τ_p, τ_c, c, hb, hprefix⟩ := hc.1 hl₀
    obtain ⟨borrow, hb', hborrow⟩ := hΩ.read hb
    obtain ⟨d, rfl, hd⟩ := hborrow.invert
    exact ⟨π_b, β, τ_p, τ_c, d, hb', hprefix⟩
  · intro π ℓ b₀ β f p ts hb
    obtain ⟨old, hb₀, hrel⟩ := hΩ.read_back hb
    have heq : old = .cyclicResBorrow ℓ b₀ β f p ts := hrel.invert_back
    subst old
    obtain ⟨π_l, vis, β_l, f_l, ts_l, c, hl, hprefix⟩ := hc.2 hb₀
    obtain ⟨loan, hl', hloan⟩ := hΩ.read hl
    obtain ⟨c', rfl, hc'⟩ := hloan.invert
    exact ⟨π_l, vis, β_l, f_l, ts_l, c', hl', hprefix⟩

end BorrowCheck.LLBCA

end
