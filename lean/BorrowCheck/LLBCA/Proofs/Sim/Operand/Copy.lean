/-
  BorrowCheck.LLBCA.Proofs.Sim.Operand.Copy — Copy typing, canonical-form, and conversion
  infrastructure used by the operand simulation.
-/
import BorrowCheck.LLBCA.Proofs.Sim.TypeInversion
import BorrowCheck.LLBCA.Proofs.Sim.Contracts
import BorrowCheck.LLBCA.Proofs.Sim.Helpers
import BorrowCheck.BC.EvalRvalue

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx Path PathElem PathElems)

/-! ### ToBC / subtyping inversions for shared borrows and loans -/

theorem toBC_shrBorrow_inv {v : Value} {α : Lifetime} {τ_b : BC.Value}
    (h : ToBC v (.shrBorrow α τ_b)) :
    ∃ ℓ P, v = .shrBorrow ℓ P α τ_b := by
  cases h with
  | shrBorrow hv hτ => injection hτ with h1 h2; subst h1; subst h2; exact ⟨_, _, hv⟩
  | lit _ hτ => simp [BC.Literal.Val.toType] at hτ
  | pair _ hτ _ _ => simp at hτ
  | box _ _ hτ => simp at hτ
  | mutLoan _ hτ => simp at hτ
  | mutBorrow _ _ hτ => simp at hτ
  | virtualMutLoan _ hτ => simp at hτ
  | shrLoan _ _ hτ => simp at hτ
  | bot _ hτ => simp at hτ

/-- Inversion of subtyping into a shared-borrow type. Either the subtype is a shared borrow, or a
    loan under a dead lifetime. -/
theorem subtype_shrBorrow_right_inv {Γ : LftCtx} {σ : BC.Value} {β : Lifetime} {τ' : BC.Value}
    (h : BC.Subtype Γ σ (.shrBorrow β τ')) :
    (∃ α τ, σ = .shrBorrow α τ)
    ∨ (∃ α τ, σ = .mutLoan α τ ∧ BC.LftDead Γ α)
    ∨ (∃ α τ, σ = .shrLoan α τ ∧ BC.LftDead Γ α) := by
  cases h with
  | refl he => exact Or.inl ⟨_, _, he⟩
  | shrBorrow hv0 _ _ _ => exact Or.inl ⟨_, _, hv0⟩
  | mutBorrow _ hb _ _ _ => simp at hb
  | mutLoan _ hb _ _ => simp at hb
  | shrLoan _ hb _ _ => simp at hb
  | box _ hb _ => simp at hb
  | pair _ hb _ _ => simp at hb
  | boxBot _ hb _ _ => simp at hb
  | pairBot _ hb _ _ _ => simp at hb
  | litBot _ hb _ => simp at hb
  | mutBorrowBot _ hb _ _ _ => simp at hb
  | shrBorrowBot _ hb _ => simp at hb
  | botBot _ hb _ => simp at hb
  | mutLoanDeadLeft hv0 _ hdead _ => exact Or.inr (Or.inl ⟨_, _, hv0, hdead⟩)
  | shrLoanDeadLeft hv0 _ hdead _ => exact Or.inr (Or.inr ⟨_, _, hv0, hdead⟩)
  | mutLoanRight _ hb _ => simp at hb
  | shrLoanRight _ hb _ => simp at hb

/-- Inversion of subtyping into a shared-loan type. Either the subtype is a shared loan (`refl`
    or `Subtype-SharedLoan`), a value subtyping the loan body (`Subtype-SharedLoan-Right`), or a
    loan under a dead lifetime. -/
theorem subtype_shrLoan_right_inv {Γ : LftCtx} {σ : BC.Value} {β : Lifetime} {τ' : BC.Value}
    (h : BC.Subtype Γ σ (.shrLoan β τ')) :
    (∃ α τ, σ = .shrLoan α τ ∧ BC.Subtype Γ τ τ')
    ∨ (BC.Subtype Γ σ τ')
    ∨ (∃ α τ, σ = .mutLoan α τ ∧ BC.LftDead Γ α)
    ∨ (∃ α τ, σ = .shrLoan α τ ∧ BC.LftDead Γ α) := by
  cases h with
  | refl he => subst he; exact Or.inl ⟨_, _, rfl, BC.Subtype.refl rfl⟩
  | shrLoan hv0 hv1 _ hs => injection hv1 with hβ hτ; subst hβ; subst hτ; exact Or.inl ⟨_, _, hv0, hs⟩
  | shrLoanRight hv0 hv1 hs =>
      subst hv0; injection hv1 with _ hτ; subst hτ; exact Or.inr (Or.inl hs)
  | mutBorrow _ hb _ _ _ => simp at hb
  | shrBorrow _ hb _ _ => simp at hb
  | mutLoan _ hb _ _ => simp at hb
  | box _ hb _ => simp at hb
  | pair _ hb _ _ => simp at hb
  | boxBot _ hb _ _ => simp at hb
  | pairBot _ hb _ _ _ => simp at hb
  | litBot _ hb _ => simp at hb
  | mutBorrowBot _ hb _ _ _ => simp at hb
  | shrBorrowBot _ hb _ => simp at hb
  | botBot _ hb _ => simp at hb
  | mutLoanDeadLeft hv0 _ hdead _ => exact Or.inr (Or.inr (Or.inl ⟨_, _, hv0, hdead⟩))
  | shrLoanDeadLeft hv0 _ hdead _ => exact Or.inr (Or.inr (Or.inr ⟨_, _, hv0, hdead⟩))
  | mutLoanRight _ hb _ => simp at hb

/-- **Canonical forms for shared borrows.** Under the liveness invariant, a value of
    shared-borrow type is a shared borrow. -/
theorem canonical_forms_shrBorrow {Γ : LftCtx} {v : Value} {β : Lifetime} {τ_b : BC.Value}
    (hwf : LftCtxWellFormed Γ) (hal : Value.AllLive Γ v)
    (h : HasType Γ v (.shrBorrow β τ_b)) :
    ∃ ℓ P α τ, v = .shrBorrow ℓ P α τ := by
  obtain ⟨σ, hto, hsub⟩ := h
  rcases subtype_shrBorrow_right_inv hsub with
    ⟨α, τ, hσ⟩ | ⟨α, τ, hml, hdead⟩ | ⟨α, τ, hsl, hdead⟩
  · subst hσ; obtain ⟨ℓ, P, hv⟩ := toBC_shrBorrow_inv hto; exact ⟨_, _, _, _, hv⟩
  · rcases toBC_mutLoan_inv (hml ▸ hto) with ⟨_, hv⟩ | ⟨_, hv⟩
    · subst hv; exact absurd hal.1 (lftDead_not_live hwf hdead)
    · subst hv; exact absurd hal.1 (lftDead_not_live hwf hdead)
  · obtain ⟨_, _, hv, _⟩ := toBC_shrLoan_inv (hsl ▸ hto); subst hv
    exact absurd hal.1 (lftDead_not_live hwf hdead)

/-- Combining two typed components into a typed pair. -/
theorem hasType_pair {Γ : LftCtx} {v₁ v₂ : Value} {τ₁ τ₂ : BC.Value}
    (h₁ : HasType Γ v₁ τ₁) (h₂ : HasType Γ v₂ τ₂) :
    HasType Γ (.pair v₁ v₂) (.pair τ₁ τ₂) := by
  obtain ⟨σ₁, hto1, hs1⟩ := h₁
  obtain ⟨σ₂, hto2, hs2⟩ := h₂
  exact ⟨.pair σ₁ σ₂, ToBC.pair rfl rfl hto1 hto2, BC.Subtype.pair rfl rfl hs1 hs2⟩

/-- **Copy value simulation.** Given a BC copy `Copy τ τ'` and an LLBC^α value `v` of type `τ`,
    there is a copied LLBC^α value `v'` with `Copy v v'` and `HasType v' τ'`.

    Shared-loan-right is handled by recursively copying the same value: the BC copy peels a
    virtual loan layer which is absent from the LLBC^α value. -/
theorem copy_value_sim {Γ : LftCtx} {v : Value} {τ τ' : BC.Value}
    (hwf : LftCtxWellFormed Γ) (hal : Value.AllLive Γ v)
    (hty : HasType Γ v τ) (hcp : BC.Copy τ τ') :
    ∃ v', Copy v v' ∧ HasType Γ v' τ' := by
  induction hcp generalizing v with
  | lit he he' =>
      subst he; subst he'
      obtain ⟨lv, hv, _⟩ := canonical_forms_lit hwf hal hty
      exact ⟨v, Copy.lit hv hv, hv ▸ hty⟩
  | shrBorrow he he' =>
      subst he; subst he'
      obtain ⟨ℓ', P', α', τ', hv⟩ := canonical_forms_shrBorrow hwf hal hty
      exact ⟨v, Copy.shrBorrow hv hv, hty⟩
  | pair he he' hcp1 hcp2 ih1 ih2 =>
      subst he; subst he'
      obtain ⟨v₁, v₂, hv, hty1, hty2, hal1, hal2⟩ := hasType_pair_inv hwf hal hty
      subst hv
      obtain ⟨v₁', hcv1, hty1'⟩ := ih1 hal1 hty1
      obtain ⟨v₂', hcv2, hty2'⟩ := ih2 hal2 hty2
      exact ⟨.pair v₁' v₂', Copy.pair rfl rfl hcv1 hcv2, hasType_pair hty1' hty2'⟩
  | shrLoan he hcp_inner ih =>
      subst he
      obtain ⟨σ, hto, hsub⟩ := hty
      rcases subtype_shrLoan_right_inv hsub with
        ⟨α', τ, hσ, hs⟩ | hresid | ⟨α', τ, hml, hdead⟩ | ⟨α', τ, hsl, hdead⟩
      · -- genuine shared loan: peel and recurse
        subst hσ
        obtain ⟨ℓ', v_inner, hv, hto_inner⟩ := toBC_shrLoan_inv hto
        subst hv
        obtain ⟨v', hcv, hty'⟩ := ih hal.2 ⟨τ, hto_inner, hs⟩
        exact ⟨v', Copy.shrLoan rfl hcv, hty'⟩
      · -- `Subtype-SharedLoan-Right`: value subtypes the loan body but is not a loan
        exact ih hal ⟨σ, hto, hresid⟩
      · rcases toBC_mutLoan_inv (hml ▸ hto) with ⟨_, hv⟩ | ⟨_, hv⟩
        · subst hv; exact absurd hal.1 (lftDead_not_live hwf hdead)
        · subst hv; exact absurd hal.1 (lftDead_not_live hwf hdead)
      · obtain ⟨_, _, hv, _⟩ := toBC_shrLoan_inv (hsl ▸ hto); subst hv
        exact absurd hal.1 (lftDead_not_live hwf hdead)


end BorrowCheck.LLBCA
