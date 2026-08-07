import BorrowCheck.LLBCA.Proofs.Sim.Contracts
import BorrowCheck.LLBCA.Proofs.Sim.Helpers
import BorrowCheck.BC.EvalRvalue

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx LftLive LftDead)

theorem subtype_box_right_inv {Γ : LftCtx} {σ τ : BC.Value}
    (h : BC.Subtype Γ σ (.box τ)) :
    (∃ σ', σ = .box σ' ∧ BC.Subtype Γ σ' τ) ∨
    (∃ α τ0, σ = .mutLoan α τ0 ∧ LftDead Γ α) ∨
    (∃ α τ0, σ = .shrLoan α τ0 ∧ LftDead Γ α) := by
  cases h with
  | refl he =>
      exact Or.inl ⟨τ, he, .refl rfl⟩
  | box hv0 hv1 hs =>
      injection hv1 with hτ
      subst hτ
      exact Or.inl ⟨_, hv0, hs⟩
  | mutLoanDeadLeft hv0 _ hdead _ =>
      exact Or.inr (Or.inl ⟨_, _, hv0, hdead⟩)
  | shrLoanDeadLeft hv0 _ hdead _ =>
      exact Or.inr (Or.inr ⟨_, _, hv0, hdead⟩)
  | mutBorrow _ hb _ _ _ => simp at hb
  | shrBorrow _ hb _ _ => simp at hb
  | mutLoan _ hb _ _ => simp at hb
  | shrLoan _ hb _ _ => simp at hb
  | pair _ hb _ _ => simp at hb
  | bot _ hb _ _ => simp at hb
  | mutBorrowDeadRight he _ _ _ _ => cases he
  | shrBorrowDeadRight he _ _ _ => cases he
  | mutLoanRight _ hb _ _ => simp at hb
  | mutLoanSame _ hb _ => simp at hb
  | shrLoanRight _ hb _ => simp at hb

theorem subtype_pair_right_inv {Γ : LftCtx} {σ τ₁ τ₂ : BC.Value}
    (h : BC.Subtype Γ σ (.pair τ₁ τ₂)) :
    (∃ σ₁ σ₂, σ = .pair σ₁ σ₂ ∧
      BC.Subtype Γ σ₁ τ₁ ∧ BC.Subtype Γ σ₂ τ₂) ∨
    (∃ α τ0, σ = .mutLoan α τ0 ∧ LftDead Γ α) ∨
    (∃ α τ0, σ = .shrLoan α τ0 ∧ LftDead Γ α) := by
  cases h with
  | refl he =>
      exact Or.inl ⟨τ₁, τ₂, he, .refl rfl, .refl rfl⟩
  | pair hv0 hv1 hs1 hs2 =>
      injection hv1 with h1 h2
      subst h1
      subst h2
      exact Or.inl ⟨_, _, hv0, hs1, hs2⟩
  | mutLoanDeadLeft hv0 _ hdead _ =>
      exact Or.inr (Or.inl ⟨_, _, hv0, hdead⟩)
  | shrLoanDeadLeft hv0 _ hdead _ =>
      exact Or.inr (Or.inr ⟨_, _, hv0, hdead⟩)
  | mutBorrow _ hb _ _ _ => simp at hb
  | shrBorrow _ hb _ _ => simp at hb
  | mutLoan _ hb _ _ => simp at hb
  | shrLoan _ hb _ _ => simp at hb
  | box _ hb _ => simp at hb
  | bot _ hb _ _ => simp at hb
  | mutBorrowDeadRight he _ _ _ _ => cases he
  | shrBorrowDeadRight he _ _ _ => cases he
  | mutLoanRight _ hb _ _ => simp at hb
  | mutLoanSame _ hb _ => simp at hb
  | shrLoanRight _ hb _ => simp at hb

theorem subtype_mutBorrow_right_inv {Γ : LftCtx} {σ : BC.Value}
    {α : Option Lifetime} {τ_p τ_c : BC.Value}
    (h : BC.Subtype Γ σ (.mutBorrow α τ_p τ_c)) :
    (∃ β σ_p σ_c, σ = .mutBorrow β σ_p σ_c ∧
      BC.Subtype Γ σ_c τ_c) ∨
    (∃ γ τ0, σ = .mutLoan γ τ0 ∧ LftDead Γ γ) ∨
    (∃ γ τ0, σ = .shrLoan γ τ0 ∧ LftDead Γ γ) ∨
    (BC.Forgettable Γ none false σ ∧ LftDead Γ α ∧
      BC.Compat σ (.mutBorrow α τ_p τ_c)) := by
  cases h with
  | refl he =>
      exact Or.inl ⟨α, τ_p, τ_c, he, .refl rfl⟩
  | mutBorrow hv0 hv1 _ _ hsc =>
      injection hv1 with _ _ h3
      subst h3
      exact Or.inl ⟨_, _, _, hv0, hsc⟩
  | mutLoanDeadLeft hv0 _ hdead _ =>
      exact Or.inr (Or.inl ⟨_, _, hv0, hdead⟩)
  | shrLoanDeadLeft hv0 _ hdead _ =>
      exact Or.inr (Or.inr (Or.inl ⟨_, _, hv0, hdead⟩))
  | mutBorrowDeadRight he hdead hforget _ hc =>
      injection he with hα hτp hτc
      subst hα
      subst hτp
      subst hτc
      exact Or.inr (Or.inr (Or.inr ⟨hforget, hdead, hc⟩))
  | shrBorrow _ hb _ _ => simp at hb
  | mutLoan _ hb _ _ => simp at hb
  | shrLoan _ hb _ _ => simp at hb
  | box _ hb _ => simp at hb
  | pair _ hb _ _ => simp at hb
  | bot _ hb _ _ => simp at hb
  | shrBorrowDeadRight he _ _ _ => cases he
  | mutLoanRight _ hb _ _ => simp at hb
  | mutLoanSame _ hb _ => simp at hb
  | shrLoanRight _ hb _ => simp at hb

theorem toBC_box_inv {v : Value} {τ : BC.Value}
    (h : ToBC v (.box τ)) :
    ∃ v', v = .box v' ∧ ToBC v' τ := by
  cases h with
  | box hv hc hτ =>
      injection hτ with hτ'
      subst hτ'
      exact ⟨_, hv, hc⟩
  | lit _ hτ => simp [BC.Literal.Val.toType] at hτ
  | pair _ hτ _ _ => simp at hτ
  | mutLoan _ hτ => simp at hτ
  | mutBorrow _ _ hτ => simp at hτ
  | deadMutBorrow _ hτ => simp at hτ
  | virtualMutLoan _ hτ => simp at hτ
  | fakeMutLoan _ _ hτ => simp at hτ
  | shrLoan _ _ hτ => simp at hτ
  | shrBorrow _ hτ => simp at hτ
  | deadShrBorrow _ hτ => simp at hτ
  | bot _ hτ => simp at hτ

theorem toBC_pair_inv {v : Value} {τ₁ τ₂ : BC.Value}
    (h : ToBC v (.pair τ₁ τ₂)) :
    ∃ v₁ v₂, v = .pair v₁ v₂ ∧ ToBC v₁ τ₁ ∧ ToBC v₂ τ₂ := by
  cases h with
  | pair hv hτ hc1 hc2 =>
      injection hτ with h1 h2
      subst h1
      subst h2
      exact ⟨_, _, hv, hc1, hc2⟩
  | lit _ hτ => simp [BC.Literal.Val.toType] at hτ
  | box _ _ hτ => simp at hτ
  | mutLoan _ hτ => simp at hτ
  | mutBorrow _ _ hτ => simp at hτ
  | deadMutBorrow _ hτ => simp at hτ
  | virtualMutLoan _ hτ => simp at hτ
  | fakeMutLoan _ _ hτ => simp at hτ
  | shrLoan _ _ hτ => simp at hτ
  | shrBorrow _ hτ => simp at hτ
  | deadShrBorrow _ hτ => simp at hτ
  | bot _ hτ => simp at hτ

theorem toBC_mutBorrow_inv {v : Value} {α : Option Lifetime}
    {τ_p τ_c : BC.Value} (h : ToBC v (.mutBorrow α τ_p τ_c)) :
    (∃ ℓ α₀ v_cur,
      v = .mutBorrow ℓ α₀ α τ_p v_cur ∧ ToBC v_cur τ_c) ∨
    (∃ v_inner, v = .deadMutBorrow α τ_p τ_c v_inner) := by
  cases h with
  | mutBorrow hv hc hτ =>
      injection hτ with hα hτp hτc
      subst hα
      subst hτp
      subst hτc
      exact Or.inl ⟨_, _, _, hv, hc⟩
  | deadMutBorrow hv hτ =>
      injection hτ with hα hτp hτc
      subst hα
      subst hτp
      subst hτc
      exact Or.inr ⟨_, hv⟩
  | lit _ hτ => simp [BC.Literal.Val.toType] at hτ
  | pair _ hτ _ _ => simp at hτ
  | box _ _ hτ => simp at hτ
  | mutLoan _ hτ => simp at hτ
  | virtualMutLoan _ hτ => simp at hτ
  | fakeMutLoan _ _ hτ => simp at hτ
  | shrLoan _ _ hτ => simp at hτ
  | shrBorrow _ hτ => simp at hτ
  | deadShrBorrow _ hτ => simp at hτ
  | bot _ hτ => simp at hτ

theorem toBC_mutLoan_inv {v : Value} {α : Option Lifetime}
    {τ : BC.Value} (h : ToBC v (.mutLoan α τ)) :
    (∃ ℓ α₀ α' τ_f τs,
      v = .mutLoan ℓ α₀ α' τ_f τs ∧
      α = some α' ∧ latestFuture τ_f τs = τ) ∨
    (∃ α₀ α' v_inner τ_f τs,
      v = .virtualMutLoan α₀ α' v_inner τ_f τs ∧
      α = some α' ∧ latestFuture τ_f τs = τ) ∨
    (∃ v_inner, v = .fakeMutLoan α v_inner ∧ ToBC v_inner τ) := by
  cases h with
  | mutLoan hv hτ =>
      injection hτ with hα hfuture
      exact Or.inl ⟨_, _, _, _, _, hv, hα, hfuture.symm⟩
  | virtualMutLoan hv hτ =>
      injection hτ with hα hfuture
      exact Or.inr (Or.inl
        ⟨_, _, _, _, _, hv, hα, hfuture.symm⟩)
  | fakeMutLoan hv hinner hτ =>
      injection hτ with hα hτ
      subst hα
      subst hτ
      exact Or.inr (Or.inr ⟨_, hv, hinner⟩)
  | lit _ hτ => simp [BC.Literal.Val.toType] at hτ
  | pair _ hτ _ _ => simp at hτ
  | box _ _ hτ => simp at hτ
  | mutBorrow _ _ hτ => simp at hτ
  | deadMutBorrow _ hτ => simp at hτ
  | shrLoan _ _ hτ => simp at hτ
  | shrBorrow _ hτ => simp at hτ
  | deadShrBorrow _ hτ => simp at hτ
  | bot _ hτ => simp at hτ

theorem toBC_shrLoan_inv {v : Value} {α : Option Lifetime}
    {τ : BC.Value} (h : ToBC v (.shrLoan α τ)) :
    ∃ ℓ v_inner, v = .shrLoan ℓ α v_inner ∧ ToBC v_inner τ := by
  cases h with
  | shrLoan hv hc hτ =>
      injection hτ with hα hτ
      subst hα
      subst hτ
      exact ⟨_, _, hv, hc⟩
  | lit _ hτ => simp [BC.Literal.Val.toType] at hτ
  | pair _ hτ _ _ => simp at hτ
  | box _ _ hτ => simp at hτ
  | mutLoan _ hτ => simp at hτ
  | mutBorrow _ _ hτ => simp at hτ
  | deadMutBorrow _ hτ => simp at hτ
  | virtualMutLoan _ hτ => simp at hτ
  | fakeMutLoan _ _ hτ => simp at hτ
  | shrBorrow _ hτ => simp at hτ
  | deadShrBorrow _ hτ => simp at hτ
  | bot _ hτ => simp at hτ

theorem toBC_shrBorrow_inv {v : Value} {α : Option Lifetime}
    {τ_b : BC.Value} (h : ToBC v (.shrBorrow α τ_b)) :
    (∃ ℓ P α₀ τ₀,
      v = .shrBorrow ℓ P α₀ τ₀ α τ_b) ∨
    (∃ v_inner, v = .deadShrBorrow α τ_b v_inner) := by
  cases h with
  | shrBorrow hv hτ =>
      injection hτ with hα hτ
      subst hα
      subst hτ
      exact Or.inl ⟨_, _, _, _, hv⟩
  | deadShrBorrow hv hτ =>
      injection hτ with hα hτ
      subst hα
      subst hτ
      exact Or.inr ⟨_, hv⟩
  | lit _ hτ => simp [BC.Literal.Val.toType] at hτ
  | pair _ hτ _ _ => simp at hτ
  | box _ _ hτ => simp at hτ
  | mutLoan _ hτ => simp at hτ
  | mutBorrow _ _ hτ => simp at hτ
  | deadMutBorrow _ hτ => simp at hτ
  | virtualMutLoan _ hτ => simp at hτ
  | fakeMutLoan _ _ hτ => simp at hτ
  | shrLoan _ _ hτ => simp at hτ
  | bot _ hτ => simp at hτ

end BorrowCheck.LLBCA
