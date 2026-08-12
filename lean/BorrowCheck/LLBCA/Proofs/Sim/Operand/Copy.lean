import BorrowCheck.LLBCA.Proofs.Sim.TypeInversion
import BorrowCheck.LLBCA.Proofs.Sim.Contracts
import BorrowCheck.LLBCA.Proofs.Sim.Helpers
import BorrowCheck.BC.EvalRvalue

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)

theorem subtype_shrBorrow_right_inv {Δ : BC.TyVarCtx} {Γ : LftCtx} {σ : BC.Value}
    {β : Option Lifetime} {τ' : BC.Value}
    (h : BC.Subtype D Δ Γ σ (.shrBorrow β τ')) :
    (∃ α τ, σ = .shrBorrow α τ) ∨
    (∃ α τ, σ = .mutLoan α τ ∧ BC.LftDead Γ α) ∨
    (∃ α τ, σ = .shrLoan α τ ∧ BC.LftDead Γ α) ∨
    (BC.Forgettable D Δ Γ false σ ∧ BC.LftDead Γ β ∧
      BC.Compat D σ (.shrBorrow β τ')) := by
  cases h with
  | refl he => exact Or.inl ⟨_, _, he⟩
  | shrBorrow hv0 _ _ _ => exact Or.inl ⟨_, _, hv0⟩
  | mutLoanDeadLeft hv0 _ hdead _ =>
      exact Or.inr (Or.inl ⟨_, _, hv0, hdead⟩)
  | shrLoanDeadLeft hv0 _ hdead _ =>
      exact Or.inr (Or.inr (Or.inl ⟨_, _, hv0, hdead⟩))
  | shrBorrowDeadRight he hdead hforget hc =>
      injection he with hβ hτ
      subst hβ
      subst hτ
      exact Or.inr (Or.inr (Or.inr ⟨hforget, hdead, hc⟩))
  | mutBorrow _ hb _ _ _ => simp at hb
  | mutLoan _ hb _ _ => simp at hb
  | shrLoan _ hb _ _ => simp at hb
  | box _ hb _ => simp at hb
  | tuple _ hb _ _ => simp at hb
  | bot _ hb _ _ => simp at hb
  | mutBorrowDeadRight he _ _ _ _ => cases he
  | mutLoanRight _ hb _ _ => simp at hb
  | mutLoanSame _ hb _ => simp at hb
  | shrLoanRight _ hb _ => simp at hb
  | adt _ hb _ _ _ _ _ _ _ => simp at hb
  | cons _ hb _ _ _ => simp at hb
  | consAdt _ hb _ _ _ _ _ => simp at hb
  | adtStruct _ hb _ _ _ _ _ _ => simp at hb

theorem subtype_shrLoan_right_inv {Δ : BC.TyVarCtx} {Γ : LftCtx} {σ : BC.Value}
    {β : Option Lifetime} {τ' : BC.Value}
    (h : BC.Subtype D Δ Γ σ (.shrLoan β τ')) :
    (∃ α τ, σ = .shrLoan α τ ∧ BC.Subtype D Δ Γ τ τ') ∨
    (BC.Subtype D Δ Γ σ τ') ∨
    (∃ α τ, σ = .mutLoan α τ ∧ BC.LftDead Γ α) ∨
    (∃ α τ, σ = .shrLoan α τ ∧ BC.LftDead Γ α) := by
  cases h with
  | refl he =>
      subst he
      exact Or.inl ⟨_, _, rfl, .refl rfl⟩
  | shrLoan hv0 hv1 _ hs =>
      injection hv1 with hβ hτ
      subst hβ
      subst hτ
      exact Or.inl ⟨_, _, hv0, hs⟩
  | shrLoanRight hv0 hv1 hs =>
      subst hv0
      injection hv1 with _ hτ
      subst hτ
      exact Or.inr (Or.inl hs)
  | mutLoanDeadLeft hv0 _ hdead _ =>
      exact Or.inr (Or.inr (Or.inl ⟨_, _, hv0, hdead⟩))
  | shrLoanDeadLeft hv0 _ hdead _ =>
      exact Or.inr (Or.inr (Or.inr ⟨_, _, hv0, hdead⟩))
  | mutBorrow _ hb _ _ _ => simp at hb
  | shrBorrow _ hb _ _ => simp at hb
  | mutLoan _ hb _ _ => simp at hb
  | box _ hb _ => simp at hb
  | tuple _ hb _ _ => simp at hb
  | bot _ hb _ _ => simp at hb
  | mutBorrowDeadRight he _ _ _ _ => cases he
  | shrBorrowDeadRight he _ _ _ => cases he
  | mutLoanRight _ hb _ _ => simp at hb
  | mutLoanSame _ hb _ => simp at hb
  | adt _ hb _ _ _ _ _ _ _ => simp at hb
  | cons _ hb _ _ _ => simp at hb
  | consAdt _ hb _ _ _ _ _ => simp at hb
  | adtStruct _ hb _ _ _ _ _ _ => simp at hb

end BorrowCheck.LLBCA
