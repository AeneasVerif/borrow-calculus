import Mathlib.Data.Finset.Basic
import BorrowCheck.LLBCA.Typing
import BorrowCheck.BC.Proofs.Subtyping
import BorrowCheck.DocGen.Attr

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx LftGe LftLe)

/-- Explicit subtyping/retargeting between LLBC^α values. `Λ` contains loan identifiers already
    in use; rules which introduce a shared loan require freshness with respect to `Λ`. -/
@[rules "LLBCα subtyping rules", "Subtype"]
inductive Subtype : LftCtx → Finset LoanId → Value → Value → Prop where
  | refl : ∀ {Γ : LftCtx} {Λ : Finset LoanId} {v v' : Value},
      v = v' →
      Subtype Γ Λ v v'
  | mutBorrow : ∀ {Γ : LftCtx} {Λ : Finset LoanId} {v v' : Value}
      {ℓ : LoanId} {α β : Lifetime}
      {τ_p τ'_p : BC.Value} {v_c v'_c : Value},
      v = .mutBorrow ℓ α τ_p v_c →
      v' = .mutBorrow ℓ β τ'_p v'_c →
      LftGe Γ α β →
      BC.Subtype Γ τ'_p τ_p →
      Subtype Γ Λ v_c v'_c →
      Subtype Γ Λ v v'
  | shrBorrow : ∀ {Γ : LftCtx} {Λ : Finset LoanId} {v v' : Value}
      {ℓ : LoanId} {P : Projs} {α β : Lifetime}
      {τ τ' : BC.Value},
      v = .shrBorrow ℓ P α τ →
      v' = .shrBorrow ℓ P β τ' →
      LftGe Γ α β →
      BC.SharedSubtype Γ τ τ' →
      Subtype Γ Λ v v'
  | mutLoan : ∀ {Γ : LftCtx} {Λ : Finset LoanId} {v v' : Value}
      {ℓ : LoanId} {α β : Lifetime} {τ τ' : BC.Value},
      v = .mutLoan ℓ α τ →
      v' = .mutLoan ℓ β τ' →
      LftLe Γ α β →
      BC.Subtype (Γ.kill β) τ τ' →
      Subtype Γ Λ v v'
  | virtualMutLoan : ∀ {Γ : LftCtx} {Λ : Finset LoanId}
      {v v' v_inner v'_inner : Value} {α β : Lifetime} {τ τ' : BC.Value},
      v = .virtualMutLoan α v_inner τ →
      v' = .virtualMutLoan β v'_inner τ' →
      LftLe Γ α β →
      BC.Subtype (Γ.kill β) τ τ' →
      Subtype Γ Λ v_inner v'_inner →
      HasType (Γ.kill β) v'_inner τ' →
      Subtype Γ Λ v v'
  | shrLoan : ∀ {Γ : LftCtx} {Λ : Finset LoanId}
      {v v' v_inner v'_inner : Value} {ℓ : LoanId} {α β : Lifetime},
      v = .shrLoan ℓ α v_inner →
      v' = .shrLoan ℓ β v'_inner →
      LftLe Γ α β →
      Subtype Γ Λ v_inner v'_inner →
      Subtype Γ Λ v v'
  | box : ∀ {Γ : LftCtx} {Λ : Finset LoanId} {v v' v_inner v'_inner : Value},
      v = .box v_inner →
      v' = .box v'_inner →
      Subtype Γ Λ v_inner v'_inner →
      Subtype Γ Λ v v'
  | pair : ∀ {Γ : LftCtx} {Λ : Finset LoanId} {v v' v₁ v₂ v'₁ v'₂ : Value},
      v = .pair v₁ v₂ →
      v' = .pair v'₁ v'₂ →
      Subtype Γ Λ v₁ v'₁ →
      Subtype Γ (Λ ∪ v'₁.loanSet) v₂ v'₂ →
      Subtype Γ Λ v v'
  | bot : ∀ {Γ : LftCtx} {Λ : Finset LoanId}
      {v v' v_inner v'_inner : Value} {τ : BC.Value},
      v = v_inner →
      v' = .bot (some v'_inner) τ →
      Subtype Γ Λ v_inner v'_inner →
      HasType Γ v'_inner (.bot τ) →
      Subtype Γ Λ v v'
  | botBotEmpty : ∀ {Γ : LftCtx} {Λ : Finset LoanId} {v v' : Value}
      {τ τ_b : BC.Value},
      v = .bot none τ →
      v' = .bot none τ_b →
      BC.Compat τ τ_b →
      Subtype Γ Λ v v'
  | botBotValue : ∀ {Γ : LftCtx} {Λ : Finset LoanId}
      {v v' v_inner w_inner : Value} {τ τ_b : BC.Value},
      v = .bot (some v_inner) τ →
      v' = .bot (some w_inner) τ_b →
      BC.Compat τ τ_b →
      Subtype Γ Λ v_inner w_inner →
      HasType Γ w_inner (.bot τ) →
      Subtype Γ Λ v v'
  | mutLoanRight : ∀ {Γ : LftCtx} {Λ : Finset LoanId}
      {v v' v_inner v'_inner : Value} {α : Lifetime} {τ : BC.Value},
      v = v_inner →
      v' = .virtualMutLoan α v'_inner τ →
      Subtype Γ Λ v_inner v'_inner →
      HasType (Γ.kill α) v'_inner τ →
      Subtype Γ Λ v v'
  | shrLoanRight : ∀ {Γ : LftCtx} {Λ : Finset LoanId}
      {v v' v_inner v'_inner : Value} {ℓ : LoanId}
      {α : Lifetime},
      v = v_inner →
      v' = .shrLoan ℓ α v'_inner →
      ℓ ∉ Λ →
      Subtype Γ (insert ℓ Λ) v_inner v'_inner →
      Subtype Γ Λ v v'

end BorrowCheck.LLBCA
