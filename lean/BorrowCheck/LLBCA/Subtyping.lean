import Mathlib.Data.Finset.Basic
import BorrowCheck.LLBCA.Typing
import BorrowCheck.BC.Proofs.Subtyping
import BorrowCheck.DocGen.Attr

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx LftGe LftLe)

/-- Almost-equal shared subtyping on BC types, used only by the LLBC^α proofs. The types
    are structurally equal except that exposed shared loans may have longer lifetimes on
    the right. There is deliberately no shared-borrow congruence rule. -/
@[rules "Almost-equal shared subtyping rules", "EqSharedSubtype"]
inductive EqSharedSubtype : LftCtx → BC.Value → BC.Value → Prop where
  | refl : ∀ {Γ : LftCtx} {v₀ v₁ : BC.Value},
      v₀ = v₁ →
      EqSharedSubtype Γ v₀ v₁
  | mutBorrow : ∀ {Γ : LftCtx} {v₀ v₁ : BC.Value}
      {α : Lifetime} {τ_p τ_c τ'_c : BC.Value},
      v₀ = .mutBorrow α τ_p τ_c →
      v₁ = .mutBorrow α τ_p τ'_c →
      EqSharedSubtype Γ τ_c τ'_c →
      EqSharedSubtype Γ v₀ v₁
  | mutLoan : ∀ {Γ : LftCtx} {v₀ v₁ : BC.Value}
      {α : Lifetime} {τ τ' : BC.Value},
      v₀ = .mutLoan α τ →
      v₁ = .mutLoan α τ' →
      EqSharedSubtype Γ τ τ' →
      EqSharedSubtype Γ v₀ v₁
  | shrLoan : ∀ {Γ : LftCtx} {v₀ v₁ : BC.Value}
      {α β : Lifetime} {τ τ' : BC.Value},
      v₀ = .shrLoan α τ →
      v₁ = .shrLoan β τ' →
      LftLe Γ α β →
      EqSharedSubtype Γ τ τ' →
      EqSharedSubtype Γ v₀ v₁
  | shrLoanRight : ∀ {Γ : LftCtx} {v₀ v₁ : BC.Value}
      {α : Lifetime} {τ τ' : BC.Value},
      v₀ = τ →
      v₁ = .shrLoan α τ' →
      EqSharedSubtype Γ τ τ' →
      EqSharedSubtype Γ v₀ v₁
  | box : ∀ {Γ : LftCtx} {v₀ v₁ τ τ' : BC.Value},
      v₀ = .box τ →
      v₁ = .box τ' →
      EqSharedSubtype Γ τ τ' →
      EqSharedSubtype Γ v₀ v₁
  | pair : ∀ {Γ : LftCtx} {v₀ v₁ τ₁ τ₂ τ'₁ τ'₂ : BC.Value},
      v₀ = .pair τ₁ τ₂ →
      v₁ = .pair τ'₁ τ'₂ →
      EqSharedSubtype Γ τ₁ τ'₁ →
      EqSharedSubtype Γ τ₂ τ'₂ →
      EqSharedSubtype Γ v₀ v₁
  | bot : ∀ {Γ : LftCtx} {v₀ v₁ τ τ' : BC.Value},
      v₀ = .bot τ →
      v₁ = .bot τ' →
      EqSharedSubtype Γ τ τ' →
      EqSharedSubtype Γ v₀ v₁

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
      {ℓ : LoanId} {α_s α β : Lifetime}
      {τ_s τ'_s τ_f τ'_f : BC.Value},
      v = .mutLoan ℓ α_s α τ_s τ_f →
      v' = .mutLoan ℓ α_s β τ'_s τ'_f →
      LftLe Γ α β →
      EqSharedSubtype Γ τ_s τ'_s →
      BC.Subtype Γ τ'_s τ'_f →
      BC.Subtype Γ τ_f τ'_f →
      Subtype Γ Λ v v'
  | virtualMutLoan : ∀ {Γ : LftCtx} {Λ : Finset LoanId}
      {v v' v_inner v'_inner : Value} {α_s α β : Lifetime}
      {τ_s τ'_s τ_f τ'_f : BC.Value},
      v = .virtualMutLoan α_s α v_inner τ_s τ_f →
      v' = .virtualMutLoan α_s β v'_inner τ'_s τ'_f →
      LftLe Γ α β →
      EqSharedSubtype Γ τ_s τ'_s →
      BC.Subtype Γ τ'_s τ'_f →
      BC.SharedSubtype Γ τ'_s τ'_f →
      BC.Subtype Γ τ_f τ'_f →
      Subtype Γ Λ v_inner v'_inner →
      HasType Γ v'_inner τ'_f →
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
      {v v' v_inner v'_inner : Value} {τ τ' : BC.Value},
      v = v_inner →
      v' = .bot (some v'_inner) τ →
      Subtype Γ Λ v_inner v'_inner →
      Forgettable Γ none v'_inner →
      ToBC v'_inner τ' →
      BC.Compat τ' τ →
      Subtype Γ Λ v v'
  | botBotEmpty : ∀ {Γ : LftCtx} {Λ : Finset LoanId} {v v' : Value}
      {τ τ_b : BC.Value},
      v = .bot none τ →
      v' = .bot none τ_b →
      BC.Compat τ τ_b →
      Subtype Γ Λ v v'
  | botBotValue : ∀ {Γ : LftCtx} {Λ : Finset LoanId}
      {v v' v_inner w_inner : Value} {τ τ_b τ_w : BC.Value},
      v = .bot (some v_inner) τ →
      v' = .bot (some w_inner) τ_b →
      BC.Compat τ τ_b →
      Subtype Γ Λ v_inner w_inner →
      Forgettable Γ none w_inner →
      ToBC w_inner τ_w →
      BC.Compat τ_w τ_b →
      Subtype Γ Λ v v'
  | mutLoanRight : ∀ {Γ : LftCtx} {Λ : Finset LoanId}
      {v v' v_inner v'_inner : Value} {α_s α : Lifetime}
      {τ_s τ_f : BC.Value},
      v = v_inner →
      v' = .virtualMutLoan α_s α v'_inner τ_s τ_f →
      LftLe Γ α_s α →
      BC.Subtype Γ τ_s τ_f →
      BC.SharedSubtype Γ τ_s τ_f →
      Subtype Γ Λ v_inner v'_inner →
      HasType Γ v'_inner τ_f →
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
