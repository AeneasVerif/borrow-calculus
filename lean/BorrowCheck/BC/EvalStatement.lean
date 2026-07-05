/-
  BorrowCheck.BC.EvalStatement — Statement evaluation judgements
-/
import BorrowCheck.BC.Statement
import BorrowCheck.BC.EvalOperand

namespace BorrowCheck.BC

/-- Statement evaluation judgement: `Γ, Ω ⊢ s ⇓ Γ', Ω'`

  Currently only assignment is defined. The rule proceeds in three steps:
  1. Evaluate the rvalue `rv`, producing type `τ_rv`, updated `Γ₁`, `Ω₁`.
  2. Access the destination place `p` for writing: obtain current type `τ_dest` and
     path `π_dest`. Check that `τ_dest` is assignable.
  3. Write `τ_rv` at `π_dest` in `Ω₁`, producing `Ω₂`.
-/
inductive EvalStmt (Γ : LftCtx) (Ω : Env) (s : Statement) (Γ' : LftCtx) (Ω' : Env) : Prop where
  /-- Eval-Assign -/
  | assign :
      ∀ {p rv τ_rv Γ₁ Ω₁ τ_dest π_dest Ω₂},
      s = .assign p rv →
      EvalRv Γ Ω rv τ_rv Γ₁ Ω₁ →
      EnvAccess Ω₁ p.toPath .mut τ_dest π_dest →
      τ_dest.isAssignable = true →
      EnvWrite Ω₁ π_dest τ_rv Ω₂ →
      Γ' = Γ₁ →
      Ω' = Ω₂ →
      EvalStmt Γ Ω s Γ' Ω'

end BorrowCheck.BC
