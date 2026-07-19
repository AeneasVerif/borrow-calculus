/-
  BorrowCheck.LLBCA.EvalStatement — Statement evaluation for LLBC^α

  Mirrors BC's `EvalStmt` (`doc` has no explicit LLBC^α assignment rule; we follow the BC
  rule on values). The destination must be assignable and droppable (subtype of bottom).
-/
import BorrowCheck.BC.Statement
import BorrowCheck.LLBCA.EvalRvalue

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx Statement)

/-- Statement evaluation judgement: `Γ, Ω ⊢ s ⇓ Γ', Ω'`. -/
inductive EvalStmt (Γ : LftCtx) (Ω : Env) (s : Statement) (Γ' : LftCtx) (Ω' : Env) : Prop where
  /-- Eval-Assign -/
  | assign :
      ∀ {p rv v_rv Ω₁ v_dest τ_dest π_dest Ω₂},
      s = .assign p rv →
      EvalRv Γ Ω rv v_rv Ω₁ →
      Place Ω₁ p .mut v_dest π_dest →
      v_dest.isAssignable = true →
      ToBC v_dest τ_dest →
      BC.Subtype Γ τ_dest (.bot τ_dest) →
      EnvWrite Ω₁ π_dest v_rv Ω₂ →
      Γ' = Γ →
      Ω' = Ω₂ →
      EvalStmt Γ Ω s Γ' Ω'

end BorrowCheck.LLBCA
