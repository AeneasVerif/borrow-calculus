/-
  BorrowCheck.BC.EvalStatement — Statement evaluation judgements
-/
import BorrowCheck.BC.Statement
import BorrowCheck.BC.EvalRvalue
import BorrowCheck.BC.Subtyping
import BorrowCheck.DocGen.Attr

namespace BorrowCheck.BC

/-- Statement evaluation judgement: `Γ, Ω ⊢ s ⇓ Ω'` -/
@[rules "Assignment rule", "Eval", typst "jevalstmt" [true, true, true, true]]
inductive EvalStmt (Γ : LftCtx) (Ω : Env) (s : Statement) (Ω' : Env) : Prop where
  /-- Eval-Assign -/
  | assign :
      ∀ {p rv τ_rv Ω₁ τ_dest π_dest Ω₂},
      s = .assign p rv →
      EvalRv Γ Ω rv τ_rv Ω₁ →
      EnvAccess Γ Ω₁ p .mut τ_dest π_dest →
      τ_dest.isAssignable = true →
      Forgettable Γ none false τ_dest →
      Compat τ_rv τ_dest →
      EnvWrite Ω₁ π_dest τ_rv Ω₂ →
      Ω' = Ω₂ →
      EvalStmt Γ Ω s Ω'

/-! ### DocGen annotations -/
attribute [docRule "Assign"] EvalStmt.assign

end BorrowCheck.BC
