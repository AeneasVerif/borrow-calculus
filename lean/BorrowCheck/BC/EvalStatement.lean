/-
  BorrowCheck.BC.EvalStatement — Statement evaluation judgements
-/
module

public import BorrowCheck.BC.Statement
public import BorrowCheck.BC.EvalRvalue
public import BorrowCheck.BC.Subtyping
public import BorrowCheck.DocGen.Attr

@[expose] public section

namespace BorrowCheck.BC

/-- Statement evaluation judgement: `Γ, Ω ⊢ s ⇓ Ω'` -/
@[rules "Assignment rule", "Eval", typst "jevalstmt" [true, true, true, true, true, true]]
inductive EvalStmt (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (Ω : Env)
    (s : Statement) (Ω' : Env) : Prop where
  /-- Eval-Assign -/
  | assign :
      ∀ {p rv τ_rv Ω₁ τ_dest π_dest Ω₂},
      s = .assign p rv →
      EvalRv D Δ Γ Ω rv τ_rv Ω₁ →
      EnvAccess Γ Ω₁ p .mut τ_dest π_dest →
      Forgettable D Δ Γ ∅ false τ_dest →
      Compat D τ_rv τ_dest →
      EnvWrite Ω₁ π_dest τ_rv Ω₂ →
      Ω' = Ω₂ →
      EvalStmt D Δ Γ Ω s Ω'

/-! ### DocGen annotations -/
attribute [docRule "Assign"] EvalStmt.assign

end BorrowCheck.BC

end
