import Lean
import BorrowCheck.BC.EvalStatement
import BorrowCheck.BC.EvalRvalueFormat

namespace BorrowCheck.BC.EvalStatementFormat

scoped notation:50 Γ:arg "; " Ω:arg " ⊢ " s " ⇓⟨" Γ' ", " Ω' "⟩" =>
  _root_.BorrowCheck.BC.EvalStmt Γ Ω s Γ' Ω'

open scoped BorrowCheck.BC.EvalRvalueFormat BorrowCheck.BC.EvalStatementFormat

variable {Γ : LftCtx} {Ω Ω₁ Ω₂ : Env}
variable {p : Place} {π_dest : Path} {rv : Rvalue}
variable {τ_rv τ_dest : Value}

namespace EvalStmt

theorem assignThm
    (hRv : Γ; Ω ⊢ rv ⇓⟨τ_rv, Ω₁⟩)
    (hAccess : Ω₁ ⊢ p ⇒[.mut] (τ_dest, π_dest))
    (hAssignable : τ_dest.isAssignable = true)
    (hSubBot : Subtype Γ τ_dest (.bot τ_dest))
    (hCompat : Compat τ_rv τ_dest)
    (hWrite : ⊢ₑ Ω₁⟦π_dest ← τ_rv⟧ = Ω₂) :
    Γ; Ω ⊢ (.assign p rv) ⇓⟨Γ, Ω₂⟩ :=
  _root_.BorrowCheck.BC.EvalStmt.assign rfl hRv hAccess hAssignable hSubBot hCompat hWrite rfl rfl

end EvalStmt

end BorrowCheck.BC.EvalStatementFormat
