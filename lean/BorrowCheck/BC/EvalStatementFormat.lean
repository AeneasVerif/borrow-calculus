import Lean
import BorrowCheck.BC.EvalStatement
import BorrowCheck.BC.EvalRvalueFormat

namespace BorrowCheck.BC.EvalStatementFormat

scoped notation:50 D:arg "; " Δ:arg "; " Γ:arg "; " Ω:arg " ⊢ " s " ⇓ " Out =>
  _root_.BorrowCheck.BC.EvalStmt D Δ Γ Ω s Out

scoped notation:50 D:arg "; " Δ:arg "; " Γ:arg "; " Ω:arg " ⊢ᵇ " b " ⇓ " Out =>
  _root_.BorrowCheck.BC.EvalBlock D Δ Γ Ω b Out

end BorrowCheck.BC.EvalStatementFormat
