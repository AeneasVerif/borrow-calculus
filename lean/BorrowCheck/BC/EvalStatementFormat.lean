import Lean
import BorrowCheck.BC.EvalStatement
import BorrowCheck.BC.EvalRvalueFormat

namespace BorrowCheck.BC.EvalStatementFormat

scoped notation:50 Γ:arg "; " Ω:arg " ⊢ " s " ⇓ " Ω' =>
  _root_.BorrowCheck.BC.EvalStmt Γ Ω s Ω'

end BorrowCheck.BC.EvalStatementFormat
