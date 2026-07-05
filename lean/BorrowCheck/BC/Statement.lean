/-
  BorrowCheck.BC.Statement — Statement definitions (simplified)
-/
import BorrowCheck.BC.Rvalue

namespace BorrowCheck.BC

/-- Statements (simplified: only assignment for now). -/
inductive Statement where
  | assign : Place → Rvalue → Statement   -- p := rv
  deriving Inhabited

end BorrowCheck.BC
