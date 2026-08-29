/-
  BorrowCheck.BC.Statement — Statement definitions (simplified)
-/
module

public import BorrowCheck.BC.Rvalue
public import BorrowCheck.DocGen.Attr

@[expose] public section

namespace BorrowCheck.BC

/-- Statements (simplified: only assignment for now). -/
inductive Statement where
  | assign : Place → Rvalue → Statement   -- p := rv
  deriving Inhabited

/-! ### DocGen annotations -/
attribute [typst "sassign" [false, true] false] Statement.assign

end BorrowCheck.BC

end
