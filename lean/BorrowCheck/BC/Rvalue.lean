import BorrowCheck.BC.Env
import BorrowCheck.BC.Path

namespace BorrowCheck.BC

/-- A place projection element (user-facing, no loan projection). -/
inductive Proj where
  | deref : Proj
  | fst : Proj
  | snd : Proj
  deriving DecidableEq, Inhabited

abbrev Projs := List Proj

/-- A place: a variable name and a list of projections. -/
structure Place where
  var : String
  elems : Projs
  deriving Inhabited

/-- Append further projections to a place. -/
instance : HAppend Place Projs Place where
  hAppend p ps := ⟨p.var, p.elems ++ ps⟩

inductive Operand where
  | move : Place → Operand
  | copy : Place → Operand
  | lit : Literal.Val → Operand
  | pair : Operand → Operand → Operand
  deriving Inhabited

inductive BinOp where
  | add : BinOp
  | sub : BinOp
  deriving DecidableEq, Inhabited

inductive UnOp where
  | neg : UnOp
  deriving DecidableEq, Inhabited

inductive Rvalue where
  | op : Operand → Rvalue
  | mutBorrow : Place → Rvalue
  | shrBorrow : Place → Rvalue
  | binOp : BinOp → Operand → Operand → Rvalue
  | unOp : UnOp → Operand → Rvalue
  | new : Operand → Rvalue
  deriving Inhabited

end BorrowCheck.BC
