import BorrowCheck.BC.Env
import BorrowCheck.BC.Access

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

/-- Convert a place projection to a path element. -/
def Proj.toPathElem : Proj → PathElem
  | .deref => .deref
  | .fst => .fst
  | .snd => .snd

/-- Convert a place to a path (for environment access). -/
def Place.toPath (p : Place) : Path :=
  ⟨p.var, p.elems.map Proj.toPathElem⟩

inductive LitVal where
  | bool : Bool → LitVal
  | u32 : UInt32 → LitVal
  | i32 : Int32 → LitVal
  deriving DecidableEq, Inhabited

inductive Operand where
  | move : Place → Operand
  | copy : Place → Operand
  | lit : LitVal → Operand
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
