module

public import BorrowCheck.BC.Env
public import BorrowCheck.BC.Path
public import BorrowCheck.DocGen.Attr

@[expose] public section

namespace BorrowCheck.BC

/-- A place projection element (user-facing, no loan projection). -/
inductive Proj where
  | deref : Proj
  | field : Nat → Proj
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
  | tuple : List Operand → Operand
  /-- `T.C_n⟨α⃗, τ⃗⟩(op⃗)`: a constructor applied to operands. The lifetime
      arguments are *concrete*: a constructor application never introduces an
      empty lifetime (those only ever arise from ending). -/
  | cons : String → Nat → List Lifetime → List Value → List Operand → Operand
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
  | resBorrow : Place → Rvalue
  | binOp : BinOp → Operand → Operand → Rvalue
  | unOp : UnOp → Operand → Rvalue
  | new : Operand → Rvalue
  /-- `f⟨for<n>; ℓ⃗; τ⃗⟩`: create a pointer to the function `f`, binding `n`
      lifetimes, instantiated with the lifetime arguments `ℓ⃗` (free lifetimes,
      or lifetimes `⟨0, m⟩` bound by the pointer type, with `m < n`) and the
      type arguments `τ⃗`. -/
  | fnPtr : String → Nat → List LftVar → List Value → Rvalue
  deriving Inhabited

/-! ### DocGen annotations -/
attribute [typst "pderef"] Proj.deref
attribute [typst "pfield" [true] false] Proj.field
attribute [typst "omove" [false] false] Operand.move
attribute [typst "ocopy" [false] false] Operand.copy
attribute [typst "olit" [true] false] Operand.lit
attribute [typst "otuple" [true] false] Operand.tuple
attribute [typst "ocons" [true, true, true, true, true] false] Operand.cons
attribute [typst "rop" [true] false] Rvalue.op
attribute [typst "rmutbrw" [false] false] Rvalue.mutBorrow
attribute [typst "rshrbrw" [false] false] Rvalue.shrBorrow
attribute [typst "erbrw" [false] false] Rvalue.resBorrow
attribute [typst "rbinop" [true, true, true] false] Rvalue.binOp
attribute [typst "runop" [true, true] false] Rvalue.unOp
attribute [typst "rnew" [true] false] Rvalue.new
attribute [typst "efnptr" [true, true, true, true] false] Rvalue.fnPtr
attribute [typst "badd"] BinOp.add
attribute [typst "bsub"] BinOp.sub
attribute [typst "uneg"] UnOp.neg

end BorrowCheck.BC

end
