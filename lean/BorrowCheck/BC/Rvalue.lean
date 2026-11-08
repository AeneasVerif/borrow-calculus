/-
  BorrowCheck.BC.Rvalue — Places, operands and rvalues

  See `doc/BC/01-grammar.typ`.
-/
module

public import BorrowCheck.BC.Env
public import BorrowCheck.DocGen.Attr

@[expose] public section

namespace BorrowCheck.BC

/-- A place projection element (user-facing, no loan projection). -/
inductive Proj where
  | deref : Proj
  /-- `.i`: the field `i` of a tuple. -/
  | tupleField : Nat → Proj
  /-- `T.C_n.f`: the field `f` of the constructor `n` of `T`. -/
  | consField : String → Nat → Nat → Proj
  deriving DecidableEq, Inhabited

abbrev Projs := List Proj

/-- A place `(x, P)`: a variable name and a list of projections. -/
structure Place where
  var : String
  projs : Projs
  deriving Inhabited

/-- Append further projections to a place. -/
instance : HAppend Place Projs Place where
  hAppend p ps := ⟨p.var, p.projs ++ ps⟩

inductive Operand where
  | move : Place → Operand
  | copy : Place → Operand
  | lit : Literal.Val → Operand
  | tuple : List Operand → Operand
  /-- `T.C_n⟨τs⟩(ops)`: a constructor applied to operands. -/
  | cons : String → Nat → List Ty → List Operand → Operand
  deriving Inhabited

/-- Arithmetic operators `⊙_arith`. -/
inductive ArithOp where
  | add : ArithOp
  | sub : ArithOp
  | mul : ArithOp
  | div : ArithOp
  | rem : ArithOp
  deriving DecidableEq, Inhabited

/-- Comparison operators `⊙_cmp`. -/
inductive CmpOp where
  | lt : CmpOp
  | le : CmpOp
  | gt : CmpOp
  | ge : CmpOp
  | eq : CmpOp
  | ne : CmpOp
  deriving DecidableEq, Inhabited

/-- Bitwise operators `⊙_bit`. -/
inductive BitOp where
  | and : BitOp
  | or : BitOp
  | xor : BitOp
  deriving DecidableEq, Inhabited

/-- Shift operators `⊙_shift`. -/
inductive ShiftOp where
  | shl : ShiftOp
  | shr : ShiftOp
  deriving DecidableEq, Inhabited

/-- Binary operators `⊙ ::= ⊙_arith | ⊙_cmp | ⊙_bit | ⊙_shift`. The sub-grammars
    of the reference are mirrored by nested inductives, so that a rule for one
    group quantifies over exactly the operators of that group. -/
inductive BinOp where
  | arith : ArithOp → BinOp
  | cmp : CmpOp → BinOp
  | bit : BitOp → BinOp
  | shift : ShiftOp → BinOp
  deriving DecidableEq, Inhabited

/-- Unary operators: `!` (boolean or bitwise not) and `-` (integer negation). -/
inductive UnOp where
  | not : UnOp
  | neg : UnOp
  deriving DecidableEq, Inhabited

inductive Rvalue where
  | op : Operand → Rvalue
  | mutBorrow : Place → Rvalue
  | shrBorrow : Place → Rvalue
  | resBorrow : Place → Rvalue
  | unOp : UnOp → Operand → Rvalue
  | binOp : BinOp → Operand → Operand → Rvalue
  /-- `op as τ_int`: cast to an integer type. -/
  | cast : Operand → IntTy → Rvalue
  | new : Operand → Rvalue
  /-- `for<n> f⟨αs, τs⟩`: create a pointer to the function `f`, binding `n`
      lifetimes, instantiated with the lifetime arguments `αs` (free lifetimes,
      or lifetimes `⟨0, m⟩` bound by the pointer type, with `m < n`) and the
      type arguments `τs`. -/
  | fnPtr : String → Nat → List LftVar → List Ty → Rvalue
  deriving Inhabited

/-! ### DocGen annotations -/
attribute [typst "pderef"] Proj.deref
attribute [typst "pfield" [true] false] Proj.tupleField
attribute [typst "pconsfield" [true, true, true] false] Proj.consField
attribute [typst "tpath" [true, true] false] Place.mk
attribute [typst "emove" [false] false] Operand.move
attribute [typst "ecopy" [false] false] Operand.copy
attribute [typst "olit" [true] false] Operand.lit
attribute [typst "otuple" [true] false] Operand.tuple
attribute [typst "ocons" [true, true, true, true] false] Operand.cons
attribute [typst "rop" [true] false] Rvalue.op
attribute [typst "embrw" [false] false] Rvalue.mutBorrow
attribute [typst "ebrw" [false] false] Rvalue.shrBorrow
attribute [typst "erbrw" [false] false] Rvalue.resBorrow
attribute [typst "runop" [true, true] false] Rvalue.unOp
attribute [typst "rbinop" [true, true, true] false] Rvalue.binOp
attribute [typst "ecast" [true, true] false] Rvalue.cast
attribute [typst "enew" [false] false] Rvalue.new
attribute [typst "efnptr" [true, true, true, true] false] Rvalue.fnPtr
attribute [typst "badd"] ArithOp.add
attribute [typst "bsub"] ArithOp.sub
attribute [typst "bmul"] ArithOp.mul
attribute [typst "bdiv"] ArithOp.div
attribute [typst "brem"] ArithOp.rem
attribute [typst "blt"] CmpOp.lt
attribute [typst "ble"] CmpOp.le
attribute [typst "bgt"] CmpOp.gt
attribute [typst "bge"] CmpOp.ge
attribute [typst "beq"] CmpOp.eq
attribute [typst "bne"] CmpOp.ne
attribute [typst "band"] BitOp.and
attribute [typst "bor"] BitOp.or
attribute [typst "bxor"] BitOp.xor
attribute [typst "bshl"] ShiftOp.shl
attribute [typst "bshr"] ShiftOp.shr
attribute [typst "uneg"] UnOp.not
attribute [typst "uminus"] UnOp.neg

end BorrowCheck.BC

end
