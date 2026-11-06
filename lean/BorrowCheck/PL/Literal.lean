/-
  BorrowCheck.PL.Literal — Operations on literals

  See `doc/PL.typ` (§ Rvalues).
-/
module

public import BorrowCheck.BC.Rvalue

@[expose] public section

namespace BorrowCheck.BC

/-! ### Operations on literals (`doc/PL.typ`, § Rvalues) -/

/-- The arithmetic operator `⊙_arith`: the mathematical operation on integers;
    `/` truncates toward zero, and `%` is the remainder of `/`, which has the
    sign of the dividend.

    The reference leaves `/` and `%` undefined for a zero divisor; Lean's total
    `Int.tdiv` and `Int.tmod` give `a / 0 = 0` and `a % 0 = a`. This is
    harmless: Rv-BinOp-Arith (in PL) requires `¬ arith_abort`, which excludes
    a zero divisor, so these values are never used. -/
def ArithOp.denote : ArithOp → Int → Int → Int
  | .add, a, b => a + b
  | .sub, a, b => a - b
  | .mul, a, b => a * b
  | .div, a, b => a.tdiv b
  | .rem, a, b => a.tmod b

/-- The comparison operator `⊙_cmp`: the mathematical comparison on integers,
    yielding `true` or `false`. -/
def CmpOp.denote : CmpOp → Int → Int → Bool
  | .lt, a, b => decide (a < b)
  | .le, a, b => decide (a ≤ b)
  | .gt, a, b => decide (a > b)
  | .ge, a, b => decide (a ≥ b)
  | .eq, a, b => decide (a = b)
  | .ne, a, b => decide (a ≠ b)

/-- `to_int(n : τ_int)`: the integer denoted by an integer literal, reading
    signed integers in two's complement. The reference describes `arith` and
    `cmp` informally; `to_int`, `arith` and `cmp` are the mechanization's
    precise rendering of that description. -/
@[typst "lvtoint" [true, false] false]
def Literal.toInt (τ_int : IntTy) (n : BitVec τ_int.width) : Int :=
  if τ_int.signed ∧ n.toNat ≥ 2 ^ (τ_int.width - 1) then (n.toNat : Int) - 2 ^ τ_int.width
  else (n.toNat : Int)

/-- `to_int(false) := 0`, `to_int(true) := 1`: the boolean counterpart of
    `Literal.toInt`, through which `Literal.cmpBool` renders the reference's
    informal `false < true`. -/
@[typst "lvtointbool" [true] false]
def Literal.toIntBool : Bool → Int
  | false => 0
  | true => 1

/-- `arith(⊙_arith, n : τ_int, m : τ_int)`:
    `((n ⊙_arith m) mod 2^width(τ_int)) : τ_int` if `⊙_arith ∈ {+, -, *}`, and
    `((to_int(n : τ_int) ⊙_arith to_int(m : τ_int)) mod 2^width(τ_int)) : τ_int`
    if `⊙_arith ∈ {/, %}`: the bit vectors are read as natural numbers, the
    operation is the mathematical one (on integers, see `ArithOp.denote`), and
    `mod` takes values in `[0, 2^width(τ_int))`. The reference describes `arith`
    informally (wrapping `+`, `-`, `*`; division truncating toward zero;
    remainder with the sign of the dividend); this is the mechanization's
    precise rendering of that description. -/
@[typst "lvarith" [true, true, false, false] false]
def Literal.arith («⊙_arith» : ArithOp) (τ_int : IntTy) (n m : BitVec τ_int.width) :
    Literal.Val :=
  match «⊙_arith» with
  | .add | .sub | .mul =>
    .int τ_int (BitVec.ofNat τ_int.width
      ((«⊙_arith».denote (n.toNat : Int) (m.toNat : Int) % 2 ^ τ_int.width).toNat))
  | .div | .rem =>
    .int τ_int (BitVec.ofNat τ_int.width
      ((«⊙_arith».denote (Literal.toInt τ_int n) (Literal.toInt τ_int m)
        % 2 ^ τ_int.width).toNat))

/-- `arith_abort(⊙_arith, n : τ_int, m : τ_int)`: division by zero or signed
    overflow,
    `⊙_arith ∈ {/, %} ∧ (m = 0 ∨
      (signed(τ_int) ∧ n = 2^(width(τ_int) - 1) ∧ m = 2^(width(τ_int)) - 1))`,
    where the bit vectors `n`, `m` are read as natural numbers. -/
@[typst "lvarithabort" [true, true, false, false] false]
def Literal.arithAbort («⊙_arith» : ArithOp) (τ_int : IntTy) (n m : BitVec τ_int.width) :
    Prop :=
  «⊙_arith» ∈ [ArithOp.div, ArithOp.rem] ∧
    (m.toNat = 0 ∨
      (τ_int.signed ∧ n.toNat = 2 ^ (τ_int.width - 1) ∧ m.toNat = 2 ^ τ_int.width - 1))

/-- `cmp(⊙_cmp, n : τ_int, m : τ_int)`: integer comparison, through `to_int`.
    The reference describes `cmp` informally (signed integers compared in two's
    complement); this is the mechanization's precise rendering of that
    description. -/
@[typst "lvcmp" [true, true, false, false] false]
def Literal.cmp («⊙_cmp» : CmpOp) (τ_int : IntTy) (n m : BitVec τ_int.width) :
    Literal.Val :=
  .bool («⊙_cmp».denote (Literal.toInt τ_int n) (Literal.toInt τ_int m))

/-- `bool_neg(b : bool)`, the boolean negation of `Rv-BoolNot`. -/
@[typst "lvboolneg" [true] false]
def Literal.boolNeg (b : Bool) : Literal.Val :=
  .bool (!b)

/-- `cmp(⊙_cmp, b : bool, b' : bool)`: boolean comparison, through `to_int`,
    so that `false < true`. The reference describes `cmp` informally on integer
    and boolean literals; Lean splits it into `Literal.cmp` and
    `Literal.cmpBool`, the mechanization's precise rendering of that
    description. -/
@[typst "lvcmpbool" [true, true, true] false]
def Literal.cmpBool («⊙_cmp» : CmpOp) (b b' : Bool) : Literal.Val :=
  .bool («⊙_cmp».denote (Literal.toIntBool b) (Literal.toIntBool b'))

/-- The bitwise operator `⊙_bit` on booleans: the corresponding boolean
    operation. -/
def BitOp.denote : BitOp → Bool → Bool → Bool
  | .and, b, b' => b && b'
  | .or, b, b' => b || b'
  | .xor, b, b' => Bool.xor b b'

/-- `bit(⊙_bit, n : τ_int, m : τ_int)`: `⊙_bit` applied bitwise. The
    reference describes `bit` informally; this is the mechanization's precise
    rendering of that description. -/
@[typst "lvbit" [true, true, false, false] false]
def Literal.bit («⊙_bit» : BitOp) (τ_int : IntTy) (n m : BitVec τ_int.width) :
    Literal.Val :=
  match «⊙_bit» with
  | .and => .int τ_int (n &&& m)
  | .or => .int τ_int (n ||| m)
  | .xor => .int τ_int (n ^^^ m)

/-- `bit(⊙_bit, b : bool, b' : bool)`: the boolean operation corresponding to
    `⊙_bit`. As for `Literal.cmp` and `Literal.cmpBool`, Lean splits the
    reference's `bit` into an integer and a boolean function. -/
@[typst "lvbitbool" [true, true, true] false]
def Literal.bitBool («⊙_bit» : BitOp) (b b' : Bool) : Literal.Val :=
  .bool («⊙_bit».denote b b')

/-- `not(n : τ_int) := (2^w - 1 - n) : τ_int` with `w = width(τ_int)`, the bit
    vector `n` being read as a natural number. -/
@[typst "lvintnot" [true, false] false]
def Literal.intNot (τ_int : IntTy) (n : BitVec τ_int.width) : Literal.Val :=
  .int τ_int (BitVec.ofNat τ_int.width (2 ^ τ_int.width - 1 - n.toNat))

/-- `neg(n : τ_int) := ((2^w - n) mod 2^w) : τ_int` with `w = width(τ_int)`,
    the bit vector `n` being read as a natural number. -/
@[typst "lvneg" [true, false] false]
def Literal.neg (τ_int : IntTy) (n : BitVec τ_int.width) : Literal.Val :=
  .int τ_int (BitVec.ofNat τ_int.width ((2 ^ τ_int.width - n.toNat) % 2 ^ τ_int.width))

/-- `shift(⊙_shift, n : τ_int, m : τ'_int)`, with `w = width(τ_int)` and the
    shift amount `k = m mod w`, the bit vectors being read as natural numbers:
    `shift(<<, n : τ_int, m : τ'_int) := ((n · 2^k) mod 2^w) : τ_int` and
    `shift(>>, n : τ_int, m : τ'_int) := (⌊to_int(n : τ_int) / 2^k⌋ mod 2^w) : τ_int`,
    where `to_int` is `Literal.toInt` (the mechanization's precise rendering). -/
@[typst "lvshift" [true, true, false, true, false] false]
def Literal.shift («⊙_shift» : ShiftOp) (τ_int : IntTy) (n : BitVec τ_int.width)
    (τ'_int : IntTy) (m : BitVec τ'_int.width) : Literal.Val :=
  let k := m.toNat % τ_int.width
  match «⊙_shift» with
  | .shl => .int τ_int (BitVec.ofNat τ_int.width ((n.toNat * 2 ^ k) % 2 ^ τ_int.width))
  | .shr => .int τ_int (BitVec.ofNat τ_int.width
      ((Int.fdiv (Literal.toInt τ_int n) (2 ^ k) % 2 ^ τ_int.width).toNat))

/-- `cast(τ_int, n : τ'_int) := (to_int(n : τ'_int) mod 2^w) : τ_int` with
    `w = width(τ_int)`, where `to_int` is `Literal.toInt` (the mechanization's
    precise rendering). -/
@[typst "lvcast" [true, true, false] false]
def Literal.cast (τ_int τ'_int : IntTy) (n : BitVec τ'_int.width) : Literal.Val :=
  .int τ_int (BitVec.ofNat τ_int.width
    ((Literal.toInt τ'_int n % 2 ^ τ_int.width).toNat))

/-- `cast(τ_int, false : bool) := 0 : τ_int` and
    `cast(τ_int, true : bool) := 1 : τ_int`. -/
@[typst "lvcastbool" [true, true] false]
def Literal.castBool (τ_int : IntTy) : Bool → Literal.Val
  | false => .int τ_int 0
  | true => .int τ_int 1

end BorrowCheck.BC

end
