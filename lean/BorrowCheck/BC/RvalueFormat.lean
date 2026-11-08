import Lean
import BorrowCheck.BC.Rvalue
import BorrowCheck.BC.Path
import BorrowCheck.BC.EnvFormat

namespace BorrowCheck.BC

open Lean PrettyPrinter Delaborator SubExpr
open scoped BorrowCheck.BC

declare_syntax_cat bcPathProj
syntax "*" : bcPathProj
syntax "↓" : bcPathProj
syntax ".0" : bcPathProj
syntax ".1" : bcPathProj
scoped syntax:max (name := bcPathNum) num bcPathProj+ : term
scoped syntax:max (name := bcPlace) ident bcPathProj+ : term
scoped syntax:max (name := bcLitValU32) num noWs "u32" : term
scoped syntax:max (name := bcLitValI32Pos) num noWs "i32" : term
scoped syntax:max (name := bcLitValI32Neg) "-" num noWs "i32" : term
scoped syntax:lead (name := bcMove) "move" ppSpace term : term
scoped syntax:lead (name := bcCopy) "copy" ppSpace term : term
scoped syntax:lead (name := bcMutBorrowRvalue) "&mut" ppSpace term : term
scoped syntax:lead (name := bcResBorrowRvalue) "&res" ppSpace term : term
scoped syntax:lead (name := bcShrBorrowRvalue) "&" term : term
scoped syntax:lead (name := bcBoxNew) "Box::new" "(" term ")" : term
/-- `op as τ_int`. The keyword is a non-reserved symbol, so that `as` remains
    usable as an identifier where this scope is open. -/
scoped syntax:50 (name := bcCast) term:51 &" as " term:51 : term

def PathElem.fmt : PathElem → String
  | .deref => "*"
  | .loan => "↓"
  | .field i => s!".{i}"

def Path.fmt (p : Path) : String :=
  match p.projs with
  | .field i :: rest =>
      toString p.pos ++ " " ++ String.join (s!".{i}" :: rest.map PathElem.fmt)
  | _ => toString p.pos ++ String.join (p.projs.map PathElem.fmt)

instance : Repr Path where
  reprPrec p _ := p.fmt

instance : ToString Path where
  toString := Path.fmt

instance (n : Nat) : OfNat Path n where
  ofNat := ⟨n, []⟩

def Proj.fmt : Proj → String
  | .deref => "*"
  | .tupleField i => s!".{i}"
  | .consField T n f => s!"{T}.C{n}.{f}"

def Place.fmt (p : Place) : String :=
  match p.projs with
  | .tupleField _ :: _ | .consField .. :: _ =>
      p.var ++ " " ++ String.join (p.projs.map Proj.fmt)
  | _ => p.var ++ String.join (p.projs.map Proj.fmt)

instance : Repr Place where
  reprPrec p _ := p.fmt

instance : ToString Place where
  toString := Place.fmt

def Operand.fmt : Operand → String
  | .move p => s!"move {p.fmt}"
  | .copy p => s!"copy {p.fmt}"
  | .lit l => l.fmt
  | .tuple ops => s!"({String.intercalate ", " (ops.map Operand.fmt)})"
  | .cons T n τs ops =>
      s!"{T}.C{n}⟨{String.intercalate ", " (τs.map Ty.fmt)}⟩({String.intercalate ", " (ops.map Operand.fmt)})"

instance : Repr Operand where
  reprPrec o _ := o.fmt

instance : ToString Operand where
  toString := Operand.fmt

def ArithOp.fmt : ArithOp → String
  | .add => "+"
  | .sub => "-"
  | .mul => "*"
  | .div => "/"
  | .rem => "%"

def CmpOp.fmt : CmpOp → String
  | .lt => "<"
  | .le => "≤"
  | .gt => ">"
  | .ge => "≥"
  | .eq => "=="
  | .ne => "!="

def BitOp.fmt : BitOp → String
  | .and => "&"
  | .or => "|"
  | .xor => "^"

def ShiftOp.fmt : ShiftOp → String
  | .shl => "<<"
  | .shr => ">>"

def BinOp.fmt : BinOp → String
  | .arith «⊙_arith» => «⊙_arith».fmt
  | .cmp «⊙_cmp» => «⊙_cmp».fmt
  | .bit «⊙_bit» => «⊙_bit».fmt
  | .shift «⊙_shift» => «⊙_shift».fmt

instance : Repr BinOp where
  reprPrec op _ := op.fmt

instance : ToString BinOp where
  toString := BinOp.fmt

def UnOp.fmt : UnOp → String
  | .not => "!"
  | .neg => "-"

instance : Repr UnOp where
  reprPrec op _ := op.fmt

instance : ToString UnOp where
  toString := UnOp.fmt

def Rvalue.fmt : Rvalue → String
  | .op o => o.fmt
  | .mutBorrow p => s!"&mut {p.fmt}"
  | .shrBorrow p => s!"&{p.fmt}"
  | .resBorrow p => s!"&res {p.fmt}"
  | .binOp bop o₁ o₂ => s!"{o₁.fmt} {bop.fmt} {o₂.fmt}"
  | .unOp uop o => s!"{uop.fmt}{o.fmt}"
  | .cast o τ_int => s!"{o.fmt} as {τ_int}"
  | .new o => s!"Box::new({o.fmt})"
  | .fnPtr f n ℓs τs =>
      let args := (ℓs.map toString) ++ (τs.map Ty.fmt)
      s!"for<{n}> {f}⟨{String.intercalate ", " args}⟩"

instance : Repr Rvalue where
  reprPrec r _ := r.fmt

instance : ToString Rvalue where
  toString := Rvalue.fmt

private def identTerm (s : String) : Term :=
  ⟨Syntax.ident .none s.toRawSubstring (.mkSimple s) []⟩

private def parseTerm (s : String) : DelabM Term := do
  let env ← getEnv
  match Lean.Parser.runParserCategory env `term s with
  | Except.ok stx => pure ⟨stx⟩
  | Except.error _ => failure

private def delabArg (i : Nat) : Delab :=
  withNaryArg i delab

private def getStringArg (i : Nat) : DelabM String := do
  match ← withNaryArg i getExpr with
  | .lit (.strVal s) => pure s
  | _ => failure

private unsafe def evalArgAs {α : Type} (constName : Name) (i : Nat) : DelabM α := do
  let e ← withNaryArg i getExpr
  Lean.Meta.evalExpr α (.const constName []) e

private unsafe def evalCurrentAs {α : Type} (constName : Name) : DelabM α := do
  let e ← getExpr
  Lean.Meta.evalExpr α (.const constName []) e

-- `#check`/`#print` use the compact path syntax requested for delaboration.
private def projDelabFmt : PathElem → String
  | .deref => "*"
  | .loan => "↓"
  | .field i => s!".{i}"

private def pathDelabFmt (var : Nat) (projs : List PathElem) : String :=
  match projs with
  | .field i :: rest =>
      toString var ++ " " ++ String.join (s!".{i}" :: rest.map projDelabFmt)
  | _ => toString var ++ String.join (projs.map projDelabFmt)

private def projSyntaxToTerm : TSyntax `bcPathProj → MacroM (TSyntax `term)
  | `(bcPathProj| *) => `(.deref)
  | `(bcPathProj| ↓) => `(.loan)
  | `(bcPathProj| .0) => `(.field 0)
  | `(bcPathProj| .1) => `(.field 1)
  | _ => Macro.throwUnsupported

scoped macro_rules
  | `(bcPathNum| $n:num $[$ps:bcPathProj]*) => do
      let projTerms ← ps.mapM projSyntaxToTerm
      let nTerm : TSyntax `term := ⟨n.raw⟩
      `(term| (Path.mk) $nTerm [ $projTerms,* ])

scoped macro_rules
  | `(bcPlace| $x:ident $[$ps:bcPathProj]*) => do
      let projTerms ← ps.mapM projSyntaxToTerm
      let xTerm : TSyntax `term := ⟨Syntax.mkStrLit x.getId.toString⟩
      `(term| (Place.mk) $xTerm [ $projTerms,* ])

private def placeElemDelabFmt : Proj → String
  | .deref => "*"
  | .tupleField i => s!".{i}"
  | .consField T n f => s!"{T}.C{n}.{f}"

private def placeDelabFmt (var : String) (elems : List Proj) : String :=
  match elems with
  | .tupleField _ :: _ | .consField .. :: _ =>
      var ++ " " ++ String.join (elems.map placeElemDelabFmt)
  | _ => var ++ String.join (elems.map placeElemDelabFmt)

private unsafe def exprToProj (e : Expr) : DelabM PathElem := do
  if e.isConstOf ``BorrowCheck.BC.PathElem.deref then
    pure .deref
  else if e.isConstOf ``BorrowCheck.BC.PathElem.loan then
    pure .loan
  else if e.isAppOfArity ``BorrowCheck.BC.PathElem.field 1 then
    let i ← Lean.Meta.evalExpr Nat (.const ``Nat []) e.getAppArgs[0]!
    pure (.field i)
  else
    failure

private unsafe def evalProjList (e : Expr) : DelabM (List PathElem) := do
  if e.isAppOfArity ``List.nil 1 then
    pure []
  else
    guard <| e.isAppOfArity ``List.cons 3
    let args := e.getAppArgs
    let head ← exprToProj args[1]!
    let tail ← evalProjList args[2]!
    pure (head :: tail)

private unsafe def exprToPlaceElem (e : Expr) : DelabM Proj := do
  if e.isConstOf ``BorrowCheck.BC.Proj.deref then
    pure .deref
  else if e.isAppOfArity ``BorrowCheck.BC.Proj.tupleField 1 then
    let i ← Lean.Meta.evalExpr Nat (.const ``Nat []) e.getAppArgs[0]!
    pure (.tupleField i)
  else if e.isAppOfArity ``BorrowCheck.BC.Proj.consField 3 then
    Lean.Meta.evalExpr Proj (.const ``BorrowCheck.BC.Proj []) e
  else
    failure

private unsafe def evalPlaceElemList (e : Expr) : DelabM (List Proj) := do
  if e.isAppOfArity ``List.nil 1 then
    pure []
  else
    guard <| e.isAppOfArity ``List.cons 3
    let args := e.getAppArgs
    let head ← exprToPlaceElem args[1]!
    let tail ← evalPlaceElemList args[2]!
    pure (head :: tail)

@[app_delab BorrowCheck.BC.Path.mk]
unsafe def delabPath : Delab := do
  try
    let path ← evalCurrentAs (α := Path) ``BorrowCheck.BC.Path
    let text := pathDelabFmt path.pos path.projs
    if path.projs.isEmpty then
      pure <| Syntax.mkNumLit (toString path.pos)
    else
      parseTerm text
  catch _ =>
    failure

@[app_delab BorrowCheck.BC.Proj.deref]
def delabPlaceElemDeref : Delab := do
  parseTerm "(.deref : Proj)"

@[app_delab BorrowCheck.BC.Proj.tupleField]
def delabPlaceElemField : Delab := do
  let i ← delabArg 0
  `((.field $i : Proj))

@[app_delab BorrowCheck.BC.Place.mk]
unsafe def delabPlace : Delab := do
  let var := ← getStringArg 0
  let elemsExpr ← withNaryArg 1 getExpr
  let elems ← evalPlaceElemList elemsExpr
  let text := placeDelabFmt var elems
  if elems.isEmpty then
    pure <| identTerm text
  else
    parseTerm text

@[app_delab BorrowCheck.BC.Operand.move]
def delabOperandMove : Delab := do
  let p ← delabArg 0
  `(move $p)

@[app_delab BorrowCheck.BC.Operand.copy]
def delabOperandCopy : Delab := do
  let p ← delabArg 0
  `(copy $p)

@[app_delab BorrowCheck.BC.Operand.lit]
def delabOperandLit : Delab := do
  delabArg 0

@[app_delab BorrowCheck.BC.Rvalue.op]
def delabRvalueOp : Delab := do
  delabArg 0

@[app_delab BorrowCheck.BC.Rvalue.mutBorrow]
def delabRvalueMutBorrow : Delab := do
  let p ← delabArg 0
  `(&mut $p)

@[app_delab BorrowCheck.BC.Rvalue.resBorrow]
def delabRvalueResBorrow : Delab := do
  let p ← delabArg 0
  `(&res $p)

@[app_delab BorrowCheck.BC.Rvalue.shrBorrow]
def delabRvalueShrBorrow : Delab := do
  let p ← delabArg 0
  pure <| ⟨Syntax.node .none `BorrowCheck.BC.bcShrBorrowRvalue #[.atom .none "&", p.raw]⟩

@[app_delab BorrowCheck.BC.Rvalue.binOp]
def delabRvalueBinOp : Delab := do
  let opExpr ← withNaryArg 0 getExpr
  let o₁ ← delabArg 1
  let o₂ ← delabArg 2
  guard (opExpr.isAppOfArity ``BorrowCheck.BC.BinOp.arith 1 ||
    opExpr.isAppOfArity ``BorrowCheck.BC.BinOp.cmp 1 ||
    opExpr.isAppOfArity ``BorrowCheck.BC.BinOp.bit 1 ||
    opExpr.isAppOfArity ``BorrowCheck.BC.BinOp.shift 1)
  let .const op _ := opExpr.appArg! | failure
  if op == ``BorrowCheck.BC.ArithOp.add then `($o₁ + $o₂)
  else if op == ``BorrowCheck.BC.ArithOp.sub then `($o₁ - $o₂)
  else if op == ``BorrowCheck.BC.ArithOp.mul then `($o₁ * $o₂)
  else if op == ``BorrowCheck.BC.ArithOp.div then `($o₁ / $o₂)
  else if op == ``BorrowCheck.BC.ArithOp.rem then `($o₁ % $o₂)
  else if op == ``BorrowCheck.BC.CmpOp.lt then `($o₁ < $o₂)
  else if op == ``BorrowCheck.BC.CmpOp.le then `($o₁ ≤ $o₂)
  else if op == ``BorrowCheck.BC.CmpOp.gt then `($o₁ > $o₂)
  else if op == ``BorrowCheck.BC.CmpOp.ge then `($o₁ ≥ $o₂)
  else if op == ``BorrowCheck.BC.CmpOp.eq then `($o₁ == $o₂)
  else if op == ``BorrowCheck.BC.CmpOp.ne then `($o₁ != $o₂)
  /- Lean's bitwise and shift notations: the single-character Rust operators of
     `BitOp.fmt` / `ShiftOp.fmt` would clash with existing term syntax (`&`
     borrows, `|` in set-builder and `fun` alternatives, `^` powers). -/
  else if op == ``BorrowCheck.BC.BitOp.and then `($o₁ &&& $o₂)
  else if op == ``BorrowCheck.BC.BitOp.or then `($o₁ ||| $o₂)
  else if op == ``BorrowCheck.BC.BitOp.xor then `($o₁ ^^^ $o₂)
  else if op == ``BorrowCheck.BC.ShiftOp.shl then `($o₁ <<< $o₂)
  else if op == ``BorrowCheck.BC.ShiftOp.shr then `($o₁ >>> $o₂)
  else failure

@[app_delab BorrowCheck.BC.Rvalue.unOp]
def delabRvalueUnOp : Delab := do
  let opExpr ← withNaryArg 0 getExpr
  let o ← delabArg 1
  if opExpr.isConstOf ``BorrowCheck.BC.UnOp.not then
    `(!$o)
  else if opExpr.isConstOf ``BorrowCheck.BC.UnOp.neg then
    `(-$o)
  else
    failure

@[app_delab BorrowCheck.BC.Rvalue.cast]
def delabRvalueCast : Delab := do
  let o ← delabArg 0
  let τ_int ← delabArg 1
  pure <| ⟨Syntax.node .none `BorrowCheck.BC.bcCast #[o.raw, .atom .none "as", τ_int.raw]⟩

@[app_delab BorrowCheck.BC.Rvalue.new]
def delabRvalueNew : Delab := do
  let o ← delabArg 0
  pure <| ⟨Syntax.node .none `BorrowCheck.BC.bcBoxNew
    #[.atom .none "Box::new", .atom .none "(", o.raw, .atom .none ")"]⟩

/--
info: 0 : Path
-/
#guard_msgs in #check (Path.mk 0 [] : Path)

/--
info: 0* : Path
-/
#guard_msgs in #check (Path.mk 0 [.deref] : Path)

/--
info: 0*.0 : Path
-/
#guard_msgs in #check (Path.mk 0 [.deref, .field 0] : Path)

/--
info: 0↓ : Path
-/
#guard_msgs in #check (Path.mk 0 [.loan] : Path)

/--
info: 0 .0 : Path
-/
#guard_msgs in #check (Path.mk 0 [.field 0] : Path)

/--
info: 0 .1 : Path
-/
#guard_msgs in #check (Path.mk 0 [.field 1] : Path)

/--
info: x : Place
-/
#guard_msgs in #check (Place.mk "x" [] : Place)

/--
info: x*.0 : Place
-/
#guard_msgs in #check (Place.mk "x" [.deref, .tupleField 0] : Place)

/--
info: x.0 : Place
-/
#guard_msgs in #check (Place.mk "x" [.tupleField 0] : Place)

/--
info: x.1 : Place
-/
#guard_msgs in #check (Place.mk "x" [.tupleField 1] : Place)

/--
info: move x
-/
#guard_msgs in #eval Operand.move (Place.mk "x" [])

/--
info: move x : Operand
-/
#guard_msgs in #check (Operand.move (Place.mk "x" []) : Operand)

/--
info: copy x*
-/
#guard_msgs in #eval Operand.copy (Place.mk "x" [.deref])

/--
info: 42u32
-/
#guard_msgs in #eval Operand.lit (.int .u32 42)

/--
info: true : Literal.Val
-/
#guard_msgs in #check (Literal.Val.bool true : Literal.Val)

/--
info: 42u32 : Literal.Val
-/
#guard_msgs in #check (Literal.Val.int .u32 42 : Literal.Val)

/--
info: 7i32 : Literal.Val
-/
#guard_msgs in #check (Literal.Val.int .i32 7 : Literal.Val)

/--
info: (move x, 0u32)
-/
#guard_msgs in #eval Operand.tuple [.move (Place.mk "x" []), .lit (.int .u32 0)]

/--
info: 42u32 : Operand
-/
#guard_msgs in #check (Operand.lit (.int .u32 42) : Operand)

/--
info: &mut x
-/
#guard_msgs in #eval Rvalue.mutBorrow (Place.mk "x" [])

/--
info: &mut x : Rvalue
-/
#guard_msgs in #check (Rvalue.mutBorrow (Place.mk "x" []) : Rvalue)

/--
info: &x
-/
#guard_msgs in #eval Rvalue.shrBorrow (Place.mk "x" [])

/--
info: &x : Rvalue
-/
#guard_msgs in #check (Rvalue.shrBorrow (Place.mk "x" []) : Rvalue)

/--
info: 1u32 + 2u32 : Rvalue
-/
#guard_msgs in
#check (Rvalue.binOp (.arith .add) (.lit (.int .u32 1)) (.lit (.int .u32 2)) : Rvalue)

/--
info: 1u32 ≤ 2u32 : Rvalue
-/
#guard_msgs in
#check (Rvalue.binOp (.cmp .le) (.lit (.int .u32 1)) (.lit (.int .u32 2)) : Rvalue)

/--
info: true != false : Rvalue
-/
#guard_msgs in
#check (Rvalue.binOp (.cmp .ne) (.lit (.bool true)) (.lit (.bool false)) : Rvalue)

/--
info: !true : Rvalue
-/
#guard_msgs in #check (Rvalue.unOp .not (.lit (.bool true)) : Rvalue)

/--
info: -move x : Rvalue
-/
#guard_msgs in #check (Rvalue.unOp .neg (.move (Place.mk "x" [])) : Rvalue)

/--
info: 1u32 &&& 2u32 : Rvalue
-/
#guard_msgs in
#check (Rvalue.binOp (.bit .and) (.lit (.int .u32 1)) (.lit (.int .u32 2)) : Rvalue)

/--
info: 1u32 <<< 2u32 : Rvalue
-/
#guard_msgs in
#check (Rvalue.binOp (.shift .shl) (.lit (.int .u32 1)) (.lit (.int .u32 2)) : Rvalue)

/--
info: true as IntTy.u8 : Rvalue
-/
#guard_msgs in #check (Rvalue.cast (.lit (.bool true)) .u8 : Rvalue)

/--
info: Box::new(move x)
-/
#guard_msgs in #eval Rvalue.new (.move (Place.mk "x" []))

/--
info: Box::new(move x) : Rvalue
-/
#guard_msgs in #check (Rvalue.new (.move (Place.mk "x" [])) : Rvalue)

end BorrowCheck.BC
