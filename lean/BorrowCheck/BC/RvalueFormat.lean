import Lean
import BorrowCheck.BC.Rvalue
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
scoped syntax:lead (name := bcShrBorrowRvalue) "&" term : term
scoped syntax:lead (name := bcBoxNew) "Box::new" "(" term ")" : term

def LitVal.fmt : LitVal → String
  | .bool b => if b then "true" else "false"
  | .u32 n => s!"{n}u32"
  | .i32 n => s!"{n}i32"

instance : Repr LitVal where
  reprPrec v _ := v.fmt

instance : ToString LitVal where
  toString := LitVal.fmt

def PathElem.fmt : PathElem → String
  | .deref => "*"
  | .loan => "↓"
  | .fst => ".0"
  | .snd => ".1"

def Path.fmt (p : Path) : String :=
  match p.projs with
  | .fst :: rest => toString p.pos ++ " " ++ String.join (".0" :: rest.map PathElem.fmt)
  | .snd :: rest => toString p.pos ++ " " ++ String.join (".1" :: rest.map PathElem.fmt)
  | _ => toString p.pos ++ String.join (p.projs.map PathElem.fmt)

instance : Repr Path where
  reprPrec p _ := p.fmt

instance : ToString Path where
  toString := Path.fmt

instance (n : Nat) : OfNat Path n where
  ofNat := ⟨n, []⟩

def Proj.fmt : Proj → String
  | .deref => "*"
  | .fst => ".0"
  | .snd => ".1"

def Place.fmt (p : Place) : String :=
  match p.elems with
  | .fst :: rest => p.var ++ " " ++ String.join (".0" :: rest.map Proj.fmt)
  | .snd :: rest => p.var ++ " " ++ String.join (".1" :: rest.map Proj.fmt)
  | _ => p.var ++ String.join (p.elems.map Proj.fmt)

instance : Repr Place where
  reprPrec p _ := p.fmt

instance : ToString Place where
  toString := Place.fmt

def Operand.fmt : Operand → String
  | .move p => s!"move {p.fmt}"
  | .copy p => s!"copy {p.fmt}"
  | .lit l => l.fmt
  | .pair o₁ o₂ => s!"({o₁.fmt}, {o₂.fmt})"

instance : Repr Operand where
  reprPrec o _ := o.fmt

instance : ToString Operand where
  toString := Operand.fmt

def BinOp.fmt : BinOp → String
  | .add => "+"
  | .sub => "-"

instance : Repr BinOp where
  reprPrec op _ := op.fmt

instance : ToString BinOp where
  toString := BinOp.fmt

def UnOp.fmt : UnOp → String
  | .neg => "!"

instance : Repr UnOp where
  reprPrec op _ := op.fmt

instance : ToString UnOp where
  toString := UnOp.fmt

def Rvalue.fmt : Rvalue → String
  | .op o => o.fmt
  | .mutBorrow p => s!"&mut {p.fmt}"
  | .shrBorrow p => s!"&{p.fmt}"
  | .binOp bop o₁ o₂ => s!"{o₁.fmt} {bop.fmt} {o₂.fmt}"
  | .unOp uop o => s!"{uop.fmt}{o.fmt}"
  | .new o => s!"Box::new({o.fmt})"

instance : Repr Rvalue where
  reprPrec r _ := r.fmt

instance : ToString Rvalue where
  toString := Rvalue.fmt

private def identTerm (s : String) : Term :=
  ⟨Syntax.ident .none s.toRawSubstring (.mkSimple s) []⟩

private def u32LitTerm (n : UInt32) : Term :=
  ⟨Syntax.node .none `BorrowCheck.BC.bcLitValU32 #[Syntax.mkNumLit (toString n), .atom .none "u32"]⟩

private def i32LitTerm (n : Int32) : Term :=
  let s := toString n
  if s.startsWith "-" then
    ⟨Syntax.node .none `BorrowCheck.BC.bcLitValI32Neg #[.atom .none "-", Syntax.mkNumLit (s.drop 1 |>.toString), .atom .none "i32"]⟩
  else
    ⟨Syntax.node .none `BorrowCheck.BC.bcLitValI32Pos #[Syntax.mkNumLit s, .atom .none "i32"]⟩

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
  | .fst => ".0"
  | .snd => ".1"

private def pathDelabFmt (var : Nat) (projs : List PathElem) : String :=
  match projs with
  | .fst :: rest => toString var ++ " " ++ String.join (".0" :: rest.map projDelabFmt)
  | .snd :: rest => toString var ++ " " ++ String.join (".1" :: rest.map projDelabFmt)
  | _ => toString var ++ String.join (projs.map projDelabFmt)

private def projSyntaxToTerm : TSyntax `bcPathProj → MacroM (TSyntax `term)
  | `(bcPathProj| *) => `(.deref)
  | `(bcPathProj| ↓) => `(.loan)
  | `(bcPathProj| .0) => `(.fst)
  | `(bcPathProj| .1) => `(.snd)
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
  | .fst => ".0"
  | .snd => ".1"

private def placeDelabFmt (var : String) (elems : List Proj) : String :=
  match elems with
  | .fst :: rest => var ++ " " ++ String.join (".0" :: rest.map placeElemDelabFmt)
  | .snd :: rest => var ++ " " ++ String.join (".1" :: rest.map placeElemDelabFmt)
  | _ => var ++ String.join (elems.map placeElemDelabFmt)

private def exprToProj (e : Expr) : DelabM PathElem := do
  if e.isConstOf ``BorrowCheck.BC.PathElem.deref then
    pure .deref
  else if e.isConstOf ``BorrowCheck.BC.PathElem.loan then
    pure .loan
  else if e.isConstOf ``BorrowCheck.BC.PathElem.fst then
    pure .fst
  else if e.isConstOf ``BorrowCheck.BC.PathElem.snd then
    pure .snd
  else
    failure

private partial def evalProjList (e : Expr) : DelabM (List PathElem) := do
  if e.isAppOfArity ``List.nil 1 then
    pure []
  else
    guard <| e.isAppOfArity ``List.cons 3
    let args := e.getAppArgs
    let head ← exprToProj args[1]!
    let tail ← evalProjList args[2]!
    pure (head :: tail)

private def exprToPlaceElem (e : Expr) : DelabM Proj := do
  if e.isConstOf ``BorrowCheck.BC.Proj.deref then
    pure .deref
  else if e.isConstOf ``BorrowCheck.BC.Proj.fst then
    pure .fst
  else if e.isConstOf ``BorrowCheck.BC.Proj.snd then
    pure .snd
  else
    failure

private partial def evalPlaceElemList (e : Expr) : DelabM (List Proj) := do
  if e.isAppOfArity ``List.nil 1 then
    pure []
  else
    guard <| e.isAppOfArity ``List.cons 3
    let args := e.getAppArgs
    let head ← exprToPlaceElem args[1]!
    let tail ← evalPlaceElemList args[2]!
    pure (head :: tail)

@[app_delab BorrowCheck.BC.LitVal.bool]
def delabLitValBool : Delab := do
  let e ← withNaryArg 0 getExpr
  if e.isConstOf ``Bool.true then
    pure <| identTerm "true"
  else if e.isConstOf ``Bool.false then
    pure <| identTerm "false"
  else
    failure

@[app_delab BorrowCheck.BC.LitVal.u32]
unsafe def delabLitValU32 : Delab := do
  try
    let value ← evalCurrentAs (α := LitVal) ``BorrowCheck.BC.LitVal
    match value with
    | .u32 n => pure <| u32LitTerm n
    | _ => failure
  catch _ =>
    failure

@[app_delab BorrowCheck.BC.LitVal.i32]
unsafe def delabLitValI32 : Delab := do
  try
    let value ← evalCurrentAs (α := LitVal) ``BorrowCheck.BC.LitVal
    match value with
    | .i32 n => pure <| i32LitTerm n
    | _ => failure
  catch _ =>
    failure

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

@[app_delab BorrowCheck.BC.Proj.fst]
def delabPlaceElemFst : Delab := do
  parseTerm "(.fst : Proj)"

@[app_delab BorrowCheck.BC.Proj.snd]
def delabPlaceElemSnd : Delab := do
  parseTerm "(.snd : Proj)"

@[app_delab BorrowCheck.BC.Place.mk]
def delabPlace : Delab := do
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

@[app_delab BorrowCheck.BC.Operand.pair]
def delabOperandPair : Delab := do
  let o₁ ← delabArg 0
  let o₂ ← delabArg 1
  `(($o₁, $o₂))

@[app_delab BorrowCheck.BC.Rvalue.op]
def delabRvalueOp : Delab := do
  delabArg 0

@[app_delab BorrowCheck.BC.Rvalue.mutBorrow]
def delabRvalueMutBorrow : Delab := do
  let p ← delabArg 0
  `(&mut $p)

@[app_delab BorrowCheck.BC.Rvalue.shrBorrow]
def delabRvalueShrBorrow : Delab := do
  let p ← delabArg 0
  pure <| ⟨Syntax.node .none `BorrowCheck.BC.bcShrBorrowRvalue #[.atom .none "&", p.raw]⟩

@[app_delab BorrowCheck.BC.Rvalue.binOp]
def delabRvalueBinOp : Delab := do
  let opExpr ← withNaryArg 0 getExpr
  let o₁ ← delabArg 1
  let o₂ ← delabArg 2
  if opExpr.isConstOf ``BorrowCheck.BC.BinOp.add then
    `($o₁ + $o₂)
  else if opExpr.isConstOf ``BorrowCheck.BC.BinOp.sub then
    `($o₁ - $o₂)
  else
    failure

@[app_delab BorrowCheck.BC.Rvalue.unOp]
def delabRvalueUnOp : Delab := do
  let opExpr ← withNaryArg 0 getExpr
  let o ← delabArg 1
  if opExpr.isConstOf ``BorrowCheck.BC.UnOp.neg then
    `(!$o)
  else
    failure

@[app_delab BorrowCheck.BC.Rvalue.new]
def delabRvalueNew : Delab := do
  let o ← delabArg 0
  pure <| ⟨Syntax.node .none `BorrowCheck.BC.bcBoxNew #[.atom .none "Box::new", .atom .none "(", o.raw, .atom .none ")"]⟩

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
#guard_msgs in #check (Path.mk 0 [.deref, .fst] : Path)

/--
info: 0↓ : Path
-/
#guard_msgs in #check (Path.mk 0 [.loan] : Path)

/--
info: 0 .0 : Path
-/
#guard_msgs in #check (Path.mk 0 [.fst] : Path)

/--
info: 0 .1 : Path
-/
#guard_msgs in #check (Path.mk 0 [.snd] : Path)

/--
info: x : Place
-/
#guard_msgs in #check (Place.mk "x" [] : Place)

/--
info: x*.0 : Place
-/
#guard_msgs in #check (Place.mk "x" [.deref, .fst] : Place)

/--
info: x.0 : Place
-/
#guard_msgs in #check (Place.mk "x" [.fst] : Place)

/--
info: x.1 : Place
-/
#guard_msgs in #check (Place.mk "x" [.snd] : Place)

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
#guard_msgs in #eval Operand.lit (.u32 42)

/--
info: true : LitVal
-/
#guard_msgs in #check (LitVal.bool true : LitVal)

/--
info: 42u32 : LitVal
-/
#guard_msgs in #check (LitVal.u32 42 : LitVal)

/--
info: 7i32 : LitVal
-/
#guard_msgs in #check (LitVal.i32 7 : LitVal)

/--
info: (move x, 0u32)
-/
#guard_msgs in #eval Operand.pair (.move (Place.mk "x" [])) (.lit (.u32 0))

/--
info: 42u32 : Operand
-/
#guard_msgs in #check (Operand.lit (.u32 42) : Operand)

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
#guard_msgs in #check (Rvalue.binOp .add (.lit (.u32 1)) (.lit (.u32 2)) : Rvalue)

/--
info: !true : Rvalue
-/
#guard_msgs in #check (Rvalue.unOp .neg (.lit (.bool true)) : Rvalue)

/--
info: Box::new(move x)
-/
#guard_msgs in #eval Rvalue.new (.move (Place.mk "x" []))

/--
info: Box::new(move x) : Rvalue
-/
#guard_msgs in #check (Rvalue.new (.move (Place.mk "x" [])) : Rvalue)

end BorrowCheck.BC
