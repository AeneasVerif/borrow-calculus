/-
  BorrowCheck.LLBC.Format — Pretty printing for LLBC
-/
import Lean
import BorrowCheck.LLBC.Env
import BorrowCheck.BC.EnvFormat

namespace BorrowCheck.LLBC

open Lean PrettyPrinter Delaborator SubExpr
open scoped BorrowCheck.BC

open Lean Parser Term in
def u32PrettyParser : Parser := num >> symbol "u32"

syntax:max (name := llbcU32Pretty) u32PrettyParser : term

open Lean Parser Term in
def i32PosPrettyParser : Parser := num >> symbol "i32"

syntax:max (name := llbcI32PosPretty) i32PosPrettyParser : term

open Lean Parser Term in
def i32NegPrettyParser : Parser := symbol "-" >> num >> symbol "i32"

syntax:max (name := llbcI32NegPretty) i32NegPrettyParser : term

open Lean Parser Term in
def botPrettyParser : Parser := symbol "⊥"

syntax:max (name := llbcBotPretty) botPrettyParser : term

private def identTerm (s : String) : Term :=
  ⟨Syntax.ident .none s.toRawSubstring (.mkSimple s) []⟩

private def parseTerm (s : String) : DelabM Term := do
  let env ← getEnv
  match Lean.Parser.runParserCategory env `term s with
  | .ok stx => pure ⟨stx⟩
  | .error _ => failure

private def delabArg (i : Nat) : Delab :=
  withNaryArg i delab

private def delabExpr (e : Expr) : DelabM Term :=
  withTheReader SubExpr (fun s => { s with expr := e }) delab

private def isValueAtomExpr (e : Expr) : Bool :=
  e.isAppOfArity ``BorrowCheck.LLBC.Value.bool 1 ||
  e.isAppOfArity ``BorrowCheck.LLBC.Value.u32 1 ||
  e.isAppOfArity ``BorrowCheck.LLBC.Value.i32 1 ||
  e.isAppOfArity ``BorrowCheck.LLBC.Value.bot 0 ||
  e.isAppOfArity ``BorrowCheck.LLBC.Value.mutLoan 1

@[app_delab BorrowCheck.LLBC.LoanId.mk]
def delabLoanId : Delab := do
  let some n := (← withNaryArg 0 getExpr).nat? | failure
  pure <| identTerm s!"ℓ{toSubscript n}"

@[app_delab BorrowCheck.LLBC.Value.bool]
def delabValueBool : Delab := do
  let e ← withNaryArg 0 getExpr
  if e.isConstOf ``Bool.true then
    parseTerm "true"
  else if e.isConstOf ``Bool.false then
    parseTerm "false"
  else
    failure

@[app_delab BorrowCheck.LLBC.Value.u32]
def delabValueU32 : Delab := do
  let some n ← Lean.Meta.getUInt32Value? (← withNaryArg 0 getExpr) | failure
  let num : Syntax := Syntax.mkNumLit (toString n)
  pure <| ⟨Syntax.node .none `BorrowCheck.LLBC.llbcU32Pretty #[num, .atom .none "u32"]⟩

@[app_delab BorrowCheck.LLBC.Value.i32]
def delabValueI32 : Delab := do
  let some n := (← withNaryArg 0 getExpr).int? | failure
  let digits : Syntax := Syntax.mkNumLit (toString n.natAbs)
  if n < 0 then
    pure <| ⟨Syntax.node .none `BorrowCheck.LLBC.llbcI32NegPretty #[.atom .none "-", digits, .atom .none "i32"]⟩
  else
    pure <| ⟨Syntax.node .none `BorrowCheck.LLBC.llbcI32PosPretty #[digits, .atom .none "i32"]⟩

@[app_delab BorrowCheck.LLBC.Value.pair]
def delabValuePair : Delab := do
  let v₁ ← delabArg 0
  let v₂ ← delabArg 1
  `(($v₁, $v₂))

@[app_delab BorrowCheck.LLBC.Value.mutLoan]
def delabValueMutLoan : Delab := do
  let l ← delabArg 0
  let ml := identTerm "ML"
  `($ml $l)

@[app_delab BorrowCheck.LLBC.Value.mutBorrow]
def delabValueMutBorrow : Delab := do
  let argExpr ← withNaryArg 1 getExpr
  let l ← delabArg 0
  let v ← delabArg 1
  let mb := identTerm "MB"
  if isValueAtomExpr argExpr then
    `($mb $l $v)
  else
    `($mb $l ($v))

@[app_delab BorrowCheck.LLBC.Value.box]
def delabValueBox : Delab := do
  let argExpr ← withNaryArg 0 getExpr
  let v ← delabArg 0
  let box := identTerm "Box"
  if isValueAtomExpr argExpr then
    `($box $v)
  else
    `($box ($v))

@[app_delab BorrowCheck.LLBC.Value.bot]
def delabValueBot : Delab := do
  pure <| ⟨Syntax.node .none `BorrowCheck.LLBC.llbcBotPretty #[.atom .none "⊥"]⟩

@[app_delab BorrowCheck.LLBC.TypedBinder.mk]
def delabTypedBinder : Delab := do
  let binder ← delabArg 0
  let ty ← delabArg 1
  `(($binder : $ty))

private def delabEnvEntry (e : Expr) : DelabM Term := do
  guard <| e.isAppOfArity ``Prod.mk 4
  let args := e.getAppArgs
  let binder ← delabExpr args[2]!
  let value ← delabExpr args[3]!
  `($binder ↦ $value)

private partial def delabEnvEntries (e : Expr) : DelabM (Array Term) := do
  if e.isAppOfArity ``List.nil 1 then
    pure #[]
  else
    guard <| e.isAppOfArity ``List.cons 3
    let args := e.getAppArgs
    let head ← delabEnvEntry args[1]!
    let tail ← delabEnvEntries args[2]!
    pure <| #[head] ++ tail

@[app_delab BorrowCheck.LLBC.Env.mk]
def delabEnv : Delab := do
  let bindingsExpr ← withNaryArg 0 getExpr
  let entries ← delabEnvEntries bindingsExpr
  `(⟪$[$entries],*⟫)

/-- Is this value an atom (no parens needed when used as argument)? -/
def Value.isAtom : Value → Bool
  | .bool _ | .u32 _ | .i32 _ | .bot | .mutLoan _ => true
  | _ => false

/-- Pretty-print an LLBC value in document style. -/
def Value.fmt : Value → String
  | .bool b => if b then "true" else "false"
  | .u32 n => s!"{n}u32"
  | .i32 n => s!"{n}i32"
  | .pair v1 v2 => s!"({v1.fmt}, {v2.fmt})"
  | .mutLoan l => s!"ML {l}"
  | .mutBorrow l v =>
    let inner := v.fmt
    s!"MB {l} {if v.isAtom then inner else s!"({inner})"}"
  | .box v =>
    let inner := v.fmt
    s!"Box {if v.isAtom then inner else s!"({inner})"}"
  | .bot => "⊥"

instance : Repr Value where
  reprPrec v _ := Value.fmt v

instance : ToString Value where
  toString := Value.fmt

instance : Repr TypedBinder where
  reprPrec tb _ := s!"{tb.binder} : {tb.ty}"

instance : ToString TypedBinder where
  toString tb := s!"{tb.binder} : {tb.ty}"

/-- Pretty-print an LLBC environment with vertical binder listing. -/
def Env.fmt (env : Env) : String :=
  if env.bindings.isEmpty then "[]"
  else
    let lines := env.bindings.map fun (tb, v) => s!"  {tb} ↦ {v}"
    String.intercalate "\n" lines

instance : Repr Env where
  reprPrec env _ := Env.fmt env

instance : ToString Env where
  toString := Env.fmt

-- ═══════════════════════════════════════════════════════════════════════════
-- Tests
-- ═══════════════════════════════════════════════════════════════════════════

private def l0 : LoanId := ⟨0⟩
private def l1 : LoanId := ⟨1⟩

/--
info: true
-/
#guard_msgs in #eval Value.bool true

/--
info: ℓ₀ : LoanId
-/
#guard_msgs in #check (LoanId.mk 0 : LoanId)

/--
info: true : Value
-/
#guard_msgs in #check (Value.bool true : Value)

/--
info: 42u32
-/
#guard_msgs in #eval Value.u32 42

/--
info: 42u32 : Value
-/
#guard_msgs in #check (Value.u32 42 : Value)

/--
info: -7i32 : Value
-/
#guard_msgs in #check (Value.i32 (-7) : Value)

/--
info: (true, 0u32)
-/
#guard_msgs in #eval Value.pair (.bool true) (.u32 0)

/--
info: (true, 0u32) : Value
-/
#guard_msgs in #check (Value.pair (.bool true) (.u32 0) : Value)

/--
info: ML ℓ₀
-/
#guard_msgs in #eval Value.mutLoan l0

/--
info: ML ℓ₀ : Value
-/
#guard_msgs in #check (Value.mutLoan (LoanId.mk 0) : Value)

/--
info: MB ℓ₀ 0u32
-/
#guard_msgs in #eval Value.mutBorrow l0 (.u32 0)

/--
info: MB ℓ₀ (Box 0u32) : Value
-/
#guard_msgs in #check (Value.mutBorrow (LoanId.mk 0) (.box (.u32 0)) : Value)

/--
info: Box 0u32
-/
#guard_msgs in #eval Value.box (.u32 0)

/--
info: Box (MB ℓ₀ 0u32) : Value
-/
#guard_msgs in #check (Value.box (Value.mutBorrow (LoanId.mk 0) (.u32 0)) : Value)

/--
info: ⊥
-/
#guard_msgs in #eval Value.bot

/--
info: ⊥ : Value
-/
#guard_msgs in #check (Value.bot : Value)

/--
info: MB ℓ₀ ML ℓ₁
-/
#guard_msgs in #eval Value.mutBorrow l0 (.mutLoan l1)

/--
info: (x : «u32») : TypedBinder
-/
#guard_msgs in #check (TypedBinder.mk (.named "x") (.lit .u32) : TypedBinder)

private def testEnv : Env := ⟨[
  (⟨.named "x", .lit .u32⟩, Value.u32 0),
  (⟨.named "p", .mutBorrow ⟨"a"⟩ (.lit .u32) (.lit .u32)⟩, Value.mutBorrow l0 (.u32 0)),
  (⟨.anon, .lit .bool⟩, Value.bot)
]⟩

/--
info:   x : u32 ↦ 0u32
  p : &'a mut (u32 | u32) ↦ MB ℓ₀ 0u32
  _ : bool ↦ ⊥
-/
#guard_msgs in #eval testEnv

/--
info: private def BorrowCheck.LLBC.testEnv : Env :=
⟪
  (x : «u32») ↦ 0u32,
  (p : &'a mut («u32» | «u32»)) ↦ MB l0 0u32,
  (_ : bool) ↦ ⊥
⟫
-/
#guard_msgs in #print testEnv

end BorrowCheck.LLBC
