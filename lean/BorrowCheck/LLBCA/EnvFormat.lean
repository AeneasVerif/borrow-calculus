/-
  BorrowCheck.LLBCA.Format — Pretty printing for LLBC^α
-/
import Lean
import BorrowCheck.LLBCA.Env
import BorrowCheck.LLBC.EnvFormat

namespace BorrowCheck.LLBCA

open Lean PrettyPrinter Delaborator SubExpr
open scoped BorrowCheck.BC

scoped syntax:lead "MB" term term " (" term " | " term ")" : term
scoped syntax:lead (name := llbcaShrLoan) "SL" term ppSpace term ppSpace term : term
scoped syntax:lead (name := llbcaShrBorrow) "SB" term term ppSpace "(" term " | " term ")" : term
scoped syntax:lead "⊥" "(" term ")" : term

open scoped BorrowCheck.LLBCA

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
  e.isAppOfArity ``BorrowCheck.LLBCA.Value.bool 1 ||
  e.isAppOfArity ``BorrowCheck.LLBCA.Value.u32 1 ||
  e.isAppOfArity ``BorrowCheck.LLBCA.Value.i32 1 ||
  e.isAppOfArity ``BorrowCheck.LLBCA.Value.bot 1 ||
  e.isAppOfArity ``BorrowCheck.LLBCA.Value.mutLoan 3 ||
  e.isAppOfArity ``BorrowCheck.LLBCA.Value.shrLoan 3

@[app_delab BorrowCheck.LLBCA.Value.bool]
def delabValueBool : Delab := do
  let e ← withNaryArg 0 getExpr
  if e.isConstOf ``Bool.true then
    parseTerm "true"
  else if e.isConstOf ``Bool.false then
    parseTerm "false"
  else
    failure

@[app_delab BorrowCheck.LLBCA.Value.u32]
def delabValueU32 : Delab := do
  let some n ← Lean.Meta.getUInt32Value? (← withNaryArg 0 getExpr) | failure
  parseTerm s!"{n}u32"

@[app_delab BorrowCheck.LLBCA.Value.i32]
def delabValueI32 : Delab := do
  let some n := (← withNaryArg 0 getExpr).int? | failure
  parseTerm s!"{n}i32"

@[app_delab BorrowCheck.LLBCA.Value.pair]
def delabValuePair : Delab := do
  let v₁ ← delabArg 0
  let v₂ ← delabArg 1
  `(($v₁, $v₂))

@[app_delab BorrowCheck.LLBCA.Value.mutLoan]
def delabValueMutLoan : Delab := do
  let l ← delabArg 0
  let α ← delabArg 1
  let τ ← delabArg 2
  let ml := identTerm "ML"
  `($ml $l $α $τ)

@[app_delab BorrowCheck.LLBCA.Value.mutBorrow]
def delabValueMutBorrow : Delab := do
  let argExpr ← withNaryArg 3 getExpr
  let l ← delabArg 0
  let α ← delabArg 1
  let τ ← delabArg 2
  let v ← delabArg 3
  let mb := identTerm "MB"
  if isValueAtomExpr argExpr then
    `($mb $l $α $τ $v)
  else
    `($mb $l $α $τ ($v))

@[app_delab BorrowCheck.LLBCA.Value.shrLoan]
def delabValueShrLoan : Delab := do
  let argExpr ← withNaryArg 2 getExpr
  let l ← delabArg 0
  let α ← delabArg 1
  let v ← delabArg 2
  let v' : Term ←
    if isValueAtomExpr argExpr then
      pure v
    else
      `(($v))
  if isValueAtomExpr argExpr then
    pure <| ⟨Syntax.node .none `BorrowCheck.LLBCA.llbcaShrLoan #[.atom .none "SL", l.raw, α.raw, v'.raw]⟩
  else
    pure <| ⟨Syntax.node .none `BorrowCheck.LLBCA.llbcaShrLoan #[.atom .none "SL", l.raw, α.raw, v'.raw]⟩

@[app_delab BorrowCheck.LLBCA.Value.shrBorrow]
def delabValueShrBorrow : Delab := do
  let l ← delabArg 0
  let α ← delabArg 1
  let promise ← delabArg 2
  let cur ← delabArg 3
  pure <| ⟨Syntax.node .none `BorrowCheck.LLBCA.llbcaShrBorrow
    #[.atom .none "SB", l.raw, α.raw, .atom .none "(", promise.raw, .atom .none "|", cur.raw, .atom .none ")"]⟩

@[app_delab BorrowCheck.LLBCA.Value.box]
def delabValueBox : Delab := do
  let argExpr ← withNaryArg 0 getExpr
  let v ← delabArg 0
  let box := identTerm "Box"
  if isValueAtomExpr argExpr then
    `($box $v)
  else
    `($box ($v))

@[app_delab BorrowCheck.LLBCA.Value.bot]
def delabValueBot : Delab := do
  let τ ← delabArg 0
  `(⊥($τ))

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

@[app_delab BorrowCheck.LLBCA.Env.mk]
def delabEnv : Delab := do
  let bindingsExpr ← withNaryArg 0 getExpr
  let entries ← delabEnvEntries bindingsExpr
  `(⟪$[$entries],*⟫)

/-- Is this value an atom (no parens needed when used as argument)? -/
def Value.isAtom : Value → Bool
  | .bool _ | .u32 _ | .i32 _ | .bot _ | .mutLoan .. | .shrLoan .. => true
  | _ => false

/-- Pretty-print an LLBC^α value in document style. -/
def Value.fmt : Value → String
  | .bool b => if b then "true" else "false"
  | .u32 n => s!"{n}u32"
  | .i32 n => s!"{n}i32"
  | .pair v1 v2 => s!"({v1.fmt}, {v2.fmt})"
  | .mutLoan l α τ => s!"ML {l} {α} {τ}"
  | .mutBorrow l α τp vc =>
    s!"MB {l} {α} ({τp} | {vc.fmt})"
  | .shrLoan l α v =>
    let inner := v.fmt
    s!"SL {l} {α} {if v.isAtom then inner else s!"({inner})"}"
  | .shrBorrow l α promise cur =>
    s!"SB {l} {α} ({promise.fmt} | {cur.fmt})"
  | .box v =>
    let inner := v.fmt
    s!"Box {if v.isAtom then inner else s!"({inner})"}"
  | .bot τ => s!"⊥({τ})"

instance : Repr Value where
  reprPrec v _ := Value.fmt v

instance : ToString Value where
  toString := Value.fmt

/-- Pretty-print an LLBC^α environment with vertical binder listing. -/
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
private def α : Lifetime := ⟨"α"⟩
private def β : Lifetime := ⟨"β"⟩

/--
info: true
-/
#guard_msgs in #eval Value.bool true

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
info: ML ℓ₀ 'α u32
-/
#guard_msgs in #eval Value.mutLoan l0 α (.lit .u32)

/--
info: ML ℓ₀ α «u32» : Value
-/
#guard_msgs in #check (Value.mutLoan (LLBC.LoanId.mk 0) α (.lit .u32) : Value)

/--
info: MB ℓ₀ 'α (u32 | 0u32)
-/
#guard_msgs in #eval Value.mutBorrow l0 α (.lit .u32) (.u32 0)

/--
info: SL ℓ₀ 'α 0u32
-/
#guard_msgs in #eval Value.shrLoan l0 α (.u32 0)

/--
info: SL ℓ₀ α 0u32 : Value
-/
#guard_msgs in #check (Value.shrLoan (LLBC.LoanId.mk 0) α (.u32 0) : Value)

/--
info: SB ℓ₀ 'α (0u32 | 0u32)
-/
#guard_msgs in #eval Value.shrBorrow l0 α (.u32 0) (.u32 0)

/--
info: SB ℓ₀ α (0u32 | SL ℓ₁ β 0u32) : Value
-/
#guard_msgs in #check
  (Value.shrBorrow (LLBC.LoanId.mk 0) α (.u32 0) (Value.shrLoan (LLBC.LoanId.mk 1) β (.u32 0)) : Value)

/--
info: «MB» ℓ₀ α «u32» (ML ℓ₁ β «u32») : Value
-/
#guard_msgs in #check
  (Value.mutBorrow (LLBC.LoanId.mk 0) α (.lit .u32) (Value.mutLoan (LLBC.LoanId.mk 1) β (.lit .u32)) : Value)

/--
info: Box 0u32
-/
#guard_msgs in #eval Value.box (.u32 0)

/--
info: Box («MB» ℓ₀ α «u32» 0u32) : Value
-/
#guard_msgs in #check
  (Value.box (Value.mutBorrow (LLBC.LoanId.mk 0) α (.lit .u32) (.u32 0)) : Value)

/--
info: ⊥(u32)
-/
#guard_msgs in #eval Value.bot (.lit .u32)

/--
info: ⊥(«u32») : Value
-/
#guard_msgs in #check (Value.bot (.lit .u32) : Value)

/--
info: MB ℓ₀ 'α (u32 | ML ℓ₁ 'β u32)
-/
#guard_msgs in #eval Value.mutBorrow l0 α (.lit .u32) (Value.mutLoan l1 β (.lit .u32))

/--
info: SB ℓ₀ 'α (0u32 | SL ℓ₁ 'β 0u32)
-/
#guard_msgs in #eval Value.shrBorrow l0 α (.u32 0) (Value.shrLoan l1 β (.u32 0))

private def testEnv : Env := ⟨[
  (⟨.named "x", .lit .u32⟩, Value.u32 0),
  (⟨.named "p", .mutBorrow α (.lit .u32) (.lit .u32)⟩,
    Value.mutBorrow l0 α (.lit .u32) (Value.mutLoan l1 β (.lit .u32))),
  (⟨.anon, .lit .bool⟩, Value.bot (.lit .bool))
]⟩

/--
info:   x : u32 ↦ 0u32
  p : &'α mut (u32 | u32) ↦ MB ℓ₀ 'α (u32 | ML ℓ₁ 'β u32)
  _ : bool ↦ ⊥(bool)
-/
#guard_msgs in #eval testEnv

/--
info: private def BorrowCheck.LLBCA.testEnv : Env :=
⟪
  (x : «u32») ↦ 0u32,
  (p : &α mut («u32» | «u32»)) ↦ «MB» l0 α «u32» (ML l1 β «u32»),
  (_ : bool) ↦ ⊥(bool)
⟫
-/
#guard_msgs in #print testEnv

end BorrowCheck.LLBCA
