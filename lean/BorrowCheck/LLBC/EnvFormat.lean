/-
  BorrowCheck.LLBC.Format — Pretty printing for LLBC
-/
import Lean
import BorrowCheck.LLBC.Env
import BorrowCheck.BC.EnvFormat

namespace BorrowCheck.BC

open Lean PrettyPrinter Delaborator SubExpr

private def identTerm (s : String) : Term :=
  ⟨Syntax.ident .none s.toRawSubstring (.mkSimple s) []⟩

private def getStringArg (i : Nat) : DelabM String := do
  let .lit (.strVal s) ← withNaryArg i getExpr | failure
  pure s

@[app_delab BorrowCheck.BC.Binder.named]
def delabBinderNamed : Delab := do
  let name ← getStringArg 0
  pure <| identTerm name

@[app_delab BorrowCheck.BC.Binder.anon]
def delabBinderAnon : Delab := do
  pure <| identTerm "_"

-- ── Binder formatting ───────────────────────────────────────────────────────

instance : Repr Binder where
  reprPrec b _ :=
    match b with
    | .named s => s
    | .anon => "_"

instance : ToString Binder where
  toString b :=
    match b with
    | .named s => s
    | .anon => "_"

/--
info: x : Binder
-/
#guard_msgs in #check (Binder.named "x" : Binder)

/--
info: _ : Binder
-/
#guard_msgs in #check (Binder.anon : Binder)

end BorrowCheck.BC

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
  e.isAppOfArity ``BorrowCheck.LLBC.Value.lit 1 ||
  e.isAppOfArity ``BorrowCheck.LLBC.Value.bot 1

@[app_delab BorrowCheck.LLBC.LoanId.mk]
def delabLoanId : Delab := do
  let some n := (← withNaryArg 0 getExpr).nat? | failure
  pure <| identTerm s!"ℓ{toSubscript n}"

@[app_delab BorrowCheck.LLBC.BoxId.mk]
def delabBoxId : Delab := do
  let some n := (← withNaryArg 0 getExpr).nat? | failure
  pure <| identTerm s!"id_box{toSubscript n}"

@[app_delab BorrowCheck.LLBC.Value.lit]
def delabValueLit : Delab := do
  delabArg 0

@[app_delab BorrowCheck.LLBC.Value.mutLoan]
def delabValueMutLoan : Delab := do
  let l ← delabArg 0
  let τ ← delabArg 1
  let ml := identTerm "ML"
  `($ml $l ($τ))

@[app_delab BorrowCheck.LLBC.Value.cyclicMutLoan]
def delabValueCyclicMutLoan : Delab := do
  let l ← delabArg 0
  let τ ← delabArg 1
  let cml := identTerm "CML"
  `($cml $l ($τ))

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

@[app_delab BorrowCheck.LLBC.Value.cyclicMutBorrow]
def delabValueCyclicMutBorrow : Delab := do
  let argExpr ← withNaryArg 2 getExpr
  let l ← delabArg 0
  let τ ← delabArg 1
  let v ← delabArg 2
  let cmb := identTerm "CMB"
  if isValueAtomExpr argExpr then
    `($cmb $l ($τ) $v)
  else
    `($cmb $l ($τ) ($v))

@[app_delab BorrowCheck.LLBC.Value.shrLoan]
def delabValueShrLoan : Delab := do
  let argExpr ← withNaryArg 1 getExpr
  let l ← delabArg 0
  let v ← delabArg 1
  let sl := identTerm "SL"
  if isValueAtomExpr argExpr then
    `($sl $l $v)
  else
    `($sl $l ($v))

@[app_delab BorrowCheck.LLBC.Value.resBorrow]
def delabValueResBorrow : Delab := do
  let ℓ ← delabArg 0
  let τ ← delabArg 1
  let rb := identTerm "RB"
  `($rb $ℓ ($τ))

@[app_delab BorrowCheck.LLBC.Value.cyclicResBorrow]
def delabValueCyclicResBorrow : Delab := do
  let ℓ ← delabArg 0
  let τ ← delabArg 1
  let crb := identTerm "CRB"
  `($crb $ℓ ($τ))

@[app_delab BorrowCheck.LLBC.Value.resLoan]
def delabValueResLoan : Delab := do
  let ℓ ← delabArg 0
  let v ← delabArg 1
  let τ ← delabArg 2
  let rl := identTerm "RL"
  `($rl $ℓ ($v) ($τ))

@[app_delab BorrowCheck.LLBC.Value.cyclicResLoan]
def delabValueCyclicResLoan : Delab := do
  let ℓ ← delabArg 0
  let τ ← delabArg 1
  let v ← delabArg 2
  let crl := identTerm "CRL"
  `($crl $ℓ ($τ) ($v))

@[app_delab BorrowCheck.LLBC.Value.shrBorrow]
def delabValueShrBorrow : Delab := do
  let l ← delabArg 0
  let P ← delabArg 1
  let τ ← delabArg 2
  let sb := identTerm "SB"
  `($sb $l $P ($τ))

@[app_delab BorrowCheck.LLBC.Value.box]
def delabValueBox : Delab := do
  let argExpr ← withNaryArg 1 getExpr
  let id_box ← delabArg 0
  let v ← delabArg 1
  let box := identTerm "Box"
  if isValueAtomExpr argExpr then
    `($box $id_box $v)
  else
    `($box $id_box ($v))

@[app_delab BorrowCheck.LLBC.Value.bot]
def delabValueBot : Delab := do
  let τ ← delabArg 0
  `(⊥($τ))

@[app_delab BorrowCheck.LLBC.Value.adt]
def delabValueAdt : Delab := do
  let T ← delabArg 0
  let n ← delabArg 1
  let τs ← delabArg 2
  let vs ← delabArg 3
  let adt := identTerm "Adt"
  `($adt $T ($n) ($τs) ($vs))

private def delabEnvEntry (e : Expr) : DelabM Term := do
  if e.isAppOfArity ``BorrowCheck.LLBC.EnvElem.frame 0 then
    return identTerm "Frame"
  guard <| e.isAppOfArity ``BorrowCheck.LLBC.EnvElem.binding 2
  let args := e.getAppArgs
  let binder ← delabExpr args[0]!
  let value ← delabExpr args[1]!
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
  | .lit _ | .tuple _ | .bot _ => true
  | _ => false

/-- Pretty-print an LLBC value in document style. -/
def Value.fmt : Value → String
  | .lit lv => lv.fmt
  | .tuple vs => s!"({String.intercalate ", " (vs.map Value.fmt)})"
  | .mutLoan l τ => s!"ML {l} ({τ})"
  | .cyclicMutLoan l τ => s!"CML {l} ({τ})"
  | .mutBorrow l v =>
    let inner := v.fmt
    s!"MB {l} {if v.isAtom then inner else s!"({inner})"}"
  | .cyclicMutBorrow l τ v =>
    let inner := v.fmt
    s!"CMB {l} ({τ}) {if v.isAtom then inner else s!"({inner})"}"
  | .resBorrow ℓ τ => s!"RB {ℓ} ({τ})"
  | .cyclicResBorrow ℓ τ => s!"CRB {ℓ} ({τ})"
  | .resLoan ℓ v τ => s!"RL {ℓ} ({v.fmt}) ({τ})"
  | .cyclicResLoan ℓ τ v => s!"CRL {ℓ} ({τ}) ({v.fmt})"
  | .shrLoan l v =>
    let inner := v.fmt
    s!"SL {l} {if v.isAtom then inner else s!"({inner})"}"
  | .shrBorrow l τ => s!"SB {l} ({τ})"
  | .box id_box v =>
    let inner := v.fmt
    s!"Box {id_box} {if v.isAtom then inner else s!"({inner})"}"
  | .adt T n τs vs =>
    s!"Adt {T} {n} ({String.intercalate ", " (τs.map BC.Value.fmt)}) \
      ({String.intercalate ", " (vs.map Value.fmt)})"
  | .bot τ => s!"⊥({τ})"
  | .fnPtr f τs => s!"FnPtr {f} ⟨{String.intercalate ", " (τs.map BC.Value.fmt)}⟩"

instance : Repr Value where
  reprPrec v _ := Value.fmt v

instance : ToString Value where
  toString := Value.fmt

/-- Pretty-print an LLBC environment with vertical binder listing. -/
def Env.fmt (env : Env) : String :=
  if env.elems.isEmpty then "[]"
  else
    let lines := env.elems.map fun e =>
      match e with
      | .binding b v => s!"  {b} ↦ {v}"
      | .frame => "  Frame"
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
#guard_msgs in #eval Value.lit (.bool true)

/--
info: ℓ₀ : LoanId
-/
#guard_msgs in #check (LoanId.mk 0 : LoanId)

/--
info: true : Value
-/
#guard_msgs in #check (Value.lit (.bool true) : Value)

/--
info: 42u32
-/
#guard_msgs in #eval Value.lit (.int .u32 42)

/--
info: 42u32 : Value
-/
#guard_msgs in #check (Value.lit (.int .u32 42) : Value)

/--
info: -7i32 : Value
-/
#guard_msgs in #check (Value.lit (.int .i32 (-7)) : Value)

/--
info: (true, 0u32)
-/
#guard_msgs in #eval Value.tuple [.lit (.bool true), .lit (.int .u32 0)]

/--
info: Value.tuple [true, 0u32] : Value
-/
#guard_msgs in #check (Value.tuple [.lit (.bool true), .lit (.int .u32 0)] : Value)

/--
info: ML ℓ₀ (u32)
-/
#guard_msgs in #eval Value.mutLoan l0 (.lit (.int .u32))

/--
info: ML ℓ₀ («u32») : Value
-/
#guard_msgs in #check (Value.mutLoan (LoanId.mk 0) (.lit (.int .u32)) : Value)

/--
info: MB ℓ₀ 0u32
-/
#guard_msgs in #eval Value.mutBorrow l0 (.lit (.int .u32 0))

/--
info: MB ℓ₀ (Box id_box₀ 0u32) : Value
-/
#guard_msgs in #check (Value.mutBorrow (LoanId.mk 0) (.box ⟨0⟩ (.lit (.int .u32 0))) : Value)

/--
info: Box id_box₀ 0u32
-/
#guard_msgs in #eval Value.box ⟨0⟩ (.lit (.int .u32 0))

/--
info: Box id_box₀ (MB ℓ₀ 0u32) : Value
-/
#guard_msgs in #check (Value.box ⟨0⟩ (Value.mutBorrow (LoanId.mk 0) (.lit (.int .u32 0))) : Value)

/--
info: ⊥(u32)
-/
#guard_msgs in #eval Value.bot (.lit (.int .u32))

/--
info: ⊥(«u32») : Value
-/
#guard_msgs in #check (Value.bot (.lit (.int .u32)) : Value)

/--
info: MB ℓ₀ (ML ℓ₁ (u32))
-/
#guard_msgs in #eval Value.mutBorrow l0 (.mutLoan l1 (.lit (.int .u32)))

/--
info: SL ℓ₀ 7u32
-/
#guard_msgs in #eval Value.shrLoan l0 (.lit (.int .u32 7))

/--
info: SB ℓ₀ (u32)
-/
#guard_msgs in #eval Value.shrBorrow l0 (.lit (.int .u32))

/--
info: CML ℓ₀ (u32)
-/
#guard_msgs in #eval Value.cyclicMutLoan l0 (.lit (.int .u32))

/--
info: CMB ℓ₀ (&∅ mut (u32 | u32)) 7u32
-/
#guard_msgs in #eval Value.cyclicMutBorrow l0
  (.mutBorrow none (.lit (.int .u32)) (.lit (.int .u32))) (.lit (.int .u32 7))

/--
info: Adt T 0 (u32) (7u32)
-/
#guard_msgs in #eval Value.adt "T" 0 [.lit (.int .u32)] [.lit (.int .u32 7)]

/--
info: Adt Empty 0 () ()
-/
#guard_msgs in #eval Value.adt "Empty" 0 [] []

private def testEnv : Env := ⟨[
  .binding (.named "x") (.lit (.int .u32 0)),
  .binding (.named "p") (.mutBorrow l0 (.lit (.int .u32 0))),
  .frame,
  .binding (.named "outer") (.bot (.lit .bool))
]⟩

/--
info:   x ↦ 0u32
  p ↦ MB ℓ₀ 0u32
  Frame
  outer ↦ ⊥(bool)
-/
#guard_msgs in #eval testEnv

/--
info: private def BorrowCheck.LLBC.testEnv : Env :=
⟪
  x ↦ 0u32,
  p ↦ MB l0 0u32,
  Frame,
  outer ↦ ⊥(bool)
⟫
-/
#guard_msgs in #print testEnv

#guard testEnv.findVarPos "outer" = none
#guard (testEnv.lookup 2).isNone
#guard match testEnv.lookup 3 with
  | some (.bot (.lit .bool)) => true
  | _ => false

end BorrowCheck.LLBC
