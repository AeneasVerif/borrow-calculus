/-
  BorrowCheck.LLBCA.EnvFormat — Pretty printing for LLBC^α
-/
import Lean
import BorrowCheck.LLBCA.Env
import BorrowCheck.LLBC.EnvFormat

namespace BorrowCheck.LLBCA

open Lean PrettyPrinter Delaborator SubExpr
open scoped BorrowCheck.BC

scoped syntax:lead "MB" term term " (" term " | " term ")" : term
scoped syntax:lead "⊥" "(" term "," term ")" : term

open scoped BorrowCheck.LLBCA

private def identTerm (s : String) : Term :=
  ⟨Syntax.ident .none s.toRawSubstring (.mkSimple s) []⟩

private def delabArg (i : Nat) : Delab :=
  withNaryArg i delab

private def delabExpr (e : Expr) : DelabM Term :=
  withTheReader SubExpr (fun s => { s with expr := e }) delab

private def isValueAtomExpr (e : Expr) : Bool :=
  e.isAppOfArity ``BorrowCheck.LLBCA.Value.lit 1 ||
  e.isAppOfArity ``BorrowCheck.LLBCA.Value.bot 2 ||
  e.isAppOfArity ``BorrowCheck.LLBCA.Value.mutLoan 6 ||
  e.isAppOfArity ``BorrowCheck.LLBCA.Value.deadMutBorrow 4 ||
  e.isAppOfArity ``BorrowCheck.LLBCA.Value.virtualMutLoan 5 ||
  e.isAppOfArity ``BorrowCheck.LLBCA.Value.fakeMutLoan 2 ||
  e.isAppOfArity ``BorrowCheck.LLBCA.Value.shrLoan 4 ||
  e.isAppOfArity ``BorrowCheck.LLBCA.Value.deadShrBorrow 3

@[app_delab BorrowCheck.LLBCA.Value.lit]
def delabValueLit : Delab := do
  delabArg 0

@[app_delab BorrowCheck.LLBCA.Value.mutLoan]
def delabValueMutLoan : Delab := do
  let l ← delabArg 0
  let α₀ ← delabArg 1
  let α ← delabArg 2
  let τ_f ← delabArg 3
  let τs ← delabArg 4
  let ml := identTerm "ML"
  `($ml $l $α₀ $α $τ_f $τs)

@[app_delab BorrowCheck.LLBCA.Value.mutBorrow]
def delabValueMutBorrow : Delab := do
  let argExpr ← withNaryArg 4 getExpr
  let l ← delabArg 0
  let α₀ ← delabArg 1
  let α ← delabArg 2
  let τ ← delabArg 3
  let v ← delabArg 4
  let mb := identTerm "MB"
  if isValueAtomExpr argExpr then
    `($mb $l $α₀ $α $τ $v)
  else
    `($mb $l $α₀ $α $τ ($v))

@[app_delab BorrowCheck.LLBCA.Value.virtualMutLoan]
def delabValueVirtualMutLoan : Delab := do
  let α₀ ← delabArg 0
  let α ← delabArg 1
  let v ← delabArg 2
  let τf ← delabArg 3
  let τs ← delabArg 4
  let vml := identTerm "VML"
  `($vml $α₀ $α $v $τf $τs)

@[app_delab BorrowCheck.LLBCA.Value.fakeMutLoan]
def delabValueFakeMutLoan : Delab := do
  let α ← delabArg 0
  let v ← delabArg 1
  let fml := identTerm "FML"
  `($fml $α $v)

@[app_delab BorrowCheck.LLBCA.Value.shrLoan]
def delabValueShrLoan : Delab := do
  let argExpr ← withNaryArg 3 getExpr
  let vis ← delabArg 0
  let l ← delabArg 1
  let α ← delabArg 2
  let v ← delabArg 3
  let sl := identTerm "SL"
  if isValueAtomExpr argExpr then
    `($sl $vis $l $α $v)
  else
    `($sl $vis $l $α ($v))

@[app_delab BorrowCheck.LLBCA.Value.shrBorrow]
def delabValueShrBorrow : Delab := do
  let l ← delabArg 0
  let p ← delabArg 1
  let α₀ ← delabArg 2
  let τ₀ ← delabArg 3
  let α ← delabArg 4
  let τ ← delabArg 5
  let sb := identTerm "SB"
  `($sb $l $p $α₀ $τ₀ $α $τ)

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
  let v ← delabArg 0
  let τ ← delabArg 1
  `(⊥($v, $τ))

private def delabEnvEntry (e : Expr) : DelabM Term := do
  if e.isAppOfArity ``BorrowCheck.LLBCA.EnvElem.frame 0 then
    return identTerm "Frame"
  guard <| e.isAppOfArity ``BorrowCheck.LLBCA.EnvElem.binding 2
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

@[app_delab BorrowCheck.LLBCA.Env.mk]
def delabEnv : Delab := do
  let bindingsExpr ← withNaryArg 0 getExpr
  let entries ← delabEnvEntries bindingsExpr
  `(⟪$[$entries],*⟫)

/-- Format a place projection. -/
def projFmt : BC.Proj → String
  | .deref => "*"
  | .field i => s!".{i}"

/-- Format a list of place projections. -/
def projsFmt (P : Projs) : String :=
  "[" ++ String.intercalate ", " (P.map projFmt) ++ "]"

/-- Is this value an atom (no parens needed when used as argument)? -/
def Value.isAtom : Value → Bool
  | .lit _ | .var .. | .bot .. | .mutLoan ..
  | .deadMutBorrow .. | .virtualMutLoan .. | .shrLoan .. | .deadShrBorrow .. => true
  | .cyclicMutLoan .. => true
  | .fakeMutLoan .. => true
  | _ => false

/-- Pretty-print an LLBC^α value in document style. -/
def Value.fmt : Value → String
  | .lit lv => lv.fmt
  | .var name v =>
    let inner := v.fmt
    s!"Var {name} {if v.isAtom then inner else s!"({inner})"}"
  | .tuple vs => s!"({String.intercalate ", " (vs.map Value.fmt)})"
  | .mutLoan vis l α₀ α τ_f τs => s!"ML {vis} {l} {α₀} {α} {τ_f} {τs}"
  | .mutBorrow l α₀ α τp vc =>
    s!"MB {l} {α₀} {α} ({τp} | {vc.fmt})"
  | .deadMutBorrow α τp τc v =>
      match v with
      | none => s!"DMB {α} ({τp} | {τc}) none"
      | some v => s!"DMB {α} ({τp} | {τc}) (some {v.fmt})"
  | .virtualMutLoan α₀ α v τ_f τs =>
    s!"VML {α₀} {α} {v.fmt} {τ_f} {τs}"
  | .fakeMutLoan α v => s!"FML {α} {v.fmt}"
  | .cyclicMutLoan vis l α τ_f τs => s!"CML {vis} {l} {α} {τ_f} {τs}"
  | .cyclicMutBorrow l β τp τc vc => s!"CMB {l} {β} ({τp} | {τc}) {vc.fmt}"
  | .shrLoan vis l α v =>
    let inner := v.fmt
    s!"SL {vis} {l} {α} {if v.isAtom then inner else s!"({inner})"}"
  | .shrBorrow l p α₀ τ₀ α τ =>
    s!"SB {l} {projsFmt p} {α₀} {τ₀} {α} {τ}"
  | .deadShrBorrow α τ v =>
      match v with
      | none => s!"DSB {α} {τ} none"
      | some v => s!"DSB {α} {τ} (some {v.fmt})"
  | .box v =>
    let inner := v.fmt
    s!"Box {if v.isAtom then inner else s!"({inner})"}"
  | .adt T n? cons αs τs vs =>
    let ctor := match n? with | none => "∅" | some n => toString n
    s!"Adt {T} {ctor} {cons} {αs} {τs} ({String.intercalate ", " (vs.map Value.fmt)})"
  | .bot v τ =>
    let inner := match v with | none => "∅" | some w => w.fmt
    s!"⊥({inner}, {τ})"

instance : Repr Value where
  reprPrec v _ := Value.fmt v

instance : ToString Value where
  toString := Value.fmt

/-- Pretty-print an LLBC^α environment with vertical binder listing. -/
def Env.fmt (env : Env) : String :=
  if env.elems.isEmpty then "[]"
  else
    let lines := env.elems.map fun e =>
      match e with
      | .binding tb v => s!"  {tb} ↦ {v}"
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
private def α : Lifetime := ⟨"α"⟩
private def β : Lifetime := ⟨"β"⟩

/--
info: true
-/
#guard_msgs in #eval Value.lit (.bool true)

/--
info: true : Value
-/
#guard_msgs in #check (Value.lit (.bool true) : Value)

/--
info: 42u32
-/
#guard_msgs in #eval Value.lit (.u32 42)

/--
info: (true, 0u32)
-/
#guard_msgs in #eval Value.tuple [.lit (.bool true), .lit (.u32 0)]

/--
info: ML true ℓ₀ 'α 'α u32 []
-/
#guard_msgs in #eval Value.mutLoan true l0 α α (.lit .u32) []

/--
info: MB ℓ₀ 'α (some 'α) (u32 | 0u32)
-/
#guard_msgs in #eval Value.mutBorrow l0 α (some α) (.lit .u32) (.lit (.u32 0))

/--
info: SL true ℓ₀ (some 'α) 0u32
-/
#guard_msgs in #eval Value.shrLoan true l0 (some α) (.lit (.u32 0))

/--
info: SB ℓ₀ [] 'α u32 (some 'α) u32
-/
#guard_msgs in
#eval Value.shrBorrow l0 [] α (.lit .u32) (some α) (.lit .u32)

/--
info: SB ℓ₀ [*] 'α u32 (some 'α) u32
-/
#guard_msgs in
#eval Value.shrBorrow l0 [.deref] α (.lit .u32) (some α) (.lit .u32)

/--
info: Box 0u32
-/
#guard_msgs in #eval Value.box (.lit (.u32 0))

/--
info: ⊥(∅, u32)
-/
#guard_msgs in #eval Value.bot none (.lit .u32)

/--
info: MB ℓ₀ 'α (some 'α) (u32 | ML true ℓ₁ 'β 'β u32 [])
-/
#guard_msgs in
#eval Value.mutBorrow l0 α (some α) (.lit .u32)
  (Value.mutLoan true l1 β β (.lit .u32) [])

/--
info: SL true ℓ₀ (some 'α) (MB ℓ₁ 'β (some 'β) (u32 | 0u32))
-/
#guard_msgs in
#eval Value.shrLoan true l0 (some α)
  (Value.mutBorrow l1 β (some β) (.lit .u32) (.lit (.u32 0)))

private def testEnv : Env := ⟨[
  .binding ⟨.named "x", .lit .u32⟩ (Value.lit (.u32 0)),
  .binding ⟨.named "p", .mutBorrow (some α) (.lit .u32) (.lit .u32)⟩
    (Value.mutBorrow l0 α (some α) (.lit .u32)
      (Value.mutLoan true l1 β β (.lit .u32) [])),
  .frame,
  .binding ⟨.anon, .lit .bool⟩ (Value.bot none (.lit .bool))
]⟩

/--
info:   x : u32 ↦ 0u32
  p : &'α mut (u32 | u32) ↦ MB ℓ₀ 'α (some 'α) (u32 | ML true ℓ₁ 'β 'β u32 [])
  Frame
  _ : bool ↦ ⊥(∅, bool)
-/
#guard_msgs in #eval testEnv

end BorrowCheck.LLBCA
