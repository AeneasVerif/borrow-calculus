/-
  BorrowCheck.BC.EnvFormat — Pretty printing for BC
-/
import Lean
import BorrowCheck.BC.Env
import BorrowCheck.BC.LifetimeFormat

namespace BorrowCheck.BC

open Lean PrettyPrinter Delaborator SubExpr

open Lean Parser Term in
def lifetimeParser : Parser := rawCh '\'' >> Lean.Parser.ident

syntax:max (name := bcLifetime) lifetimeParser : term
scoped syntax:lead term " ↦ " term : term
open Lean Parser Term in
def envEntrySepParser : Parser := "," >> ppLine

open Lean Parser Term in
def envPrettyParser : Parser := leading_parser
  "⟪" >> ppLine >> sepByIndent termParser ", " envEntrySepParser (allowTrailingSep := true) >> ppDedent ppLine >> "⟫"

scoped syntax:max (name := bcEnvPretty) envPrettyParser : term
scoped syntax:lead "&" term " mut " "(" term " | " term ")" : term
scoped syntax:lead "&" term " res " term:arg term:arg term:arg : term
scoped syntax:lead (name := bcShrBorrow) "&" term ppSpace term : term
scoped syntax:lead "⌊" term " mut " term "⌋" : term
scoped syntax:lead "⌊" term " res " "(" term " | " term ")" term:arg term "⌋" : term
scoped syntax:lead (name := bcShrLoan) "⌊" term ppSpace term "⌋" : term
scoped syntax:lead "⊥" "(" term ")" : term

open scoped BorrowCheck.BC

macro_rules
  | `($lhs ↦ $rhs) => `(($lhs, $rhs))
  -- the entries are listed in declaration order: the last binding first
  | `(⟪$[$entries],*⟫) => do
    let es := entries.reverse
    `({ bindings := [$es,*] })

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

/-- Strip the coercions `LftVar.ofOpt` and `LftVar.free` of a lifetime variable. -/
private partial def stripLftVarCoe (e : Expr) : Expr :=
  if e.isAppOfArity ``BorrowCheck.BC.LftVar.ofOpt 1 then
    stripLftVarCoe e.getAppArgs[0]!
  else if e.isAppOfArity ``BorrowCheck.BC.LftVar.free 1 then
    e.getAppArgs[0]!
  else e

private def delabOptionalLifetimeArg (i : Nat) : DelabM Term := do
  let e := stripLftVarCoe (← withNaryArg i getExpr)
  if e.isAppOfArity ``Option.some 2 then
    delabExpr (stripLftVarCoe e.getAppArgs[1]!)
  else if e.isAppOfArity ``Option.none 1 then
    -- the empty lifetime, displayed verbatim
    pure ⟨Syntax.node .none strLitKind #[.atom .none "∅"]⟩
  else
    withNaryArg i delab

private def getStringArg (i : Nat) : DelabM String := do
  let .lit (.strVal s) ← withNaryArg i getExpr | failure
  pure s

private def isValueAtomExpr (e : Expr) : Bool :=
  e.isAppOfArity ``BorrowCheck.BC.Ty.lit 1

@[app_delab BorrowCheck.BC.Lifetime.mk]
def delabLifetime : Delab := do
  let name ← getStringArg 0
  let id : Syntax := .ident .none name.toRawSubstring (.mkSimple name) []
  pure <| ⟨.node .none `BorrowCheck.BC.bcLifetime #[.atom .none "'", id]⟩

@[app_delab BorrowCheck.BC.Literal.Ty.bool]
def delabLiteralBool : Delab := do
  pure <| identTerm "bool"

/-- `Literal.Ty.int τ_int` is displayed as the integer type itself (`u32`, …). -/
@[app_delab BorrowCheck.BC.Literal.Ty.int]
def delabLiteralInt : Delab := do
  let .const n _ := (← withNaryArg 0 getExpr) | failure
  guard (n.getPrefix == ``BorrowCheck.BC.IntTy)
  pure <| identTerm n.getString!

@[app_delab BorrowCheck.BC.Literal.Ty.val]
def delabLiteralValue : Delab := do
  delabArg 0

@[app_delab BorrowCheck.BC.Ty.lit]
def delabValueLit : Delab := do
  delabArg 0

@[app_delab BorrowCheck.BC.Ty.mutBorrow]
def delabValueMutBorrow : Delab := do
  let α ← delabOptionalLifetimeArg 0
  let promise ← delabArg 1
  let cur ← delabArg 2
  `(& $α mut ($promise | $cur))

@[app_delab BorrowCheck.BC.Ty.shrBorrow]
def delabValueShrBorrow : Delab := do
  let α ← delabOptionalLifetimeArg 0
  let τ ← delabArg 1
  pure <| ⟨Syntax.node .none `BorrowCheck.BC.bcShrBorrow
    #[.atom .none "&", α.raw, τ.raw]⟩

@[app_delab BorrowCheck.BC.Ty.resBorrow]
def delabValueResBorrow : Delab := do
  let α ← delabOptionalLifetimeArg 0
  let τ_p ← delabArg 1
  let β ← delabOptionalLifetimeArg 2
  let τ_f ← delabArg 3
  `(& $α res $τ_p $β $τ_f)

@[app_delab BorrowCheck.BC.Ty.resLoan]
def delabValueResLoan : Delab := do
  let α ← delabOptionalLifetimeArg 0
  let τ_p ← delabArg 1
  let τ_c ← delabArg 2
  let β ← delabOptionalLifetimeArg 3
  let τ_f ← delabArg 4
  `(⌊$α res ($τ_p | $τ_c) $β $τ_f⌋)

@[app_delab BorrowCheck.BC.Ty.box]
def delabValueBox : Delab := do
  let argExpr ← withNaryArg 0 getExpr
  let v ← delabArg 0
  let box := identTerm "Box"
  if isValueAtomExpr argExpr then
    `($box $v)
  else
    `($box ($v))

@[app_delab BorrowCheck.BC.Ty.mutLoan]
def delabValueMutLoan : Delab := do
  let α ← delabOptionalLifetimeArg 0
  let v ← delabArg 1
  `(⌊$α mut $v⌋)

@[app_delab BorrowCheck.BC.Ty.shrLoan]
def delabValueShrLoan : Delab := do
  let argExpr ← withNaryArg 1 getExpr
  let α ← delabOptionalLifetimeArg 0
  let v ← delabArg 1
  let v' : Term ←
    if isValueAtomExpr argExpr then
      pure v
    else
      `(($v))
  pure <| ⟨Syntax.node .none `BorrowCheck.BC.bcShrLoan #[.atom .none "⌊", α.raw, v'.raw, .atom .none "⌋"]⟩

@[app_delab BorrowCheck.BC.Ty.bot]
def delabValueBot : Delab := do
  let v ← delabArg 0
  `(⊥($v))

private def delabEnvEntry (e : Expr) : DelabM Term := do
  guard <| e.isAppOfArity ``Prod.mk 4
  let args := e.getAppArgs
  let binder : Term ←
    match args[2]! with
    | .lit (.strVal s) =>
      -- a name that is not an identifier (`@out`) is displayed verbatim
      if (Name.mkSimple s).toString == s then pure (identTerm s)
      else pure ⟨Syntax.node .none strLitKind #[.atom .none s]⟩
    | be => delabExpr be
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

/-- `⟪x₀ ↦ τ₀, …, xₙ ↦ τₙ⟫`: the bindings in declaration order, that is the list
    `Env.bindings` (most recent binding first) reversed. -/
@[app_delab BorrowCheck.BC.Env.mk]
def delabEnv : Delab := do
  let bindingsExpr ← withNaryArg 0 getExpr
  let entries ← delabEnvEntries bindingsExpr
  let entries := entries.reverse
  `(⟪$[$entries],*⟫)

-- ── Literal.Ty formatting ──────────────────────────────────────────────────────

def IntTy.fmt : IntTy → String
  | .u8 => "u8"
  | .u16 => "u16"
  | .u32 => "u32"
  | .u64 => "u64"
  | .u128 => "u128"
  | .i8 => "i8"
  | .i16 => "i16"
  | .i32 => "i32"
  | .i64 => "i64"
  | .i128 => "i128"
  | .usize => "usize"
  | .isize => "isize"

instance : ToString IntTy where
  toString := IntTy.fmt

/-- Integer literals are displayed Rust-style, e.g. `42u32` or `-7i32`. -/
def Literal.Val.fmt : Literal.Val → String
  | .bool b => if b then "true" else "false"
  | .int τ_int n =>
      if τ_int.signed then s!"{n.toInt}{τ_int}" else s!"{n.toNat}{τ_int}"

def Literal.Ty.fmt : Literal.Ty → String
  | .bool => "bool"
  | .int τ_int => τ_int.fmt
  | .val lit => lit.fmt

instance : Repr Literal.Ty where
  reprPrec l _ := l.fmt

instance : ToString Literal.Ty where
  toString := Literal.Ty.fmt

instance : Repr Literal.Val where
  reprPrec v _ := v.fmt

instance : ToString Literal.Val where
  toString := Literal.Val.fmt

@[app_delab BorrowCheck.BC.Literal.Val.bool]
def delabLitValBool : Delab := do
  let e ← withNaryArg 0 getExpr
  if e.isConstOf ``Bool.true then
    parseTerm "true"
  else if e.isConstOf ``Bool.false then
    parseTerm "false"
  else
    failure

/-- Closed integer literals are displayed through `Literal.Val.fmt`, when the
    current syntax accepts the result (e.g. `42u32`). -/
@[app_delab BorrowCheck.BC.Literal.Val.int]
unsafe def delabLitValInt : Delab := do
  let e ← getExpr
  guard (!e.hasFVar && !e.hasMVar)
  let lit ← try Lean.Meta.evalExpr Literal.Val (.const ``BorrowCheck.BC.Literal.Val []) e
    catch _ => failure
  parseTerm lit.fmt

-- ── Value formatting ────────────────────────────────────────────────────────

/-- Is this value an atom (no parens needed when used as argument)? -/
def Ty.isAtom : Ty → Bool
  | .lit _ => true
  | .var _ => true
  | _ => false

/-- Pretty-print a BC value in document style. -/
private def optionalLifetimeFmt : Option LftVar → String
  | none => "∅"
  | some (.free α) => toString α
  | some (.bound ⟨d, i⟩) => s!"⟨{d}, {i}⟩"

def Ty.fmt : Ty → String
  | .lit l => l.fmt
  | .var name => name
  | .tuple vs => s!"({String.intercalate ", " (vs.map Ty.fmt)})"
  | .mutBorrow α promise cur =>
    s!"&{optionalLifetimeFmt α} mut ({promise.fmt} | {cur.fmt})"
  | .shrBorrow α τ => s!"&{optionalLifetimeFmt α} {τ.fmt}"
  | .box v =>
    let inner := v.fmt
    s!"Box {if v.isAtom then inner else s!"({inner})"}"
  | .mutLoan α v => s!"⌊{optionalLifetimeFmt α} mut {v.fmt}⌋"
  | .shrLoan α v => s!"⌊{optionalLifetimeFmt α} {v.fmt}⌋"
  | .resBorrow α τ_p β τ_f =>
      s!"&{optionalLifetimeFmt α} res ({τ_p.fmt}) {optionalLifetimeFmt β} ({τ_f.fmt})"
  | .resLoan α τ_p τ_c β τ_f =>
      s!"⌊{optionalLifetimeFmt α} res ({τ_p.fmt} | {τ_c.fmt}) {optionalLifetimeFmt β} {τ_f.fmt}⌋"
  | .adt T αs τs =>
      let args := (αs.map optionalLifetimeFmt) ++ (τs.map Ty.fmt)
      s!"{T}⟨{String.intercalate ", " args}⟩"
  | .cons T n τs υs =>
      let args := τs.map Ty.fmt
      let fields := υs.map Ty.fmt
      s!"{T}.C{n}⟨{String.intercalate ", " args}⟩ ({String.intercalate ", " fields})"
  | .bot v => s!"⊥({v.fmt})"
  | .fnPtr n C τs τ =>
      let cs := C.map (fun c => s!"{optionalLifetimeFmt c.shorter} ≤ {optionalLifetimeFmt c.longer}")
      s!"for<{n}> fn({String.intercalate ", " (τs.map Ty.fmt)}) → {τ.fmt} where \{{String.intercalate ", " cs}}"
  | .symbolic s τ => s!"s{s.id}:{τ.fmt}"
  | .ifThenElse s τ₀ τ₁ => s!"if s{s.id} then {τ₀.fmt} else {τ₁.fmt}"
  | .variants T τs V =>
      let args := τs.map Ty.fmt
      let fields := V.map fun υs? => match _ : υs? with
        | none => none
        | some υs => some (String.intercalate ", " (υs.map Ty.fmt))
      let vs := fields.zipIdx.filterMap fun (f?, n) => f?.map fun f => s!"C{n}({f})"
      s!"{T}⟨{String.intercalate ", " args}⟩.\{{String.intercalate ", " vs}}"

instance : Repr Ty where
  reprPrec v _ := Ty.fmt v

instance : ToString Ty where
  toString := Ty.fmt

-- ── Env formatting ──────────────────────────────────────────────────────────

/-- Pretty-print a BC environment with vertical binder listing. -/
def Env.fmt (env : Env) : String :=
  if env.bindings.isEmpty then "[]"
  else
    let lines := env.bindings.map fun (b, v) => s!"  {b} ↦ {v}"
    String.intercalate "\n" lines

instance : Repr Env where
  reprPrec env _ := Env.fmt env

instance : ToString Env where
  toString := Env.fmt

-- ═══════════════════════════════════════════════════════════════════════════
-- Tests
-- ═══════════════════════════════════════════════════════════════════════════

private def α : Lifetime := ⟨"α"⟩
private def β : Lifetime := ⟨"β"⟩

/--
info: bool
-/
#guard_msgs in #eval Ty.lit .bool

/--
info: 'α : Lifetime
-/
#guard_msgs in #check (Lifetime.mk "α" : Lifetime)

/--
info: bool : Literal.Ty
-/
#guard_msgs in #check (Literal.Ty.bool : Literal.Ty)

/--
info: u32 : Literal.Ty
-/
#guard_msgs in #check (Literal.Ty.int .u32 : Literal.Ty)

/--
info: i32 : Literal.Ty
-/
#guard_msgs in #check (Literal.Ty.int .i32 : Literal.Ty)

/--
info: u32
-/
#guard_msgs in #eval Ty.lit (.int .u32)

/--
info: u32 : Ty
-/
#guard_msgs in #check (Ty.lit (.int .u32) : Ty)

/--
info: (u32, bool)
-/
#guard_msgs in #eval Ty.tuple [.lit (.int .u32), .lit .bool]

/--
info: Ty.tuple [u32, bool] : Ty
-/
#guard_msgs in #check (Ty.tuple [.lit (.int .u32), .lit .bool] : Ty)

/--
info: &'α mut (u32 | u32)
-/
#guard_msgs in #eval Ty.mutBorrow α (.lit (.int .u32)) (.lit (.int .u32))

/--
info: &α mut (u32 | u32) : Ty
-/
#guard_msgs in #check (Ty.mutBorrow α (.lit (.int .u32)) (.lit (.int .u32)) : Ty)

/--
info: &'α u32
-/
#guard_msgs in #eval Ty.shrBorrow α (.lit (.int .u32))

/--
info: &α u32 : Ty
-/
#guard_msgs in #check (Ty.shrBorrow α (.lit (.int .u32)) : Ty)

/--
info: ⌊'α mut u32⌋
-/
#guard_msgs in #eval Ty.mutLoan α (.lit (.int .u32))

/--
info: ⌊α mut u32⌋ : Ty
-/
#guard_msgs in #check (Ty.mutLoan α (.lit (.int .u32)) : Ty)

/--
info: ⌊'α u32⌋
-/
#guard_msgs in #eval Ty.shrLoan α (.lit (.int .u32))

/--
info: ⌊α u32⌋ : Ty
-/
#guard_msgs in #check (Ty.shrLoan α (.lit (.int .u32)) : Ty)

/--
info: Box u32
-/
#guard_msgs in #eval Ty.box (.lit (.int .u32))

/--
info: Box (&α mut (u32 | u32)) : Ty
-/
#guard_msgs in #check (Ty.box (Ty.mutBorrow α (.lit (.int .u32)) (.lit (.int .u32))) : Ty)

/--
info: ⊥(u32)
-/
#guard_msgs in #eval Ty.bot (.lit (.int .u32))

/--
info: ⊥(u32) : Ty
-/
#guard_msgs in #check (Ty.bot (.lit (.int .u32)) : Ty)

/--
info: &'α mut (u32 | ⌊'β mut u32⌋)
-/
#guard_msgs in #eval Ty.mutBorrow α (.lit (.int .u32)) (Ty.mutLoan β (.lit (.int .u32)))

/--
info: &'α ⌊'β u32⌋
-/
#guard_msgs in #eval Ty.shrBorrow α (Ty.shrLoan β (.lit (.int .u32)))

/--
info: &α ⌊β u32⌋ : Ty
-/
#guard_msgs in #check (Ty.shrBorrow α (Ty.shrLoan β (.lit (.int .u32))) : Ty)

/--
info: ⌊α (&β mut (u32 | u32))⌋ : Ty
-/
#guard_msgs in #check (Ty.shrLoan α (Ty.mutBorrow β (.lit (.int .u32)) (.lit (.int .u32))) : Ty)

/--
info: Box (&'α mut (u32 | u32))
-/
#guard_msgs in #eval Ty.box (Ty.mutBorrow α (.lit (.int .u32)) (.lit (.int .u32)))

private def testEnv0 : Env := ⟨[
  ("x", .lit (.int .u32)),
  ("p", .mutBorrow α (.lit (.int .u32)) (.mutLoan β (.lit (.int .u32)))),
  ("q", .lit .bool)
]⟩

/--
info:   x ↦ u32
  p ↦ &'α mut (u32 | ⌊'β mut u32⌋)
  q ↦ bool
-/
#guard_msgs in #eval testEnv0

/--
info: private def BorrowCheck.BC.testEnv0 : Env :=
⟪
  q ↦ bool,
  p ↦ &α mut (u32 | ⌊β mut u32⌋),
  x ↦ u32
⟫
-/
#guard_msgs in #print testEnv0

private def testEnv1 (α β : Lifetime) : Env := ⟨[
  ("x", .lit (.int .u32)),
  ("p", .mutBorrow α (.lit (.int .u32)) (.mutLoan β (.lit (.int .u32)))),
  ("q", .lit .bool)
]⟩

/--
info: private def BorrowCheck.BC.testEnv1 : Lifetime → Lifetime → Env :=
fun α β =>
  ⟪
    q ↦ bool,
    p ↦ &α mut (u32 | ⌊β mut u32⌋),
    x ↦ u32
  ⟫
-/
#guard_msgs in #print testEnv1

end BorrowCheck.BC
