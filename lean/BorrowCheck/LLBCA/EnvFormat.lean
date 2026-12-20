/-
  BorrowCheck.LLBCA.EnvFormat — Pretty printing for LLBC^α
-/
import Lean
import BorrowCheck.LLBCA.Env
import BorrowCheck.LLBC.EnvFormat
import Mathlib.Data.Finset.Sort

namespace BorrowCheck.LLBCA

open Lean PrettyPrinter Delaborator SubExpr
open scoped BorrowCheck.BC

scoped syntax:lead "MB" term term " (" term " | " term ")" : term
scoped syntax:lead "RL" term:arg term:arg term:arg
  " (" term " | " term ")" term:arg term:arg term:arg term:arg : term
scoped syntax:lead "ARL" term:arg
  " (" term " | " term ")" term:arg term:arg term:arg : term
scoped syntax:lead "⊥" "(" term "," term ")" : term

open scoped BorrowCheck.LLBCA

private def identTerm (s : String) : Term :=
  ⟨Syntax.ident .none s.toRawSubstring (.mkSimple s) []⟩

private def delabArg (i : Nat) : Delab :=
  withNaryArg i delab

private def delabExpr (e : Expr) : DelabM Term :=
  withTheReader SubExpr (fun s => { s with expr := e }) delab

private def isValueAtomExpr (e : Expr) : Bool :=
  e.isAppOfArity ``BorrowCheck.LLBCA.Value.bot 2 ||
  e.isAppOfArity ``BorrowCheck.LLBCA.Value.mutLoan 6 ||
  e.isAppOfArity ``BorrowCheck.LLBCA.Value.deadMutBorrow 6 ||
  e.isAppOfArity ``BorrowCheck.LLBCA.Value.virtualMutLoan 5 ||
  e.isAppOfArity ``BorrowCheck.LLBCA.Value.fakeMutLoan 2 ||
  e.isAppOfArity ``BorrowCheck.LLBCA.Value.shrLoan 4 ||
  e.isAppOfArity ``BorrowCheck.LLBCA.Value.deadShrBorrow 4

@[app_delab BorrowCheck.LLBCA.Value.lit]
def delabValueLit : Delab := do
  let q ← delabArg 0
  let payload ← delabArg 1
  let literal := identTerm "Literal"
  `($literal $q $payload)

@[app_delab BorrowCheck.LLBCA.Literal.mk]
def delabLiteral : Delab := do
  let transparent ← delabArg 0
  let lit ← delabArg 1
  `(($transparent, $lit))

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
  let argExpr ← withNaryArg 5 getExpr
  let l ← delabArg 0
  let α₀ ← delabArg 1
  let α ← delabArg 2
  let τ₀ ← delabArg 3
  let τ ← delabArg 4
  let v ← delabArg 5
  let mb := identTerm "MB"
  if isValueAtomExpr argExpr then
    `($mb $l $α₀ $α $τ₀ $τ $v)
  else
    `($mb $l $α₀ $α $τ₀ $τ ($v))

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
  let α₀ ← delabArg 1
  let τ₀ ← delabArg 2
  let α ← delabArg 3
  let τ ← delabArg 4
  let sb := identTerm "SB"
  `($sb $l $α₀ $τ₀ $α $τ)

@[app_delab BorrowCheck.LLBCA.Value.box]
def delabValueBox : Delab := do
  let argExpr ← withNaryArg 0 getExpr
  let v ← delabArg 0
  let box := identTerm "Box"
  if isValueAtomExpr argExpr then
    `($box $v)
  else
    `($box ($v))

@[app_delab BorrowCheck.LLBCA.Value.resBorrow]
def delabValueResBorrow : Delab := do
  let «res» ← delabArg 0
  let ℓ ← delabArg 1
  let α₀ ← delabArg 2
  let α ← delabArg 3
  let τ_p ← delabArg 4
  let τs ← delabArg 5
  let β₀ ← delabArg 6
  let β ← delabArg 7
  let τ_f_0 ← delabArg 8
  let τ_f ← delabArg 9
  let rb := identTerm "RB"
  `($rb $«res» $ℓ ($α₀, $α) ($τ_p) ($τs) ($β₀, $β) ($τ_f_0) ($τ_f))

@[app_delab BorrowCheck.LLBCA.Value.activatedResBorrow]
def delabValueActivatedResBorrow : Delab := do
  let α ← delabArg 0
  let τ_p ← delabArg 1
  let β ← delabArg 2
  let τ_f ← delabArg 3
  let v_b ← delabArg 4
  let arb := identTerm "ARB"
  `($arb $α ($τ_p) $β ($τ_f) ($v_b))

@[app_delab BorrowCheck.LLBCA.Value.cyclicResBorrow]
def delabValueCyclicResBorrow : Delab := do
  let ℓ ← delabArg 0
  let Α_c ← delabArg 1
  let β₀ ← delabArg 2
  let β ← delabArg 3
  let τ_f_0 ← delabArg 4
  let τ_f ← delabArg 5
  let τ_p ← delabArg 6
  let τs ← delabArg 7
  let crb := identTerm "CRB"
  `($crb $ℓ $Α_c ($β₀, $β) ($τ_f_0) ($τ_f) ($τ_p) ($τs))

@[app_delab BorrowCheck.LLBCA.Value.resLoan]
def delabValueResLoan : Delab := do
  let «res» ← delabArg 0
  let ℓ ← delabArg 1
  let α₀ ← delabArg 2
  let α ← delabArg 3
  let τ_p ← delabArg 4
  let v_c ← delabArg 5
  let vis ← delabArg 6
  let β₀ ← delabArg 7
  let β ← delabArg 8
  let τ_f ← delabArg 9
  let τs ← delabArg 10
  `(RL $«res» $ℓ ($α₀, $α) ($τ_p | $v_c) $vis ($β₀, $β) ($τ_f) ($τs))

@[app_delab BorrowCheck.LLBCA.Value.activatedResLoan]
def delabValueActivatedResLoan : Delab := do
  let α ← delabArg 0
  let τ_p ← delabArg 1
  let τ_c ← delabArg 2
  let β ← delabArg 3
  let τ_f ← delabArg 4
  let v_l ← delabArg 5
  `(ARL $α ($τ_p | $τ_c) $β ($τ_f) ($v_l))

@[app_delab BorrowCheck.LLBCA.Value.cyclicResLoan]
def delabValueCyclicResLoan : Delab := do
  let vis ← delabArg 0
  let ℓ ← delabArg 1
  let Α_c ← delabArg 2
  let β₀ ← delabArg 3
  let β ← delabArg 4
  let τ_f ← delabArg 5
  let τs ← delabArg 6
  let v_c ← delabArg 7
  let crl := identTerm "CRL"
  `($crl $vis $ℓ $Α_c ($β₀, $β) ($τ_f) ($τs) ($v_c))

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

/-- Is this value an atom (no parens needed when used as argument)? -/
def Value.isAtom : Value → Bool
  | .var .. | .bot .. | .mutLoan ..
  | .deadMutBorrow .. | .virtualMutLoan .. | .shrLoan .. | .deadShrBorrow .. => true
  | .cyclicMutLoan .. => true
  | .fakeMutLoan .. => true
  | _ => false

def Literal.fmt (lit : Literal) : String :=
  s!"({lit.transparent}, {lit.lit.fmt})"

/-- Pretty-print a lifetime set, its elements sorted by their printed form. -/
def lftSetFmt (Α : BC.LftSet) : String :=
  "{" ++ ", ".intercalate ((Α.image (fun a => s!"{a}")).sort (· ≤ ·)) ++ "}"

/-- Pretty-print an LLBC^α value in document style. -/
def Value.fmt : Value → String
  | .lit none lv => s!"Literal none {lv.fmt}"
  | .lit (some (s, vis)) lv => s!"Literal (some (s{s.id}, {vis})) {lv.fmt}"
  | .var name v =>
    let inner := v.fmt
    s!"Var {name} {if v.isAtom then inner else s!"({inner})"}"
  | .tuple vs => s!"({String.intercalate ", " (vs.map Value.fmt)})"
  | .mutLoan vis l α₀ α τ_f τs => s!"ML {vis} {l} {α₀} {α} {τ_f} {τs}"
  | .mutBorrow l α₀ α τp_0 τp vc =>
    s!"MB {l} {α₀} {α} {τp_0} ({τp} | {vc.fmt})"
  | .deadMutBorrow α τp_0 τp τc_0 τc none =>
      s!"DMB {α} {τp_0} {τc_0} ({τp} | {τc})"
  | .deadMutBorrow α τp_0 τp τc_0 τc (some w) =>
      s!"DMB {α} {τp_0} {τc_0} ({τp} | {τc}) ({w.fmt})"
  | .virtualMutLoan α₀ α v τ_f τs =>
    s!"VML {α₀} {α} {v.fmt} {τ_f} {τs}"
  | .fakeMutLoan α v => s!"FML {α} {v.fmt}"
  | .cyclicMutLoan vis l Α_c α τ_f τs =>
    s!"CML {vis} {l} {lftSetFmt Α_c} {α} {τ_f} {τs}"
  | .cyclicMutBorrow l Α_c β τp_0 τp τc_0 τc vc =>
    s!"CMB {l} {lftSetFmt Α_c} {β} {τp_0} {τc_0} ({τp} | {τc}) {vc.fmt}"
  | .pinnedMutBorrow l α₀ β τp_0 τp τc vc =>
    s!"PMB {l} {α₀} {β} {τp_0} ({τp} | {τc}) {vc.fmt}"
  | .shrLoan vis l α v =>
    let inner := v.fmt
    s!"SL {vis} {l} {α} {if v.isAtom then inner else s!"({inner})"}"
  | .shrBorrow l α₀ τ₀ α τ =>
    s!"SB {l} {α₀} {τ₀} {α} {τ}"
  | .deadShrBorrow α τ₀ τ none => s!"DSB {α} {τ₀} {τ}"
  | .deadShrBorrow α τ₀ τ (some w) => s!"DSB {α} {τ₀} {τ} ({w.fmt})"
  | .resBorrow «res» ℓ α₀ α τ_p τs β₀ β τ_f_0 τ_f =>
      s!"RB {«res»} {ℓ} ({α₀}, {α}) ({τ_p}) {τs} ({β₀}, {β}) ({τ_f_0}) ({τ_f})"
  | .activatedResBorrow α τ_p β τ_f v_b =>
      s!"ARB {α} ({τ_p}) {β} ({τ_f}) ({v_b.fmt})"
  | .cyclicResBorrow ℓ Α_c β₀ β τ_f_0 τ_f τ_p τs =>
      s!"CRB {ℓ} {lftSetFmt Α_c} ({β₀}, {β}) ({τ_f_0}) ({τ_f}) ({τ_p}) {τs}"
  | .resLoan «res» ℓ α₀ α τ_p v_c vis β₀ β τ_f τs =>
      s!"RL {«res»} {ℓ} ({α₀}, {α}) ({τ_p} | {v_c.fmt}) {vis} ({β₀}, {β}) ({τ_f}) {τs}"
  | .activatedResLoan α τ_p τ_c β τ_f v_l =>
      s!"ARL {α} ({τ_p} | {τ_c}) {β} ({τ_f}) ({v_l.fmt})"
  | .cyclicResLoan vis ℓ Α_c β₀ β τ_f τs v_c =>
      s!"CRL {vis} {ℓ} {lftSetFmt Α_c} ({β₀}, {β}) ({τ_f}) {τs} ({v_c.fmt})"
  | .box v =>
    let inner := v.fmt
    s!"Box {if v.isAtom then inner else s!"({inner})"}"
  | .adt T n cons αs? τs vs ηs ζ φ =>
    s!"Adt {T} {n} {cons} {αs?} {τs} ({String.intercalate ", " (vs.map Value.fmt)}) {ηs} {ζ} {φ}"
  | .variants T n τs vs V =>
    s!"Variants {T} {n} {τs} ({String.intercalate ", " (vs.map Value.fmt)}) {V}"
  | .bot v τ =>
    let inner := match v with | none => "∅" | some w => w.fmt
    s!"⊥({inner}, {τ})"
  | .fnPtr f τs τ_fn τ_fn_0 =>
    s!"FnPtr {f} ⟨{String.intercalate ", " (τs.map BC.Ty.fmt)}⟩ ({τ_fn_0}, {τ_fn})"
  | .ifThenElse s b v τ_i_0 τ => s!"if s{s.id}:{b} ({v.fmt}, {τ_i_0}, {τ})"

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
private def α : Lifetime := ⟨"α"⟩
private def β : Lifetime := ⟨"β"⟩

/--
info: Literal none (false, true)
-/
#guard_msgs in #eval Value.lit none ⟨false, .bool true⟩

/--
info: Literal none (false, true) : Value
-/
#guard_msgs in #check (Value.lit none ⟨false, .bool true⟩ : Value)

/--
info: Literal none (false, 42u32)
-/
#guard_msgs in #eval Value.lit none ⟨false, .int .u32 42⟩

/--
info: (Literal none (false, true), Literal none (false, 0u32))
-/
#guard_msgs in #eval Value.tuple [.lit none ⟨false, .bool true⟩, .lit none ⟨false, .int .u32 0⟩]

/--
info: ML true ℓ₀ 'α 'α u32 []
-/
#guard_msgs in #eval Value.mutLoan true l0 α α (.lit (.int .u32)) []

/--
info: MB ℓ₀ 'α (some 'α) u32 (u32 | Literal none (false, 0u32))
-/
#guard_msgs in
#eval Value.mutBorrow l0 α (some α) (.lit (.int .u32)) (.lit (.int .u32))
  (.lit none ⟨false, .int .u32 0⟩)

/--
info: SL true ℓ₀ (some 'α) (Literal none (false, 0u32))
-/
#guard_msgs in #eval Value.shrLoan true l0 (some α) (.lit none ⟨false, .int .u32 0⟩)

/--
info: SB ℓ₀ 'α u32 (some 'α) u32
-/
#guard_msgs in
#eval Value.shrBorrow l0 α (.lit (.int .u32)) (some α) (.lit (.int .u32))

/--
info: Box (Literal none (false, 0u32))
-/
#guard_msgs in #eval Value.box (.lit none ⟨false, .int .u32 0⟩)

/--
info: ⊥(∅, u32)
-/
#guard_msgs in #eval Value.bot none (.lit (.int .u32))

/--
info: MB ℓ₀ 'α (some 'α) u32 (u32 | ML true ℓ₁ 'β 'β u32 [])
-/
#guard_msgs in
#eval Value.mutBorrow l0 α (some α) (.lit (.int .u32)) (.lit (.int .u32))
  (Value.mutLoan true l1 β β (.lit (.int .u32)) [])

/--
info: SL true ℓ₀ (some 'α) (MB ℓ₁ 'β (some 'β) u32 (u32 | Literal none (false, 0u32)))
-/
#guard_msgs in
#eval Value.shrLoan true l0 (some α)
  (Value.mutBorrow l1 β (some β) (.lit (.int .u32)) (.lit (.int .u32)) (.lit none ⟨false, .int .u32 0⟩))

private def testEnv : Env := ⟨[
  .binding (.named "x") (Value.lit none ⟨false, .int .u32 0⟩),
  .binding (.named "p")
    (Value.mutBorrow l0 α (some α) (.lit (.int .u32)) (.lit (.int .u32))
      (Value.mutLoan true l1 β β (.lit (.int .u32)) [])),
  .frame,
  .binding .anon (Value.bot none (.lit .bool))
], ∅⟩

/--
info:   x ↦ Literal none (false, 0u32)
  p ↦ MB ℓ₀ 'α (some 'α) u32 (u32 | ML true ℓ₁ 'β 'β u32 [])
  Frame
  _ ↦ ⊥(∅, bool)
-/
#guard_msgs in #eval testEnv

/--
info: Literal (some (s0, true)) (true, false)
-/
#guard_msgs in #eval Value.lit (some (⟨0⟩, true)) ⟨true, .bool false⟩

/--
info: if s0:false (Literal none (false, 0u32), u32, u32)
-/
#guard_msgs in #eval Value.ifThenElse ⟨0⟩ false (.lit none ⟨false, .int .u32 0⟩) (.lit (.int .u32)) (.lit (.int .u32))

end BorrowCheck.LLBCA
