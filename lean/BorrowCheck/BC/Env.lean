module

public import Mathlib.Data.Finset.Basic
public import BorrowCheck.BC.Lifetime
public import BorrowCheck.DocGen.Attr

@[expose] public section

public meta section
macro "get_elem_tactic" : tactic => `(tactic| grind)

end

namespace BorrowCheck.BC

/-- Integer types `τ_int`. -/
inductive IntTy where
  | u8 : IntTy
  | u16 : IntTy
  | u32 : IntTy
  | u64 : IntTy
  | u128 : IntTy
  | usize : IntTy
  | i8 : IntTy
  | i16 : IntTy
  | i32 : IntTy
  | i64 : IntTy
  | i128 : IntTy
  | isize : IntTy
  deriving DecidableEq, Inhabited

/-- `width(τ_int)`: the bit width of an integer type. The width `w` of
    `usize` and `isize` is the word size of the target platform, here the one
    of the platform Lean runs on (`System.Platform.numBits`, 32 or 64). -/
@[typst "pwidth" [true] false]
def IntTy.width : IntTy → Nat
  | .u8 => 8
  | .i8 => 8
  | .u16 => 16
  | .i16 => 16
  | .u32 => 32
  | .i32 => 32
  | .u64 => 64
  | .i64 => 64
  | .u128 => 128
  | .i128 => 128
  | .usize => System.Platform.numBits
  | .isize => System.Platform.numBits

/-- `signed(τ_int)`: whether an integer type is signed. -/
@[typst "psigned" [true] false]
def IntTy.signed : IntTy → Bool
  | .u8 => false
  | .u16 => false
  | .u32 => false
  | .u64 => false
  | .u128 => false
  | .usize => false
  | .i8 => true
  | .i16 => true
  | .i32 => true
  | .i64 => true
  | .i128 => true
  | .isize => true

/-- A concrete literal value: a boolean, or an integer literal `n : τ_int` with
    `n ∈ BitVec(width(τ_int))`. -/
inductive Literal.Val where
  | bool : Bool → Literal.Val
  | int : (τ_int : IntTy) → BitVec τ_int.width → Literal.Val
  deriving DecidableEq, Inhabited

/-- Scalar literal types and singleton literal types. -/
inductive Literal.Ty where
  | bool : Literal.Ty
  | int : IntTy → Literal.Ty
  | val : Literal.Val → Literal.Ty
  deriving DecidableEq, Inhabited

/-- Symbolic identifiers have a separate namespace from program variables. -/
structure SymbolId where
  id : Nat
  deriving DecidableEq, Inhabited

/-- The type corresponding to a concrete literal value. -/
@[typst "vtype" [true] false]
def Literal.Val.ty : Literal.Val → Literal.Ty
  | .bool _ => .bool
  | .int τ_int _ => .int τ_int

/-- BC values/types -/
inductive Value where
  | lit : Literal.Ty → Value
  | var : String → Value
  | mutBorrow : Option LftVar → Value → Value → Value
  | mutLoan : Option LftVar → Value → Value
  | shrBorrow : Option LftVar → Value → Value
  | shrLoan : Option LftVar → Value → Value
  | resBorrow : Option LftVar → Value → Option LftVar → Value → Value
  | resLoan : Option LftVar → Value → Value → Option LftVar → Value → Value
  | box : Value → Value
  | tuple : List Value → Value
  /-- `T⟨α?⃗, τ⃗⟩`: an ADT applied to lifetime and type arguments. -/
  | adt : String → List (Option LftVar) → List Value → Value
  /-- `T.C_n⟨τ⃗⟩ υ⃗`: an application of the `n`-th constructor of `T`.
      The type arguments record layout only; `υ⃗` are the current field types. -/
  | cons : String → Nat → List Value → List Value → Value
  | bot : Value → Value
  /-- `for<n> fn(τ⃗) → τ where C`: a (higher-ranked) function pointer, binding
      `n` lifetimes which scope over the constraints `C`, the input types `τ⃗`
      and the output type `τ` (`doc/BC/01-grammar.typ`). -/
  | fnPtr : Nat → List LftVarConstraint → List Value → Value → Value
  | symbolic : SymbolId → Literal.Ty → Value
  | ifThenElse : SymbolId → Value → Value → Value
  deriving Inhabited

/-- The BC type corresponding to a literal value. -/
@[typst "vtype" [true] false]
def Literal.Val.toType (lv : Literal.Val) : Value :=
  .lit lv.ty

/-- Literal membership in a scalar or singleton literal type. -/
@[typst "vty" [true, true] false]
def Literal.Val.HasType (lit : Literal.Val) (τ : Value) : Prop :=
  lit.toType = τ ∨ Value.lit (.val lit) = τ

/-- `is_literal_type(τ)`: `τ` is one of the literal types.

    `Eval-Switch` (`doc/BC/14-statements.typ`) needs it: its coverage premise
    quantifies over the literal *values* of `τ_lit`, and is therefore vacuous
    when `τ_lit` has none — which would let BC switch on, say, a box with an
    unconstrained outcome set, and LLBC^α could not follow. -/
@[typst "pislit" [true] false]
def Value.IsLitType : Value → Prop
  | .lit .bool => True
  | .lit (.int _) => True
  | .lit (.val _) => True
  | _ => False

/-- `lifetimes_nl(τ)`: the free lifetimes occurring in a BC type (including those of
    the constraints of function pointers), ignoring layout annotations: the types
    inside bottom annotations and the type arguments of unfolded constructors
    (`doc/BC/04-lifetimes.typ`, § Bound lifetimes). -/
@[typst "plftsnl" [true] false]
def Value.lifetimes : Value → Finset Lifetime
  | .lit _ => ∅
  | .var _ => ∅
  | .tuple τs => τs.foldl (fun acc τ => acc ∪ τ.lifetimes) ∅
  | .mutBorrow α τ_p τ_c =>
      LftVar.freeLifetimes α ∪ τ_p.lifetimes ∪ τ_c.lifetimes
  | .shrBorrow α τ => LftVar.freeLifetimes α ∪ τ.lifetimes
  | .mutLoan α τ => LftVar.freeLifetimes α ∪ τ.lifetimes
  | .shrLoan α τ => LftVar.freeLifetimes α ∪ τ.lifetimes
  | .resBorrow α τ_p β τ_f =>
      LftVar.freeLifetimes α ∪ τ_p.lifetimes ∪ LftVar.freeLifetimes β ∪ τ_f.lifetimes
  | .resLoan α τ_p τ_c β τ_f =>
      LftVar.freeLifetimes α ∪ τ_p.lifetimes ∪ τ_c.lifetimes ∪
        LftVar.freeLifetimes β ∪ τ_f.lifetimes
  | .box τ => τ.lifetimes
  | .adt _ αs τs =>
      (αs.flatMap (fun α => (LftVar.toFree? α).toList)).toFinset ∪
        τs.foldl (fun acc τ => acc ∪ τ.lifetimes) ∅
  | .cons _ _ _ υs =>
      υs.foldl (fun acc υ => acc ∪ υ.lifetimes) ∅
  | .bot _ => ∅
  | .fnPtr _ C τs τ =>
      LftVarConstraint.lifetimes C ∪
        τs.foldl (fun acc τ => acc ∪ τ.lifetimes) ∅ ∪ τ.lifetimes
  | .symbolic _ _ => ∅
  | .ifThenElse _ τ₀ τ₁ => τ₀.lifetimes ∪ τ₁.lifetimes

/-- `lifetimes(τ)`: every lifetime occurring in a BC type, *including* the ones of
    a bottom annotation.

    `Value.lifetimes` deliberately ignores a bottom's annotation, which is only
    layout information. Two conditions have to see it: declaration consistency
    (`doc/BC/15-adt.typ`), which must constrain every occurrence, and the
    freshness of the substitution of `Eval-Call-Body-Return`
    (`doc/Proofs/llbca.typ`, § Statement evaluation) — the callee frame is built
    out of bottoms carrying σ-instantiated annotations, and those annotations
    survive `popFrame`. -/
@[typst "plfts" [true] false]
def Value.allLifetimes : Value → Finset Lifetime
  | .lit _ => ∅
  | .var _ => ∅
  | .tuple τs => τs.foldl (fun acc τ => acc ∪ τ.allLifetimes) ∅
  | .mutBorrow α τ_p τ_c =>
      LftVar.freeLifetimes α ∪ τ_p.allLifetimes ∪ τ_c.allLifetimes
  | .shrBorrow α τ => LftVar.freeLifetimes α ∪ τ.allLifetimes
  | .mutLoan α τ => LftVar.freeLifetimes α ∪ τ.allLifetimes
  | .shrLoan α τ => LftVar.freeLifetimes α ∪ τ.allLifetimes
  | .resBorrow α τ_p β τ_f =>
      LftVar.freeLifetimes α ∪ τ_p.allLifetimes ∪ LftVar.freeLifetimes β ∪ τ_f.allLifetimes
  | .resLoan α τ_p τ_c β τ_f =>
      LftVar.freeLifetimes α ∪ τ_p.allLifetimes ∪ τ_c.allLifetimes ∪
        LftVar.freeLifetimes β ∪ τ_f.allLifetimes
  | .box τ => τ.allLifetimes
  | .adt _ αs τs =>
      (αs.flatMap (fun α => (LftVar.toFree? α).toList)).toFinset ∪
        τs.foldl (fun acc τ => acc ∪ τ.allLifetimes) ∅
  | .cons _ _ τs υs =>
      τs.foldl (fun acc τ => acc ∪ τ.allLifetimes) ∅ ∪
        υs.foldl (fun acc υ => acc ∪ υ.allLifetimes) ∅
  | .bot τ => τ.allLifetimes
  | .fnPtr _ C τs τ =>
      LftVarConstraint.lifetimes C ∪
        τs.foldl (fun acc τ => acc ∪ τ.allLifetimes) ∅ ∪ τ.allLifetimes
  | .symbolic _ _ => ∅
  | .ifThenElse _ τ₀ τ₁ => τ₀.allLifetimes ∪ τ₁.allLifetimes

/-- `lifetimes(τ⃗)`: the lifetimes of a list of types. -/
@[typst "plfts" [true] false]
def Values.allLifetimes (τs : List Value) : Finset Lifetime :=
  τs.foldl (fun acc τ => acc ∪ τ.allLifetimes) ∅

/-- Symbolic identifiers occurring outside layout annotations. -/
@[typst "symbof" [true] false]
def Value.symbols : Value → Finset SymbolId
  | .lit _ | .var _ | .bot _ => ∅
  | .tuple τs | .adt _ _ τs | .cons _ _ _ τs =>
      τs.foldl (fun acc τ => acc ∪ τ.symbols) ∅
  | .mutBorrow _ τ_p τ_c => τ_p.symbols ∪ τ_c.symbols
  | .shrBorrow _ τ | .mutLoan _ τ | .shrLoan _ τ | .box τ => τ.symbols
  | .resBorrow _ τ_p _ τ_f => τ_p.symbols ∪ τ_f.symbols
  | .resLoan _ τ_p τ_c _ τ_f => τ_p.symbols ∪ τ_c.symbols ∪ τ_f.symbols
  | .fnPtr _ _ τs τ => τs.foldl (fun acc τ => acc ∪ τ.symbols) ∅ ∪ τ.symbols
  | .symbolic s _ => {s}
  | .ifThenElse s τ₀ τ₁ => {s} ∪ τ₀.symbols ∪ τ₁.symbols

/-- Rename symbolic identifiers, preserving layout annotations. -/
@[typst "tsubst" [true, true] false]
def Value.substSymbols (σ : SymbolId → SymbolId) : Value → Value
  | .lit τ => .lit τ
  | .var a => .var a
  | .tuple τs => .tuple (τs.map (substSymbols σ))
  | .mutBorrow α τ_p τ_c => .mutBorrow α (substSymbols σ τ_p) (substSymbols σ τ_c)
  | .shrBorrow α τ => .shrBorrow α (substSymbols σ τ)
  | .mutLoan α τ => .mutLoan α (substSymbols σ τ)
  | .shrLoan α τ => .shrLoan α (substSymbols σ τ)
  | .resBorrow α τ_p β τ_f => .resBorrow α (substSymbols σ τ_p) β (substSymbols σ τ_f)
  | .resLoan α τ_p τ_c β τ_f =>
      .resLoan α (substSymbols σ τ_p) (substSymbols σ τ_c) β (substSymbols σ τ_f)
  | .box τ => .box (substSymbols σ τ)
  | .adt T αs τs => .adt T αs (τs.map (substSymbols σ))
  | .cons T n τs υs => .cons T n τs (υs.map (substSymbols σ))
  | .bot τ => .bot τ
  | .fnPtr n C τs τ => .fnPtr n C (τs.map (substSymbols σ)) (substSymbols σ τ)
  | .symbolic s τ => .symbolic (σ s) τ
  | .ifThenElse s τ₀ τ₁ => .ifThenElse (σ s) (substSymbols σ τ₀) (substSymbols σ τ₁)

/-! ### Bound lifetimes: shifting, opening and local closure

See `doc/BC/04-lifetimes.typ`, § Bound lifetimes and function-pointer binders. -/

/-- Shift the bound lifetimes `⟨d, i⟩` with `d ≥ c` of a type to `⟨d + 1, i⟩`
    (`c` is incremented under every function-pointer binder). Used by the
    capture-avoiding substitutions when they go under a binder. -/
def Value.shiftLft (c : Nat) : Value → Value
  | .lit τ => .lit τ
  | .var a => .var a
  | .tuple τs => .tuple (τs.map (shiftLft c))
  | .mutBorrow α τ_p τ_c =>
      .mutBorrow (α.map (LftVar.shift c)) (shiftLft c τ_p) (shiftLft c τ_c)
  | .shrBorrow α τ => .shrBorrow (α.map (LftVar.shift c)) (shiftLft c τ)
  | .mutLoan α τ => .mutLoan (α.map (LftVar.shift c)) (shiftLft c τ)
  | .shrLoan α τ => .shrLoan (α.map (LftVar.shift c)) (shiftLft c τ)
  | .resBorrow α τ_p β τ_f =>
      .resBorrow (α.map (LftVar.shift c)) (shiftLft c τ_p)
        (β.map (LftVar.shift c)) (shiftLft c τ_f)
  | .resLoan α τ_p τ_c β τ_f =>
      .resLoan (α.map (LftVar.shift c)) (shiftLft c τ_p) (shiftLft c τ_c)
        (β.map (LftVar.shift c)) (shiftLft c τ_f)
  | .box τ => .box (shiftLft c τ)
  | .adt T αs τs => .adt T (αs.map (·.map (LftVar.shift c))) (τs.map (shiftLft c))
  | .cons T n τs υs => .cons T n (τs.map (shiftLft c)) (υs.map (shiftLft c))
  | .bot τ => .bot (shiftLft c τ)
  | .fnPtr n C τs τ =>
      .fnPtr n (LftVarConstraint.shift (c + 1) C)
        (τs.map (shiftLft (c + 1))) (shiftLft (c + 1) τ)
  | .symbolic s τ => .symbolic s τ
  | .ifThenElse s τ₀ τ₁ => .ifThenElse s (shiftLft c τ₀) (shiftLft c τ₁)

/-- Open a type at the binder `k`: replace every bound lifetime `⟨k, i⟩` by the
    optional free lifetime `βs[i]` (`k` is incremented under every
    function-pointer binder, and the constraints are opened as well). -/
def Value.openLft (k : Nat) (βs : List (Option Lifetime)) : Value → Value
  | .lit τ => .lit τ
  | .var a => .var a
  | .tuple τs => .tuple (τs.map (openLft k βs))
  | .mutBorrow α τ_p τ_c =>
      .mutBorrow (α.bind (LftVar.openLft k βs)) (openLft k βs τ_p) (openLft k βs τ_c)
  | .shrBorrow α τ => .shrBorrow (α.bind (LftVar.openLft k βs)) (openLft k βs τ)
  | .mutLoan α τ => .mutLoan (α.bind (LftVar.openLft k βs)) (openLft k βs τ)
  | .shrLoan α τ => .shrLoan (α.bind (LftVar.openLft k βs)) (openLft k βs τ)
  | .resBorrow α τ_p β τ_f =>
      .resBorrow (α.bind (LftVar.openLft k βs)) (openLft k βs τ_p)
        (β.bind (LftVar.openLft k βs)) (openLft k βs τ_f)
  | .resLoan α τ_p τ_c β τ_f =>
      .resLoan (α.bind (LftVar.openLft k βs)) (openLft k βs τ_p) (openLft k βs τ_c)
        (β.bind (LftVar.openLft k βs)) (openLft k βs τ_f)
  | .box τ => .box (openLft k βs τ)
  | .adt T αs τs =>
      .adt T (αs.map (·.bind (LftVar.openLft k βs))) (τs.map (openLft k βs))
  | .cons T n τs υs => .cons T n (τs.map (openLft k βs)) (υs.map (openLft k βs))
  | .bot τ => .bot (openLft k βs τ)
  | .fnPtr n C τs τ =>
      .fnPtr n (LftVarConstraint.openLft (k + 1) βs C)
        (τs.map (openLft (k + 1) βs)) (openLft (k + 1) βs τ)
  | .symbolic s τ => .symbolic s τ
  | .ifThenElse s τ₀ τ₁ => .ifThenElse s (openLft k βs τ₀) (openLft k βs τ₁)

/-- Close a type at the binder `k` (the dual of `Value.openLft`): replace every
    free lifetime `βs[i]` by the bound lifetime `⟨k, i⟩` (`k` is incremented under
    every function-pointer binder, and the constraints are closed as well). -/
def Value.closeLft (k : Nat) (βs : List Lifetime) : Value → Value
  | .lit τ => .lit τ
  | .var a => .var a
  | .tuple τs => .tuple (τs.map (closeLft k βs))
  | .mutBorrow α τ_p τ_c =>
      .mutBorrow (α.map (LftVar.closeLft k βs)) (closeLft k βs τ_p) (closeLft k βs τ_c)
  | .shrBorrow α τ => .shrBorrow (α.map (LftVar.closeLft k βs)) (closeLft k βs τ)
  | .mutLoan α τ => .mutLoan (α.map (LftVar.closeLft k βs)) (closeLft k βs τ)
  | .shrLoan α τ => .shrLoan (α.map (LftVar.closeLft k βs)) (closeLft k βs τ)
  | .resBorrow α τ_p β τ_f =>
      .resBorrow (α.map (LftVar.closeLft k βs)) (closeLft k βs τ_p)
        (β.map (LftVar.closeLft k βs)) (closeLft k βs τ_f)
  | .resLoan α τ_p τ_c β τ_f =>
      .resLoan (α.map (LftVar.closeLft k βs)) (closeLft k βs τ_p) (closeLft k βs τ_c)
        (β.map (LftVar.closeLft k βs)) (closeLft k βs τ_f)
  | .box τ => .box (closeLft k βs τ)
  | .adt T αs τs =>
      .adt T (αs.map (·.map (LftVar.closeLft k βs))) (τs.map (closeLft k βs))
  | .cons T n τs υs => .cons T n (τs.map (closeLft k βs)) (υs.map (closeLft k βs))
  | .bot τ => .bot (closeLft k βs τ)
  | .fnPtr n C τs τ =>
      .fnPtr n (LftVarConstraint.closeLft (k + 1) βs C)
        (τs.map (closeLft (k + 1) βs)) (closeLft (k + 1) βs τ)
  | .symbolic s τ => .symbolic s τ
  | .ifThenElse s τ₀ τ₁ => .ifThenElse s (closeLft k βs τ₀) (closeLft k βs τ₁)

/-- `open(β?⃗, τ)`: open the body `τ` of a function pointer with the optional
    free lifetimes `β?⃗`. -/
@[typst "topen" [true, true] false]
def Value.openBody (βs : List (Option Lifetime)) (τ : Value) : Value :=
  τ.openLft 0 βs

/-- `open(β?⃗, C)`: open the constraints `C` of a function pointer. -/
@[typst "topen" [true, true] false]
def LftVarConstraint.openBody (βs : List (Option Lifetime)) (C : List LftVarConstraint) :
    List LftVarConstraint :=
  LftVarConstraint.openLft 0 βs C

/-- `open(β?⃗, C)` seen as constraints between optional free lifetimes
    (`LftVarConstraint.toFree`): the opened constraints of a function pointer, as
    used by `Γ ∪ {β⃗, C}`, `Γ ⊢ C` and `end_Γ(C)`, which the reference only
    defines on optional free lifetimes (`doc/BC/01-grammar.typ`, ⚠ Convention).
    The conversion is only exact when the opened constraints are closed
    (`LftVarConstraint.Closed (LftVarConstraint.openBody βs C)`, which the rules
    using it require or which holds by construction): a remaining bound endpoint
    is mapped to `∅`. -/
@[typst "topen" [true, true] false]
def LftVarConstraint.openFree (βs : List (Option Lifetime)) (C : List LftVarConstraint) :
    List LftOptConstraint :=
  (LftVarConstraint.openBody βs C).map LftVarConstraint.toFree

/-- `close(β⃗, τ)`: close the free lifetimes `β⃗` of `τ`, which become the
    lifetimes bound by a new outermost binder. -/
@[typst "tclose" [true, true] false]
def Value.closeBody (βs : List Lifetime) (τ : Value) : Value :=
  τ.closeLft 0 βs

/-- `close(β⃗, C)`: close the free lifetimes `β⃗` of the constraints `C`. -/
@[typst "tclose" [true, true] false]
def LftVarConstraint.closeBody (βs : List Lifetime) (C : List LftVarConstraint) :
    List LftVarConstraint :=
  LftVarConstraint.closeLft 0 βs C

/-- `close(β⃗, C)` on constraints between optional free lifetimes: the
    constraints become those of a function-pointer type (`LftOptConstraint.toVar`)
    whose free lifetimes `β⃗` are bound by a new outermost binder. -/
@[typst "tclose" [true, true] false]
def LftOptConstraint.closeBody (βs : List Lifetime) (C : List LftOptConstraint) :
    List LftVarConstraint :=
  LftVarConstraint.closeBody βs (C.map LftOptConstraint.toVar)

mutual
/-- `closed_in(A, τ)`: every bound lifetime of `τ` (including those of the layout
    annotations and of the constraints of its function pointers) refers to an
    existing binder, the arities of the binders enclosing `τ` being `A`
    (innermost first) (`doc/BC/04-lifetimes.typ`, § Bound lifetimes). -/
@[typst "pclosedin" [true, true] false]
def Value.ClosedIn (A : List Nat) : Value → Prop
  | .lit _ => True
  | .var _ => True
  | .tuple τs => Values.ClosedIn A τs
  | .mutBorrow α τ_p τ_c => LftVar.ClosedIn A α ∧ Value.ClosedIn A τ_p ∧ Value.ClosedIn A τ_c
  | .shrBorrow α τ => LftVar.ClosedIn A α ∧ Value.ClosedIn A τ
  | .mutLoan α τ => LftVar.ClosedIn A α ∧ Value.ClosedIn A τ
  | .shrLoan α τ => LftVar.ClosedIn A α ∧ Value.ClosedIn A τ
  | .resBorrow α τ_p β τ_f =>
      LftVar.ClosedIn A α ∧ Value.ClosedIn A τ_p ∧ LftVar.ClosedIn A β ∧ Value.ClosedIn A τ_f
  | .resLoan α τ_p τ_c β τ_f =>
      LftVar.ClosedIn A α ∧ Value.ClosedIn A τ_p ∧ Value.ClosedIn A τ_c ∧
        LftVar.ClosedIn A β ∧ Value.ClosedIn A τ_f
  | .box τ => Value.ClosedIn A τ
  | .adt _ αs τs => (∀ α ∈ αs, LftVar.ClosedIn A α) ∧ Values.ClosedIn A τs
  | .cons _ _ τs υs => Values.ClosedIn A τs ∧ Values.ClosedIn A υs
  | .bot τ => Value.ClosedIn A τ
  | .fnPtr n C τs τ =>
      (∀ c ∈ C, LftVar.ClosedIn (n :: A) c.shorter ∧ LftVar.ClosedIn (n :: A) c.longer) ∧
        Values.ClosedIn (n :: A) τs ∧ Value.ClosedIn (n :: A) τ
  | .symbolic _ _ => True
  | .ifThenElse _ τ₀ τ₁ => Value.ClosedIn A τ₀ ∧ Value.ClosedIn A τ₁

/-- `closed_in(A, τ⃗)`, pointwise. -/
@[typst "pclosedin" [true, true] false]
def Values.ClosedIn (A : List Nat) : List Value → Prop
  | [] => True
  | τ :: τs => Value.ClosedIn A τ ∧ Values.ClosedIn A τs
end

/-- `closed(τ) ::= closed_in([], τ)`: `τ` has no dangling bound lifetimes. -/
@[typst "pclosed" [true] false]
def Value.Closed (τ : Value) : Prop := τ.ClosedIn []

/-- `closed_in(A, C)`: the bound lifetimes of the constraints `C` refer to
    existing binders. -/
@[typst "pclosedin" [true, true] false]
def LftVarConstraint.ClosedIn (A : List Nat) (C : List LftVarConstraint) : Prop :=
  ∀ c ∈ C, LftVar.ClosedIn A c.shorter ∧ LftVar.ClosedIn A c.longer

/-- `closed(C) ::= closed_in([], C)`: the constraints `C` have no dangling bound
    lifetimes. -/
@[typst "pclosed" [true] false]
def LftVarConstraint.Closed (C : List LftVarConstraint) : Prop :=
  LftVarConstraint.ClosedIn [] C

/-- `τ' = expand(s, b, τ)`: simplify the conditional types on `s`; symbolic
    literals and layouts are unchanged (`doc/BC/14-statements.typ`, symbolic value
    expansion). The reference defines `expand` as a function; it is mechanized as
    a relation, with one constructor per clause (the conditional clause is split
    in three), so that its lifetime metavariables range over *free* lifetimes
    (`doc/BC/01-grammar.typ`, ⚠ Convention) and the binder of a function pointer
    is opened with fresh lifetimes. The relation is lifted pointwise to lists
    (`hlen` and a pointwise premise). -/
@[typst "jexpand" [true, true, true, true] false]
inductive Value.Expand (s : SymbolId) (b : Bool) : Value → Value → Prop where
  | lit : ∀ {τ τ' : Value} {τ_lit : Literal.Ty},
      τ = .lit τ_lit →
      τ' = .lit τ_lit →
      Expand s b τ τ'
  | var : ∀ {τ τ' : Value} {a : String},
      τ = .var a →
      τ' = .var a →
      Expand s b τ τ'
  | tuple : ∀ {τ τ' : Value} {τs τs' : List Value},
      τ = .tuple τs →
      τ' = .tuple τs' →
      (hlen : τs.length = τs'.length) →
      (∀ i (hi : i < τs.length), Expand s b τs[i] τs'[i]) →
      Expand s b τ τ'
  | mutBorrow : ∀ {τ τ' : Value} {α : Option Lifetime} {τ_p τ_c τ'_p τ'_c : Value},
      τ = .mutBorrow α τ_p τ_c →
      τ' = .mutBorrow α τ'_p τ'_c →
      Expand s b τ_p τ'_p →
      Expand s b τ_c τ'_c →
      Expand s b τ τ'
  | shrBorrow : ∀ {τ τ' : Value} {α : Option Lifetime} {τ₀ τ'₀ : Value},
      τ = .shrBorrow α τ₀ →
      τ' = .shrBorrow α τ'₀ →
      Expand s b τ₀ τ'₀ →
      Expand s b τ τ'
  | resBorrow : ∀ {τ τ' : Value} {α β : Option Lifetime} {τ_p τ_f τ'_p τ'_f : Value},
      τ = .resBorrow α τ_p β τ_f →
      τ' = .resBorrow α τ'_p β τ'_f →
      Expand s b τ_p τ'_p →
      Expand s b τ_f τ'_f →
      Expand s b τ τ'
  | box : ∀ {τ τ' τ₀ τ'₀ : Value},
      τ = .box τ₀ →
      τ' = .box τ'₀ →
      Expand s b τ₀ τ'₀ →
      Expand s b τ τ'
  | adt : ∀ {τ τ' : Value} {T : String} {αs : List (Option Lifetime)} {τs τs' : List Value},
      τ = .adt T (αs.map LftVar.ofOpt) τs →
      τ' = .adt T (αs.map LftVar.ofOpt) τs' →
      (hlen : τs.length = τs'.length) →
      (∀ j (hj : j < τs.length), Expand s b τs[j] τs'[j]) →
      Expand s b τ τ'
  | cons : ∀ {τ τ' : Value} {T : String} {n : Nat} {τs υs υs' : List Value},
      τ = .cons T n τs υs →
      τ' = .cons T n τs υs' →
      (hlen : υs.length = υs'.length) →
      (∀ k (hk : k < υs.length), Expand s b υs[k] υs'[k]) →
      Expand s b τ τ'
  | mutLoan : ∀ {τ τ' : Value} {α : Option Lifetime} {τ₀ τ'₀ : Value},
      τ = .mutLoan α τ₀ →
      τ' = .mutLoan α τ'₀ →
      Expand s b τ₀ τ'₀ →
      Expand s b τ τ'
  | shrLoan : ∀ {τ τ' : Value} {α : Option Lifetime} {τ₀ τ'₀ : Value},
      τ = .shrLoan α τ₀ →
      τ' = .shrLoan α τ'₀ →
      Expand s b τ₀ τ'₀ →
      Expand s b τ τ'
  | resLoan : ∀ {τ τ' : Value} {α β : Option Lifetime}
      {τ_p τ_c τ_f τ'_p τ'_c τ'_f : Value},
      τ = .resLoan α τ_p τ_c β τ_f →
      τ' = .resLoan α τ'_p τ'_c β τ'_f →
      Expand s b τ_p τ'_p →
      Expand s b τ_c τ'_c →
      Expand s b τ_f τ'_f →
      Expand s b τ τ'
  | bot : ∀ {τ τ' τ₀ : Value},
      τ = .bot τ₀ →
      τ' = .bot τ₀ →
      Expand s b τ τ'
  /-- The binder is opened with fresh lifetimes and closed back. As in
      `End-FnPtr`, `τ'_k = close(β⃗, expand(s, b, open(β⃗, τ_k)))` is split in two
      premises (through the intermediate `τ''_k`): Lean does not accept the
      relation nested inside an equation. -/
  | fnPtr : ∀ {τ τ' : Value} {n : Nat} {C : List LftVarConstraint}
      {τs τs' τs'' : List Value} {τ₀ τ'₀ τ''₀ : Value} {βs : List Lifetime},
      τ = .fnPtr n C τs τ₀ →
      τ' = .fnPtr n C τs' τ'₀ →
      Fresh n βs τ.allLifetimes →
      (hlen : τs.length = τs''.length) →
      (hlen' : τs.length = τs'.length) →
      (∀ k (hk : k < τs.length), Expand s b (τs[k].openBody (βs.map some)) τs''[k]) →
      (∀ k (hk : k < τs.length), τs'[k] = τs''[k].closeBody βs) →
      Expand s b (τ₀.openBody (βs.map some)) τ''₀ →
      τ'₀ = τ''₀.closeBody βs →
      Expand s b τ τ'
  | symbolic : ∀ {τ τ' : Value} {s' : SymbolId} {τ_lit : Literal.Ty},
      τ = .symbolic s' τ_lit →
      τ' = .symbolic s' τ_lit →
      Expand s b τ τ'
  /-- `if s = s' then (if b then expand(s, b, τ₀) …)`, the `true` branch. -/
  | ifThenElseTrue : ∀ {τ τ' τ₀ τ₁ : Value},
      τ = .ifThenElse s τ₀ τ₁ →
      b = true →
      Expand s b τ₀ τ' →
      Expand s b τ τ'
  /-- `if s = s' then (… else expand(s, b, τ₁))`, the `false` branch. -/
  | ifThenElseFalse : ∀ {τ τ' τ₀ τ₁ : Value},
      τ = .ifThenElse s τ₀ τ₁ →
      b = false →
      Expand s b τ₁ τ' →
      Expand s b τ τ'
  /-- `… else ite(s', expand(s, b, τ₀), expand(s, b, τ₁))`. -/
  | ifThenElseOther : ∀ {τ τ' τ₀ τ₁ τ'₀ τ'₁ : Value} {s' : SymbolId},
      τ = .ifThenElse s' τ₀ τ₁ →
      s ≠ s' →
      τ' = .ifThenElse s' τ'₀ τ'₁ →
      Expand s b τ₀ τ'₀ →
      Expand s b τ₁ τ'₁ →
      Expand s b τ τ'

/-- `τs' = expand(s, b, τs)`: symbolic value expansion lifted pointwise to lists
    of types (`Value.Expand`). -/
@[typst "jexpand" [true, true, true, true] false]
def Values.Expand (s : SymbolId) (b : Bool) (τs τs' : List Value) : Prop :=
  List.Forall₂ (Value.Expand s b) τs τs'

/-- A variable binder for the pointer languages (LLBC / LLBCA): either a named variable
    or an anonymous temporary. The Borrow Calculus itself only uses named bindings — its
    environments map variable names (`String`) directly — so `BC.Env` does not use this
    type. It is kept here as the shared binder definition aliased by `LLBC` and `LLBCA`. -/
inductive Binder where
  | named : String → Binder
  | anon : Binder
  deriving DecidableEq, Inhabited

/-- A BC environment: a list of (variable name, type) pairs. BC bindings are always named;
    there are no anonymous bindings in the Borrow Calculus.

    Where the reference writes `Ω[x]` and `Ω[x := τ]`, addressing a binding by
    *name*, this mechanization addresses it by *position*: `Env.findVarPos`
    resolves a variable to the index of its binding, and `Env.lookup` /
    `Env.update` act at that index. -/
structure Env where
  bindings : List (String × Value)
  deriving Inhabited

@[typst "symbof" [true] false]
def Env.symbols (Ω : Env) : Finset SymbolId :=
  Ω.bindings.foldl (fun acc (_, τ) => acc ∪ τ.symbols) ∅

@[typst "tsubst" [true, true] false]
def Env.substSymbols (σ : SymbolId → SymbolId) (Ω : Env) : Env :=
  ⟨Ω.bindings.map fun (x, τ) => (x, τ.substSymbols σ)⟩

/-- `Ω' = expand(s, b, Ω) ::= [(x, expand(s, b, τ)) | (x, τ) ∈ Ω]`: symbolic
    value expansion lifted pointwise to environments (`Value.Expand`). -/
@[typst "jexpand" [true, true, true, true] false]
def Env.Expand (s : SymbolId) (b : Bool) (Ω Ω' : Env) : Prop :=
  List.Forall₂ (fun p p' => p.1 = p'.1 ∧ Value.Expand s b p.2 p'.2)
    Ω.bindings Ω'.bindings

@[typst "elookup" [true, true] false]
def Env.lookup (env : Env) (i : Nat) : Option Value :=
  (env.bindings[i]?).map Prod.snd

def Env.lookupVar (env : Env) (x : String) : Option Value :=
  (env.bindings.find? (fun (y, _) => x = y)).map Prod.snd

@[typst "efindpos" [true, true] false]
def Env.findVarPos (env : Env) (x : String) : Option Nat :=
  env.bindings.findIdx? (fun (y, _) => y == x)

@[typst "eupdate" [true, true, true] false]
def Env.update (env : Env) (i : Nat) (τ : Value) : Env :=
  match env.bindings[i]? with
  | some (b, _) => { bindings := env.bindings.set i (b, τ) }
  | none => env

/-! ### DocGen annotations -/
attribute [typst "tlit" [true] false] Value.lit
attribute [typst "tvar" [true] false] Value.var
attribute [typst "ttuple" [true] false] Value.tuple
attribute [typst "tmutb" [true, true, true]] Value.mutBorrow
attribute [typst "tshrb" [true, true]] Value.shrBorrow
attribute [typst "tmutl" [true, true]] Value.mutLoan
attribute [typst "tshrl" [true, true] false] Value.shrLoan
attribute [typst "tresb" [true, true, true, true] false] Value.resBorrow
attribute [typst "tresl" [true, true, true, true, true] false] Value.resLoan
attribute [typst "tbox" [true]] Value.box
attribute [typst "tadt" [true, true, true]] Value.adt
attribute [typst "tcons" [true, true, true, false]] Value.cons
attribute [typst "tbot" [true] false] Value.bot
attribute [typst "tfnptr" [true, true, true, false]] Value.fnPtr
attribute [typst "tsymb" [true, true] false] Value.symbolic
attribute [typst "tite" [true, true, true] false] Value.ifThenElse
attribute [typst "tbool"] Literal.Ty.bool
attribute [typst "tlit" [true] false] Literal.Ty.int
attribute [typst "tu8"] IntTy.u8
attribute [typst "tu16"] IntTy.u16
attribute [typst "tu32"] IntTy.u32
attribute [typst "tu64"] IntTy.u64
attribute [typst "tu128"] IntTy.u128
attribute [typst "ti8"] IntTy.i8
attribute [typst "ti16"] IntTy.i16
attribute [typst "ti32"] IntTy.i32
attribute [typst "ti64"] IntTy.i64
attribute [typst "ti128"] IntTy.i128
attribute [typst "tusize"] IntTy.usize
attribute [typst "tisize"] IntTy.isize
attribute [typst "tlit" [true] false] Literal.Ty.val

end BorrowCheck.BC

end
