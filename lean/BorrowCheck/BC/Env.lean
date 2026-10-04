module

public import Mathlib.Data.Finset.Basic
public import BorrowCheck.BC.Lifetime
public import BorrowCheck.DocGen.Attr

@[expose] public section

public meta section
macro "get_elem_tactic" : tactic => `(tactic| grind)

end

namespace BorrowCheck.BC

/-- A concrete literal value. -/
inductive Literal.Val where
  | bool : Bool → Literal.Val
  | u32 : UInt32 → Literal.Val
  | i32 : Int32 → Literal.Val
  deriving DecidableEq, Inhabited

/-- Scalar literal types and singleton literal types. -/
inductive Literal.Ty where
  | bool : Literal.Ty
  | u32 : Literal.Ty
  | i32 : Literal.Ty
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
  | .u32 _ => .u32
  | .i32 _ => .i32

/-- Whether a literal value is a Boolean. -/
def Literal.Val.isBool : Literal.Val → Bool
  | .bool _ => true
  | _ => false

/-- Whether a literal type is `bool` or a Boolean singleton. -/
def Literal.Ty.isBool : Literal.Ty → Bool
  | .bool => true
  | .val lit => lit.isBool
  | _ => false

/-- BC values/types -/
inductive Value where
  | lit : Literal.Ty → Value
  | var : String → Value
  | tuple : List Value → Value
  | mutBorrow : Option Lifetime → Value → Value → Value
  | shrBorrow : Option Lifetime → Value → Value
  | mutLoan : Option Lifetime → Value → Value
  | shrLoan : Option Lifetime → Value → Value
  | resBorrow : Option Lifetime → Value → Option Lifetime → Value → Value
  | resLoan : Option Lifetime → Value → Value → Option Lifetime → Value → Value
  | box : Value → Value
  /-- `T⟨α?⃗, τ⃗⟩`: an ADT applied to lifetime and type arguments. -/
  | adt : String → List (Option Lifetime) → List Value → Value
  /-- `T.C_n⟨τ⃗⟩ υ⃗`: an application of the `n`-th constructor of `T`.
      The type arguments record layout only; `υ⃗` are the current field types. -/
  | cons : String → Nat → List Value → List Value → Value
  | bot : Value → Value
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

    `Eval-Switch` (`doc/BC/13-statements.typ`) needs it: its coverage premise
    quantifies over the literal *values* of `τ_lit`, and is therefore vacuous
    when `τ_lit` has none — which would let BC switch on, say, a box with an
    unconstrained outcome set, and LLBC^α could not follow. -/
@[typst "pislit" [true] false]
def Value.IsLitType : Value → Prop
  | .lit _ => True
  | _ => False

/-- Lifetimes occurring in a BC type, ignoring bottom and constructor layout annotations. -/
def Value.lifetimes : Value → Finset Lifetime
  | .lit _ => ∅
  | .var _ => ∅
  | .tuple τs => τs.foldl (fun acc τ => acc ∪ τ.lifetimes) ∅
  | .mutBorrow α τ_p τ_c =>
      α.toList.toFinset ∪ τ_p.lifetimes ∪ τ_c.lifetimes
  | .shrBorrow α τ => α.toList.toFinset ∪ τ.lifetimes
  | .mutLoan α τ => α.toList.toFinset ∪ τ.lifetimes
  | .shrLoan α τ => α.toList.toFinset ∪ τ.lifetimes
  | .resBorrow α τ_p β τ_f =>
      α.toList.toFinset ∪ τ_p.lifetimes ∪ β.toList.toFinset ∪ τ_f.lifetimes
  | .resLoan α τ_p τ_c β τ_f =>
      α.toList.toFinset ∪ τ_p.lifetimes ∪ τ_c.lifetimes ∪
        β.toList.toFinset ∪ τ_f.lifetimes
  | .box τ => τ.lifetimes
  | .adt _ αs τs =>
      (αs.flatMap Option.toList).toFinset ∪
        τs.foldl (fun acc τ => acc ∪ τ.lifetimes) ∅
  | .cons _ _ _ υs =>
      υs.foldl (fun acc υ => acc ∪ υ.lifetimes) ∅
  | .bot _ => ∅
  | .symbolic _ _ => ∅
  | .ifThenElse _ τ₀ τ₁ => τ₀.lifetimes ∪ τ₁.lifetimes

/-- `lifetimes(τ)`: every lifetime occurring in a BC type, *including* the ones of
    a bottom annotation.

    `Value.lifetimes` deliberately ignores a bottom's annotation, which is only
    layout information. Two conditions have to see it: declaration consistency
    (`doc/BC/14-adt.typ`), which must constrain every occurrence, and the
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
      α.toList.toFinset ∪ τ_p.allLifetimes ∪ τ_c.allLifetimes
  | .shrBorrow α τ => α.toList.toFinset ∪ τ.allLifetimes
  | .mutLoan α τ => α.toList.toFinset ∪ τ.allLifetimes
  | .shrLoan α τ => α.toList.toFinset ∪ τ.allLifetimes
  | .resBorrow α τ_p β τ_f =>
      α.toList.toFinset ∪ τ_p.allLifetimes ∪ β.toList.toFinset ∪ τ_f.allLifetimes
  | .resLoan α τ_p τ_c β τ_f =>
      α.toList.toFinset ∪ τ_p.allLifetimes ∪ τ_c.allLifetimes ∪
        β.toList.toFinset ∪ τ_f.allLifetimes
  | .box τ => τ.allLifetimes
  | .adt _ αs τs =>
      (αs.flatMap Option.toList).toFinset ∪
        τs.foldl (fun acc τ => acc ∪ τ.allLifetimes) ∅
  | .cons _ _ τs υs =>
      τs.foldl (fun acc τ => acc ∪ τ.allLifetimes) ∅ ∪
        υs.foldl (fun acc υ => acc ∪ υ.allLifetimes) ∅
  | .bot τ => τ.allLifetimes
  | .symbolic _ _ => ∅
  | .ifThenElse _ τ₀ τ₁ => τ₀.allLifetimes ∪ τ₁.allLifetimes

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
  | .symbolic s τ => .symbolic (σ s) τ
  | .ifThenElse s τ₀ τ₁ => .ifThenElse (σ s) (substSymbols σ τ₀) (substSymbols σ τ₁)

/-- `expand(s, b, τ)`: replace the Boolean symbolic value `s` with the singleton `b` in the
    current types. Promised and future types, layouts, ADT type parameters and
    ended mutable borrows are unchanged. -/
@[typst "pexpand" [true, true, true] false]
def Value.expand (s : SymbolId) (b : Bool) : Value → Value
  | .lit τ => .lit τ
  | .var a => .var a
  | .tuple τs => .tuple (τs.map (expand s b))
  | .mutBorrow none τ_p τ_c => .mutBorrow none τ_p τ_c
  | .mutBorrow (some α) τ_p τ_c => .mutBorrow (some α) τ_p (expand s b τ_c)
  | .shrBorrow α τ => .shrBorrow α (expand s b τ)
  | .mutLoan α τ => .mutLoan α τ
  | .shrLoan α τ => .shrLoan α (expand s b τ)
  | .resBorrow α τ_p β τ_f => .resBorrow α τ_p β τ_f
  | .resLoan α τ_p τ_c β τ_f => .resLoan α τ_p (expand s b τ_c) β τ_f
  | .box τ => .box (expand s b τ)
  | .adt T αs τs => .adt T αs τs
  | .cons T n τs υs => .cons T n τs (υs.map (expand s b))
  | .bot τ => .bot τ
  | .symbolic s' τ =>
      if s = s' ∧ τ.isBool then .lit (.val (.bool b)) else .symbolic s' τ
  | .ifThenElse s' τ₀ τ₁ => .ifThenElse s' (expand s b τ₀) (expand s b τ₁)

/-- Simplify conditional guards; symbolic literals and layouts are unchanged. -/
@[typst "simpifs" [true, true, true] false]
def Value.simpIfs (s : SymbolId) (b : Bool) : Value → Value
  | .lit τ => .lit τ
  | .var a => .var a
  | .tuple τs => .tuple (τs.map (simpIfs s b))
  | .mutBorrow α τ_p τ_c => .mutBorrow α (simpIfs s b τ_p) (simpIfs s b τ_c)
  | .shrBorrow α τ => .shrBorrow α (simpIfs s b τ)
  | .mutLoan α τ => .mutLoan α (simpIfs s b τ)
  | .shrLoan α τ => .shrLoan α (simpIfs s b τ)
  | .resBorrow α τ_p β τ_f => .resBorrow α (simpIfs s b τ_p) β (simpIfs s b τ_f)
  | .resLoan α τ_p τ_c β τ_f =>
      .resLoan α (simpIfs s b τ_p) (simpIfs s b τ_c) β (simpIfs s b τ_f)
  | .box τ => .box (simpIfs s b τ)
  | .adt T αs τs => .adt T αs (τs.map (simpIfs s b))
  | .cons T n τs υs => .cons T n τs (υs.map (simpIfs s b))
  | .bot τ => .bot τ
  | .symbolic s' τ => .symbolic s' τ
  | .ifThenElse s' τ₀ τ₁ =>
      if s = s' then
        if b then simpIfs s b τ₀ else simpIfs s b τ₁
      else
        .ifThenElse s' (simpIfs s b τ₀) (simpIfs s b τ₁)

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

@[typst "pexpand" [true, true, true] false]
def Env.expand (s : SymbolId) (b : Bool) (Ω : Env) : Env :=
  ⟨Ω.bindings.map fun (x, τ) => (x, τ.expand s b)⟩

@[typst "simpifs" [true, true, true] false]
def Env.simpIfs (s : SymbolId) (b : Bool) (Ω : Env) : Env :=
  ⟨Ω.bindings.map fun (x, τ) => (x, τ.simpIfs s b)⟩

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
attribute [typst "tsymb" [true, true] false] Value.symbolic
attribute [typst "tite" [true, true, true] false] Value.ifThenElse
attribute [typst "tbool"] Literal.Ty.bool
attribute [typst "tu32"] Literal.Ty.u32
attribute [typst "ti32"] Literal.Ty.i32
attribute [typst "tlit" [true] false] Literal.Ty.val

end BorrowCheck.BC

end
