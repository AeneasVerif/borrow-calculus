/-
  BorrowCheck.BC.Ty — Types

  See `doc/BC/01-grammar.typ` (grammar) and `doc/BC/04-lifetimes.typ`
  (§ Bound lifetimes and function-pointer binders).
-/
module

public import Mathlib.Data.Finset.Basic
public import BorrowCheck.BC.Lifetime
public import BorrowCheck.DocGen.Attr

@[expose] public section

public meta section
/- Index bounds of `xs[i]` are proved by `grind`, through the extension point
   `get_elem_tactic_extensible` of the core `get_elem_tactic`. -/
macro_rules | `(tactic| get_elem_tactic_extensible) => `(tactic| grind)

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
structure SymbolicId where
  id : Nat
  deriving DecidableEq, Inhabited

/-- The type corresponding to a concrete literal value. -/
@[typst "vtype" [true] false]
def Literal.Val.ty : Literal.Val → Literal.Ty
  | .bool _ => .bool
  | .int τ_int _ => .int τ_int

/-- BC values/types -/
inductive Ty where
  | lit : Literal.Ty → Ty
  | var : String → Ty
  | mutBorrow : Option LftVar → Ty → Ty → Ty
  | mutLoan : Option LftVar → Ty → Ty
  | shrBorrow : Option LftVar → Ty → Ty
  | shrLoan : Option LftVar → Ty → Ty
  | resBorrow : Option LftVar → Ty → Option LftVar → Ty → Ty
  | resLoan : Option LftVar → Ty → Ty → Option LftVar → Ty → Ty
  | box : Ty → Ty
  | tuple : List Ty → Ty
  /-- `T⟨αs, τs⟩`: an ADT applied to lifetime and type arguments. -/
  | adt : String → List (Option LftVar) → List Ty → Ty
  /-- `T.C_n⟨τs⟩ υs`: an application of the `n`-th constructor of `T`.
      The type arguments record layout only; `υs` are the current field types. -/
  | cons : String → Nat → List Ty → List Ty → Ty
  | bot : Ty → Ty
  /-- `for<n> fn(τs) → τ where C`: a (higher-ranked) function pointer, binding
      `n` lifetimes which scope over the constraints `C`, the input types `τs`
      and the output type `τ` (`doc/BC/01-grammar.typ`). -/
  | fnPtr : Nat → List LftVarConstraint → List Ty → Ty → Ty
  | symbolic : SymbolicId → Literal.Ty → Ty
  | ifThenElse : SymbolicId → Ty → Ty → Ty
  /-- `T⟨τs⟩.V`: a set of variants of `T`, represented as a list indexed by the
      constructor indices: `V[n] = some υs` when the constructor `C_n`, with
      current field types `υs`, is in the set, and `none` otherwise. The type
      arguments record layout only. -/
  | variants : String → List Ty → List (Option (List Ty)) → Ty
  deriving Inhabited

public meta section
/- Termination of the recursions into the field types `υs` of a set of variants
   `T⟨τs⟩.V` (`υs` with `some υs ∈ V`, `υ ∈ υs`), which the default
   `decreasing_trivial` does not see through `Option`. -/
macro_rules | `(tactic| decreasing_trivial) => `(tactic| (subst_vars; have := List.sizeOf_lt_of_mem (by assumption : (_ : Ty) ∈ (_ : List Ty)); have := List.sizeOf_lt_of_mem (by assumption : some (_ : List Ty) ∈ (_ : List (Option (List Ty)))); simp only [Option.some.sizeOf_spec] at *; omega))

end

/-- `V(n)`: the field types of the constructor `C_n` in the set of variants `V`,
    or `none` if `C_n` is not in the set (in particular if `n ≥ |V|`)
    (`doc/BC/01-grammar.typ`). -/
@[typst "vlookup" [true, true] false]
def Variants.lookup (V : List (Option (List Ty))) (n : Nat) : Option (List Ty) :=
  V[n]?.join

/-- The BC type corresponding to a literal value. -/
@[typst "vtype" [true] false]
def Literal.Val.toType (lv : Literal.Val) : BC.Ty :=
  .lit lv.ty

/-- Literal membership in a scalar or singleton literal type. -/
@[typst "vty" [true, true] false]
def Literal.Val.HasType (lit : Literal.Val) (τ : BC.Ty) : Prop :=
  lit.toType = τ ∨ Ty.lit (.val lit) = τ

/-- `is_literal_type(τ)`: `τ` is one of the literal types.

    `Eval-Switch` (`doc/BC/14-statements.typ`) needs it: its coverage premise
    quantifies over the literal *values* of `τ_lit`, and is therefore vacuous
    when `τ_lit` has none — which would let BC switch on, say, a box with an
    unconstrained outcome set, and LLBC^α could not follow. -/
@[typst "pislit" [true] false]
def Ty.IsLitType : Ty → Prop
  | .lit .bool => True
  | .lit (.int _) => True
  | .lit (.val _) => True
  | _ => False

/-- `lifetimes(τ)`: the free lifetimes occurring in a BC type, including the ones of
    the constraints of function pointers and ignoring layout annotations (bottom
    annotations and the type arguments of unfolded constructors and sets of
    variants)
    (`doc/BC/04-lifetimes.typ`, § Bound lifetimes). -/
@[typst "plfts" [true] false]
def Ty.lifetimes : Ty → Finset Lifetime
  | .lit _ => ∅
  | .var _ => ∅
  | .mutBorrow α τ_p τ_c =>
      LftVar.freeLifetimes α ∪ τ_p.lifetimes ∪ τ_c.lifetimes
  | .mutLoan α τ => LftVar.freeLifetimes α ∪ τ.lifetimes
  | .shrBorrow α τ => LftVar.freeLifetimes α ∪ τ.lifetimes
  | .shrLoan α τ => LftVar.freeLifetimes α ∪ τ.lifetimes
  | .resBorrow α τ_p β τ_f =>
      LftVar.freeLifetimes α ∪ τ_p.lifetimes ∪ LftVar.freeLifetimes β ∪ τ_f.lifetimes
  | .resLoan α τ_p τ_c β τ_f =>
      LftVar.freeLifetimes α ∪ τ_p.lifetimes ∪ τ_c.lifetimes ∪
        LftVar.freeLifetimes β ∪ τ_f.lifetimes
  | .box τ => τ.lifetimes
  | .tuple τs => τs.foldl (fun acc τ => acc ∪ τ.lifetimes) ∅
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
  | .variants _ _ V =>
      V.foldl (fun acc υs? => acc ∪ match _ : υs? with
        | none => ∅
        | some υs => υs.foldl (fun acc υ => acc ∪ υ.lifetimes) ∅) ∅

/-- `lifetimes(τs)`: the free lifetimes of a list of types. -/
@[typst "plfts" [true] false]
def Tys.lifetimes (τs : List Ty) : Finset Lifetime :=
  τs.foldl (fun acc τ => acc ∪ τ.lifetimes) ∅

/-- `∀ α? ∈ τ, P(α?)`: `P` holds for every (optional) lifetime occurring in
    `τ`, with the same traversal as `Ty.lifetimes`: the lifetimes of the
    constraints of function pointers are included, layout annotations (bottom
    annotations and the type arguments of unfolded constructors and sets of
    variants) are ignored,
    and the binders of function pointers are not opened (bound lifetimes are
    passed to `P` as they are) (`doc/BC/04-lifetimes.typ`, § Liveness,
    validity, and types with all-valid lifetimes). -/
def Ty.allLifetimes (P : Option LftVar → Prop) : Ty → Prop
  | .lit _ => True
  | .var _ => True
  | .mutBorrow α τ_p τ_c =>
      P α ∧ τ_p.allLifetimes P ∧ τ_c.allLifetimes P
  | .mutLoan α τ => P α ∧ τ.allLifetimes P
  | .shrBorrow α τ => P α ∧ τ.allLifetimes P
  | .shrLoan α τ => P α ∧ τ.allLifetimes P
  | .resBorrow α τ_p β τ_f =>
      P α ∧ τ_p.allLifetimes P ∧ P β ∧ τ_f.allLifetimes P
  | .resLoan α τ_p τ_c β τ_f =>
      P α ∧ τ_p.allLifetimes P ∧ τ_c.allLifetimes P ∧ P β ∧ τ_f.allLifetimes P
  | .box τ => τ.allLifetimes P
  | .tuple τs => ∀ τ ∈ τs, τ.allLifetimes P
  | .adt _ αs τs => (∀ α ∈ αs, P α) ∧ ∀ τ ∈ τs, τ.allLifetimes P
  | .cons _ _ _ υs => ∀ υ ∈ υs, υ.allLifetimes P
  | .bot _ => True
  | .fnPtr _ C τs τ =>
      (∀ c ∈ C, P c.shorter ∧ P c.longer) ∧
        (∀ τ ∈ τs, τ.allLifetimes P) ∧ τ.allLifetimes P
  | .symbolic _ _ => True
  | .ifThenElse _ τ₀ τ₁ => τ₀.allLifetimes P ∧ τ₁.allLifetimes P
  | .variants _ _ V => ∀ υs, some υs ∈ V → ∀ υ ∈ υs, υ.allLifetimes P

/-- `symbolic_ids(τ)`: the symbolic ids occurring in `τ`, ignoring layout
    annotations (`doc/BC/01-grammar.typ`, *Symbolic values*). -/
@[typst "symbof" [true] false]
def Ty.symbolicIds : Ty → Finset SymbolicId
  | .lit _ => ∅
  | .var _ => ∅
  | .mutBorrow _ τ_p τ_c => τ_p.symbolicIds ∪ τ_c.symbolicIds
  | .mutLoan _ τ => τ.symbolicIds
  | .shrBorrow _ τ => τ.symbolicIds
  | .shrLoan _ τ => τ.symbolicIds
  | .resBorrow _ τ_p _ τ_f => τ_p.symbolicIds ∪ τ_f.symbolicIds
  | .resLoan _ τ_p τ_c _ τ_f => τ_p.symbolicIds ∪ τ_c.symbolicIds ∪ τ_f.symbolicIds
  | .box τ => τ.symbolicIds
  | .tuple τs => τs.foldl (fun acc τ => acc ∪ τ.symbolicIds) ∅
  | .adt _ _ τs => τs.foldl (fun acc τ => acc ∪ τ.symbolicIds) ∅
  | .cons _ _ _ υs => υs.foldl (fun acc υ => acc ∪ υ.symbolicIds) ∅
  | .bot _ => ∅
  | .fnPtr _ _ τs τ => τs.foldl (fun acc τ => acc ∪ τ.symbolicIds) ∅ ∪ τ.symbolicIds
  | .symbolic s _ => {s}
  | .ifThenElse s τ₀ τ₁ => {s} ∪ τ₀.symbolicIds ∪ τ₁.symbolicIds
  | .variants _ _ V =>
      V.foldl (fun acc υs? => acc ∪ match _ : υs? with
        | none => ∅
        | some υs => υs.foldl (fun acc υ => acc ∪ υ.symbolicIds) ∅) ∅

/-- Rename the symbolic ids of a type, preserving layout annotations. -/
@[typst "tsubst" [true, true] false]
def Ty.substSymbolicIds (σ : SymbolicId → SymbolicId) : Ty → Ty
  | .lit τ => .lit τ
  | .var a => .var a
  | .mutBorrow α τ_p τ_c => .mutBorrow α (substSymbolicIds σ τ_p) (substSymbolicIds σ τ_c)
  | .mutLoan α τ => .mutLoan α (substSymbolicIds σ τ)
  | .shrBorrow α τ => .shrBorrow α (substSymbolicIds σ τ)
  | .shrLoan α τ => .shrLoan α (substSymbolicIds σ τ)
  | .resBorrow α τ_p β τ_f => .resBorrow α (substSymbolicIds σ τ_p) β (substSymbolicIds σ τ_f)
  | .resLoan α τ_p τ_c β τ_f =>
      .resLoan α (substSymbolicIds σ τ_p) (substSymbolicIds σ τ_c) β (substSymbolicIds σ τ_f)
  | .box τ => .box (substSymbolicIds σ τ)
  | .tuple τs => .tuple (τs.map (substSymbolicIds σ))
  | .adt T αs τs => .adt T αs (τs.map (substSymbolicIds σ))
  | .cons T n τs υs => .cons T n τs (υs.map (substSymbolicIds σ))
  | .bot τ => .bot τ
  | .fnPtr n C τs τ => .fnPtr n C (τs.map (substSymbolicIds σ)) (substSymbolicIds σ τ)
  | .symbolic s τ => .symbolic (σ s) τ
  | .ifThenElse s τ₀ τ₁ => .ifThenElse (σ s) (substSymbolicIds σ τ₀) (substSymbolicIds σ τ₁)
  | .variants T τs V =>
      .variants T τs (V.map fun υs? => match _ : υs? with
        | none => none
        | some υs => some (υs.map (substSymbolicIds σ)))

/-! ### Bound lifetimes: shifting, opening and local closure

See `doc/BC/04-lifetimes.typ`, § Bound lifetimes and function-pointer binders. -/

/-- Shift the bound lifetimes `⟨d, i⟩` with `d ≥ c` of a type to `⟨d + 1, i⟩`
    (`c` is incremented under every function-pointer binder). Used by the
    capture-avoiding substitutions when they go under a binder. -/
def Ty.shiftLft (c : Nat) : Ty → Ty
  | .lit τ => .lit τ
  | .var a => .var a
  | .mutBorrow α τ_p τ_c =>
      .mutBorrow (α.map (LftVar.shift c)) (shiftLft c τ_p) (shiftLft c τ_c)
  | .mutLoan α τ => .mutLoan (α.map (LftVar.shift c)) (shiftLft c τ)
  | .shrBorrow α τ => .shrBorrow (α.map (LftVar.shift c)) (shiftLft c τ)
  | .shrLoan α τ => .shrLoan (α.map (LftVar.shift c)) (shiftLft c τ)
  | .resBorrow α τ_p β τ_f =>
      .resBorrow (α.map (LftVar.shift c)) (shiftLft c τ_p)
        (β.map (LftVar.shift c)) (shiftLft c τ_f)
  | .resLoan α τ_p τ_c β τ_f =>
      .resLoan (α.map (LftVar.shift c)) (shiftLft c τ_p) (shiftLft c τ_c)
        (β.map (LftVar.shift c)) (shiftLft c τ_f)
  | .box τ => .box (shiftLft c τ)
  | .tuple τs => .tuple (τs.map (shiftLft c))
  | .adt T αs τs => .adt T (αs.map (·.map (LftVar.shift c))) (τs.map (shiftLft c))
  | .cons T n τs υs => .cons T n (τs.map (shiftLft c)) (υs.map (shiftLft c))
  | .bot τ => .bot (shiftLft c τ)
  | .fnPtr n C τs τ =>
      .fnPtr n (LftVarConstraint.shift (c + 1) C)
        (τs.map (shiftLft (c + 1))) (shiftLft (c + 1) τ)
  | .symbolic s τ => .symbolic s τ
  | .ifThenElse s τ₀ τ₁ => .ifThenElse s (shiftLft c τ₀) (shiftLft c τ₁)
  | .variants T τs V =>
      .variants T (τs.map (shiftLft c)) (V.map fun υs? => match _ : υs? with
        | none => none
        | some υs => some (υs.map (shiftLft c)))

/-- `open(βs, τ)`: open a type at the binder `k` (by default `0`, the body `τ`
    of a function pointer): replace every bound lifetime `⟨k, i⟩` by the
    optional free lifetime `βs[i]` (`k` is incremented under every
    function-pointer binder, and the constraints are opened as well). -/
@[typst "topen" [true, true, true] false]
def Ty.open (βs : List (Option Lifetime)) (k : Nat := 0) : Ty → Ty
  | .lit τ => .lit τ
  | .var a => .var a
  | .mutBorrow α τ_p τ_c =>
      .mutBorrow (α.bind (LftVar.open βs k)) (Ty.open βs k τ_p) (Ty.open βs k τ_c)
  | .mutLoan α τ => .mutLoan (α.bind (LftVar.open βs k)) (Ty.open βs k τ)
  | .shrBorrow α τ => .shrBorrow (α.bind (LftVar.open βs k)) (Ty.open βs k τ)
  | .shrLoan α τ => .shrLoan (α.bind (LftVar.open βs k)) (Ty.open βs k τ)
  | .resBorrow α τ_p β τ_f =>
      .resBorrow (α.bind (LftVar.open βs k)) (Ty.open βs k τ_p)
        (β.bind (LftVar.open βs k)) (Ty.open βs k τ_f)
  | .resLoan α τ_p τ_c β τ_f =>
      .resLoan (α.bind (LftVar.open βs k)) (Ty.open βs k τ_p) (Ty.open βs k τ_c)
        (β.bind (LftVar.open βs k)) (Ty.open βs k τ_f)
  | .box τ => .box (Ty.open βs k τ)
  | .tuple τs => .tuple (τs.map (Ty.open βs k))
  | .adt T αs τs =>
      .adt T (αs.map (·.bind (LftVar.open βs k))) (τs.map (Ty.open βs k))
  | .cons T n τs υs => .cons T n (τs.map (Ty.open βs k)) (υs.map (Ty.open βs k))
  | .bot τ => .bot (Ty.open βs k τ)
  | .fnPtr n C τs τ =>
      .fnPtr n (LftVarConstraint.open βs (k + 1) C)
        (τs.map (Ty.open βs (k + 1))) (Ty.open βs (k + 1) τ)
  | .symbolic s τ => .symbolic s τ
  | .ifThenElse s τ₀ τ₁ => .ifThenElse s (Ty.open βs k τ₀) (Ty.open βs k τ₁)
  | .variants T τs V =>
      .variants T (τs.map (Ty.open βs k)) (V.map fun υs? => match _ : υs? with
        | none => none
        | some υs => some (υs.map (Ty.open βs k)))

/-- `close(βs, τ)`: close a type at the binder `k` (by default `0`: the free
    lifetimes `βs` of `τ` become the lifetimes bound by a new outermost binder),
    the dual of `Ty.open`: replace every free lifetime `βs[i]` by the bound
    lifetime `⟨k, i⟩` (`k` is incremented under every function-pointer binder,
    and the constraints are closed as well). -/
@[typst "tclose" [true, true, true] false]
def Ty.close (βs : List Lifetime) (k : Nat := 0) : Ty → Ty
  | .lit τ => .lit τ
  | .var a => .var a
  | .mutBorrow α τ_p τ_c =>
      .mutBorrow (α.map (LftVar.close βs k)) (Ty.close βs k τ_p) (Ty.close βs k τ_c)
  | .mutLoan α τ => .mutLoan (α.map (LftVar.close βs k)) (Ty.close βs k τ)
  | .shrBorrow α τ => .shrBorrow (α.map (LftVar.close βs k)) (Ty.close βs k τ)
  | .shrLoan α τ => .shrLoan (α.map (LftVar.close βs k)) (Ty.close βs k τ)
  | .resBorrow α τ_p β τ_f =>
      .resBorrow (α.map (LftVar.close βs k)) (Ty.close βs k τ_p)
        (β.map (LftVar.close βs k)) (Ty.close βs k τ_f)
  | .resLoan α τ_p τ_c β τ_f =>
      .resLoan (α.map (LftVar.close βs k)) (Ty.close βs k τ_p) (Ty.close βs k τ_c)
        (β.map (LftVar.close βs k)) (Ty.close βs k τ_f)
  | .box τ => .box (Ty.close βs k τ)
  | .tuple τs => .tuple (τs.map (Ty.close βs k))
  | .adt T αs τs =>
      .adt T (αs.map (·.map (LftVar.close βs k))) (τs.map (Ty.close βs k))
  | .cons T n τs υs => .cons T n (τs.map (Ty.close βs k)) (υs.map (Ty.close βs k))
  | .bot τ => .bot (Ty.close βs k τ)
  | .fnPtr n C τs τ =>
      .fnPtr n (LftVarConstraint.close βs (k + 1) C)
        (τs.map (Ty.close βs (k + 1))) (Ty.close βs (k + 1) τ)
  | .symbolic s τ => .symbolic s τ
  | .ifThenElse s τ₀ τ₁ => .ifThenElse s (Ty.close βs k τ₀) (Ty.close βs k τ₁)
  | .variants T τs V =>
      .variants T (τs.map (Ty.close βs k)) (V.map fun υs? => match _ : υs? with
        | none => none
        | some υs => some (υs.map (Ty.close βs k)))

/-- `open(βs, C)` seen as constraints between optional free lifetimes
    (`LftVarConstraint.toFree`): the opened constraints of a function pointer, as
    used by `Γ ∪ {βs, C}`, `Γ ⊢ C` and `end_Γ(C)`, which the reference only
    defines on optional free lifetimes (`doc/BC/01-grammar.typ`, ⚠ Convention).
    The conversion is only exact when the opened constraints are closed
    (`LftVarConstraint.Closed (LftVarConstraint.open βs C)`, which holds by
    construction where it is used): a remaining bound lifetime is mapped to `∅`.
    The rules of BC use the coercion encoding `open(βs, C) = ↑C_o` instead. -/
@[typst "topen" [true, true] false]
def LftVarConstraint.openFree (βs : List (Option Lifetime)) (C : List LftVarConstraint) :
    List LftOptConstraint :=
  (LftVarConstraint.open βs 0 C).map LftVarConstraint.toFree

/-- `close(βs, C)` on constraints between optional free lifetimes: the
    constraints become those of a function-pointer type (`LftOptConstraint.toVar`)
    whose free lifetimes `βs` are bound by a new outermost binder. -/
@[typst "tclose" [true, true] false]
def LftOptConstraint.close (βs : List Lifetime) (C : List LftOptConstraint) :
    List LftVarConstraint :=
  LftVarConstraint.close βs 0 (C.map LftOptConstraint.toVar)

mutual
/-- `closed_in(A, τ)`: every bound lifetime of `τ` (including those of the layout
    annotations and of the constraints of its function pointers) refers to an
    existing binder, the arities of the binders enclosing `τ` being `A`
    (innermost first) (`doc/BC/04-lifetimes.typ`, § Bound lifetimes). -/
@[typst "pclosedin" [true, true] false]
def Ty.ClosedIn (A : List Nat) : Ty → Prop
  | .lit _ => True
  | .var _ => True
  | .mutBorrow α τ_p τ_c => LftVar.ClosedIn A α ∧ Ty.ClosedIn A τ_p ∧ Ty.ClosedIn A τ_c
  | .mutLoan α τ => LftVar.ClosedIn A α ∧ Ty.ClosedIn A τ
  | .shrBorrow α τ => LftVar.ClosedIn A α ∧ Ty.ClosedIn A τ
  | .shrLoan α τ => LftVar.ClosedIn A α ∧ Ty.ClosedIn A τ
  | .resBorrow α τ_p β τ_f =>
      LftVar.ClosedIn A α ∧ Ty.ClosedIn A τ_p ∧ LftVar.ClosedIn A β ∧ Ty.ClosedIn A τ_f
  | .resLoan α τ_p τ_c β τ_f =>
      LftVar.ClosedIn A α ∧ Ty.ClosedIn A τ_p ∧ Ty.ClosedIn A τ_c ∧
        LftVar.ClosedIn A β ∧ Ty.ClosedIn A τ_f
  | .box τ => Ty.ClosedIn A τ
  | .tuple τs => Tys.ClosedIn A τs
  | .adt _ αs τs => (∀ α ∈ αs, LftVar.ClosedIn A α) ∧ Tys.ClosedIn A τs
  | .cons _ _ τs υs => Tys.ClosedIn A τs ∧ Tys.ClosedIn A υs
  | .bot τ => Ty.ClosedIn A τ
  | .fnPtr n C τs τ =>
      (∀ c ∈ C, LftVar.ClosedIn (n :: A) c.shorter ∧ LftVar.ClosedIn (n :: A) c.longer) ∧
        Tys.ClosedIn (n :: A) τs ∧ Ty.ClosedIn (n :: A) τ
  | .symbolic _ _ => True
  | .ifThenElse _ τ₀ τ₁ => Ty.ClosedIn A τ₀ ∧ Ty.ClosedIn A τ₁
  | .variants _ τs V => Tys.ClosedIn A τs ∧ Variants.ClosedIn A V

/-- `closed_in(A, τs)`, pointwise. -/
@[typst "pclosedin" [true, true] false]
def Tys.ClosedIn (A : List Nat) : List Ty → Prop
  | [] => True
  | τ :: τs => Ty.ClosedIn A τ ∧ Tys.ClosedIn A τs

/-- `closed_in(A, V)`: `closed_in(A, υs)` for every `some υs` of a set of variants. -/
@[typst "pclosedin" [true, true] false]
def Variants.ClosedIn (A : List Nat) : List (Option (List Ty)) → Prop
  | [] => True
  | υs? :: V => OptTys.ClosedIn A υs? ∧ Variants.ClosedIn A V

/-- `closed_in(A, υs?)`: `closed_in(A, υs)` if `υs? = some υs`. -/
@[typst "pclosedin" [true, true] false]
def OptTys.ClosedIn (A : List Nat) : Option (List Ty) → Prop
  | none => True
  | some υs => Tys.ClosedIn A υs
end

/-- `closed(τ) ::= closed_in([], τ)`: `τ` has no dangling bound lifetimes. -/
@[typst "pclosed" [true] false]
def Ty.Closed (τ : Ty) : Prop := τ.ClosedIn []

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

attribute [typst "borelse" [true, true] false] Bool.or

attribute [typst "bandalso" [true, true] false] Bool.and

/-! ### DocGen annotations -/
attribute [typst "tlit" [true] false] Ty.lit
attribute [typst "tvar" [true] false] Ty.var
attribute [typst "ttuple" [true] false] Ty.tuple
attribute [typst "tmutb" [true, true, true]] Ty.mutBorrow
attribute [typst "tshrb" [true, true]] Ty.shrBorrow
attribute [typst "tmutl" [true, true]] Ty.mutLoan
attribute [typst "tshrl" [true, true] false] Ty.shrLoan
attribute [typst "tresb" [true, true, true, true] false] Ty.resBorrow
attribute [typst "tresl" [true, true, true, true, true] false] Ty.resLoan
attribute [typst "tbox" [true]] Ty.box
attribute [typst "tadt" [true, true, true]] Ty.adt
attribute [typst "tcons" [true, true, true, false]] Ty.cons
attribute [typst "tbot" [true] false] Ty.bot
attribute [typst "tfnptr" [true, true, true, false]] Ty.fnPtr
attribute [typst "tsymb" [true, true] false] Ty.symbolic
attribute [typst "tite" [true, true, true] false] Ty.ifThenElse
attribute [typst "tvariants" [true, true, true]] Ty.variants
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
