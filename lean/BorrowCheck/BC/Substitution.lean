/-
  BorrowCheck.BC.Substitution — Substitutions on BC syntax

  The instantiation `σ` of the binders of a declaration
  (`doc/BC/05-compatibility.typ`, `doc/BC/11-rvalue.typ`, …), the maps on the
  free lifetimes of a type (`doc/BC/04-lifetimes.typ`), the renamings of
  lifetimes (`doc/BC/12-reorganization.typ`), and the renaming substitutions
  `σ(τ)`, `σ(f_d.body)` used by `Eval-Call-Body-*` in `doc/Proofs/llbca.typ`.

  `doc/Proofs/llbca.typ` (§ Statement evaluation) uses `σ(τ)` and
  `σ(f_d.body)` in `Eval-Call-Body-Return` and `Eval-Call-Body-Stop`: entering a
  function body instantiates the binders of its signature *and* renames the
  lifetimes the signature does not bind, so that they do not collide with the
  lifetimes already in use at the call site.

  Unlike `Value.substFunDecl`, which is driven by a declaration and maps every
  unbound lifetime to `∅`, a `Subst` is a total renaming: it is defined on every
  lifetime, which is what lets `Eval-Call-*` rename the *inner* lifetimes of the
  callee's body.
-/
module

public import BorrowCheck.BC.Declarations
public import BorrowCheck.BC.Env
public import BorrowCheck.DocGen.Attr

@[expose] public section

namespace BorrowCheck.BC

/-- A substitution `σ`: a total renaming of lifetimes together with an
    instantiation of type variables. -/
structure Subst where
  /-- `σ(α)`: the lifetime `α` is renamed to `σ(α)`. -/
  lft : Lifetime → Lifetime
  /-- `σ(a)`: the type variable `a` is instantiated by `σ(a)`. -/
  ty : String → Value

/-- Substitute supplied signature arguments, leaving unbound names unchanged.
    Evaluation rules check both argument counts before using this substitution. -/
@[typst "signatureSubst" [true, true, true, true] false]
def Subst.ofParams (lifetimes : List Lifetime) (typeVars : List String)
    (αs : List Lifetime) (τs : List Value) : Subst where
  lft α :=
    match lifetimes.findIdx? (fun β => decide (β = α)) with
    | some i => (αs[i]?).getD α
    | none => α
  ty a :=
    match typeVars.findIdx? (fun b => b == a) with
    | some j => (τs[j]?).getD (.var a)
    | none => .var a

/-- `σ(α)`: the renaming of a lifetime. A wrapper around the projection, so that
    document generation renders the application rather than the field. -/
@[typst "tsubst" [true, true] false]
def Subst.applyLft (σ : Subst) (α : Lifetime) : Lifetime := σ.lft α

/-- `σ(a)`: the instantiation of a type variable; see `Subst.applyLft`. -/
@[typst "tsubst" [true, true] false]
def Subst.applyTy (σ : Subst) (a : String) : Value := σ.ty a

/-- The substitution `σ` seen from under a function-pointer binder: the bound
    lifetimes of the types it substitutes are shifted. -/
def Subst.shift (σ : Subst) : Subst where
  lft := σ.lft
  ty a := (σ.ty a).shiftLft 0

/-- `σ(τ)`: apply `σ` inside a BC type. Only free lifetimes and type variables are
    replaced, and the substitution avoids captures: under a function-pointer
    binder, the bound lifetimes of the substituted types are shifted (the
    reference only substitutes closed types, for which shifting is the
    identity). -/
@[typst "tsubst" [true, true] false]
def Value.subst : Subst → Value → Value
  | _, .lit l => .lit l
  | σ, .var a => σ.ty a
  | σ, .tuple τs => .tuple (τs.map (Value.subst σ))
  | σ, .mutBorrow α τ_p τ_c =>
      .mutBorrow (α.map (LftVar.rename σ.lft)) (τ_p.subst σ) (τ_c.subst σ)
  | σ, .shrBorrow α τ => .shrBorrow (α.map (LftVar.rename σ.lft)) (τ.subst σ)
  | σ, .mutLoan α τ => .mutLoan (α.map (LftVar.rename σ.lft)) (τ.subst σ)
  | σ, .shrLoan α τ => .shrLoan (α.map (LftVar.rename σ.lft)) (τ.subst σ)
  | σ, .resBorrow α τ_p β τ_f =>
      .resBorrow (α.map (LftVar.rename σ.lft)) (τ_p.subst σ)
        (β.map (LftVar.rename σ.lft)) (τ_f.subst σ)
  | σ, .resLoan α τ_p τ_c β τ_f =>
      .resLoan (α.map (LftVar.rename σ.lft)) (τ_p.subst σ) (τ_c.subst σ)
        (β.map (LftVar.rename σ.lft)) (τ_f.subst σ)
  | σ, .box τ => .box (τ.subst σ)
  | σ, .adt T αs τs =>
      .adt T (αs.map (fun α => α.map (LftVar.rename σ.lft))) (τs.map (Value.subst σ))
  | σ, .cons T n τs υs =>
      .cons T n (τs.map (Value.subst σ))
        (υs.map (Value.subst σ))
  | σ, .bot τ => .bot (τ.subst σ)
  | σ, .fnPtr n C τs τ =>
      .fnPtr n
        (C.map (fun c => ⟨c.shorter.map (LftVar.rename σ.lft),
          c.longer.map (LftVar.rename σ.lft)⟩))
        (τs.map (Value.subst σ.shift)) (τ.subst σ.shift)
  | _, .symbolic s τ => .symbolic s τ
  | σ, .ifThenElse s τ₀ τ₁ => .ifThenElse s (τ₀.subst σ) (τ₁.subst σ)

/-- `σ(op)`: apply `σ` inside an operand. Places carry neither lifetimes nor
    types, so they are left untouched. -/
@[typst "tsubst" [true, true] false]
def Operand.subst (σ : Subst) : Operand → Operand
  | .move p => .move p
  | .copy p => .copy p
  | .lit lv => .lit lv
  | .tuple ops => .tuple (ops.map (Operand.subst σ))
  | .cons T n τs ops =>
      .cons T n (τs.map (Value.subst σ)) (ops.map (Operand.subst σ))

/-- `σ(rv)`: apply `σ` inside an rvalue. -/
@[typst "tsubst" [true, true] false]
def Rvalue.subst (σ : Subst) : Rvalue → Rvalue
  | .op op₀ => .op (op₀.subst σ)
  | .mutBorrow p => .mutBorrow p
  | .shrBorrow p => .shrBorrow p
  | .resBorrow p => .resBorrow p
  | .binOp b op₀ op₁ => .binOp b (op₀.subst σ) (op₁.subst σ)
  | .unOp u op₀ => .unOp u (op₀.subst σ)
  | .cast op₀ τ_int => .cast (op₀.subst σ) τ_int
  | .new op₀ => .new (op₀.subst σ)
  | .fnPtr f n ℓs τs => .fnPtr f n (ℓs.map (LftVar.rename σ.lft)) (τs.map (Value.subst σ))

mutual

/-- `σ(s)`: apply `σ` inside a statement. -/
@[typst "tsubst" [true, true] false]
def Statement.subst (σ : Subst) : Statement → Statement
  | .assign p rv => .assign p (rv.subst σ)
  | .abort => .abort
  | .free p => .free p
  | .call p f αs τs ops =>
      .call p f (αs.map σ.lft) (τs.map (Value.subst σ))
        (ops.map (Operand.subst σ))
  | .callPtr p op αs ops =>
      .callPtr p (op.subst σ) (αs.map σ.lft) (ops.map (Operand.subst σ))
  | .return => .return
  | .break n => .break n
  | .continue n => .continue n
  | .nop => .nop
  | .switch p branches fallback =>
      .switch p (Statement.substLitBranches σ branches)
        (Statement.substFallback σ fallback)
  | .match p branches =>
      .match p (Statement.substCtorBranches σ branches)
  | .loop b => .loop (Block.subst σ b)

/-- `σ(b⃗)`: apply `σ` inside the branches of a `switch`. -/
def Statement.substLitBranches (σ : Subst) :
    PartialMap Literal.Val (List Statement) → PartialMap Literal.Val (List Statement)
  | ⟨dom, get⟩ => ⟨dom, fun lv h => Block.subst σ (get lv h)⟩

/-- `σ(b⃗)`: apply `σ` inside the branches of a `match`. -/
def Statement.substCtorBranches (σ : Subst) :
    PartialMap Nat (List Statement) → PartialMap Nat (List Statement)
  | ⟨dom, get⟩ => ⟨dom, fun n h => Block.subst σ (get n h)⟩

/-- `σ(b?)`: apply `σ` inside an optional fallback block. -/
def Statement.substFallback (σ : Subst) :
    Option (List Statement) → Option (List Statement)
  | none => none
  | some b => some (Block.subst σ b)

/-- `σ(block)`: apply `σ` inside a block. -/
@[typst "tsubst" [true, true] false]
def Block.subst (σ : Subst) : List Statement → List Statement
  | [] => []
  | s :: b => Statement.subst σ s :: Block.subst σ b

end

/-! ### Instantiating the binders of a declaration

The reference writes `σ = {T_d.lifetimes[i] ↦ α?_i, T_d.typeVars[j] ↦ τ_j}` and
applies `σ` to the *declared* type of a constructor field. We model `σ` by the
declaration together with the actual arguments. -/

/-- The actual lifetime argument substituted for a bound lifetime of `T_d`.
    Lifetimes that are not bound by the declaration are mapped to `none`
    (this shouldn't happen for well-formed types, but this modelling choice
    allows proving some important theorems without requiring any well-formedness
    assumptions). -/
def TypeDecl.lftArg {L : Type} (T_d : TypeDecl) (αs : List (Option L))
    (α : Lifetime) : Option L :=
  match T_d.lifetimes.findIdx? (fun b => b.name = α) with
  | some i => (αs[i]?).getD none
  | none => none

/-- The actual type argument substituted for a bound type variable of `T_d`.
    `none` means the variable is not bound by the declaration. -/
def TypeDecl.tyArg (T_d : TypeDecl) (τs : List Value)
    (a : String) : Option Value :=
  match T_d.typeVars.findIdx? (fun b => b.name = a) with
  | some j => τs[j]?
  | none => none

/-- `σ(ℓ^?)`: instantiate a lifetime of a declared type. A free lifetime is
    replaced by its argument (`∅` if `T_d` does not bind it); a bound lifetime
    is left unchanged. -/
def TypeDecl.substLftVar (T_d : TypeDecl) (αs : List (Option LftVar)) :
    Option LftVar → Option LftVar
  | some (.free α) => T_d.lftArg αs α
  | some (.bound b) => some (.bound b)
  | none => none

/-- `σ(C)`: instantiate the constraints of a function-pointer type. -/
def TypeDecl.substConstraints (T_d : TypeDecl) (αs : List (Option LftVar))
    (C : List LftVarConstraint) : List LftVarConstraint :=
  C.map (fun c => ⟨T_d.substLftVar αs c.shorter, T_d.substLftVar αs c.longer⟩)

/-- `σ(τ)`: instantiate the binders of `T_d` inside a declared type.

    Only free lifetimes and type variables are replaced. The substitution avoids
    captures: when it goes under a function-pointer binder, the bound lifetimes
    of the substituted lifetimes and types are shifted (the reference only
    substitutes free lifetimes and closed types, for which shifting is the
    identity). -/
@[typst "tsubst" [true, true] false]
def Value.substDecl (T_d : TypeDecl) :
    List (Option LftVar) → List Value → Value → Value
  | _, _, .lit l => .lit l
  | _, τs, .var a => (T_d.tyArg τs a).getD (.var a)
  | αs, τs, .tuple vs => .tuple (vs.map (Value.substDecl T_d αs τs))
  | αs, τs, .mutBorrow α τ_p τ_c =>
      .mutBorrow (T_d.substLftVar αs α)
        (τ_p.substDecl T_d αs τs) (τ_c.substDecl T_d αs τs)
  | αs, τs, .shrBorrow α τ =>
      .shrBorrow (T_d.substLftVar αs α) (τ.substDecl T_d αs τs)
  | αs, τs, .mutLoan α τ =>
      .mutLoan (T_d.substLftVar αs α) (τ.substDecl T_d αs τs)
  | αs, τs, .shrLoan α τ =>
      .shrLoan (T_d.substLftVar αs α) (τ.substDecl T_d αs τs)
  | αs, τs, .resBorrow α τ_p β τ_f =>
      .resBorrow (T_d.substLftVar αs α) (τ_p.substDecl T_d αs τs)
        (T_d.substLftVar αs β) (τ_f.substDecl T_d αs τs)
  | αs, τs, .resLoan α τ_p τ_c β τ_f =>
      .resLoan (T_d.substLftVar αs α)
        (τ_p.substDecl T_d αs τs) (τ_c.substDecl T_d αs τs)
        (T_d.substLftVar αs β) (τ_f.substDecl T_d αs τs)
  | αs, τs, .box τ => .box (τ.substDecl T_d αs τs)
  | αs, τs, .adt U βs υs =>
      .adt U (βs.map (T_d.substLftVar αs))
        (υs.map (Value.substDecl T_d αs τs))
  | αs, τs, .cons U n υs ws =>
      .cons U n
        (υs.map (Value.substDecl T_d αs τs))
        (ws.map (Value.substDecl T_d αs τs))
  | αs, τs, .bot τ => .bot (τ.substDecl T_d αs τs)
  | αs, τs, .fnPtr n C υs τ =>
      let αs' := αs.map (·.map (LftVar.shift 0))
      let τs' := τs.map (Value.shiftLft 0)
      .fnPtr n (T_d.substConstraints αs' C)
        (υs.map (Value.substDecl T_d αs' τs')) (τ.substDecl T_d αs' τs')
  | _, _, .symbolic s τ => .symbolic s τ
  | αs, τs, .ifThenElse s τ₀ τ₁ =>
      .ifThenElse s (τ₀.substDecl T_d αs τs) (τ₁.substDecl T_d αs τs)

/-- The instantiated types of the fields of the `n`-th constructor of `T_d`,
    under the arguments `αs`/`τs`: `σ(T_d.C_n.fields)`. Total, as
    `TypeDecl.ctor`. The arguments `αs` are optional free lifetimes
    (`doc/BC/01-grammar.typ`, ⚠ Convention). -/
@[typst "dfieldtypes" [true, true, true, true]]
def TypeDecl.fieldTypes (T_d : TypeDecl) (n : Nat)
    (αs : List (Option Lifetime)) (τs : List Value) : List Value :=
  (T_d.ctor n).types.map (fun τ => τ.substDecl T_d (αs.map LftVar.ofOpt) τs)

/-- The lifetime arguments `∅⃗` instantiating every lifetime parameter of `T_d`
    with `∅`: the instantiation used to compare the fields of a constructor
    application with its declaration (`σ = {T_d.lifetimes_i ↦ ∅, …}` in
    `well_formed`, `doc/BC/13-well-formed.typ`). -/
@[typst "dlftemptyargs" [true] false]
def TypeDecl.emptyLftArgs (T_d : TypeDecl) : List (Option Lifetime) :=
  List.replicate T_d.lifetimes.length none

/-- The empty declaration: no parameters, no constructors, no clauses, no
    constraints. Used to package the binders of a function declaration
    (`FunDecl.binders`). -/
def TypeDecl.default : TypeDecl where
  name := ""
  lifetimes := []
  typeVars := []
  constructors := []
  move := none
  copy := none
  forget := []
  call := []
  lifetimeConstraints := ∅

instance : Inhabited TypeDecl := ⟨TypeDecl.default⟩

/-- The binders of a function declaration, packaged as a type declaration.

    `Value.substDecl` reads only the *names* of the binders it substitutes, so
    instantiating the binders of a function declaration is exactly instantiating
    those of this declaration; the variances it has to invent are never
    observed. -/
def FunDecl.binders (f_d : FunDecl) : TypeDecl :=
  { TypeDecl.default with
    name := ""
    lifetimes := f_d.lifetimes.map (fun α => ⟨α, .invariant⟩)
    typeVars := f_d.typeVars.map (fun a => ⟨a, .invariant⟩) }

/-- `σ(τ)`: instantiate the binders of `f_d` inside `τ`, at the lifetime arguments
    `αs` and the type arguments `τs`. -/
@[typst "tsubstfun" [true, true, true, true] false]
def Value.substFunDecl (f_d : FunDecl) (αs : List Lifetime) (τs : List Value)
    (τ : Value) : Value :=
  τ.substDecl f_d.binders (αs.map (fun α => some (.free α))) τs

/-- `σ(α)`: the actual lifetime argument substituted for a lifetime bound by
    `f_d`. A lifetime that `f_d` does not bind is mapped to `∅`; `FunDecl.WellFormed`
    rules that case out for the input, output and local types. -/
@[typst "lsubstfun" [true, true, true] false]
def FunDecl.lftSubst (f_d : FunDecl) (αs : List Lifetime)
    (α : Lifetime) : Option Lifetime :=
  match f_d.lifetimes.findIdx? (fun β => β = α) with
  | some i => αs[i]?
  | none => none

/-- `C`: the declared lifetime constraints of `f_d`, instantiated with the
    lifetime arguments `αs`, in declaration order
    (`doc/BC/11-rvalue.typ`, Definition (instantiated signature)). -/
def FunDecl.instConstraints (f_d : FunDecl) (αs : List (Option Lifetime)) :
    List LftOptConstraint :=
  f_d.lifetimeConstraints.map (fun c₀ =>
    ⟨f_d.binders.lftArg αs c₀.shorter, f_d.binders.lftArg αs c₀.longer⟩)

/-- `sig_𝒟(f, γ⃗, α?⃗, τ⃗)` for `𝒟[f] = f_d`: the type of a pointer to `f`
    instantiated with the (free) lifetime arguments `αs` and the type arguments
    `τs`, the lifetimes `γs` being bound by the pointer type
    (`doc/BC/11-rvalue.typ`, Definition (instantiated signature)):
    `for<n> fn(close(γ⃗, σ(τ⃗_k))) → close(γ⃗, σ(f_d.output)) where close(γ⃗, C)`,
    where `n = |γ⃗|`, `σ = {f_d.lifetimes[i] ↦ α?_i, f_d.typeVars[j] ↦ τ_j}` and
    `C = {σ(α) ≤ σ(β) | (α ≤ β) ∈ f_d.lifetimeConstraints}`. The arguments
    `αs` are optional free lifetimes (`doc/BC/01-grammar.typ`, ⚠ Convention).

    As for `Value.substFunDecl`, `σ` is `Value.substDecl` (resp.
    `TypeDecl.lftArg`) at `f_d.binders`, so a lifetime that `f_d` does not bind
    is mapped to `∅`; `FunDecl.WellFormed` rules that case out for the
    signature. The signature is a function of the declaration rather than of
    the name: the lookup `𝒟[f] = f_d` is a separate premise of the rules that
    use it. -/
def FunDecl.sig (f_d : FunDecl) (γs : List Lifetime) (αs : List (Option Lifetime))
    (τs : List Value) : Value :=
  .fnPtr γs.length (LftOptConstraint.closeBody γs (f_d.instConstraints αs))
    (f_d.inputs.map (fun p =>
      (p.2.substDecl f_d.binders (αs.map LftVar.ofOpt) τs).closeBody γs))
    ((f_d.output.substDecl f_d.binders (αs.map LftVar.ofOpt) τs).closeBody γs)

/-- `sig_𝒟(f, γ⃗, α?⃗, τ⃗)`: the instantiated signature of the function `f`
    declared in `𝒟` (`FunDecl.sig`). The lookup is total: an undeclared function
    yields the default type. The rules using it only apply it to functions whose
    declaration exists, so the default is never observed. -/
@[typst "tfnsig" [true, true, true, true, true] false]
def DeclCtx.fnSig (D : DeclCtx) (f : String) (γs : List Lifetime)
    (αs : List (Option Lifetime)) (τs : List Value) : Value :=
  match D.funs.find? (·.name = f) with
  | some f_d => f_d.sig γs αs τs
  | none => default

/-! ### Maps on the free lifetimes of a type -/

/-- Apply `g` to every optional free lifetime occurring in a BC type, including
    the lifetimes of bottom and constructor layout annotations and of the
    constraints of function pointers. Bound lifetimes are left unchanged.
    Rendered as the application `g(τ)` of the substitution `g` (e.g.
    `Value.replaceDead`). -/
@[typst "tsubst" [true, true] false]
def Value.mapOptLifetimes (g : Option Lifetime → Option Lifetime) : Value → Value
  | .lit l => .lit l
  | .var a => .var a
  | .tuple τs => .tuple (τs.map (Value.mapOptLifetimes g))
  | .mutBorrow α τ_p τ_c =>
      .mutBorrow (LftVar.mapFree g α) (τ_p.mapOptLifetimes g) (τ_c.mapOptLifetimes g)
  | .shrBorrow α τ => .shrBorrow (LftVar.mapFree g α) (τ.mapOptLifetimes g)
  | .mutLoan α τ => .mutLoan (LftVar.mapFree g α) (τ.mapOptLifetimes g)
  | .shrLoan α τ => .shrLoan (LftVar.mapFree g α) (τ.mapOptLifetimes g)
  | .resBorrow α τ_p β τ_f =>
      .resBorrow (LftVar.mapFree g α) (τ_p.mapOptLifetimes g) (LftVar.mapFree g β) (τ_f.mapOptLifetimes g)
  | .resLoan α τ_p τ_c β τ_f =>
      .resLoan (LftVar.mapFree g α) (τ_p.mapOptLifetimes g) (τ_c.mapOptLifetimes g)
        (LftVar.mapFree g β) (τ_f.mapOptLifetimes g)
  | .box τ => .box (τ.mapOptLifetimes g)
  | .adt T αs τs => .adt T (αs.map (LftVar.mapFree g)) (τs.map (Value.mapOptLifetimes g))
  | .cons T n τs υs =>
      .cons T n (τs.map (Value.mapOptLifetimes g)) (υs.map (Value.mapOptLifetimes g))
  | .bot τ => .bot (τ.mapOptLifetimes g)
  | .fnPtr n C τs τ =>
      .fnPtr n (LftVarConstraint.mapFree g C)
        (τs.map (Value.mapOptLifetimes g)) (τ.mapOptLifetimes g)
  | .symbolic s τ => .symbolic s τ
  | .ifThenElse s τ₀ τ₁ =>
      .ifThenElse s (τ₀.mapOptLifetimes g) (τ₁.mapOptLifetimes g)

open Classical in
/-- `replace_dead(Γ, γ, α?)` on optional lifetimes: replaces by `γ` the empty
    lifetime and every free lifetime that is dead in `Γ`
    (`doc/BC/04-lifetimes.typ`, § Bound lifetimes, *Replacing the dead
    lifetimes*): `replace_dead(Γ, γ, α?) ::= if Γ ⊢ dead(α?) then γ else α?`.
    It is applied to types by `Value.replaceDead`. -/
noncomputable def LftCtx.substDead (Γ : LftCtx) (γ : Lifetime) :
    Option Lifetime → Option Lifetime :=
  fun α => if LftDead Γ α then some γ else α

/-- `replace_dead(Γ, γ, τ)`: replaces by `γ` the empty lifetime and every free
    lifetime of `τ` that is dead in `Γ`, including in the lifetime constraints of
    function pointers; the bound lifetimes are left unchanged
    (`doc/BC/04-lifetimes.typ`, § Bound lifetimes, *Replacing the dead
    lifetimes*). It applies `LftCtx.substDead` to the lifetimes of `τ`
    homomorphically (`Value.mapOptLifetimes`). -/
@[reducible, typst "preplacedead" [true, true, true] false]
noncomputable def Value.replaceDead (Γ : LftCtx) (γ : Lifetime) (τ : Value) : Value :=
  τ.mapOptLifetimes (Γ.substDead γ)

/-- Like `Value.mapOptLifetimes` (in particular, the bound lifetimes are left
    unchanged), but leaves the layout annotations untouched:
    the type carried by a bottom and the type arguments of a constructor
    application (the parts ignored by `Value.AllValidLifetimes`). -/
def Value.mapOptLifetimesNoLayout (g : Option Lifetime → Option Lifetime) : Value → Value
  | .lit l => .lit l
  | .var a => .var a
  | .tuple τs => .tuple (τs.map (Value.mapOptLifetimesNoLayout g))
  | .mutBorrow α τ_p τ_c =>
      .mutBorrow (LftVar.mapFree g α) (τ_p.mapOptLifetimesNoLayout g) (τ_c.mapOptLifetimesNoLayout g)
  | .shrBorrow α τ => .shrBorrow (LftVar.mapFree g α) (τ.mapOptLifetimesNoLayout g)
  | .mutLoan α τ => .mutLoan (LftVar.mapFree g α) (τ.mapOptLifetimesNoLayout g)
  | .shrLoan α τ => .shrLoan (LftVar.mapFree g α) (τ.mapOptLifetimesNoLayout g)
  | .resBorrow α τ_p β τ_f =>
      .resBorrow (LftVar.mapFree g α) (τ_p.mapOptLifetimesNoLayout g) (LftVar.mapFree g β)
          (τ_f.mapOptLifetimesNoLayout g)
  | .resLoan α τ_p τ_c β τ_f =>
      .resLoan (LftVar.mapFree g α) (τ_p.mapOptLifetimesNoLayout g) (τ_c.mapOptLifetimesNoLayout g)
        (LftVar.mapFree g β) (τ_f.mapOptLifetimesNoLayout g)
  | .box τ => .box (τ.mapOptLifetimesNoLayout g)
  | .adt T αs τs => .adt T (αs.map (LftVar.mapFree g)) (τs.map (Value.mapOptLifetimesNoLayout g))
  | .cons T n τs υs => .cons T n τs (υs.map (Value.mapOptLifetimesNoLayout g))
  | .bot τ => .bot τ
  | .fnPtr n C τs τ =>
      .fnPtr n (LftVarConstraint.mapFree g C)
        (τs.map (Value.mapOptLifetimesNoLayout g)) (τ.mapOptLifetimesNoLayout g)
  | .symbolic s τ => .symbolic s τ
  | .ifThenElse s τ₀ τ₁ =>
      .ifThenElse s (τ₀.mapOptLifetimesNoLayout g) (τ₁.mapOptLifetimesNoLayout g)

/-! ### Renaming lifetimes (`doc/BC/12-reorganization.typ`) -/

@[grind =]
def LftConstraint.substLifetimes
    (σ : Lifetime → Lifetime) (c : LftConstraint) : LftConstraint :=
  ⟨σ c.shorter, σ c.longer⟩

@[typst "lsubst" [true, true] false]
def LftCtx.substLifetimes
    (σ : Lifetime → Lifetime) (Γ : LftCtx) : LftCtx :=
  { live := Γ.live.image σ
    frozen := Γ.frozen.image σ
    constraints := Γ.constraints.image (LftConstraint.substLifetimes σ)
    frozenLive := by grind
    liveValid := by grind }

/-- `σ(τ)`: map `σ` over every free lifetime stored in `τ`. -/
@[typst "lsubst" [true, true] false]
def Value.substLifetimes (σ : Lifetime → Lifetime) : Value → Value
  | .lit l => .lit l
  | .var name => .var name
  | .tuple τs => .tuple (τs.map (Value.substLifetimes σ))
  | .mutBorrow α τ_p τ_c =>
      .mutBorrow (α.map (LftVar.rename σ))
        (τ_p.substLifetimes σ) (τ_c.substLifetimes σ)
  | .shrBorrow α τ =>
      .shrBorrow (α.map (LftVar.rename σ)) (τ.substLifetimes σ)
  | .mutLoan α τ =>
      .mutLoan (α.map (LftVar.rename σ)) (τ.substLifetimes σ)
  | .shrLoan α τ =>
      .shrLoan (α.map (LftVar.rename σ)) (τ.substLifetimes σ)
  | .resBorrow α τ_p β τ_f =>
      .resBorrow (α.map (LftVar.rename σ)) (τ_p.substLifetimes σ)
        (β.map (LftVar.rename σ)) (τ_f.substLifetimes σ)
  | .resLoan α τ_p τ_c β τ_f =>
      .resLoan (α.map (LftVar.rename σ)) (τ_p.substLifetimes σ) (τ_c.substLifetimes σ)
        (β.map (LftVar.rename σ)) (τ_f.substLifetimes σ)
  | .box τ => .box (τ.substLifetimes σ)
  | .adt T αs τs =>
      .adt T (αs.map (fun α => α.map (LftVar.rename σ))) (τs.map (Value.substLifetimes σ))
  | .cons T n τs υs =>
      .cons T n (τs.map (Value.substLifetimes σ))
        (υs.map (Value.substLifetimes σ))
  | .bot τ => .bot (τ.substLifetimes σ)
  | .fnPtr n C τs τ =>
      .fnPtr n (C.map (fun c =>
          ⟨c.shorter.map (LftVar.rename σ), c.longer.map (LftVar.rename σ)⟩))
        (τs.map (Value.substLifetimes σ)) (τ.substLifetimes σ)
  | .symbolic s τ => .symbolic s τ
  | .ifThenElse s τ₀ τ₁ =>
      .ifThenElse s (τ₀.substLifetimes σ) (τ₁.substLifetimes σ)

@[typst "lsubst" [true, true] false]
def Env.substLifetimes (σ : Lifetime → Lifetime) (Ω : Env) : Env :=
  { bindings := Ω.bindings.map
      (fun (x, τ) => (x, τ.substLifetimes σ)) }

end BorrowCheck.BC

end
