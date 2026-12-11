/-
  BorrowCheck.BC.Substitution — Substitutions on BC syntax

  The substitutions `σ` (`Subst`) of the reference: the instantiation
  `σ = {T_d.lifetimes[i] ↦ α?_i, T_d.typeVars[j] ↦ τ_j}` of the binders of a
  declaration (`doc/BC/05-compatibility.typ`, `doc/BC/11-rvalue.typ`,
  `doc/BC/14-statements.typ`, `doc/BC/15-adt.typ`, …), the instantiation of the
  callee of a function call in LLBC, LLBCα and PL, and the renaming
  substitutions `σ(τ)`, `σ(f_d.body)` used by `Eval-Call-Body-*` in
  `doc/Proofs/llbca.typ`; the maps on the free lifetimes of a type
  (`doc/BC/04-lifetimes.typ`), and the renamings of lifetimes
  (`doc/BC/12-reorganization.typ`).

  A substitution maps a free lifetime to an *optional* lifetime: the
  instantiation of a declaration (`Subst.ofParams`, used by BC, LLBC and PL)
  maps the lifetimes the declaration does not bind to `∅` and leaves the type
  variables it does not bind unchanged. `Eval-Call-Body-*` in LLBCα use a total
  renaming of the lifetimes (`Subst.ofRenaming`), which is what lets them rename
  the *inner* lifetimes of the callee's body.
-/
module

public import BorrowCheck.BC.Declarations
public import BorrowCheck.BC.Env
public import BorrowCheck.DocGen.Attr

@[expose] public section

namespace BorrowCheck.BC

/-- A substitution `σ`: a map from the free lifetimes to optional lifetimes
    (`∅` allowed), together with an instantiation of type variables. -/
structure Subst where
  /-- `σ(α)`: the free lifetime `α` is mapped to the optional lifetime `σ(α)`. -/
  lftVars : Lifetime → Option Lifetime
  /-- `σ(a)`: the type variable `a` is instantiated by `σ(a)`. -/
  tyVars : String → Ty

attribute [typst "tsubst" [true, true] false] Subst.lftVars Subst.tyVars

/-- `{lifetimes[i] ↦ α?_i, typeVars[j] ↦ τ_j}`: the substitution of the
    arguments `αs`, `τs` for the parameters `lifetimes`, `typeVars` of a
    declaration. A lifetime that is not a parameter (or whose argument is
    missing) is mapped to `∅`; a type variable that is not a parameter (or whose
    argument is missing) is unchanged. The rules using it check the argument
    counts. -/
@[typst "signatureSubst" [true, true, true, true] false]
def Subst.ofParams (lifetimes : List Lifetime) (typeVars : List String)
    (αs : List (Option Lifetime)) (τs : List Ty) : Subst where
  lftVars α :=
    match lifetimes.findIdx? (fun β => decide (β = α)) with
    | some i => (αs[i]?).getD none
    | none => none
  tyVars a :=
    match typeVars.findIdx? (fun b => decide (b = a)) with
    | some j => (τs[j]?).getD (.var a)
    | none => .var a

/-- `σ = {T_d.lifetimes[i] ↦ α?_i, T_d.typeVars[j] ↦ τ_j}`: the instantiation of
    the binders of the type declaration `T_d` (`Subst.ofParams`). The lifetimes
    that `T_d` does not bind are mapped to `∅`. -/
@[typst "dsubstparams" [true, true, true] false]
def TypeDecl.substParams (T_d : TypeDecl) (αs : List (Option Lifetime))
    (τs : List Ty) : Subst :=
  Subst.ofParams (T_d.lifetimes.map LftBinder.name) (T_d.typeVars.map TyVarBinder.name)
    αs τs

/-- `σ = {T_d.lifetimes[i] ↦ α?_i, T_d.typeVars[j] ↦ τ_j, T_d.C_n.exists[l] ↦ γ?_l}`:
    the instantiation of the binders of the type declaration `T_d` and of the
    existential lifetimes of its `n`-th constructor (`Subst.ofParams`). The
    arguments `αs` are completed with `∅` (or truncated) to the arity of `T_d`,
    so that `γs` instantiates the existential lifetimes; the lifetimes that are
    neither bound by `T_d` nor existential in `T_d.C_n` are mapped to `∅`. -/
@[typst "dsubstparamsexists" [true, true, true, true, true] false]
def TypeDecl.substParamsExists (T_d : TypeDecl) (n : Nat) (αs : List (Option Lifetime))
    (τs : List Ty) (γs : List (Option Lifetime)) : Subst :=
  Subst.ofParams (T_d.lifetimes.map LftBinder.name ++ T_d.ctorExists n)
    (T_d.typeVars.map TyVarBinder.name)
    (T_d.lifetimes.mapIdx (fun i _ => (αs[i]?).getD none) ++ γs) τs

/-- `σ = {f_d.lifetimes[i] ↦ α?_i, f_d.typeVars[j] ↦ τ_j}`: the instantiation of
    the binders of the function declaration `f_d` (`Subst.ofParams`). A lifetime
    that `f_d` does not bind is mapped to `∅`; `FunDecl.WellFormed` rules that
    case out for the input, output and local types. -/
@[typst "dsubstparams" [true, true, true] false]
def FunDecl.substParams (f_d : FunDecl) (αs : List (Option Lifetime))
    (τs : List Ty) : Subst :=
  Subst.ofParams f_d.lifetimes f_d.typeVars αs τs

/-- The substitution of the lifetime renaming `ρ` and of the type
    instantiation `θ`: `σ(α) = ρ(α)` and `σ(a) = θ(a)`. The rules
    `Eval-Call-Body-*` and `Eval-CallPtr-Body-*` of LLBCα instantiate the callee
    with such a substitution: their reference `σ` is a total renaming of the
    lifetimes (`SubstFresh` states the injectivity and the freshness of the
    renamed lifetimes). -/
@[typst "substofrenaming" [true, true] false]
def Subst.ofRenaming (ρ : Lifetime → Lifetime) (θ : String → Ty) : Subst where
  lftVars α := some (ρ α)
  tyVars := θ

/-- `σ(α)` at a position of the syntax that has no `∅` (the lifetime arguments
    of a call, of a function-pointer creation): a lifetime that `σ` maps to `∅`
    is left unchanged (e.g. an inner lifetime of a callee's body under the
    instantiation `f_d.substParams (αs.map some) τs`). -/
@[typst "tsubst" [true, true] false]
def Subst.renameLft (σ : Subst) (α : Lifetime) : Lifetime := (σ.lftVars α).getD α

/-- The substitution `σ` seen from under a function-pointer binder: the bound
    lifetimes of the types it substitutes are shifted. -/
def Subst.shift (σ : Subst) : Subst where
  lftVars := σ.lftVars
  tyVars a := (σ.tyVars a).shiftLft 0

/-- `σ(ℓ^?)`: apply `σ` to an optional lifetime variable of a type. A free
    lifetime `α` is mapped to `σ(α)` (possibly `∅`); a bound lifetime and `∅`
    are unchanged. -/
@[typst "tsubst" [true, true] false]
def LftVar.subst (σ : Subst) : Option LftVar → Option LftVar
  | some (.free α) => LftVar.ofOpt (σ.lftVars α)
  | some (.bound b) => some (.bound b)
  | none => none

/-- `σ(τ)`: apply `σ` inside a BC type. Only free lifetimes (including those of
    the constraints of function pointers) and type variables are replaced, and
    the substitution avoids captures: under a function-pointer binder, the bound
    lifetimes of the substituted types are shifted (the reference only
    substitutes closed types, for which shifting is the identity). -/
@[typst "tsubst" [true, true] false]
def Ty.subst : Subst → Ty → Ty
  | _, .lit l => .lit l
  | σ, .var a => σ.tyVars a
  | σ, .mutBorrow α τ_p τ_c =>
      .mutBorrow (LftVar.subst σ α) (τ_p.subst σ) (τ_c.subst σ)
  | σ, .mutLoan α τ => .mutLoan (LftVar.subst σ α) (τ.subst σ)
  | σ, .shrBorrow α τ => .shrBorrow (LftVar.subst σ α) (τ.subst σ)
  | σ, .shrLoan α τ => .shrLoan (LftVar.subst σ α) (τ.subst σ)
  | σ, .resBorrow α τ_p β τ_f =>
      .resBorrow (LftVar.subst σ α) (τ_p.subst σ)
        (LftVar.subst σ β) (τ_f.subst σ)
  | σ, .resLoan α τ_p τ_c β τ_f =>
      .resLoan (LftVar.subst σ α) (τ_p.subst σ) (τ_c.subst σ)
        (LftVar.subst σ β) (τ_f.subst σ)
  | σ, .box τ => .box (τ.subst σ)
  | σ, .tuple τs => .tuple (τs.map (Ty.subst σ))
  | σ, .adt T αs τs =>
      .adt T (αs.map (LftVar.subst σ)) (τs.map (Ty.subst σ))
  | σ, .cons T n τs υs =>
      .cons T n (τs.map (Ty.subst σ))
        (υs.map (Ty.subst σ))
  | σ, .bot τ => .bot (τ.subst σ)
  | σ, .fnPtr n C τs τ =>
      .fnPtr n
        (C.map (fun c => ⟨LftVar.subst σ c.shorter, LftVar.subst σ c.longer⟩))
        (τs.map (Ty.subst σ.shift)) (τ.subst σ.shift)
  | _, .symbolic s τ => .symbolic s τ
  | σ, .ifThenElse s τ₀ τ₁ => .ifThenElse s (τ₀.subst σ) (τ₁.subst σ)
  | σ, .variants T τs V =>
      .variants T (τs.map (Ty.subst σ)) (V.map fun υs? => match _ : υs? with
        | none => none
        | some υs => some (υs.map (Ty.subst σ)))

/-- `σ(op)`: apply `σ` inside an operand. Places carry neither lifetimes nor
    types, so they are left untouched. -/
@[typst "tsubst" [true, true] false]
def Operand.subst (σ : Subst) : Operand → Operand
  | .move p => .move p
  | .copy p => .copy p
  | .lit lv => .lit lv
  | .tuple ops => .tuple (ops.map (Operand.subst σ))
  | .cons T n τs ops =>
      .cons T n (τs.map (Ty.subst σ)) (ops.map (Operand.subst σ))

/-- `σ(rv)`: apply `σ` inside an rvalue. -/
@[typst "tsubst" [true, true] false]
def Rvalue.subst (σ : Subst) : Rvalue → Rvalue
  | .op op₀ => .op (op₀.subst σ)
  | .mutBorrow p => .mutBorrow p
  | .shrBorrow p => .shrBorrow p
  | .resBorrow p => .resBorrow p
  | .unOp u op₀ => .unOp u (op₀.subst σ)
  | .binOp b op₀ op₁ => .binOp b (op₀.subst σ) (op₁.subst σ)
  | .cast op₀ τ_int => .cast (op₀.subst σ) τ_int
  | .new op₀ => .new (op₀.subst σ)
  | .fnPtr f n ℓs τs =>
      .fnPtr f n (ℓs.map (LftVar.rename σ.renameLft)) (τs.map (Ty.subst σ))

mutual

/-- `σ(s)`: apply `σ` inside a statement. -/
@[typst "tsubst" [true, true] false]
def Statement.subst (σ : Subst) : Statement → Statement
  | .assign p rv => .assign p (rv.subst σ)
  | .abort => .abort
  | .free p => .free p
  | .call p f αs τs ops =>
      .call p f (αs.map σ.renameLft) (τs.map (Ty.subst σ))
        (ops.map (Operand.subst σ))
  | .callPtr p op αs ops =>
      .callPtr p (op.subst σ) (αs.map σ.renameLft) (ops.map (Operand.subst σ))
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

/-- `σ(bs)`: apply `σ` inside the branches of a `switch`. -/
def Statement.substLitBranches (σ : Subst) :
    PartialMap Literal.Val (List Statement) → PartialMap Literal.Val (List Statement)
  | ⟨dom, get⟩ => ⟨dom, fun lv h => Block.subst σ (get lv h)⟩

/-- `σ(bs)`: apply `σ` inside the branches of a `match`. -/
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

/-! ### Instantiating the binders of a declaration -/

/-- `field_types(T_d, n, αs, τs) ::= σ(T_d.C_n.fields)` where
    `σ = {T_d.lifetimes[i] ↦ α?_i, T_d.typeVars[j] ↦ τ_j}`: the instantiated types
    of the fields of the `n`-th constructor of `T_d` (`doc/BC/15-adt.typ`). Total,
    as `TypeDecl.ctor`. The arguments `αs` are optional free lifetimes
    (`doc/BC/01-grammar.typ`, ⚠ Convention). -/
@[typst "dfieldtypes" [true, true, true, true]]
def TypeDecl.fieldTypes (T_d : TypeDecl) (n : Nat)
    (αs : List (Option Lifetime)) (τs : List Ty) : List Ty :=
  let σ := T_d.substParams αs τs
  (T_d.ctor n).types.map (Ty.subst σ)

/-- `field_types(T_d, n, αs, τs, γs) ::= σ(T_d.C_n.fields)` where
    `σ = {T_d.lifetimes[i] ↦ α?_i, T_d.typeVars[j] ↦ τ_j, T_d.C_n.exists[l] ↦ γ?_l}`:
    the instantiated types of the fields of the `n`-th constructor of `T_d`, its
    existential lifetimes being instantiated with `γs` (`doc/BC/15-adt.typ`).
    `TypeDecl.fieldTypes` is the instance in which the existential lifetimes are
    mapped to `∅`. Total, as `TypeDecl.ctor`. -/
@[typst "dfieldtypes" [true, true, true, true, true]]
def TypeDecl.fieldTypesExists (T_d : TypeDecl) (n : Nat)
    (αs : List (Option Lifetime)) (τs : List Ty) (γs : List (Option Lifetime)) : List Ty :=
  let σ := T_d.substParamsExists n αs τs γs
  (T_d.ctor n).types.map (Ty.subst σ)

/-- The lifetime arguments `[∅, …, ∅]` instantiating every lifetime parameter of `T_d`
    with `∅`: the instantiation used to compare the fields of a constructor
    application with its declaration (`σ = {T_d.lifetimes[i] ↦ ∅, …}` in
    `well_formed`, `doc/BC/13-well-formed.typ`, and `Op-Cons`,
    `doc/BC/10-operand.typ`). -/
@[typst "dlftemptyargs" [true] false]
def TypeDecl.emptyLftArgs (T_d : TypeDecl) : List (Option Lifetime) :=
  List.replicate T_d.lifetimes.length none

/-- `C = {σ(α) ≤ σ(β) | (α ≤ β) ∈ f_d.lifetimeConstraints}`: the declared lifetime
    constraints of `f_d`, instantiated by `σ`, in declaration order
    (`doc/BC/11-rvalue.typ`, Definition (instantiated signature)). -/
def FunDecl.instConstraints (f_d : FunDecl) (σ : Subst) : List LftOptConstraint :=
  f_d.lifetimeConstraints.map (fun c => ⟨σ.lftVars c.shorter, σ.lftVars c.longer⟩)

/-- `sig_𝒟(f, γs, αs, τs)` for `𝒟[f] = f_d`: the type of a pointer to `f`
    instantiated with the (free) lifetime arguments `αs` and the type arguments
    `τs`, the lifetimes `γs` being bound by the pointer type
    (`doc/BC/11-rvalue.typ`, Definition (instantiated signature)):
    `for<n> fn(close(γs, σ(τ_k))) → close(γs, σ(f_d.output)) where close(γs, C)`,
    where `n = |γs|`, `f_d.inputs = (x_k, τ_k)`,
    `σ = {f_d.lifetimes[i] ↦ α?_i, f_d.typeVars[j] ↦ τ_j}` and
    `C = {σ(α) ≤ σ(β) | (α ≤ β) ∈ f_d.lifetimeConstraints}`. The arguments
    `αs` are optional free lifetimes (`doc/BC/01-grammar.typ`, ⚠ Convention).

    A lifetime that `f_d` does not bind is mapped to `∅` by `σ`
    (`FunDecl.substParams`); `FunDecl.WellFormed` rules that case out for the
    signature. The signature is a function of the declaration rather than of
    the name: the lookup `𝒟[f] = f_d` is a separate premise of the rules that
    use it. -/
def FunDecl.sig (f_d : FunDecl) (γs : List Lifetime) (αs : List (Option Lifetime))
    (τs : List Ty) : Ty :=
  let σ := f_d.substParams αs τs
  let C := f_d.instConstraints σ
  .fnPtr γs.length (LftOptConstraint.close γs C)
    (f_d.inputs.map (fun p => (Ty.subst σ p.2).close γs))
    ((Ty.subst σ f_d.output).close γs)

/-- `sig_𝒟(f, γs, αs, τs)`: the instantiated signature of the function `f`
    declared in `𝒟` (`FunDecl.sig`). The lookup is total: an undeclared function
    yields the default type. The rules using it only apply it to functions whose
    declaration exists, so the default is never observed. -/
@[typst "tfnsig" [true, true, true, true, true] false]
def DeclCtx.fnSig (D : DeclCtx) (f : String) (γs : List Lifetime)
    (αs : List (Option Lifetime)) (τs : List Ty) : Ty :=
  match D.funs.find? (·.name = f) with
  | some f_d => f_d.sig γs αs τs
  | none => default

/-! ### Maps on the free lifetimes of a type -/

/-- Apply `g` to every optional free lifetime occurring in a BC type, including
    the lifetimes of bottom and constructor layout annotations and of the
    constraints of function pointers. Bound lifetimes are left unchanged.
    Rendered as the application `g(τ)` of the substitution `g` (e.g.
    `Ty.replaceDead`). -/
@[typst "tsubst" [true, true] false]
def Ty.mapOptLifetimes (g : Option Lifetime → Option Lifetime) : Ty → Ty
  | .lit l => .lit l
  | .var a => .var a
  | .mutBorrow α τ_p τ_c =>
      .mutBorrow (LftVar.mapFree g α) (τ_p.mapOptLifetimes g) (τ_c.mapOptLifetimes g)
  | .mutLoan α τ => .mutLoan (LftVar.mapFree g α) (τ.mapOptLifetimes g)
  | .shrBorrow α τ => .shrBorrow (LftVar.mapFree g α) (τ.mapOptLifetimes g)
  | .shrLoan α τ => .shrLoan (LftVar.mapFree g α) (τ.mapOptLifetimes g)
  | .resBorrow α τ_p β τ_f =>
      .resBorrow (LftVar.mapFree g α) (τ_p.mapOptLifetimes g) (LftVar.mapFree g β) (τ_f.mapOptLifetimes g)
  | .resLoan α τ_p τ_c β τ_f =>
      .resLoan (LftVar.mapFree g α) (τ_p.mapOptLifetimes g) (τ_c.mapOptLifetimes g)
        (LftVar.mapFree g β) (τ_f.mapOptLifetimes g)
  | .box τ => .box (τ.mapOptLifetimes g)
  | .tuple τs => .tuple (τs.map (Ty.mapOptLifetimes g))
  | .adt T αs τs => .adt T (αs.map (LftVar.mapFree g)) (τs.map (Ty.mapOptLifetimes g))
  | .cons T n τs υs =>
      .cons T n (τs.map (Ty.mapOptLifetimes g)) (υs.map (Ty.mapOptLifetimes g))
  | .bot τ => .bot (τ.mapOptLifetimes g)
  | .fnPtr n C τs τ =>
      .fnPtr n (LftVarConstraint.mapFree g C)
        (τs.map (Ty.mapOptLifetimes g)) (τ.mapOptLifetimes g)
  | .symbolic s τ => .symbolic s τ
  | .ifThenElse s τ₀ τ₁ =>
      .ifThenElse s (τ₀.mapOptLifetimes g) (τ₁.mapOptLifetimes g)
  | .variants T τs V =>
      .variants T (τs.map (Ty.mapOptLifetimes g)) (V.map fun υs? => match _ : υs? with
        | none => none
        | some υs => some (υs.map (Ty.mapOptLifetimes g)))

open Classical in
/-- `replace_dead(Γ, γ, α?)` on optional lifetimes: replaces by `γ` the empty
    lifetime and every free lifetime that is dead in `Γ`
    (`doc/BC/04-lifetimes.typ`, § Bound lifetimes, *Replacing the dead
    lifetimes*): `replace_dead(Γ, γ, α?) ::= if Γ ⊢ dead(α?) then γ else α?`.
    It is applied to types by `Ty.replaceDead`. -/
noncomputable def LftCtx.replaceDead (Γ : LftCtx) (γ : Lifetime) :
    Option Lifetime → Option Lifetime :=
  fun α => if LftDead Γ α then some γ else α

/-- `replace_dead(Γ, γ, τ)`: replaces by `γ` the empty lifetime and every free
    lifetime of `τ` that is dead in `Γ`, including in the lifetime constraints of
    function pointers; the bound lifetimes are left unchanged
    (`doc/BC/04-lifetimes.typ`, § Bound lifetimes, *Replacing the dead
    lifetimes*). It applies `LftCtx.replaceDead` to the lifetimes of `τ`
    homomorphically (`Ty.mapOptLifetimes`). -/
@[reducible, typst "preplacedead" [true, true, true] false]
noncomputable def Ty.replaceDead (Γ : LftCtx) (γ : Lifetime) (τ : Ty) : Ty :=
  τ.mapOptLifetimes (Γ.replaceDead γ)

/-- Like `Ty.mapOptLifetimes` (in particular, the bound lifetimes are left
    unchanged), but leaves the layout annotations untouched:
    the type carried by a bottom and the type arguments of a constructor
    application or of a set of variants (the parts ignored by
    `Ty.ValidLifetimes`). -/
def Ty.mapOptLifetimesNoLayout (g : Option Lifetime → Option Lifetime) : Ty → Ty
  | .lit l => .lit l
  | .var a => .var a
  | .mutBorrow α τ_p τ_c =>
      .mutBorrow (LftVar.mapFree g α) (τ_p.mapOptLifetimesNoLayout g) (τ_c.mapOptLifetimesNoLayout g)
  | .mutLoan α τ => .mutLoan (LftVar.mapFree g α) (τ.mapOptLifetimesNoLayout g)
  | .shrBorrow α τ => .shrBorrow (LftVar.mapFree g α) (τ.mapOptLifetimesNoLayout g)
  | .shrLoan α τ => .shrLoan (LftVar.mapFree g α) (τ.mapOptLifetimesNoLayout g)
  | .resBorrow α τ_p β τ_f =>
      .resBorrow (LftVar.mapFree g α) (τ_p.mapOptLifetimesNoLayout g) (LftVar.mapFree g β)
          (τ_f.mapOptLifetimesNoLayout g)
  | .resLoan α τ_p τ_c β τ_f =>
      .resLoan (LftVar.mapFree g α) (τ_p.mapOptLifetimesNoLayout g) (τ_c.mapOptLifetimesNoLayout g)
        (LftVar.mapFree g β) (τ_f.mapOptLifetimesNoLayout g)
  | .box τ => .box (τ.mapOptLifetimesNoLayout g)
  | .tuple τs => .tuple (τs.map (Ty.mapOptLifetimesNoLayout g))
  | .adt T αs τs => .adt T (αs.map (LftVar.mapFree g)) (τs.map (Ty.mapOptLifetimesNoLayout g))
  | .cons T n τs υs => .cons T n τs (υs.map (Ty.mapOptLifetimesNoLayout g))
  | .bot τ => .bot τ
  | .fnPtr n C τs τ =>
      .fnPtr n (LftVarConstraint.mapFree g C)
        (τs.map (Ty.mapOptLifetimesNoLayout g)) (τ.mapOptLifetimesNoLayout g)
  | .symbolic s τ => .symbolic s τ
  | .ifThenElse s τ₀ τ₁ =>
      .ifThenElse s (τ₀.mapOptLifetimesNoLayout g) (τ₁.mapOptLifetimesNoLayout g)
  | .variants T τs V => .variants T τs (V.map fun υs? => match _ : υs? with
        | none => none
        | some υs => some (υs.map (Ty.mapOptLifetimesNoLayout g)))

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
def Ty.substLifetimes (σ : Lifetime → Lifetime) : Ty → Ty
  | .lit l => .lit l
  | .var name => .var name
  | .mutBorrow α τ_p τ_c =>
      .mutBorrow (α.map (LftVar.rename σ))
        (τ_p.substLifetimes σ) (τ_c.substLifetimes σ)
  | .mutLoan α τ =>
      .mutLoan (α.map (LftVar.rename σ)) (τ.substLifetimes σ)
  | .shrBorrow α τ =>
      .shrBorrow (α.map (LftVar.rename σ)) (τ.substLifetimes σ)
  | .shrLoan α τ =>
      .shrLoan (α.map (LftVar.rename σ)) (τ.substLifetimes σ)
  | .resBorrow α τ_p β τ_f =>
      .resBorrow (α.map (LftVar.rename σ)) (τ_p.substLifetimes σ)
        (β.map (LftVar.rename σ)) (τ_f.substLifetimes σ)
  | .resLoan α τ_p τ_c β τ_f =>
      .resLoan (α.map (LftVar.rename σ)) (τ_p.substLifetimes σ) (τ_c.substLifetimes σ)
        (β.map (LftVar.rename σ)) (τ_f.substLifetimes σ)
  | .box τ => .box (τ.substLifetimes σ)
  | .tuple τs => .tuple (τs.map (Ty.substLifetimes σ))
  | .adt T αs τs =>
      .adt T (αs.map (fun α => α.map (LftVar.rename σ))) (τs.map (Ty.substLifetimes σ))
  | .cons T n τs υs =>
      .cons T n (τs.map (Ty.substLifetimes σ))
        (υs.map (Ty.substLifetimes σ))
  | .bot τ => .bot (τ.substLifetimes σ)
  | .fnPtr n C τs τ =>
      .fnPtr n (C.map (fun c =>
          ⟨c.shorter.map (LftVar.rename σ), c.longer.map (LftVar.rename σ)⟩))
        (τs.map (Ty.substLifetimes σ)) (τ.substLifetimes σ)
  | .symbolic s τ => .symbolic s τ
  | .ifThenElse s τ₀ τ₁ =>
      .ifThenElse s (τ₀.substLifetimes σ) (τ₁.substLifetimes σ)
  | .variants T τs V =>
      .variants T (τs.map (Ty.substLifetimes σ)) (V.map fun υs? => match _ : υs? with
        | none => none
        | some υs => some (υs.map (Ty.substLifetimes σ)))

@[typst "lsubst" [true, true] false]
def Env.substLifetimes (σ : Lifetime → Lifetime) (Ω : Env) : Env :=
  { bindings := Ω.bindings.map
      (fun (x, τ) => (x, τ.substLifetimes σ)) }

end BorrowCheck.BC

end
