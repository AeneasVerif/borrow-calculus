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
  instantiation of a declaration maps the lifetimes the declaration does not
  bind to `∅` (`Subst.ofParams`). The function calls of LLBC and PL leave those
  lifetimes unchanged (`Subst.orId`), and `Eval-Call-Body-*` in LLBCα use a
  total renaming of the lifetimes (`Subst.ofRenaming`), which is what lets them
  rename the *inner* lifetimes of the callee's body.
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
  lft : Lifetime → Option Lifetime
  /-- `σ(a)`: the type variable `a` is instantiated by `σ(a)`. -/
  ty : String → Value

attribute [typst "tsubst" [true, true] false] Subst.lft Subst.ty

/-- `{lifetimes[i] ↦ α?_i, typeVars[j] ↦ τ_j}`: the substitution of the
    arguments `αs`, `τs` for the parameters `lifetimes`, `typeVars` of a
    declaration. A lifetime that is not a parameter (or whose argument is
    missing) is mapped to `∅`; a type variable that is not a parameter (or whose
    argument is missing) is unchanged. The rules using it check the argument
    counts. -/
@[typst "signatureSubst" [true, true, true, true] false]
def Subst.ofParams (lifetimes : List Lifetime) (typeVars : List String)
    (αs : List (Option Lifetime)) (τs : List Value) : Subst where
  lft α :=
    match lifetimes.findIdx? (fun β => decide (β = α)) with
    | some i => (αs[i]?).getD none
    | none => none
  ty a :=
    match typeVars.findIdx? (fun b => decide (b = a)) with
    | some j => (τs[j]?).getD (.var a)
    | none => .var a

/-- `σ = {T_d.lifetimes[i] ↦ α?_i, T_d.typeVars[j] ↦ τ_j}`: the instantiation of
    the binders of the type declaration `T_d` (`Subst.ofParams`). A lifetime that
    `T_d` does not bind is mapped to `∅` (this shouldn't happen for well-formed
    types, but this modelling choice allows proving some important theorems
    without requiring any well-formedness assumptions). -/
@[typst "dsubstparams" [true, true, true] false]
def TypeDecl.substParams (T_d : TypeDecl) (αs : List (Option Lifetime))
    (τs : List Value) : Subst :=
  Subst.ofParams (T_d.lifetimes.map LftBinder.name) (T_d.typeVars.map TyVarBinder.name)
    αs τs

/-- `σ = {f_d.lifetimes[i] ↦ α?_i, f_d.typeVars[j] ↦ τ_j}`: the instantiation of
    the binders of the function declaration `f_d` (`Subst.ofParams`). A lifetime
    that `f_d` does not bind is mapped to `∅`; `FunDecl.WellFormed` rules that
    case out for the input, output and local types. -/
@[typst "dsubstparams" [true, true, true] false]
def FunDecl.substParams (f_d : FunDecl) (αs : List (Option Lifetime))
    (τs : List Value) : Subst :=
  Subst.ofParams f_d.lifetimes f_d.typeVars αs τs

/-- `σ` completed by the identity on the lifetimes it maps to `∅`. The function
    calls of LLBC and PL instantiate the callee with
    `(f_d.substParams αs τs).orId`: as the instantiation
    `σ = {f_d.lifetimes[i] ↦ α_i, f_d.typeVars[j] ↦ τ_j}` of their reference,
    and leaving the lifetimes `f_d` does not bind unchanged. -/
@[typst "substorid" [true] false]
def Subst.orId (σ : Subst) : Subst where
  lft α := some ((σ.lft α).getD α)
  ty := σ.ty

/-- The substitution of the lifetime renaming `ρ` and of the type
    instantiation `θ`: `σ(α) = ρ(α)` and `σ(a) = θ(a)`. The rules
    `Eval-Call-Body-*` and `Eval-CallPtr-Body-*` of LLBCα instantiate the callee
    with such a substitution: their reference `σ` is a total renaming of the
    lifetimes (`SubstFresh` states the injectivity and the freshness of the
    renamed lifetimes). -/
@[typst "substofrenaming" [true, true] false]
def Subst.ofRenaming (ρ : Lifetime → Lifetime) (θ : String → Value) : Subst where
  lft α := some (ρ α)
  ty := θ

/-- `σ(α)` at a position of the syntax that has no `∅` (the lifetime arguments
    of a call, of a function-pointer creation): a lifetime that `σ` maps to `∅`
    is left unchanged. The substitutions applied to statements (`Subst.orId`,
    `Subst.ofRenaming`) map no lifetime to `∅`, so this case does not occur. -/
@[typst "tsubst" [true, true] false]
def Subst.renameLft (σ : Subst) (α : Lifetime) : Lifetime := (σ.lft α).getD α

/-- The substitution `σ` seen from under a function-pointer binder: the bound
    lifetimes of the types it substitutes are shifted. -/
def Subst.shift (σ : Subst) : Subst where
  lft := σ.lft
  ty a := (σ.ty a).shiftLft 0

/-- `σ(ℓ^?)`: apply `σ` to an optional lifetime variable of a type. A free
    lifetime `α` is mapped to `σ(α)` (possibly `∅`); a bound lifetime and `∅`
    are unchanged. -/
@[typst "tsubst" [true, true] false]
def LftVar.subst (σ : Subst) : Option LftVar → Option LftVar
  | some (.free α) => LftVar.ofOpt (σ.lft α)
  | some (.bound b) => some (.bound b)
  | none => none

/-- `σ(τ)`: apply `σ` inside a BC type. Only free lifetimes (including those of
    the constraints of function pointers) and type variables are replaced, and
    the substitution avoids captures: under a function-pointer binder, the bound
    lifetimes of the substituted types are shifted (the reference only
    substitutes closed types, for which shifting is the identity). -/
@[typst "tsubst" [true, true] false]
def Value.subst : Subst → Value → Value
  | _, .lit l => .lit l
  | σ, .var a => σ.ty a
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
  | σ, .tuple τs => .tuple (τs.map (Value.subst σ))
  | σ, .adt T αs τs =>
      .adt T (αs.map (LftVar.subst σ)) (τs.map (Value.subst σ))
  | σ, .cons T n τs υs =>
      .cons T n (τs.map (Value.subst σ))
        (υs.map (Value.subst σ))
  | σ, .bot τ => .bot (τ.subst σ)
  | σ, .fnPtr n C τs τ =>
      .fnPtr n
        (C.map (fun c => ⟨LftVar.subst σ c.shorter, LftVar.subst σ c.longer⟩))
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
  | .unOp u op₀ => .unOp u (op₀.subst σ)
  | .binOp b op₀ op₁ => .binOp b (op₀.subst σ) (op₁.subst σ)
  | .cast op₀ τ_int => .cast (op₀.subst σ) τ_int
  | .new op₀ => .new (op₀.subst σ)
  | .fnPtr f n ℓs τs =>
      .fnPtr f n (ℓs.map (LftVar.rename σ.renameLft)) (τs.map (Value.subst σ))

mutual

/-- `σ(s)`: apply `σ` inside a statement. -/
@[typst "tsubst" [true, true] false]
def Statement.subst (σ : Subst) : Statement → Statement
  | .assign p rv => .assign p (rv.subst σ)
  | .abort => .abort
  | .free p => .free p
  | .call p f αs τs ops =>
      .call p f (αs.map σ.renameLft) (τs.map (Value.subst σ))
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
    (αs : List (Option Lifetime)) (τs : List Value) : List Value :=
  let σ := T_d.substParams αs τs
  (T_d.ctor n).types.map (Value.subst σ)

/-- The field types of a constructor are as many as its fields: lets `grind`
    discharge the index bounds of `T_d.fieldTypes n αs τs` (in proofs and
    tactics: the definitions that index field types state their bounds
    explicitly, and `WellFormed-Cons` uses the substitution `σ` of the
    reference, `doc/BC/13-well-formed.typ`). -/
@[grind =]
theorem TypeDecl.length_fieldTypes (T_d : TypeDecl) (n : Nat)
    (αs : List (Option Lifetime)) (τs : List Value) :
    (T_d.fieldTypes n αs τs).length = (T_d.ctor n).fields.length := by
  simp [TypeDecl.fieldTypes, Constructor.types]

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
  f_d.lifetimeConstraints.map (fun c => ⟨σ.lft c.shorter, σ.lft c.longer⟩)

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
    (τs : List Value) : Value :=
  let σ := f_d.substParams αs τs
  let C := f_d.instConstraints σ
  .fnPtr γs.length (LftOptConstraint.closeBody γs C)
    (f_d.inputs.map (fun p => (Value.subst σ p.2).closeBody γs))
    ((Value.subst σ f_d.output).closeBody γs)

/-- `sig_𝒟(f, γs, αs, τs)`: the instantiated signature of the function `f`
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
  | .tuple τs => .tuple (τs.map (Value.mapOptLifetimes g))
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
  | .tuple τs => .tuple (τs.map (Value.mapOptLifetimesNoLayout g))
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
  | .tuple τs => .tuple (τs.map (Value.substLifetimes σ))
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
