/-
  BorrowCheck.BC.Declarations — Type declarations and the declaration context

  See `doc/BC/15-adt.typ` (§ Type declarations) and `doc/BC/16-functions.typ`
  (§ Function declarations) for the canonical definitions; the grammar of the
  declaration context is in `doc/BC/01-grammar.typ`.
-/
module

public import BorrowCheck.BC.TypeVariable
public import BorrowCheck.BC.Statement
public import BorrowCheck.DocGen.Attr

@[expose] public section

namespace BorrowCheck.BC

attribute [grind =] List.mem_toFinset

/-- The variance of a binder of a type declaration: covariant (`+`), contravariant
    (`-`) or invariant (`=`). -/
inductive Variance where
  | covariant
  | contravariant
  | invariant
  deriving DecidableEq, Inhabited

attribute [typst "vcovar"] Variance.covariant
attribute [typst "vcontra"] Variance.contravariant
attribute [typst "vinv"] Variance.invariant

/-- `reverse(variance)`: swaps covariance and contravariance, fixes invariance. -/
@[typst "vreverse" [true] false]
def Variance.reverse : Variance → Variance
  | .covariant => .contravariant
  | .contravariant => .covariant
  | .invariant => .invariant

/-- Variance ordering: reflexive, with invariance as the top element. -/
def Variance.Le : Variance → Variance → Prop
  | _, .invariant => True
  | v, v' => v = v'

instance : LE Variance := ⟨Variance.Le⟩

/-- `compose(v, v')`: the variance obtained by entering a `v`-position inside a
    `v'`-position. This operation is symmetric. -/
@[typst "vcompose" [true, true] false]
def Variance.compose : Variance → Variance → Variance
  | .covariant, v => v
  | .contravariant, v => v.reverse
  | .invariant, _ => .invariant

/-- A lifetime bound by a type declaration, together with its variance. -/
structure LftBinder where
  name : Lifetime
  variance : Variance
  deriving DecidableEq, Inhabited

/-- A type variable bound by a type declaration, together with its variance. -/
structure TyVarBinder where
  name : String
  variance : Variance
  deriving DecidableEq, Inhabited

/-- A field of a constructor: an optional field name and a type. -/
structure Field where
  name : Option String
  type : Value
  deriving Inhabited

/-- The reference writes `T_d.C_n.fields[k]` both for the `k`-th field and for
    its type (`doc/BC/15-adt.typ`): a field coerces to its type. -/
instance : Coe Field Value := ⟨Field.type⟩

/-- A constructor `C^?⟨γ⃗⟩(x⃗^? : τ⃗)` of a type declaration: its optional name,
    the list `γ⃗` of its existential lifetimes, which are existentially quantified
    in its fields (`doc/BC/01-grammar.typ`), and the list of its fields, each a
    pair of an optional field name and a declared type. Constructor and field
    names are presentation only: the rules refer to constructors and fields by
    index. -/
structure Constructor where
  name : Option String
  /-- The existential lifetimes `γ⃗` of the constructor. -/
  «exists» : List Lifetime
  fields : List Field
  deriving Inhabited

/-- The declared types of the fields of a constructor, in order
    (`T_d.C_n.fields`, read as types, `doc/BC/15-adt.typ`). -/
@[typst "ctortypes" [true] false, grind =]
def Constructor.types (C : Constructor) : List Value :=
  C.fields.map Field.type

/-- A type declaration
    `type T⟨α^variance⃗, a^variance⃗⟩ = C^?₀⟨γ⃗⟩(x⃗^? : τ⃗) | … | C^?ₘ⟨γ⃗⟩(x⃗^? : τ⃗) where …`.

    The forgettability and callability clauses (`a : Forget`, `a : Call`) are
    represented by the names `a` of the type variables they constrain; the
    optional move and copy clauses are modeled, as in the reference, by vectors of
    booleans with one entry per type parameter. One presentational difference from
    the reference, without semantic content: where the reference reads a binder's
    variance with a separate accessor `variance(T_d, lifetimes, i)`, here a binder
    is a structure carrying its name and its variance together. -/
structure TypeDecl where
  /-- The name of the declaration. -/
  name : String
  /-- The lifetimes bound by the declaration, with their variances. -/
  lifetimes : List LftBinder
  /-- The type variables bound by the declaration, with their variances. -/
  typeVars : List TyVarBinder
  /-- The constructors of the declaration. -/
  constructors : List Constructor
  /-- The optional move clause: one boolean per type parameter, `true` when the
      parameter is named by a moveability clause `a : Move`. Its absence means
      the type is *not* moveable. -/
  move : Option (List Bool)
  /-- The optional copy clause: one boolean per type parameter, `true` when the
      parameter is named by a copy clause `a : Copy`. Its absence means the type
      is *not* copyable. -/
  copy : Option (List Bool)
  /-- The forgettability clauses `a : Forget`, requiring forgettability outside
      an indirection. -/
  forget : List String
  /-- The callability clauses `a : Call` (`doc/BC/15-adt.typ`). -/
  call : List String
  /-- The lifetime constraints declared by the type. -/
  lifetimeConstraints : Set LftConstraint

/-- `T_d.C_n`: the `n`-th constructor of a type declaration.

    The lookup is *total*: an out-of-range index yields the constructor with no
    existential lifetime and no field. Well-formed values never index out of
    range, so the default is never observed. -/
@[typst "dcons" [true, true] false]
def TypeDecl.ctor (T_d : TypeDecl) (n : Nat) : Constructor :=
  (T_d.constructors[n]?).getD ⟨none, [], []⟩

/-- `T_d.C_n.exists`: the existential lifetimes of the `n`-th constructor of a
    type declaration (`doc/BC/15-adt.typ`). Total, as `TypeDecl.ctor`. -/
@[typst "dconsexists" [true, true] false]
def TypeDecl.ctorExists (T_d : TypeDecl) (n : Nat) : List Lifetime :=
  (T_d.ctor n).exists

/-- `T_d.forget[j]`: whether the `j`-th type parameter must satisfy `Forget`.
    An out-of-range index yields `false`. -/
@[typst "dforgetclause" [true, true] false]
def TypeDecl.forgetClause (T_d : TypeDecl) (j : Nat) : Bool :=
  match T_d.typeVars[j]? with
  | some b => decide (b.name ∈ T_d.forget)
  | none => false

/-- `T_d.call[j]`: whether the `j`-th type parameter is marked `Call`.
    An out-of-range index yields `false`. -/
@[typst "dcallclause" [true, true] false]
def TypeDecl.callClause (T_d : TypeDecl) (j : Nat) : Bool :=
  match T_d.typeVars[j]? with
  | some b => decide (b.name ∈ T_d.call)
  | none => false

/-! ### Function declarations

See `doc/BC/16-functions.typ`. -/

/-- The reserved name of the output variable of a function. It is never one of
    the input or local variables of a well-formed declaration. -/
@[typst "xout"]
def outVar : String := "@out"

/-- The place designating the output variable of a function: the variable
    `outVar` with no projection. -/
@[typst "xout"]
def outPlace : Place := ⟨outVar, []⟩

/-- A function declaration
    `fn f⟨α⃗, a⃗⟩(x⃗_arg : τ⃗) → τ { let (x⃗_local : τ⃗); b } where …`.

    The moveability, copy and forgettability clauses (`a : Move`, `a : Copy`,
    `a : Forget`) are represented by the names `a` of the type variables they
    constrain, as in `TypeDecl`. The binders carry no variance, since a function
    is not a type. -/
structure FunDecl where
  /-- The name of the declaration. -/
  name : String
  /-- The lifetimes bound by the declaration. -/
  lifetimes : List Lifetime
  /-- The type variables bound by the declaration. -/
  typeVars : List String
  /-- The input variables, with their declared types. -/
  inputs : List (String × Value)
  /-- The output type. -/
  output : Value
  /-- The local variables, with their declared types. This does *not* include the
      output variable `outVar`. -/
  locals : List (String × Value)
  /-- The body of the function. -/
  body : Block
  /-- The lifetime constraints declared by the function. -/
  lifetimeConstraints : List LftConstraint
  /-- The moveability clauses `a : Move`. -/
  move : List String
  /-- The copy clauses `a : Copy`. -/
  copy : List String
  /-- The forgettability clauses `a : Forget`, requiring forgettability outside
      an indirection. -/
  forget : List String

/-- `f_d.move[j]`: whether the `j`-th type parameter must be moveable.
    An out-of-range index yields `false`. -/
@[typst "dmoveclause" [true, true] false]
def FunDecl.moveClause (f_d : FunDecl) (j : Nat) : Bool :=
  match f_d.typeVars[j]? with
  | some a => decide (a ∈ f_d.move)
  | none => false

/-- `f_d.copy[j]`: whether the `j`-th type parameter must be copyable.
    An out-of-range index yields `false`. -/
@[typst "dcopyclause" [true, true] false]
def FunDecl.copyClause (f_d : FunDecl) (j : Nat) : Bool :=
  match f_d.typeVars[j]? with
  | some a => decide (a ∈ f_d.copy)
  | none => false

/-- `f_d.forget[j]`: whether the `j`-th type parameter must satisfy `Forget`.
    An out-of-range index yields `false`. -/
@[typst "dforgetclause" [true, true] false]
def FunDecl.forgetClause (f_d : FunDecl) (j : Nat) : Bool :=
  match f_d.typeVars[j]? with
  | some a => decide (a ∈ f_d.forget)
  | none => false

/-- A declaration context `𝒟 = (T⃗_d, f⃗_d)`: a list of type declarations and a
    list of function declarations (`doc/BC/01-grammar.typ`). -/
structure DeclCtx where
  types : List TypeDecl
  funs : List FunDecl

/-- The empty declaration context. -/
def DeclCtx.empty : DeclCtx := ⟨[], []⟩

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

/-- `𝒟[T] = T_d`: `T` is declared in `𝒟` with the declaration `T_d`.

    The lookup is *partial*, exactly like `DeclCtx.HasFunDecl`: a default
    declaration for an undeclared type would let the rules read arities,
    constructors and clauses off a type that does not exist. Every rule that
    reads a type declaration therefore carries a lookup premise, which is also
    what makes a separate declaredness premise unnecessary.
    The lookup returns the first type declaration named `T`. See `doc/BC/15-adt.typ`. -/
@[typst "dlookupeq" [true, true, true] false]
def DeclCtx.HasTypeDecl (D : DeclCtx) (T : String) (T_d : TypeDecl) : Prop :=
  D.types.find? (·.name = T) = some T_d

/-! ### Instantiating the binders of a declaration

The reference writes `σ = {T_d.lifetimes[i] ↦ α?_i, T_d.typeVars[j] ↦ τ_j}` and
applies `σ` to the *declared* type of a constructor field. We model `σ` by the
declaration together with the actual arguments. -/

/-- The declared variance of the `i`-th lifetime parameter of `T_d`.

    The lookup is *total*: an index beyond the declared arity gets `invariant`,
    the most restrictive variance. Well-formed values never index out of range
    (their argument lists have the declared arity), so the default is never
    observed; making the lookup total lets the subtyping rules quantify over the
    *value's* argument list without restating the arity. -/
@[typst "dlftvariance" [true, true] false]
def TypeDecl.lftVariance (T_d : TypeDecl) (i : Nat) : Variance :=
  (T_d.lifetimes[i]?.map LftBinder.variance).getD .invariant

/-- The declared variance of the `j`-th type parameter of `T_d`; total, as
    `TypeDecl.lftVariance`. -/
@[typst "dtyvariance" [true, true] false]
def TypeDecl.tyVarVariance (T_d : TypeDecl) (j : Nat) : Variance :=
  (T_d.typeVars[j]?.map TyVarBinder.variance).getD .invariant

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

/-- A nonempty instantiated endpoint is the image of a declared binder. -/
@[grind →]
theorem TypeDecl.lftArg_some_bound {L : Type} {T_d : TypeDecl}
    {αs : List (Option L)} {α : Lifetime} {β : L}
    (h : T_d.lftArg αs α = some β) :
    ∃ b ∈ T_d.lifetimes, T_d.lftArg αs b.name = some β := by
  cases hi : T_d.lifetimes.findIdx? (fun b => b.name = α) with
  | none => simp [TypeDecl.lftArg, hi] at h
  | some i =>
      have hsome : (T_d.lifetimes.findIdx? (fun b => b.name = α)).isSome = true :=
        by simp [hi]
      rw [List.findIdx?_isSome, List.any_eq_true] at hsome
      obtain ⟨b, hb, hname⟩ := hsome
      have heq : b.name = α := by simpa using hname
      exact ⟨b, hb, heq ▸ h⟩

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

/-- The binders instantiated in the fields of the `n`-th constructor of `T_d`: the
    lifetimes of `T_d` followed by the existential lifetimes of `T_d.C_n`, and the
    type variables of `T_d`, packaged as a type declaration.

    As for `FunDecl.binders`, `Value.substDecl` reads only the *names* of the
    binders it substitutes; the variance given to the existential lifetimes is
    never observed. -/
def TypeDecl.ctorBinders (T_d : TypeDecl) (n : Nat) : TypeDecl :=
  { T_d with
    lifetimes := T_d.lifetimes ++ (T_d.ctorExists n).map (fun γ => ⟨γ, .invariant⟩) }

/-- `T_d.field_types n α?⃗ τ⃗ γ?⃗ ::= σ(T_d.C_n.fields)` where
    `σ = {T_d.lifetimes[i] ↦ α?_i, T_d.typeVars[j] ↦ τ_j, T_d.C_n.exists[l] ↦ γ?_l}`:
    the instantiated types of the fields of the `n`-th constructor of `T_d`
    (`doc/BC/15-adt.typ`). Total, as `TypeDecl.ctor`. The arguments `αs` and `γs`
    are optional free lifetimes (`doc/BC/01-grammar.typ`, ⚠ Convention).

    `σ` is `Value.substDecl` at `T_d.ctorBinders n`, whose lifetime arguments are
    `αs`, completed with `∅` (or truncated) to the arity of `T_d`, followed by
    `γs`: a missing argument is mapped to `∅`, as by `TypeDecl.lftArg`. -/
@[typst "dfieldtypes" [true, true, true, true, true]]
def TypeDecl.fieldTypes (T_d : TypeDecl) (n : Nat)
    (αs : List (Option Lifetime)) (τs : List Value)
    (γs : List (Option Lifetime)) : List Value :=
  (T_d.ctor n).types.map (fun τ =>
    τ.substDecl (T_d.ctorBinders n)
      ((T_d.lifetimes.mapIdx (fun i _ => (αs[i]?).getD none) ++ γs).map LftVar.ofOpt) τs)

/-- The instantiation `T_d.C_n.exists[l] ↦ ∅` of every existential lifetime of the
    `n`-th constructor of `T_d` with `∅` (the list `∅⃗` of length
    `|T_d.C_n.exists|`): the instantiation of `Compat-Cons-Adt`, `Op-Cons` and
    `well_formed`. -/
@[typst "dexistsemptyargs" [true, true] false]
def TypeDecl.emptyExistsArgs (T_d : TypeDecl) (n : Nat) : List (Option Lifetime) :=
  List.replicate (T_d.ctorExists n).length none

/-- The lifetime arguments `∅⃗` instantiating every lifetime parameter of `T_d`
    with `∅`: the instantiation used to compare the fields of a constructor
    application with its declaration (`σ = {T_d.lifetimes_i ↦ ∅, …}` in
    `well_formed`, `doc/BC/13-well-formed.typ`). -/
@[typst "dlftemptyargs" [true] false]
def TypeDecl.emptyLftArgs (T_d : TypeDecl) : List (Option Lifetime) :=
  List.replicate T_d.lifetimes.length none

/-- The finite support of successful lifetime-binder instantiations. -/
def TypeDecl.instLifetimes (T_d : TypeDecl)
    (αs : List (Option Lifetime)) : Finset Lifetime :=
  (T_d.lifetimes.filterMap (fun b => T_d.lftArg αs b.name)).toFinset

@[grind =]
theorem TypeDecl.mem_instLifetimes (T_d : TypeDecl)
    (αs : List (Option Lifetime)) (α : Lifetime) :
    α ∈ T_d.instLifetimes αs ↔
      ∃ b ∈ T_d.lifetimes, T_d.lftArg αs b.name = some α := by
  simp [TypeDecl.instLifetimes]

/-- The lifetime context induced by a type declaration instantiated at the
    lifetime arguments `αs`: the (non-empty) instantiated bound lifetimes,
    together with the instantiated declared lifetime constraints. -/
noncomputable def TypeDecl.instLftCtx (T_d : TypeDecl)
    (αs : List (Option Lifetime)) : LftCtx :=
  { live := T_d.instLifetimes αs
    frozen := ∅
    constraints :=
      LftConstraint.toFinset (T_d.instLifetimes αs)
        { c' | ∃ c ∈ T_d.lifetimeConstraints,
          T_d.lftArg αs c.shorter = some c'.shorter ∧
          T_d.lftArg αs c.longer = some c'.longer }
    frozenLive := by grind
    liveValid := by grind }

/-! ### Looking function declarations up, and instantiating their binders

See `doc/BC/16-functions.typ`. -/

/-- `𝒟[f] = f_d`: `f` is declared in `𝒟` with the declaration `f_d`.

    As for a type declaration (`DeclCtx.HasTypeDecl`), the lookup is
    **partial**: a default declaration would let `Eval-Call` call an undeclared
    function. The lookup returns the first function declaration named `f`. -/
@[typst "dlookupeq" [true, true, true] false]
def DeclCtx.HasFunDecl (D : DeclCtx) (f : String) (f_d : FunDecl) : Prop :=
  D.funs.find? (·.name = f) = some f_d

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

/-- `σ(α)`: the actual lifetime argument substituted for a lifetime bound by
    `f_d`. A lifetime that `f_d` does not bind is mapped to `∅`; `FunDecl.WellFormed`
    rules that case out for the input, output and local types. -/
@[typst "lsubstfun" [true, true, true] false]
def FunDecl.lftSubst (f_d : FunDecl) (αs : List Lifetime)
    (α : Lifetime) : Option Lifetime :=
  match f_d.lifetimes.findIdx? (fun β => β = α) with
  | some i => αs[i]?
  | none => none

/-- `Δ(f_d)`: the type-variable context of a function declaration — its bound
    type variables, with the `Move` constraints of its move clause, the `Copy`
    constraints of its copy clause and the `Forget` constraints of its forget
    clause (`doc/BC/16-functions.typ`). -/
@[typst "dtyvarctx" [true] false]
def FunDecl.tyVarCtx (f_d : FunDecl) : TyVarCtx :=
  { names := { a | a ∈ f_d.typeVars }
    constraints :=
      { c |
        (∃ i, ∃ _ : i < f_d.typeVars.length,
            f_d.moveClause i = true ∧ c = ⟨f_d.typeVars[i], .move⟩) ∨
        (∃ i, ∃ _ : i < f_d.typeVars.length,
            f_d.copyClause i = true ∧ c = ⟨f_d.typeVars[i], .copy⟩) ∨
        (∃ i, ∃ _ : i < f_d.typeVars.length,
            f_d.forgetClause i = true ∧
            c = ⟨f_d.typeVars[i], .forget⟩) } }

/-- `Γ_(f_d)`: the lifetime context a function body is checked under. All the
    signature lifetimes are live *and frozen*: they must outlive the body.
    Both endpoints of every exact declared constraint must be bound. -/
@[typst "dlftctx" [true, false] false]
def FunDecl.lftCtx (f_d : FunDecl)
    (hliveValid : ∀ c ∈ f_d.lifetimeConstraints,
      c.shorter ∈ f_d.lifetimes ∧ c.longer ∈ f_d.lifetimes := by grind) : LftCtx :=
  { live := f_d.lifetimes.toFinset
    frozen := f_d.lifetimes.toFinset
    constraints := f_d.lifetimeConstraints.toFinset
    frozenLive := by grind
    liveValid := by grind }

/-- `Ω_(f_d)`: the environment a function body starts from — the inputs at their
    declared types, the locals uninitialized, and the output variable
    uninitialized.

    The variables are pushed in declaration order — first `outVar`, then the
    inputs, then the locals — and a binding is pushed at the *head* of
    `Env.bindings`, so the list runs locals-last-declared first and `outVar`
    last. -/
@[typst "denv" [true] false]
def FunDecl.env (f_d : FunDecl) : Env :=
  { bindings :=
      f_d.locals.reverse.map (fun p => (p.1, Value.bot p.2)) ++
        f_d.inputs.reverse ++
        [(outVar, Value.bot f_d.output)] }

end BorrowCheck.BC

end
