/-
  BorrowCheck.BC.Declarations — Type declarations and the declaration context

  See `doc/BC/14-adt.typ` (§ Type declarations) and `doc/BC/15-functions.typ`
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

/-- A constructor of a type declaration: the list of the declared types of its
    fields. -/
structure Constructor where
  fields : List Value
  deriving Inhabited

/-- A type declaration
    `type T⟨α^variance⃗, a^variance⃗⟩ = C₀(τ⃗) | … | Cₘ(τ⃗) where …`.

    Two presentational differences from the reference, both without semantic
    content. The reference writes the moveability, forgettability and
    callability clauses as sets of constraints on named parameters (`a : Move`,
    `a : Forget`, `a : Callable`, `a : ∅`); here each clause is a *list* with one boolean entry
    per type parameter, identified by its index, with `false` for `a : ∅`.
    And where the reference reads a binder's variance with a separate accessor
    `variance(T_d, lifetimes, i)`, here a binder is a structure carrying its
    name and its variance together. -/
structure TypeDecl where
  /-- The lifetimes bound by the declaration, with their variances. -/
  lifetimes : List LftBinder
  /-- The type variables bound by the declaration, with their variances. -/
  typeVars : List TyVarBinder
  /-- The constructors of the declaration. -/
  constructors : List Constructor
  /-- The optional moveability clause: one boolean per type parameter. Its
      absence means the type is *not* moveable. -/
  move : Option (List Bool)
  /-- Mandatory forget constraints: one boolean per type parameter, requiring
      forgettability outside an indirection when true. -/
  forget : List Bool
  /-- The lifetime constraints declared by the type. -/
  lifetimeConstraints : Set LftConstraint
  /-- The mandatory callability clause: one boolean per type parameter,
      marking the type parameters that may be used inside a function pointer
      (`doc/BC/14-adt.typ`). -/
  callable : List Bool
  /-- The optional `has Callable` marker: when present, the type is callable
      if its lifetimes are live and all its type arguments are callable;
      its absence means the type is *not* callable (`doc/BC/09-callable.typ`). -/
  hasCallable : Bool

/-- `T_d.C_n`: the `n`-th constructor of a type declaration.

    The lookup is *total*: an out-of-range index yields the constructor with no
    field. Well-formed values never index out of range, so the default is never
    observed. -/
@[typst "dcons" [true, true] false]
def TypeDecl.ctor (T_d : TypeDecl) (n : Nat) : Constructor :=
  (T_d.constructors[n]?).getD ⟨[]⟩

/-- `T_d.callable[j]`: whether the `j`-th type parameter is marked as callable
    by the callability clause. Total, as `TypeDecl.ctor`: an out-of-range index
    is not marked. -/
@[typst "dcallableclause" [true, true] false]
def TypeDecl.callableClause (T_d : TypeDecl) (j : Nat) : Bool :=
  (T_d.callable[j]?).getD false

/-! ### Function declarations

See `doc/BC/15-functions.typ`. -/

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

    Two presentational differences from the reference, both without semantic
    content, and both matching what `TypeDecl` already does. The moveability and
    forgettability clauses are *lists* with one entry per type parameter,
    identified by its index, rather than sets of constraints on named parameters
    (`a : Move`, `a : Forget`, `a : ∅`): a `Bool` for each capability,
    with `false` for `a : ∅`. And the binders
    carry no variance, since a function is not a type. -/
structure FunDecl where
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
  /-- The moveability clauses: one boolean per type parameter. -/
  move : List Bool
  /-- Forget constraints: one boolean per type parameter, requiring
      forgettability outside an indirection when true. -/
  forget : List Bool
  /-- The lifetime constraints declared by the function. -/
  lifetimeConstraints : Set LftConstraint
  /-- The callability clauses: one boolean per type parameter. -/
  callable : List Bool

/-- `f_d.move[j]`: whether the `j`-th type parameter must be moveable.

    The lookup is *total*: an index beyond the clause list imposes no condition.
    `FunDecl.WellFormed` requires `f_d.move.length = f_d.typeVars.length`, so the
    default is unreachable at every index `Eval-Call` reads. -/
@[typst "dmoveclause" [true, true] false]
def FunDecl.moveClause (f_d : FunDecl) (j : Nat) : Bool :=
  (f_d.move[j]?).getD false

/-- `f_d.forget[j]`: whether the `j`-th type parameter must satisfy `Forget`.
    Total, as `FunDecl.moveClause`. -/
@[typst "dforgetclause" [true, true] false]
def FunDecl.forgetClause (f_d : FunDecl) (j : Nat) : Bool :=
  (f_d.forget[j]?).getD false

/-- `f_d.callable[j]`: whether the `j`-th type parameter must be callable.
    Total, as `FunDecl.moveClause`. -/
@[typst "dcallableclause" [true, true] false]
def FunDecl.callableClause (f_d : FunDecl) (j : Nat) : Bool :=
  (f_d.callable[j]?).getD false

/-- A declaration context `𝒟`: the type declarations and the function
    declarations. -/
structure DeclCtx where
  types : String → Option TypeDecl
  funs : String → Option FunDecl

/-- The empty declaration context. -/
def DeclCtx.empty : DeclCtx := ⟨fun _ => none, fun _ => none⟩

/-- The empty declaration: no parameters, no constructors, no clauses, no
    constraints. Used to package the binders of a function declaration
    (`FunDecl.binders`). -/
def TypeDecl.default : TypeDecl where
  lifetimes := []
  typeVars := []
  constructors := []
  move := none
  forget := []
  lifetimeConstraints := ∅
  callable := []
  hasCallable := false

instance : Inhabited TypeDecl := ⟨TypeDecl.default⟩

/-- `𝒟[T] = T_d`: `T` is declared in `𝒟` with the declaration `T_d`.

    The lookup is *partial*, exactly like `DeclCtx.HasFunDecl`: a default
    declaration for an undeclared type would let the rules read arities,
    constructors and clauses off a type that does not exist. Every rule that
    reads a type declaration therefore carries a lookup premise, which is also
    what makes a separate declaredness premise unnecessary.
    See `doc/BC/14-adt.typ`. -/
@[typst "dlookupeq" [true, true, true] false]
def DeclCtx.HasTypeDecl (D : DeclCtx) (T : String) (T_d : TypeDecl) : Prop :=
  D.types T = some T_d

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
def TypeDecl.lftArg (T_d : TypeDecl) (αs : List (Option Lifetime))
    (α : Lifetime) : Option Lifetime :=
  match T_d.lifetimes.findIdx? (fun b => b.name = α) with
  | some i => (αs[i]?).getD none
  | none => none

/-- A nonempty instantiated endpoint is the image of a declared binder. -/
@[grind →]
theorem TypeDecl.lftArg_some_bound {T_d : TypeDecl}
    {αs : List (Option Lifetime)} {α β : Lifetime}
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

/-- `σ(τ)`: instantiate the binders of `T_d` inside a declared type. -/
@[typst "tsubst" [true, true] false]
def Value.substDecl (T_d : TypeDecl) (αs : List (Option Lifetime))
    (τs : List Value) : Value → Value
  | .lit l => .lit l
  | .var a => (T_d.tyArg τs a).getD (.var a)
  | .tuple vs => .tuple (vs.map (Value.substDecl T_d αs τs))
  | .mutBorrow α τ_p τ_c =>
      .mutBorrow (α.bind (T_d.lftArg αs))
        (τ_p.substDecl T_d αs τs) (τ_c.substDecl T_d αs τs)
  | .shrBorrow α τ =>
      .shrBorrow (α.bind (T_d.lftArg αs)) (τ.substDecl T_d αs τs)
  | .mutLoan α τ =>
      .mutLoan (α.bind (T_d.lftArg αs)) (τ.substDecl T_d αs τs)
  | .shrLoan α τ =>
      .shrLoan (α.bind (T_d.lftArg αs)) (τ.substDecl T_d αs τs)
  | .resBorrow α τ_p β τ_f =>
      .resBorrow (α.bind (T_d.lftArg αs)) (τ_p.substDecl T_d αs τs)
        (β.bind (T_d.lftArg αs)) (τ_f.substDecl T_d αs τs)
  | .resLoan α τ_p τ_c β τ_f =>
      .resLoan (α.bind (T_d.lftArg αs))
        (τ_p.substDecl T_d αs τs) (τ_c.substDecl T_d αs τs)
        (β.bind (T_d.lftArg αs)) (τ_f.substDecl T_d αs τs)
  | .box τ => .box (τ.substDecl T_d αs τs)
  | .adt U βs υs =>
      .adt U (βs.map (fun β => β.bind (T_d.lftArg αs)))
        (υs.map (Value.substDecl T_d αs τs))
  | .cons U n υs ws =>
      .cons U n
        (υs.map (Value.substDecl T_d αs τs))
        (ws.map (Value.substDecl T_d αs τs))
  | .bot τ => .bot (τ.substDecl T_d αs τs)
  | .fnPtr υs τ =>
      .fnPtr (υs.map (Value.substDecl T_d αs τs)) (τ.substDecl T_d αs τs)
  | .symbolic s τ => .symbolic s τ
  | .ifThenElse s τ₀ τ₁ =>
      .ifThenElse s (τ₀.substDecl T_d αs τs) (τ₁.substDecl T_d αs τs)

/-- The instantiated types of the fields of the `n`-th constructor of `T_d`,
    under the arguments `αs`/`τs`: `σ(T_d.C_n.fields)`. Total, as
    `TypeDecl.ctor`. -/
@[typst "dfieldtypes" [true, true, true, true]]
def TypeDecl.fieldTypes (T_d : TypeDecl) (n : Nat)
    (αs : List (Option Lifetime)) (τs : List Value) : List Value :=
  (T_d.ctor n).fields.map (fun τ => τ.substDecl T_d αs τs)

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

See `doc/BC/15-functions.typ`. -/

/-- `𝒟[f] = f_d`: `f` is declared in `𝒟` with the declaration `f_d`.

    As for a type declaration (`DeclCtx.HasTypeDecl`), the lookup is
    **partial**: a default declaration would let `Eval-Call` call an undeclared
    function. -/
@[typst "dlookupeq" [true, true, true] false]
def DeclCtx.HasFunDecl (D : DeclCtx) (f : String) (f_d : FunDecl) : Prop :=
  D.funs f = some f_d

/-- The binders of a function declaration, packaged as a type declaration.

    `Value.substDecl` reads only the *names* of the binders it substitutes, so
    instantiating the binders of a function declaration is exactly instantiating
    those of this declaration; the variances it has to invent are never
    observed. -/
def FunDecl.binders (f_d : FunDecl) : TypeDecl :=
  { TypeDecl.default with
    lifetimes := f_d.lifetimes.map (fun α => ⟨α, .invariant⟩)
    typeVars := f_d.typeVars.map (fun a => ⟨a, .invariant⟩) }

/-- `σ(τ)`: instantiate the binders of `f_d` inside `τ`, at the lifetime arguments
    `αs` and the type arguments `τs`. -/
@[typst "tsubstfun" [true, true, true, true] false]
def Value.substFunDecl (f_d : FunDecl) (αs : List Lifetime) (τs : List Value)
    (τ : Value) : Value :=
  τ.substDecl f_d.binders (αs.map some) τs

/-- The signature of a function instantiated with lifetime and type arguments
    (`doc/BC/10-rvalue.typ`, Definition (instantiated signature)): the type of
    a pointer to the function, and its instantiated lifetime constraints. -/
structure FnSig where
  /-- `s.type`: the type of a pointer to the instantiated function. -/
  type : Value
  /-- `s.constraints`: the instantiated lifetime constraints, between optional
      lifetimes; the pair `(α?, β?)` stands for `α? ≤ β?`. -/
  constraints : Set (Option Lifetime × Option Lifetime)

attribute [typst "fnsigtype" [true] false] FnSig.type
attribute [typst "fnsigconstraints" [true] false] FnSig.constraints

/-- `Γ ⊢ C`: every constraint `α? ≤ β?` of `C` holds in `Γ`
    (`doc/BC/10-rvalue.typ`, Definition (instantiated signature)). -/
@[typst "lftsatisfies" [true, true] false]
def LftCtx.Satisfies (Γ : LftCtx) (C : Set (Option Lifetime × Option Lifetime)) :
    Prop :=
  ∀ c ∈ C, LftLe Γ c.1 c.2

/-- `sig_𝒟(f, α?⃗, τ⃗)` for `𝒟[f] = f_d`: the signature of `f` instantiated
    with the optional lifetime arguments `αs` and the type arguments `τs`
    (`doc/BC/10-rvalue.typ`, Definition (instantiated signature)):
    `.type ::= fn(σ(τ⃗_k)) → σ(f_d.output)` and
    `.constraints ::= {σ(α) ≤ σ(β) | (α ≤ β) ∈ f_d.lifetimeConstraints}`, where
    `σ = {f_d.lifetimes[i] ↦ α?_i, f_d.typeVars[j] ↦ τ_j}`.

    As for `Value.substFunDecl`, `σ` is `Value.substDecl` (resp.
    `TypeDecl.lftArg`) at `f_d.binders`, so a lifetime that `f_d` does not bind
    is mapped to `∅`; `FunDecl.WellFormed` rules that case out for the
    signature. The signature is a function of the declaration rather than of
    the name: the lookup `𝒟[f] = f_d` is a separate premise of the rules that
    use it. -/
@[typst "tfnsigdecl" [true, true, true] false]
def FunDecl.sig (f_d : FunDecl) (αs : List (Option Lifetime)) (τs : List Value) :
    FnSig where
  type := .fnPtr (f_d.inputs.map (fun p => p.2.substDecl f_d.binders αs τs))
    (f_d.output.substDecl f_d.binders αs τs)
  constraints := { c | ∃ c₀ ∈ f_d.lifetimeConstraints,
    c = (f_d.binders.lftArg αs c₀.shorter, f_d.binders.lftArg αs c₀.longer) }

/-- `sig_𝒟(f, α⃗?, τ⃗)`: the signature of the function `f` declared in `𝒟`,
    instantiated with `α⃗?` and `τ⃗` (`FunDecl.sig`). The lookup is total: an
    undeclared function yields the default type and no constraints. The rules
    using it only apply it to functions whose declaration exists (well-formed
    function pointers), so the default is never observed. -/
@[typst "tfnsig" [true, true, true, true] false]
def DeclCtx.fnSig (D : DeclCtx) (f : String) (αs : List (Option Lifetime))
    (τs : List Value) : FnSig :=
  match D.funs f with
  | some f_d => f_d.sig αs τs
  | none => { type := default, constraints := ∅ }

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
    type variables, with the `Move` constraints of its move clause, the
    `Forget` constraints of its forget clause and the `Callable` constraints of
    its callable clause. As for `TypeDecl.tyVarCtx`, one context carries all the
    clauses: moveability only ever reads `Move` constraints, the forgettable
    judgement only ever reads `Forget` constraints and callability only ever
    reads `Callable` constraints, so no clause is observable by another
    condition. -/
@[typst "dtyvarctx" [true] false]
def FunDecl.tyVarCtx (f_d : FunDecl) : TyVarCtx :=
  { names := { a | a ∈ f_d.typeVars }
    constraints :=
      { c |
        (∃ i, ∃ _ : i < f_d.typeVars.length,
            f_d.move[i]? = some true ∧ c = ⟨f_d.typeVars[i], .move⟩) ∨
        (∃ i, ∃ _ : i < f_d.typeVars.length,
            f_d.forget[i]? = some true ∧
            c = ⟨f_d.typeVars[i], .forget⟩) ∨
        (∃ i, ∃ _ : i < f_d.typeVars.length,
            f_d.callable[i]? = some true ∧
            c = ⟨f_d.typeVars[i], .callable⟩) } }

/-- `Γ_(f_d)`: the lifetime context a function body is checked under. All the
    signature lifetimes are live *and frozen*: they must outlive the body.
    Both endpoints of every exact declared constraint must be bound. -/
@[typst "dlftctx" [true, false] false]
noncomputable def FunDecl.lftCtx (f_d : FunDecl)
    (hliveValid : ∀ c ∈ f_d.lifetimeConstraints,
      c.shorter ∈ f_d.lifetimes ∧ c.longer ∈ f_d.lifetimes := by grind) : LftCtx :=
  { live := f_d.lifetimes.toFinset
    frozen := f_d.lifetimes.toFinset
    constraints := LftConstraint.toFinset f_d.lifetimes.toFinset f_d.lifetimeConstraints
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
