/-
  BorrowCheck.BC.Declarations — Type declarations and the declaration context

  See `doc/BC/01-grammar.typ` (§ Type declarations) for the canonical definitions.
-/
module

public import BorrowCheck.BC.TypeVariable
public import BorrowCheck.DocGen.Attr

@[expose] public section

namespace BorrowCheck.BC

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

/-- The polarity of a position: `+` for one entered in the ordinary direction,
    `-` for one entered against it. Entering the promised type of a mutable
    borrow reverses the polarity; all other recursive positions preserve it.

    See `doc/BC/17-strong-reorg.typ`, which introduces polarities for
    `polarity_ok` and `strong_endable`. -/
inductive Polarity where
  | positive
  | negative
  deriving DecidableEq, Inhabited

attribute [typst "polpos"] Polarity.positive
attribute [typst "polneg"] Polarity.negative

/-- `p̄`: the opposite polarity. -/
@[typst "polflip" [true] false]
def Polarity.flip : Polarity → Polarity
  | .positive => .negative
  | .negative => .positive

@[simp] theorem Polarity.flip_flip (p : Polarity) : p.flip.flip = p := by
  cases p
  · rfl
  · rfl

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

/-- The forgettability clause of a type declaration: the declaration-level
    `inside` boolean together with one optional `inside` boolean per type
    parameter (`none` is `a : ∅`). -/
structure ForgetClause where
  /-- Whether the type may only be forgotten behind a borrow indirection. -/
  inside : Bool
  /-- One entry per type parameter: `some inside_j` is `a : Forget_inside_j`. -/
  vars : List (Option Bool)
  deriving DecidableEq, Inhabited

/-- A type declaration
    `type T⟨α^variance⃗, a^variance⃗⟩ = C₀(τ⃗) | … | Cₘ(τ⃗) where …`.

    Two presentational differences from the reference, both without semantic
    content. The reference writes the moveability, forgettability and
    endability clauses as sets of constraints on named parameters (`a : Move`,
    `a : Forget_inside`, `a : ∅`); here each clause is a *list* with one entry
    per type parameter, identified by its index — a boolean for moveability and
    endability, an `Option Bool` for forgettability, with `none` for `a : ∅`.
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
  /-- The optional forgettability clause. Its absence means the type is *not*
      forgettable. -/
  forget : Option ForgetClause
  /-- The endability clause: one boolean per type parameter. It is mandatory. -/
  «end» : List Bool
  /-- The lifetime constraints declared by the type. -/
  lifetimeConstraints : Set LftConstraint

/-- `T_d.C_n`: the `n`-th constructor of a type declaration.

    The lookup is *total*: an out-of-range index yields the constructor with no
    field. Well-formed values never index out of range, so the default is never
    observed. -/
@[typst "dcons" [true, true] false]
def TypeDecl.ctor (T_d : TypeDecl) (n : Nat) : Constructor :=
  (T_d.constructors[n]?).getD ⟨[]⟩

/-- A declaration context `𝒟`. Only type declarations are modelled for now;
    function declarations are ignored. -/
structure DeclCtx where
  types : String → Option TypeDecl

/-- The empty declaration context. -/
def DeclCtx.empty : DeclCtx := ⟨fun _ => none⟩

/-- The default declaration, used for an undeclared type: no parameters, no
    constructors, no clauses, no constraints. -/
def TypeDecl.default : TypeDecl where
  lifetimes := []
  typeVars := []
  constructors := []
  move := none
  forget := none
  «end» := []
  lifetimeConstraints := ∅

instance : Inhabited TypeDecl := ⟨TypeDecl.default⟩

/-- `𝒟[T]`: the declaration of `T` in `𝒟`.

    The lookup is *total*: an undeclared type yields `TypeDecl.default`. This is
    what lets the rules that merely *read* a declaration avoid carrying a lookup
    premise — and hence lets the theorems about them avoid assuming, and their
    proofs avoid re-establishing, the well-formedness of every type they
    manipulate. The rules that are responsible for *establishing* declaredness
    (`Op-Cons` and the well-formedness predicates) instead require
    `DeclCtx.Mem`. See `doc/BC/01-grammar.typ`. -/
@[typst "dlookup" [true, true] false]
def DeclCtx.lookup (D : DeclCtx) (T : String) : TypeDecl :=
  (D.types T).getD .default

/-- `T ∈ 𝒟`: `T` is declared in `𝒟`. -/
@[typst "dmem" [true, true] false]
def DeclCtx.Mem (D : DeclCtx) (T : String) : Prop :=
  (D.types T).isSome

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

/-- The actual type argument substituted for a bound type variable of `T_d`.
    `none` means the variable is not bound by the declaration. -/
def TypeDecl.tyArg (T_d : TypeDecl) (τs : List Value)
    (a : String) : Option Value :=
  match T_d.typeVars.findIdx? (fun b => b.name = a) with
  | some j => τs[j]?
  | none => none

/-- `T_d.end` selects the type parameter named `a`: reaching `a` in a position
    that lifetime-ending has to explore is only legitimate when the declaration
    promises the parameter is endable.

    An unbound name is *not* endable; `TypeDecl.Consistent` rules that case out
    for the declared field types, where this is used. -/
def TypeDecl.tyVarEndable (T_d : TypeDecl) (a : String) : Prop :=
  match T_d.typeVars.findIdx? (fun b => b.name = a) with
  | some i => T_d.«end»[i]? = some true
  | none => False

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
  | .box τ => .box (τ.substDecl T_d αs τs)
  | .adt U βs υs =>
      .adt U (βs.map (fun β => β.bind (T_d.lftArg αs)))
        (υs.map (Value.substDecl T_d αs τs))
  | .cons U n βs υs ws =>
      .cons U n (βs.map (fun β => β.bind (T_d.lftArg αs)))
        (υs.map (Value.substDecl T_d αs τs))
        (ws.map (Value.substDecl T_d αs τs))
  | .bot τ => .bot (τ.substDecl T_d αs τs)

/-- The instantiated types of the fields of the `n`-th constructor of `T_d`,
    under the arguments `αs`/`τs`: `σ(T_d.C_n.fields)`. Total, as
    `TypeDecl.ctor`. -/
@[typst "dfieldtypes" [true, true, true, true] false]
def TypeDecl.fieldTypes (T_d : TypeDecl) (n : Nat)
    (αs : List (Option Lifetime)) (τs : List Value) : List Value :=
  (T_d.ctor n).fields.map (fun τ => τ.substDecl T_d αs τs)

/-- The lifetime context induced by a type declaration instantiated at the
    lifetime arguments `αs`: the (non-empty) instantiated bound lifetimes,
    together with the instantiated declared lifetime constraints. -/
def TypeDecl.instLftCtx (T_d : TypeDecl)
    (αs : List (Option Lifetime)) : LftCtx :=
  { live := { α | ∃ b ∈ T_d.lifetimes, T_d.lftArg αs b.name = some α }
    frozen := ∅
    constraints :=
      { c' | ∃ c ∈ T_d.lifetimeConstraints,
          T_d.lftArg αs c.shorter = some c'.shorter ∧
          T_d.lftArg αs c.longer = some c'.longer } }

end BorrowCheck.BC

end
