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

/-- `reverse(variance)`: swaps covariance and contravariance, fixes invariance. -/
@[typst "vreverse" [true] false]
def Variance.reverse : Variance → Variance
  | .covariant => .contravariant
  | .contravariant => .covariant
  | .invariant => .invariant

/-- `compose(v, v')`: the variance obtained by entering a `v`-position inside a
    `v'`-position. This operation is symmetric. -/
@[typst "vcompose" [true, true] false]
def Variance.compose : Variance → Variance → Variance
  | .covariant, v => v
  | .contravariant, v => v.reverse
  | .invariant, _ => .invariant

/-- Variance ordering: reflexive, with invariance as the top element. -/
def Variance.Le : Variance → Variance → Prop
  | _, .invariant => True
  | v, v' => v = v'

instance : LE Variance := ⟨Variance.Le⟩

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
  type : Ty
  deriving Inhabited

/-- The reference writes `T_d.C_n.fields[k]` both for the `k`-th field and for
    its type (`doc/BC/15-adt.typ`): a field coerces to its type. -/
instance : Coe Field Ty := ⟨Field.type⟩

/-- A constructor `C^?⟨γ⃗⟩(xs^? : τs)` of a type declaration: its optional name,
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
def Constructor.types (C : Constructor) : List Ty :=
  C.fields.map Field.type

/-- A type declaration
    `type T⟨αs^variance, as^variance⟩ = C^?₀⟨γs⟩(xs^? : τs) | … | C^?ₘ⟨γs⟩(xs^? : τs) where …`.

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
  /-- The lifetime constraints declared by the type. -/
  lifetimeConstraints : List LftConstraint
  /-- The forgettability clauses `a : Forget`, requiring forgettability outside
      an indirection. -/
  forget : List String
  /-- The callability clauses `a : Call` (`doc/BC/15-adt.typ`). -/
  call : List String
  /-- The optional move clause: one boolean per type parameter, `true` when the
      parameter is named by a moveability clause `a : Move`. Its absence means
      the type is *not* moveable. -/
  move : Option (List Bool)
  /-- The optional copy clause: one boolean per type parameter, `true` when the
      parameter is named by a copy clause `a : Copy`. Its absence means the type
      is *not* copyable. -/
  copy : Option (List Bool)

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
def TypeDecl.varIsForget (T_d : TypeDecl) (j : Nat) : Bool :=
  match T_d.typeVars[j]? with
  | some b => decide (b.name ∈ T_d.forget)
  | none => false

/-- `T_d.call[j]`: whether the `j`-th type parameter is marked `Call`.
    An out-of-range index yields `false`. -/
@[typst "dcallclause" [true, true] false]
def TypeDecl.varIsCall (T_d : TypeDecl) (j : Nat) : Bool :=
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
    `fn f⟨αs, as⟩(xs_arg : τs) → τ { let (xs_local : τs); b } where …`.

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
  inputs : List (String × Ty)
  /-- The output type. -/
  output : Ty
  /-- The local variables, with their declared types. This does *not* include the
      output variable `outVar`. -/
  locals : List (String × Ty)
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
def FunDecl.varIsMove (f_d : FunDecl) (j : Nat) : Bool :=
  match f_d.typeVars[j]? with
  | some a => decide (a ∈ f_d.move)
  | none => false

/-- `f_d.copy[j]`: whether the `j`-th type parameter must be copyable.
    An out-of-range index yields `false`. -/
@[typst "dcopyclause" [true, true] false]
def FunDecl.varIsCopy (f_d : FunDecl) (j : Nat) : Bool :=
  match f_d.typeVars[j]? with
  | some a => decide (a ∈ f_d.copy)
  | none => false

/-- `f_d.forget[j]`: whether the `j`-th type parameter must satisfy `Forget`.
    An out-of-range index yields `false`. -/
@[typst "dforgetclause" [true, true] false]
def FunDecl.varIsForget (f_d : FunDecl) (j : Nat) : Bool :=
  match f_d.typeVars[j]? with
  | some a => decide (a ∈ f_d.forget)
  | none => false

/-- A declaration context `𝒟 = (T_ds, f_ds)`: a list of type declarations and a
    list of function declarations (`doc/BC/01-grammar.typ`). -/
structure DeclCtx where
  types : List TypeDecl
  funs : List FunDecl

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

/-- `𝒟[f] = f_d`: `f` is declared in `𝒟` with the declaration `f_d`.

    As for a type declaration (`DeclCtx.HasTypeDecl`), the lookup is
    **partial**: a default declaration would let `Eval-Call` call an undeclared
    function. The lookup returns the first function declaration named `f`. -/
@[typst "dlookupeq" [true, true, true] false]
def DeclCtx.HasFunDecl (D : DeclCtx) (f : String) (f_d : FunDecl) : Prop :=
  D.funs.find? (·.name = f) = some f_d

/-! ### DocGen annotations -/
attribute [typst "vcovar"] Variance.covariant
attribute [typst "vcontra"] Variance.contravariant
attribute [typst "vinv"] Variance.invariant
attribute [typst "dbinder" [true, true] false] LftBinder.mk TyVarBinder.mk

end BorrowCheck.BC

end
