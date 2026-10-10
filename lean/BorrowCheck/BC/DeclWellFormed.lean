/-
  BorrowCheck.BC.DeclWellFormed — Well-formedness of type declarations

  See `doc/BC/14-adt.typ` for the canonical definitions.
-/
module

public import BorrowCheck.BC.WellFormed
public import BorrowCheck.BC.Subtyping
public import BorrowCheck.DocGen.Attr
public import BorrowCheck.BC.Moveable
public import BorrowCheck.BC.Callable

@[expose] public section

namespace BorrowCheck.BC

/-! ### Consistency -/

/-- The type variables that occur in a type. -/
def Value.typeVars : Value → Finset String
  | .lit _ => ∅
  | .var a => {a}
  | .tuple τs => τs.foldl (fun acc τ => acc ∪ τ.typeVars) ∅
  | .mutBorrow _ τ_p τ_c => τ_p.typeVars ∪ τ_c.typeVars
  | .shrBorrow _ τ => τ.typeVars
  | .mutLoan _ τ => τ.typeVars
  | .shrLoan _ τ => τ.typeVars
  | .resBorrow _ τ_p _ τ_f => τ_p.typeVars ∪ τ_f.typeVars
  | .resLoan _ τ_p τ_c _ τ_f => τ_p.typeVars ∪ τ_c.typeVars ∪ τ_f.typeVars
  | .box τ => τ.typeVars
  | .adt _ _ τs => τs.foldl (fun acc τ => acc ∪ τ.typeVars) ∅
  | .cons _ _ τs υs =>
      τs.foldl (fun acc τ => acc ∪ τ.typeVars) ∅ ∪
        υs.foldl (fun acc υ => acc ∪ υ.typeVars) ∅
  | .bot τ => τ.typeVars
  | .fnPtr τs τ => τs.foldl (fun acc τ => acc ∪ τ.typeVars) ∅ ∪ τ.typeVars
  | .symbolic _ _ => ∅
  | .ifThenElse _ τ₀ τ₁ => τ₀.typeVars ∪ τ₁.typeVars

/-- `tyvars(τ)`: the type variables that occur in a type, *ignoring layout
    annotations*: the type of a `⊥` and the type arguments of a constructor
    application. Unlike `Value.typeVars`, which collects every occurrence.
    See `doc/BC/14-adt.typ` (§ Well-formed callability conditions). -/
def Value.tyvars : Value → Finset String
  | .lit _ => ∅
  | .var a => {a}
  | .tuple τs => τs.foldl (fun acc τ => acc ∪ τ.tyvars) ∅
  | .mutBorrow _ τ_p τ_c => τ_p.tyvars ∪ τ_c.tyvars
  | .shrBorrow _ τ => τ.tyvars
  | .mutLoan _ τ => τ.tyvars
  | .shrLoan _ τ => τ.tyvars
  | .resBorrow _ τ_p _ τ_f => τ_p.tyvars ∪ τ_f.tyvars
  | .resLoan _ τ_p τ_c _ τ_f => τ_p.tyvars ∪ τ_c.tyvars ∪ τ_f.tyvars
  | .box τ => τ.tyvars
  | .adt _ _ τs => τs.foldl (fun acc τ => acc ∪ τ.tyvars) ∅
  | .cons _ _ _ υs => υs.foldl (fun acc υ => acc ∪ υ.tyvars) ∅
  | .bot _ => ∅
  | .fnPtr τs τ => τs.foldl (fun acc τ => acc ∪ τ.tyvars) ∅ ∪ τ.tyvars
  | .symbolic _ _ => ∅
  | .ifThenElse _ τ₀ τ₁ => τ₀.tyvars ∪ τ₁.tyvars

mutual
/-- `fn_vars(𝒟, τ)`: the type variables used inside a function pointer in `τ`,
    that is, occurring inside a function pointer type, or inside a type
    argument of an ADT for a parameter that this ADT marks as callable. Layout
    annotations (the type of a `⊥` and the type arguments of a constructor
    application) are ignored. See `doc/BC/14-adt.typ`
    (§ Well-formed callability conditions).

    The reference only defines the ADT case for a declared ADT. For an
    undeclared one, every parameter is treated as marked (the conservative
    choice); well-formed types only mention declared ADTs. -/
@[typst "pfnvars" [true, true] false]
def Value.fnVars (D : DeclCtx) : Value → Finset String
  | .lit _ => ∅
  | .var _ => ∅
  | .tuple τs => Values.fnVars D τs
  | .mutBorrow _ τ_p τ_c => τ_p.fnVars D ∪ τ_c.fnVars D
  | .shrBorrow _ τ => τ.fnVars D
  | .mutLoan _ τ => τ.fnVars D
  | .shrLoan _ τ => τ.fnVars D
  | .resBorrow _ τ_p _ τ_f => τ_p.fnVars D ∪ τ_f.fnVars D
  | .resLoan _ τ_p τ_c _ τ_f => τ_p.fnVars D ∪ τ_c.fnVars D ∪ τ_f.fnVars D
  | .box τ => τ.fnVars D
  | .adt U _ τs =>
      Values.fnVarsAdt D ((D.types U).map TypeDecl.callable |>.getD (τs.map fun _ => true)) τs
  | .cons _ _ _ υs => Values.fnVars D υs
  | .bot _ => ∅
  | τ@(.fnPtr _ _) => τ.tyvars
  | .symbolic _ _ => ∅
  | .ifThenElse _ τ₀ τ₁ => τ₀.fnVars D ∪ τ₁.fnVars D

/-- The union of the `fn_vars` of a list of types. -/
def Values.fnVars (D : DeclCtx) : List Value → Finset String
  | [] => ∅
  | τ :: τs => τ.fnVars D ∪ Values.fnVars D τs

/-- The `fn_vars` of the type arguments of an ADT whose callability clause is
    `C`: `⋃_j (if C[j] then tyvars(τ_j) else fn_vars(τ_j))`. -/
def Values.fnVarsAdt (D : DeclCtx) : List Bool → List Value → Finset String
  | _, [] => ∅
  | C, τ :: τs =>
      (if C.headD false then τ.tyvars else τ.fnVars D) ∪ Values.fnVarsAdt D C.tail τs
end

/-- Type variables in constructor type arguments and nested operands. -/
def Operand.typeVars : Operand → Finset String
  | .move _ | .copy _ | .lit _ => ∅
  | .tuple ops => ops.foldl (fun acc op => acc ∪ op.typeVars) ∅
  | .cons _ _ _ τs ops =>
      τs.foldl (fun acc τ => acc ∪ τ.typeVars) ∅ ∪
        ops.foldl (fun acc op => acc ∪ op.typeVars) ∅

def Rvalue.typeVars : Rvalue → Finset String
  | .op o | .unOp _ o | .new o => o.typeVars
  | .mutBorrow _ | .shrBorrow _ | .resBorrow _ => ∅
  | .binOp _ op₀ op₁ => op₀.typeVars ∪ op₁.typeVars
  | .fnPtr _ _ τs => τs.foldl (fun acc τ => acc ∪ τ.typeVars) ∅

/-- Symbols in the type arguments of an rvalue, ignoring constructor operand
    layout arguments: only a function pointer creation carries type arguments
    that are not layout annotations. -/
def Rvalue.symbols : Rvalue → Finset SymbolId
  | .fnPtr _ _ τs => τs.foldl (fun acc τ => acc ∪ τ.symbols) ∅
  | .op _ | .mutBorrow _ | .shrBorrow _ | .resBorrow _ | .binOp .. | .unOp .. | .new _ => ∅

mutual
/-- Type variables in all type arguments and nested blocks of a statement. -/
def Statement.typeVars : Statement → Finset String
  | .assign _ rv => rv.typeVars
  | .abort | .free _ | .return | .break _ | .continue _ | .nop => ∅
  | .call _ _ _ τs ops =>
      τs.foldl (fun acc τ => acc ∪ τ.typeVars) ∅ ∪
        ops.foldl (fun acc op => acc ∪ op.typeVars) ∅
  | .callPtr _ op ops =>
      op.typeVars ∪ ops.foldl (fun acc op => acc ∪ op.typeVars) ∅
  | .switch _ branches fallback =>
      Statement.typeVarsLitBranches branches ∪
        Statement.typeVarsFallback fallback
  | .match _ branches => Statement.typeVarsCtorBranches branches
  | .loop b => Block.typeVars b

def Statement.typeVarsLitBranches : PartialMap Literal.Val (List Statement) → Finset String
  | ⟨dom, get⟩ => dom.attach.sup fun k => Block.typeVars (get k.1 k.2)

def Statement.typeVarsCtorBranches : PartialMap Nat (List Statement) → Finset String
  | ⟨dom, get⟩ => dom.attach.sup fun k => Block.typeVars (get k.1 k.2)

def Statement.typeVarsFallback : Option (List Statement) → Finset String
  | none => ∅
  | some b => Block.typeVars b

def Block.typeVars : List Statement → Finset String
  | [] => ∅
  | s :: b => Statement.typeVars s ∪ Block.typeVars b
end

mutual
/-- Symbols in source syntax, ignoring constructor operand layout arguments. -/
def Statement.symbols : Statement → Finset SymbolId
  | .assign _ rv => rv.symbols
  | .abort | .free _ | .return | .break _ | .continue _ | .nop | .callPtr .. => ∅
  | .call _ _ _ τs _ => τs.foldl (fun acc τ => acc ∪ τ.symbols) ∅
  | .switch _ branches fallback =>
      Statement.symbolsLitBranches branches ∪ Statement.symbolsFallback fallback
  | .match _ branches => Statement.symbolsCtorBranches branches
  | .loop b => Block.symbols b

def Statement.symbolsLitBranches : PartialMap Literal.Val (List Statement) → Finset SymbolId
  | ⟨dom, get⟩ => dom.attach.sup fun k => Block.symbols (get k.1 k.2)

def Statement.symbolsCtorBranches : PartialMap Nat (List Statement) → Finset SymbolId
  | ⟨dom, get⟩ => dom.attach.sup fun k => Block.symbols (get k.1 k.2)

def Statement.symbolsFallback : Option (List Statement) → Finset SymbolId
  | none => ∅
  | some b => Block.symbols b

def Block.symbols : List Statement → Finset SymbolId
  | [] => ∅
  | s :: b => Statement.symbols s ∪ Block.symbols b
end

/-- No empty lifetime occurs anywhere in a type. -/
def Value.noEmptyLifetime : Value → Prop
  | .lit _ => True
  | .var _ => True
  | .tuple τs => ∀ τ ∈ τs, τ.noEmptyLifetime
  | .mutBorrow α τ_p τ_c =>
      α ≠ none ∧ τ_p.noEmptyLifetime ∧ τ_c.noEmptyLifetime
  | .shrBorrow α τ => α ≠ none ∧ τ.noEmptyLifetime
  | .mutLoan α τ => α ≠ none ∧ τ.noEmptyLifetime
  | .shrLoan α τ => α ≠ none ∧ τ.noEmptyLifetime
  | .resBorrow α τ_p β τ_f =>
      α ≠ none ∧ β ≠ none ∧ τ_p.noEmptyLifetime ∧ τ_f.noEmptyLifetime
  | .resLoan α τ_p τ_c β τ_f =>
      α ≠ none ∧ β ≠ none ∧ τ_p.noEmptyLifetime ∧
        τ_c.noEmptyLifetime ∧ τ_f.noEmptyLifetime
  | .box τ => τ.noEmptyLifetime
  | .adt _ αs τs =>
      (∀ α ∈ αs, α ≠ none) ∧ (∀ τ ∈ τs, τ.noEmptyLifetime)
  | .cons _ _ τs υs =>
      (∀ τ ∈ τs, τ.noEmptyLifetime) ∧
        (∀ υ ∈ υs, υ.noEmptyLifetime)
  | .bot τ => τ.noEmptyLifetime
  | .fnPtr τs τ => (∀ τ' ∈ τs, τ'.noEmptyLifetime) ∧ τ.noEmptyLifetime
  | .symbolic _ _ => True
  | .ifThenElse _ τ₀ τ₁ => τ₀.noEmptyLifetime ∧ τ₁.noEmptyLifetime

/-- The set of lifetimes bound by a type declaration. -/
def TypeDecl.boundLifetimes (T_d : TypeDecl) : Finset Lifetime :=
  (T_d.lifetimes.map LftBinder.name).toFinset

/-- The set of type variables bound by a type declaration. -/
def TypeDecl.boundTypeVars (T_d : TypeDecl) : Finset String :=
  (T_d.typeVars.map TyVarBinder.name).toFinset

/-- *Consistency*: everything referred to by the constructor fields and by the
    clauses is bound, no empty lifetime occurs in a field, the binders are
    pairwise distinct, and the clauses have the right length. -/
def TypeDecl.Consistent (T_d : TypeDecl) : Prop :=
  -- every lifetime and type variable of a field is bound
  (∀ C ∈ T_d.constructors, ∀ τ ∈ C.fields,
      τ.allLifetimes ⊆ T_d.boundLifetimes ∧
      τ.typeVars ⊆ T_d.boundTypeVars) ∧
  -- no empty lifetime appears in a constructor field
  (∀ C ∈ T_d.constructors, ∀ τ ∈ C.fields, τ.noEmptyLifetime) ∧
  -- the declared lifetime constraints only relate bound lifetimes
  (∀ c ∈ T_d.lifetimeConstraints,
      c.shorter ∈ T_d.boundLifetimes ∧ c.longer ∈ T_d.boundLifetimes) ∧
  -- the binders are pairwise distinct
  (T_d.lifetimes.map LftBinder.name).Nodup ∧
  (T_d.typeVars.map TyVarBinder.name).Nodup ∧
  -- the clauses have one entry per type parameter
  (∀ C, T_d.move = some C → C.length = T_d.typeVars.length) ∧
  T_d.callable.length = T_d.typeVars.length ∧
  T_d.forget.length = T_d.typeVars.length ∧
  (∀ C ∈ T_d.constructors, ∀ τ ∈ C.fields, τ.symbols = ∅)

/-! ### Well-formed variance conditions -/

/-- `wf_variance(𝒟, shared, polarity, T_d, τ)`: `τ` uses the binders of `T_d`
    consistently with their declared variance. `shared` records whether we are
    inside a shared borrow, `polarity` is the current variance.

    Every premise about a lifetime binder has the uniform shape
    `Variance.compose polarity q ≤ variance`, where `q` is the variance of the
    *position* the lifetime occupies, i.e. the variance at which `LftComp`
    compares it in the subtyping rules: `.covariant` for the lifetime of a borrow,
    `.contravariant` for the lifetime of a loan (the two are dual), and
    `U_d.lftVariance i` for the `i`-th lifetime argument of an ADT `U`.
    The inequality points that way because a binder declared with `variance` only
    ever yields `LftComp Γ variance`, which entails `LftComp Γ q'` exactly when
    `q' ≤ variance`. `WfVariance-Var` reads the same way, at position variance
    `.covariant`. -/
@[rules "Well-formed variance rules", "WfVariance",
  typst "pwfvariance" [true, true, true, true, true]]
inductive WfVariance : DeclCtx → Bool → Variance → TypeDecl → Value → Prop where
  /-- WfVariance-Literal -/
  | lit : ∀ {D shared p T_d} {τ : Value} {l : Literal.Ty},
      τ = .lit l → WfVariance D shared p T_d τ
  /-- WfVariance-Var -/
  | var : ∀ {D shared p T_d} {τ : Value} {a : String} {i : Nat}
      (hi : i < T_d.typeVars.length),
      τ = .var a →
      (T_d.typeVars[i]).name = a →
      p ≤ (T_d.typeVars[i]).variance →
      WfVariance D shared p T_d τ
  /-- WfVariance-Tuple -/
  | tuple : ∀ {D shared p T_d} {τ : Value} {τs : List Value},
      τ = .tuple τs →
      (∀ i (hi : i < τs.length), WfVariance D shared p T_d τs[i]) →
      WfVariance D shared p T_d τ
  /-- WfVariance-MutBorrow -/
  | mutBorrow : ∀ {D shared p T_d} {τ : Value} {α : Lifetime}
      {τ_p τ_c : Value} {i : Nat} (hi : i < T_d.lifetimes.length),
      τ = .mutBorrow (some α) τ_p τ_c →
      (T_d.lifetimes[i]).name = α →
      p ≤ (T_d.lifetimes[i]).variance →
      WfVariance D shared p.reverse T_d τ_p →
      WfVariance D shared p T_d τ_c →
      WfVariance D shared p T_d τ
  /-- WfVariance-SharedBorrow -/
  | shrBorrow : ∀ {D shared p T_d} {τ : Value} {α : Lifetime} {τ₀ : Value}
      {i : Nat} (hi : i < T_d.lifetimes.length),
      τ = .shrBorrow (some α) τ₀ →
      (T_d.lifetimes[i]).name = α →
      p ≤ (T_d.lifetimes[i]).variance →
      WfVariance D true p T_d τ₀ →
      WfVariance D shared p T_d τ
  /-- WfVariance-MutLoan -/
  | mutLoan : ∀ {D shared p T_d} {τ : Value} {α : Lifetime} {τ₀ : Value}
      {i : Nat} (hi : i < T_d.lifetimes.length),
      τ = .mutLoan (some α) τ₀ →
      (T_d.lifetimes[i]).name = α →
      p.reverse ≤ (T_d.lifetimes[i]).variance →
      WfVariance D shared p T_d τ₀ →
      WfVariance D shared p T_d τ
  /-- WfVariance-ReservedBorrow -/
  | resBorrow : ∀ {D shared p T_d} {τ : Value} {α β : Lifetime}
      {τ_p τ_f : Value} {i j : Nat}
      (hi : i < T_d.lifetimes.length) (hj : j < T_d.lifetimes.length),
      τ = .resBorrow (some α) τ_p (some β) τ_f →
      (T_d.lifetimes[i]).name = α →
      (T_d.lifetimes[j]).name = β →
      p.reverse ≤ (T_d.lifetimes[i]).variance →
      p ≤ (T_d.lifetimes[j]).variance →
      WfVariance D shared p T_d τ_p →
      WfVariance D shared p.reverse T_d τ_f →
      WfVariance D shared p T_d τ
  /-- WfVariance-ReservedLoan -/
  | resLoan : ∀ {D shared p T_d} {τ : Value} {α β : Lifetime}
      {τ_p τ_c τ_f : Value} {i j : Nat}
      (hi : i < T_d.lifetimes.length) (hj : j < T_d.lifetimes.length),
      τ = .resLoan (some α) τ_p τ_c (some β) τ_f →
      (T_d.lifetimes[i]).name = α →
      (T_d.lifetimes[j]).name = β →
      p ≤ (T_d.lifetimes[i]).variance →
      p.reverse ≤ (T_d.lifetimes[j]).variance →
      (shared = false → WfVariance D shared p.reverse T_d τ_p) →
      WfVariance D shared p T_d τ_c →
      WfVariance D shared p T_d τ_f →
      WfVariance D shared p T_d τ
  /-- WfVariance-SharedLoan-Regular -/
  | shrLoanRegular : ∀ {D p T_d} {τ : Value} {α : Lifetime} {τ₀ : Value}
      {i : Nat} (hi : i < T_d.lifetimes.length),
      τ = .shrLoan (some α) τ₀ →
      (T_d.lifetimes[i]).name = α →
      p.reverse ≤ (T_d.lifetimes[i]).variance →
      WfVariance D false p T_d τ₀ →
      WfVariance D false p T_d τ
  /-- WfVariance-SharedLoan-Shared -/
  | shrLoanShared : ∀ {D p T_d} {τ : Value} {α : Lifetime} {τ₀ : Value},
      τ = .shrLoan (some α) τ₀ →
      WfVariance D true p T_d τ₀ →
      WfVariance D true p T_d τ
  /-- WfVariance-Box -/
  | box : ∀ {D shared p T_d} {τ τ₀ : Value},
      τ = .box τ₀ →
      WfVariance D shared p T_d τ₀ →
      WfVariance D shared p T_d τ
  /-- WfVariance-Adt -/
  | adt : ∀ {D shared p T_d} {τ : Value} {U : String} {U_d : TypeDecl}
      {αs : List (Option Lifetime)} {τs : List Value},
      τ = .adt U αs τs →
      D.HasTypeDecl U U_d →
      (hlenα : αs.length = U_d.lifetimes.length) →
      -- every lifetime argument is a binder of `T_d` whose declared variance
      -- subsumes the composition of the current polarity with the variance
      -- declared for the corresponding binder of `U`
      (∀ i (hi : i < αs.length),
        ∃ l, ∃ hl : l < T_d.lifetimes.length,
          αs[i] = some (T_d.lifetimes[l]).name ∧
          p.compose (U_d.lftVariance i) ≤
            (T_d.lifetimes[l]).variance) →
      (hlenτ : τs.length = U_d.typeVars.length) →
      (∀ j (hj : j < τs.length),
        WfVariance D (shared && !U_d.callableClause j)
          (p.compose (U_d.tyVarVariance j)) T_d τs[j]) →
      WfVariance D shared p T_d τ
  /-- WfVariance-Cons -/
  | cons : ∀ {D shared p T_d} {τ : Value} {U : String} {n : Nat}
      {τs υs : List Value},
      τ = .cons U n τs υs →
      (∀ k (hk : k < υs.length), WfVariance D shared p T_d υs[k]) →
      WfVariance D shared p T_d τ
  /-- WfVariance-FnPtr: the inputs are checked at the reversed polarity, the
      output at the current one, both outside any shared borrow (function
      pointers are compared with the regular subtyping judgement). -/
  | fnPtr : ∀ {D shared p T_d} {τ : Value} {τs : List Value} {τ₀ : Value},
      τ = .fnPtr τs τ₀ →
      (∀ k (hk : k < τs.length), WfVariance D false p.reverse T_d τs[k]) →
      WfVariance D false p T_d τ₀ →
      WfVariance D shared p T_d τ
  /-- WfVariance-Bottom -/
  | bot : ∀ {D shared p T_d} {τ τ₀ : Value},
      τ = .bot τ₀ → WfVariance D shared p T_d τ

/-- A declaration has *well-formed variance conditions* when every declared field
    type of every constructor is checked at positive polarity outside any shared
    borrow. -/
def TypeDecl.WfVarianceCond (D : DeclCtx) (T_d : TypeDecl) : Prop :=
  ∀ C ∈ T_d.constructors, ∀ τ ∈ C.fields,
    WfVariance D false .covariant T_d τ

/-! ### The type-variable context induced by the clauses -/

/-- The type-variable context of a declaration: its bound type variables, with
    the `Move` constraints of its move clause, the `Forget` constraints of its
    forget clause and the `Callable` constraints of its callable clause.

    The reference builds a separate context for the moveability condition
    (carrying the move clause) and for the forgettability condition (carrying
    the forget clause). Here a single context carries both, together with the
    callable clause, and is used for both conditions. This is equivalent:
    moveability only ever reads `Move` constraints and the forgettable
    judgement only ever reads `Forget` constraints, so no clause is observable
    by another condition. The `has Callable` condition does not use this
    context: it assumes all type variables callable
    (`TypeDecl.tyVarCtxAllCallable`). -/
def TypeDecl.tyVarCtx (T_d : TypeDecl) : TyVarCtx :=
  { names := { a | a ∈ T_d.boundTypeVars }
    constraints :=
      { c |
        (∃ i, ∃ _ : i < T_d.typeVars.length, ∃ C, T_d.move = some C ∧
            C[i]? = some true ∧ c = ⟨(T_d.typeVars[i]).name, .move⟩) ∨
        (∃ i, ∃ _ : i < T_d.typeVars.length,
            T_d.forget[i]? = some true ∧
            c = ⟨(T_d.typeVars[i]).name, .forget⟩) ∨
        (∃ i, ∃ _ : i < T_d.typeVars.length,
            T_d.callable[i]? = some true ∧
            c = ⟨(T_d.typeVars[i]).name, .callable⟩) } }

/-- `T_d.tyVarCtx` with all type variables considered callable, for the
    `has Callable` condition (`doc/BC/14-adt.typ`). -/
def TypeDecl.tyVarCtxAllCallable (T_d : TypeDecl) : TyVarCtx :=
  { names := T_d.tyVarCtx.names
    constraints := T_d.tyVarCtx.constraints ∪
      { c | ∃ i, ∃ _ : i < T_d.typeVars.length,
          c = ⟨(T_d.typeVars[i]).name, .callable⟩ } }

/-- The lifetime context of a consistent declaration: its bound lifetimes,
    live, together with its declared lifetime constraints. -/
noncomputable def TypeDecl.lftCtx (T_d : TypeDecl) (hconsistent : T_d.Consistent) : LftCtx :=
  { live := T_d.boundLifetimes
    frozen := ∅
    constraints := LftConstraint.toFinset T_d.boundLifetimes T_d.lifetimeConstraints
      hconsistent.2.2.1
    frozenLive := by grind
    liveValid := by grind }

/-! ### Well-formed moveability and forgettability conditions -/

/-- If the declaration has a move clause, all its declared field types must be
    moveable under the clause, and every type parameter the clause selects must
    be declared covariant or invariant.

    The variance condition is the moveability counterpart of the one in
    `TypeDecl.WfForgettable`, and is there for the same reason: it is what lets
    moveability travel backwards along `Subtype-Adt`. At a contravariant
    selected parameter the clause premise would have to travel the *wrong* way,
    since `Subtype-Adt` compares a contravariant argument the other way round. -/
def TypeDecl.WfMoveable (D : DeclCtx) (T_d : TypeDecl) : Prop :=
  (∀ C, T_d.move = some C →
    ∀ Ctor ∈ T_d.constructors, ∀ τ ∈ Ctor.fields,
      τ.isMoveable D T_d.tyVarCtx) ∧
  (∀ C, T_d.move = some C →
    ∀ j (hj : j < T_d.typeVars.length),
      C[j]? = some true →
      (T_d.typeVars[j]).variance ≠ .contravariant)

/-- *Well-formed callability conditions*: every type variable used inside a
    function pointer in a field (`fn_vars`) is marked as callable by the
    callability clause `C`; and, if the declaration has the `has Callable`
    marker, all its declared field types must be callable assuming all type
    variables are callable (`Δ := T_d.typeVars`, all considered callable;
    `TypeDecl.tyVarCtxAllCallable`), in the lifetime context of the declaration, in
    which all its lifetimes are live (`Γ := T_d.lifetimes ∪
    T_d.lifetimeConstraints`). See `doc/BC/14-adt.typ`. -/
def TypeDecl.WfCallable (D : DeclCtx) (T_d : TypeDecl)
    (hconsistent : T_d.Consistent) : Prop :=
  (∀ Ctor ∈ T_d.constructors, ∀ τ ∈ Ctor.fields,
    ∀ j (hj : j < T_d.typeVars.length),
      (T_d.typeVars[j]).name ∈ τ.fnVars D → T_d.callableClause j = true) ∧
  (T_d.hasCallable = true →
    ∀ Ctor ∈ T_d.constructors, ∀ τ ∈ Ctor.fields,
      τ.Callable D T_d.tyVarCtxAllCallable (T_d.lftCtx hconsistent))

/-- All declared field types must be forgettable outside an indirection
    under the mandatory forget constraints, and every type
    parameter the clause selects must be declared covariant or invariant.

    The variance condition is what gives `Subtype.forgettable_left` — if a
    supertype may be forgotten then so may the type itself. At a contravariant
    selected parameter the clause premise of `Forgettable-Adt` would have to
    travel the *wrong* way along `Subtype-Adt`. -/
def TypeDecl.WfForgettable (D : DeclCtx) (T_d : TypeDecl)
    (hconsistent : T_d.Consistent) : Prop :=
  (∀ Ctor ∈ T_d.constructors, ∀ τ ∈ Ctor.fields,
      Forgettable D T_d.tyVarCtx (T_d.lftCtx hconsistent)
        ∅ false τ) ∧
  (∀ j (hj : j < T_d.typeVars.length),
      T_d.forget[j]? = some true →
      (T_d.typeVars[j]).variance ≠ .contravariant)

/-! ### Well-formed constructors -/

/-- The bare type-variable context of a declaration: only the type variables it
    binds, with no constraint. `Value.WellFormed` only ever looks at the names,
    so the moveability, forgettability and callability clauses that `TypeDecl.tyVarCtx` adds
    are not needed here. -/
def TypeDecl.boundTyVarCtx (T_d : TypeDecl) : TyVarCtx :=
  { names := { a | a ∈ T_d.boundTypeVars }, constraints := ∅ }

/-- A declaration has *well-formed constructors* when every declared field of
    every constructor is well formed at the binders of the declaration:
    the conditions to check are exactly those of `Value.WellFormed`. -/
def TypeDecl.WellFormedCtors (D : DeclCtx) (T_d : TypeDecl) : Prop :=
  ∀ C ∈ T_d.constructors, ∀ i (hi : i < C.fields.length),
    C.fields[i].WellFormed D T_d.boundTyVarCtx

/-! ### Well-formed type declaration -/

/-- A type declaration is *well formed* when it satisfies all the conditions
    above. -/
@[typst "pwfdecl" [true, true] false]
def TypeDecl.WellFormed (D : DeclCtx) (T_d : TypeDecl) : Prop :=
  ∃ hconsistent : T_d.Consistent,
  T_d.WellFormedCtors D ∧
  T_d.WfVarianceCond D ∧
  T_d.WfMoveable D ∧
  T_d.WfCallable D hconsistent ∧
  T_d.WfForgettable D hconsistent

/-! ### Well-formed function declarations

See `doc/BC/15-functions.typ` (§ Well-formed function declarations). -/

/-- A function declaration is *well formed* when its binders are pairwise
    distinct, its variables are pairwise distinct and distinct from `outVar`,
    its signature lifetimes and all type variables in its signature, locals
    and body are bound, every input, local and output type is well formed,
    no empty lifetime occurs in the signature, and the declared output type
    is moveable.

    The empty-lifetime condition is stated on the inputs and the output only:
    together they form the signature of the function. The declared type of a
    local is only ever used to build the `⊥` the local starts at
    (`FunDecl.env`), and no lifetime-sensitive judgement descends under a `⊥`. -/
@[typst "pwffundecl" [true, true] false]
def FunDecl.WellFormed (D : DeclCtx) (f_d : FunDecl) : Prop :=
  -- the binders are pairwise distinct
  f_d.lifetimes.Nodup ∧
  f_d.typeVars.Nodup ∧
  -- the variables are pairwise distinct, and none of them is the output variable
  ((f_d.inputs ++ f_d.locals).map Prod.fst).Nodup ∧
  (∀ p ∈ f_d.inputs ++ f_d.locals, p.1 ≠ outVar) ∧
  -- everything the *signature* refers to is bound
  (∀ τ ∈ f_d.inputs.map Prod.snd ++ [f_d.output],
      τ.allLifetimes ⊆ f_d.lifetimes.toFinset ∧
      τ.typeVars ⊆ f_d.typeVars.toFinset) ∧
  -- a local type is layout information only, so its *lifetimes* are left
  -- unconstrained; its type variables must still be bound
  (∀ τ ∈ f_d.locals.map Prod.snd, τ.typeVars ⊆ f_d.typeVars.toFinset) ∧
  -- the clauses have one entry per bound type variable
  f_d.move.length = f_d.typeVars.length ∧
  f_d.forget.length = f_d.typeVars.length ∧
  f_d.callable.length = f_d.typeVars.length ∧
  -- the declared lifetime constraints only relate bound lifetimes. The clauses
  -- themselves need no boundedness condition: they are positional, so they name
  -- no lifetime, and the type variable a clause constrains is `typeVars[j]`,
  -- bound by the length conditions above.
  (∀ c ∈ f_d.lifetimeConstraints,
      c.shorter ∈ f_d.lifetimes.toFinset ∧ c.longer ∈ f_d.lifetimes.toFinset) ∧
  -- every input, local and output type is well formed
  (∀ τ ∈ (f_d.inputs ++ f_d.locals).map Prod.snd ++ [f_d.output],
      τ.WellFormed D f_d.tyVarCtx) ∧
  -- no empty lifetime occurs in the signature
  (∀ τ ∈ f_d.inputs.map Prod.snd ++ [f_d.output], τ.noEmptyLifetime) ∧
  -- the output type is moveable: the caller *moves* the value held by `outVar`
  -- out of the callee frame (`doc/Proofs/llbca.typ`, `Eval-Call-Body-Return`),
  -- so the output type must be one a value can be moved at
  f_d.output.isMoveable D f_d.tyVarCtx ∧
  Block.typeVars f_d.body ⊆ f_d.typeVars.toFinset ∧
  (∀ τ ∈ f_d.inputs.map Prod.snd ++ [f_d.output], τ.symbols = ∅) ∧
  Block.symbols f_d.body = ∅

/-- Both endpoints of every constraint of a well-formed function are bound. -/
@[grind →]
theorem FunDecl.WellFormed.validLftCtx {D : DeclCtx} {f_d : FunDecl}
    (hwf : f_d.WellFormed D) :
    ∀ c ∈ f_d.lifetimeConstraints,
      c.shorter ∈ f_d.lifetimes ∧ c.longer ∈ f_d.lifetimes := by
  intro c hc
  simp only [FunDecl.WellFormed] at hwf
  rcases hwf with ⟨_, _, _, _, _, _, _, _, _, hbound, _⟩
  simpa using hbound c hc

/-- Every type declaration *and* every function declaration of a declaration
    context is well formed. -/
def DeclCtx.WellFormed (D : DeclCtx) : Prop :=
  (∀ T T_d, D.HasTypeDecl T T_d → T_d.WellFormed D) ∧
  (∀ f f_d, D.HasFunDecl f f_d → f_d.WellFormed D)

/-! ### DocGen annotations -/
attribute [docRule "Literal"] WfVariance.lit
attribute [docRule "Var"] WfVariance.var
attribute [docRule "Tuple"] WfVariance.tuple
attribute [docRule "MutBorrow"] WfVariance.mutBorrow
attribute [docRule "SharedBorrow"] WfVariance.shrBorrow
attribute [docRule "MutLoan"] WfVariance.mutLoan
attribute [docRule "ReservedBorrow"] WfVariance.resBorrow
attribute [docRule "ReservedLoan"] WfVariance.resLoan
attribute [docRule "SharedLoan-Regular"] WfVariance.shrLoanRegular
attribute [docRule "SharedLoan-Shared"] WfVariance.shrLoanShared
attribute [docRule "Box"] WfVariance.box
attribute [docRule "Adt"] WfVariance.adt
attribute [docRule "Cons"] WfVariance.cons
attribute [docRule "FnPtr"] WfVariance.fnPtr
attribute [docRule "Bottom"] WfVariance.bot

end BorrowCheck.BC

end
