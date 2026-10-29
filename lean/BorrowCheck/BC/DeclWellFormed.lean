/-
  BorrowCheck.BC.DeclWellFormed — Well-formedness of type declarations

  See `doc/BC/15-adt.typ` for the canonical definitions.
-/
module

public import BorrowCheck.BC.WellFormed
public import BorrowCheck.BC.Subtyping
public import BorrowCheck.DocGen.Attr
public import BorrowCheck.BC.Moveable
public import BorrowCheck.BC.SharedVariance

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
  | .fnPtr _ _ τs τ => τs.foldl (fun acc τ => acc ∪ τ.typeVars) ∅ ∪ τ.typeVars
  | .symbolic _ _ => ∅
  | .ifThenElse _ τ₀ τ₁ => τ₀.typeVars ∪ τ₁.typeVars

/-- `type_vars(τ)`: the type variables that occur in a type, *ignoring layout
    annotations*: the type of a `⊥` and the type arguments of a constructor
    application. Unlike `Value.typeVars`, which collects every occurrence.
    See `doc/BC/15-adt.typ` (§ Well-formed callability conditions). -/
@[typst "ptyvars" [true] false]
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
  | .fnPtr _ _ τs τ => τs.foldl (fun acc τ => acc ∪ τ.tyvars) ∅ ∪ τ.tyvars
  | .symbolic _ _ => ∅
  | .ifThenElse _ τ₀ τ₁ => τ₀.tyvars ∪ τ₁.tyvars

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
  | .fnPtr _ _ _ τs => τs.foldl (fun acc τ => acc ∪ τ.typeVars) ∅

/-- Symbols in the type arguments of an rvalue, ignoring constructor operand
    layout arguments: only a function pointer creation carries type arguments
    that are not layout annotations. -/
def Rvalue.symbols : Rvalue → Finset SymbolId
  | .fnPtr _ _ _ τs => τs.foldl (fun acc τ => acc ∪ τ.symbols) ∅
  | .op _ | .mutBorrow _ | .shrBorrow _ | .resBorrow _ | .binOp .. | .unOp .. | .new _ => ∅

mutual
/-- Type variables in all type arguments and nested blocks of a statement. -/
def Statement.typeVars : Statement → Finset String
  | .assign _ rv => rv.typeVars
  | .abort | .free _ | .return | .break _ | .continue _ | .nop => ∅
  | .call _ _ _ τs ops =>
      τs.foldl (fun acc τ => acc ∪ τ.typeVars) ∅ ∪
        ops.foldl (fun acc op => acc ∪ op.typeVars) ∅
  | .callPtr _ op _ ops =>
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
  | .fnPtr _ C τs τ =>
      (∀ c ∈ C, c.shorter ≠ none ∧ c.longer ≠ none) ∧
        (∀ τ' ∈ τs, τ'.noEmptyLifetime) ∧ τ.noEmptyLifetime
  | .symbolic _ _ => True
  | .ifThenElse _ τ₀ τ₁ => τ₀.noEmptyLifetime ∧ τ₁.noEmptyLifetime

/-- `T_d.lifetimes`: the set of lifetimes bound by a type declaration. -/
@[typst "dlifetimes" [true] false]
def TypeDecl.boundLifetimes (T_d : TypeDecl) : Finset Lifetime :=
  (T_d.lifetimes.map LftBinder.name).toFinset

/-- The set of type variables bound by a type declaration. -/
def TypeDecl.boundTypeVars (T_d : TypeDecl) : Finset String :=
  (T_d.typeVars.map TyVarBinder.name).toFinset

/-- *Consistency*: every free lifetime and type variable referred to by the
    constructor fields and by the clauses is bound (`Value.allLifetimes` only
    collects free lifetimes), the fields of a constructor may also refer to its
    existential lifetimes, the existential lifetimes of every constructor are
    pairwise distinct and distinct from the lifetimes bound by the declaration,
    the lifetime constraints do not mention existential lifetimes, no empty
    lifetime occurs in a field, the binders are pairwise distinct, and the
    clauses have the right length. -/
def TypeDecl.Consistent (T_d : TypeDecl) : Prop :=
  -- every lifetime and type variable of a field is bound, by the declaration or,
  -- for a lifetime, as an existential lifetime of the constructor
  (∀ C ∈ T_d.constructors, ∀ τ ∈ C.fields,
      τ.allLifetimes ⊆ T_d.boundLifetimes ∪ C.exists.toFinset ∧
      τ.typeVars ⊆ T_d.boundTypeVars) ∧
  -- no empty lifetime appears in a constructor field
  (∀ C ∈ T_d.constructors, ∀ τ ∈ C.fields, τ.noEmptyLifetime) ∧
  -- the declared lifetime constraints only relate bound lifetimes
  (∀ c ∈ T_d.lifetimeConstraints,
      c.shorter ∈ T_d.boundLifetimes ∧ c.longer ∈ T_d.boundLifetimes) ∧
  -- the existential lifetimes of every constructor are pairwise distinct and
  -- distinct from the lifetimes bound by the declaration
  (∀ C ∈ T_d.constructors,
      C.exists.Nodup ∧ ∀ γ ∈ C.exists, γ ∉ T_d.boundLifetimes) ∧
  -- the lifetime constraints do not mention existential lifetimes
  (∀ c ∈ T_d.lifetimeConstraints, ∀ C ∈ T_d.constructors,
      c.shorter ∉ C.exists ∧ c.longer ∉ C.exists) ∧
  -- the binders are pairwise distinct
  (T_d.lifetimes.map LftBinder.name).Nodup ∧
  (T_d.typeVars.map TyVarBinder.name).Nodup ∧
  -- the clauses have one entry per type parameter
  (∀ C, T_d.move = some C → C.length = T_d.typeVars.length) ∧
  T_d.forget.length = T_d.typeVars.length ∧
  T_d.callable.length = T_d.typeVars.length ∧
  (∀ C ∈ T_d.constructors, ∀ τ ∈ C.fields, τ.symbols = ∅)

/-! ### Well-formed variance conditions -/

/-- `lft_variance(T_d, α?, q)`: the lifetime `α?`, appearing at polarity `q`,
    is empty, is not a lifetime parameter of `T_d` (it was introduced by opening
    the binder of a function pointer), or is a lifetime parameter of `T_d` whose
    declared variance accommodates `q` (`doc/BC/15-adt.typ`). -/
@[typst "pwfvarlft" [true, true, true] false]
def WfVarLft (T_d : TypeDecl) : Option Lifetime → Variance → Prop
  | none, _ => True
  | some α, q =>
      α ∉ T_d.boundLifetimes ∨
        ∃ i, ∃ hi : i < T_d.lifetimes.length,
          (T_d.lifetimes[i]).name = α ∧ q ≤ (T_d.lifetimes[i]).variance

/-- `wf_variance(𝒟, polarity, T_d, τ)`: `τ` uses the binders of `T_d`
    consistently with their declared variance. `polarity` is the current variance.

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
  typst "pwfvariance" [true, true, true, true]]
inductive WfVariance : DeclCtx → Variance → TypeDecl → Value → Prop where
  /-- WfVariance-Literal -/
  | lit : ∀ {D p T_d} {τ : Value} {l : Literal.Ty},
      τ = .lit l → WfVariance D p T_d τ
  /-- WfVariance-Var -/
  | var : ∀ {D p T_d} {τ : Value} {a : String} {i : Nat}
      (hi : i < T_d.typeVars.length),
      τ = .var a →
      (T_d.typeVars[i]).name = a →
      p ≤ (T_d.typeVars[i]).variance →
      WfVariance D p T_d τ
  /-- WfVariance-Tuple -/
  | tuple : ∀ {D p T_d} {τ : Value} {τs : List Value},
      τ = .tuple τs →
      (∀ i (hi : i < τs.length), WfVariance D p T_d τs[i]) →
      WfVariance D p T_d τ
  /-- WfVariance-MutBorrow -/
  | mutBorrow : ∀ {D p T_d} {τ : Value} {α : Option Lifetime}
      {τ_p τ_c : Value},
      τ = .mutBorrow α τ_p τ_c →
      WfVarLft T_d α p →
      WfVariance D p.reverse T_d τ_p →
      WfVariance D p T_d τ_c →
      WfVariance D p T_d τ
  /-- WfVariance-SharedBorrow -/
  | shrBorrow : ∀ {D p T_d} {τ : Value} {α : Option Lifetime} {τ₀ : Value},
      τ = .shrBorrow α τ₀ →
      WfVarLft T_d α p →
      WfVariance D p T_d τ₀ →
      WfVariance D p T_d τ
  /-- WfVariance-MutLoan -/
  | mutLoan : ∀ {D p T_d} {τ : Value} {α : Option Lifetime} {τ₀ : Value},
      τ = .mutLoan α τ₀ →
      WfVarLft T_d α p.reverse →
      WfVariance D p T_d τ₀ →
      WfVariance D p T_d τ
  /-- WfVariance-ReservedBorrow -/
  | resBorrow : ∀ {D p T_d} {τ : Value} {α β : Option Lifetime}
      {τ_p τ_f : Value},
      τ = .resBorrow α τ_p β τ_f →
      WfVarLft T_d α p.reverse →
      WfVarLft T_d β p →
      WfVariance D p T_d τ_p →
      WfVariance D p.reverse T_d τ_f →
      WfVariance D p T_d τ
  /-- WfVariance-ReservedLoan -/
  | resLoan : ∀ {D p T_d} {τ : Value} {α β : Option Lifetime}
      {τ_p τ_c τ_f : Value},
      τ = .resLoan α τ_p τ_c β τ_f →
      WfVarLft T_d α p →
      WfVarLft T_d β p.reverse →
      WfVariance D p.reverse T_d τ_p →
      WfVariance D p T_d τ_c →
      WfVariance D p T_d τ_f →
      WfVariance D p T_d τ
  /-- WfVariance-SharedLoan -/
  | shrLoan : ∀ {D p T_d} {τ : Value} {α : Option Lifetime} {τ₀ : Value},
      τ = .shrLoan α τ₀ →
      WfVarLft T_d α p.reverse →
      WfVariance D p T_d τ₀ →
      WfVariance D p T_d τ
  /-- WfVariance-Box -/
  | box : ∀ {D p T_d} {τ τ₀ : Value},
      τ = .box τ₀ →
      WfVariance D p T_d τ₀ →
      WfVariance D p T_d τ
  /-- WfVariance-Adt -/
  | adt : ∀ {D p T_d} {τ : Value} {U : String} {U_d : TypeDecl}
      {αs : List (Option Lifetime)} {τs : List Value},
      τ = .adt U (αs.map LftVar.ofOpt) τs →
      D.HasTypeDecl U U_d →
      (hlenα : U_d.lifetimes.length = αs.length) →
      (hlenτ : U_d.typeVars.length = τs.length) →
      (∀ i (hi : i < αs.length),
        WfVarLft T_d αs[i] (p.compose (U_d.lftVariance i))) →
      (∀ j (hj : j < τs.length),
        WfVariance D (p.compose (U_d.tyVarVariance j)) T_d τs[j]) →
      WfVariance D p T_d τ
  /-- WfVariance-Cons -/
  | cons : ∀ {D p T_d} {τ : Value} {U : String} {n : Nat}
      {τs υs : List Value},
      τ = .cons U n τs υs →
      (∀ k (hk : k < υs.length), WfVariance D p T_d υs[k]) →
      WfVariance D p T_d τ
  /-- WfVariance-FnPtr: the binder is opened with fresh lifetimes; the inputs are
      checked at the reversed polarity, the output at the current one. In every
      constraint `γ? ≤ γ'?` the longer lifetime is checked at the current
      polarity and the shorter one at the reversed polarity: the supertype of a
      function pointer may only strengthen its constraints (Subtype-FnPtr).
      The premise `closed(open(β⃗, C))` is a Lean-only artefact: the
      constraints `γ? ≤ γ'?` of `open(β⃗, C)` range over optional free lifetimes
      (`doc/BC/01-grammar.typ`, ⚠ Convention), to which `open` converts them
      (`LftVarConstraint.openFree`). -/
  | fnPtr : ∀ {D p T_d} {τ : Value} {n : Nat} {C : List LftVarConstraint}
      {τs : List Value} {τ₀ : Value} {βs : List Lifetime},
      τ = .fnPtr n C τs τ₀ →
      Fresh n βs (T_d.boundLifetimes ∪ τ.allLifetimes) →
      (∀ k (hk : k < τs.length),
        WfVariance D p.reverse T_d (τs[k].openBody (βs.map some))) →
      WfVariance D p T_d (τ₀.openBody (βs.map some)) →
      LftVarConstraint.Closed (LftVarConstraint.openBody (βs.map some) C) →
      (∀ c ∈ LftVarConstraint.openFree (βs.map some) C,
        WfVarLft T_d c.shorter p.reverse ∧ WfVarLft T_d c.longer p) →
      WfVariance D p T_d τ
  /-- WfVariance-Bottom -/
  | bot : ∀ {D p T_d} {τ τ₀ : Value},
      τ = .bot τ₀ → WfVariance D p T_d τ

/-- A declaration has *well-formed variance conditions* when every declared field
    type of every constructor is checked at positive polarity. -/
def TypeDecl.WfVarianceCond (D : DeclCtx) (T_d : TypeDecl) : Prop :=
  ∀ C ∈ T_d.constructors, ∀ τ ∈ C.fields,
    WfVariance D .covariant T_d τ

/-! ### The type-variable context induced by the clauses -/

/-- `Δ(T_d)`: the type-variable context of a declaration — its bound type
    variables, with the `Move` constraints of its move clause and the `Forget`
    constraints of its forget clause (`doc/BC/15-adt.typ`). -/
@[typst "dtyvarctx" [true] false]
def TypeDecl.tyVarCtx (T_d : TypeDecl) : TyVarCtx :=
  { names := { a | a ∈ T_d.boundTypeVars }
    constraints :=
      { c |
        (∃ i, ∃ _ : i < T_d.typeVars.length, ∃ C, T_d.move = some C ∧
            C[i]? = some true ∧ c = ⟨(T_d.typeVars[i]).name, .move⟩) ∨
        (∃ i, ∃ _ : i < T_d.typeVars.length,
            T_d.forget[i]? = some true ∧
            c = ⟨(T_d.typeVars[i]).name, .forget⟩) } }

/-- The lifetime context of a consistent declaration: its bound lifetimes,
    live, together with its declared lifetime constraints. -/
noncomputable def TypeDecl.lftCtx (T_d : TypeDecl) (hconsistent : T_d.Consistent) : LftCtx :=
  { live := T_d.boundLifetimes
    frozen := ∅
    constraints := LftConstraint.toFinset T_d.boundLifetimes T_d.lifetimeConstraints
      hconsistent.2.2.1
    frozenLive := by grind
    liveValid := by grind }

/-- `Γ_n := T_d.lifetimes ∪ T_d.C_n.exists ∪ T_d.lifetimeConstraints`: the lifetime
    context of the `n`-th constructor of a consistent declaration, in which the
    bound lifetimes and the existential lifetimes of `T_d.C_n` are live, together
    with the declared lifetime constraints (`doc/BC/15-adt.typ`, § Well-formed
    forgettability conditions). -/
noncomputable def TypeDecl.ctorLftCtx (T_d : TypeDecl) (n : Nat)
    (hconsistent : T_d.Consistent) : LftCtx :=
  { live := T_d.boundLifetimes ∪ (T_d.ctorExists n).toFinset
    frozen := ∅
    constraints := LftConstraint.toFinset T_d.boundLifetimes T_d.lifetimeConstraints
      hconsistent.2.2.1
    frozenLive := by grind
    liveValid := by
      intro c hc
      have h := hconsistent.2.2.1 c ((LftConstraint.mem_toFinset _ _ _ c).mp hc)
      exact ⟨Finset.mem_union_left _ h.1, Finset.mem_union_left _ h.2⟩ }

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

/-- `a ∈ fn_vars(𝒟, τ)`: the type variable `a` occurs in `τ` at a position that
    `τ` compares in the `fnptr` mode — inside a function-pointer type, or inside an
    ADT argument at a `Callable` parameter (`doc/BC/15-adt.typ`, § Well-formed
    callability conditions).

    The reference defines `fn_vars` by equations; it is mechanized as an inductive
    membership judgement with one constructor per operand of each union (none for
    the `∅` equations), so that its lifetime metavariables range over optional
    *free* lifetimes (`doc/BC/01-grammar.typ`, ⚠ Convention) and the ADT equation
    only applies to a declared ADT. The `if` of the ADT equation is split into
    one constructor per branch. -/
@[rules "Type variables compared in the fnptr mode", "FnVars",
  typst "jinfnvars" [true, true, true] false]
inductive Value.InFnVars (D : DeclCtx) : Value → String → Prop where
  | tuple : ∀ {v : Value} {a : String} {τs : List Value} {i : Nat},
      v = .tuple τs →
      (hi : i < τs.length) →
      InFnVars D τs[i] a →
      InFnVars D v a
  | box : ∀ {v : Value} {a : String} {τ : Value},
      v = .box τ →
      InFnVars D τ a →
      InFnVars D v a
  | shrBorrow : ∀ {v : Value} {a : String} {α : Option Lifetime} {τ : Value},
      v = .shrBorrow α τ →
      InFnVars D τ a →
      InFnVars D v a
  | mutLoan : ∀ {v : Value} {a : String} {α : Option Lifetime} {τ : Value},
      v = .mutLoan α τ →
      InFnVars D τ a →
      InFnVars D v a
  | shrLoan : ∀ {v : Value} {a : String} {α : Option Lifetime} {τ : Value},
      v = .shrLoan α τ →
      InFnVars D τ a →
      InFnVars D v a
  | mutBorrowPromised : ∀ {v : Value} {a : String} {α : Option Lifetime} {τ_p τ_c : Value},
      v = .mutBorrow α τ_p τ_c →
      InFnVars D τ_p a →
      InFnVars D v a
  | mutBorrowCurrent : ∀ {v : Value} {a : String} {α : Option Lifetime} {τ_p τ_c : Value},
      v = .mutBorrow α τ_p τ_c →
      InFnVars D τ_c a →
      InFnVars D v a
  | resBorrowPromised : ∀ {v : Value} {a : String} {α β : Option Lifetime} {τ_p τ_f : Value},
      v = .resBorrow α τ_p β τ_f →
      InFnVars D τ_p a →
      InFnVars D v a
  | resBorrowFuture : ∀ {v : Value} {a : String} {α β : Option Lifetime} {τ_p τ_f : Value},
      v = .resBorrow α τ_p β τ_f →
      InFnVars D τ_f a →
      InFnVars D v a
  | resLoanPromised : ∀ {v : Value} {a : String} {α β : Option Lifetime}
      {τ_p τ_c τ_f : Value},
      v = .resLoan α τ_p τ_c β τ_f →
      InFnVars D τ_p a →
      InFnVars D v a
  | resLoanCurrent : ∀ {v : Value} {a : String} {α β : Option Lifetime}
      {τ_p τ_c τ_f : Value},
      v = .resLoan α τ_p τ_c β τ_f →
      InFnVars D τ_c a →
      InFnVars D v a
  | resLoanFuture : ∀ {v : Value} {a : String} {α β : Option Lifetime}
      {τ_p τ_c τ_f : Value},
      v = .resLoan α τ_p τ_c β τ_f →
      InFnVars D τ_f a →
      InFnVars D v a
  | ifThenElseLeft : ∀ {v : Value} {a : String} {s : SymbolId} {τ₀ τ₁ : Value},
      v = .ifThenElse s τ₀ τ₁ →
      InFnVars D τ₀ a →
      InFnVars D v a
  | ifThenElseRight : ∀ {v : Value} {a : String} {s : SymbolId} {τ₀ τ₁ : Value},
      v = .ifThenElse s τ₀ τ₁ →
      InFnVars D τ₁ a →
      InFnVars D v a
  | adtCallable : ∀ {v : Value} {a : String} {T : String} {T_d : TypeDecl}
      {αs : List (Option Lifetime)} {τs : List Value} {j : Nat},
      v = .adt T (αs.map LftVar.ofOpt) τs →
      D.HasTypeDecl T T_d →
      (hj : j < τs.length) →
      T_d.callable[j]? = some true →
      a ∈ τs[j].tyvars →
      InFnVars D v a
  | adtNotCallable : ∀ {v : Value} {a : String} {T : String} {T_d : TypeDecl}
      {αs : List (Option Lifetime)} {τs : List Value} {j : Nat},
      v = .adt T (αs.map LftVar.ofOpt) τs →
      D.HasTypeDecl T T_d →
      (hj : j < τs.length) →
      ¬ T_d.callable[j]? = some true →
      InFnVars D τs[j] a →
      InFnVars D v a
  | cons : ∀ {v : Value} {a : String} {T : String} {n : Nat} {τs υs : List Value}
      {k : Nat},
      v = .cons T n τs υs →
      (hk : k < υs.length) →
      InFnVars D υs[k] a →
      InFnVars D v a
  | fnPtr : ∀ {v : Value} {a : String} {n : Nat} {C : List LftVarConstraint}
      {τs : List Value} {τ : Value},
      v = .fnPtr n C τs τ →
      a ∈ (Value.fnPtr n C τs τ).tyvars →
      InFnVars D v a

/-! ### DocGen annotations -/
attribute [docRule "Tuple"] Value.InFnVars.tuple
attribute [docRule "Box"] Value.InFnVars.box
attribute [docRule "SharedBorrow"] Value.InFnVars.shrBorrow
attribute [docRule "MutLoan"] Value.InFnVars.mutLoan
attribute [docRule "SharedLoan"] Value.InFnVars.shrLoan
attribute [docRule "MutBorrow-Promised"] Value.InFnVars.mutBorrowPromised
attribute [docRule "MutBorrow-Current"] Value.InFnVars.mutBorrowCurrent
attribute [docRule "ReservedBorrow-Promised"] Value.InFnVars.resBorrowPromised
attribute [docRule "ReservedBorrow-Future"] Value.InFnVars.resBorrowFuture
attribute [docRule "ReservedLoan-Promised"] Value.InFnVars.resLoanPromised
attribute [docRule "ReservedLoan-Current"] Value.InFnVars.resLoanCurrent
attribute [docRule "ReservedLoan-Future"] Value.InFnVars.resLoanFuture
attribute [docRule "IfThenElse-Left"] Value.InFnVars.ifThenElseLeft
attribute [docRule "IfThenElse-Right"] Value.InFnVars.ifThenElseRight
attribute [docRule "Adt-Callable"] Value.InFnVars.adtCallable
attribute [docRule "Adt-NotCallable"] Value.InFnVars.adtNotCallable
attribute [docRule "Cons"] Value.InFnVars.cons
attribute [docRule "FnPtr"] Value.InFnVars.fnPtr

/-- `fn_vars(𝒟, τ)`: the type variables of `τ` compared in the `fnptr` mode
    (`Value.InFnVars`). -/
@[typst "pfnvars" [true, true] false]
def Value.fnVars (D : DeclCtx) (τ : Value) : Set String :=
  { a | Value.InFnVars D τ a }

/-- *Well-formed callability conditions*: every type variable of a declared field
    compared in the `fnptr` mode is marked `Callable`:
    `∀ n k. fn_vars(𝒟, T_d.C_n.fields[k]) ⊆ {T_d.typeVars[j] | T_d.callable[j]}`.
    See `doc/BC/15-adt.typ`. -/
def TypeDecl.WfCallable (D : DeclCtx) (T_d : TypeDecl) : Prop :=
  ∀ n (hn : n < T_d.constructors.length) k (hk : k < T_d.constructors[n].fields.length),
    Value.fnVars D T_d.constructors[n].fields[k] ⊆
      { a | ∃ j, ∃ hj : j < T_d.typeVars.length,
          (T_d.typeVars[j]).name = a ∧ T_d.callable[j]? = some true }

/-- For every constructor `T_d.C_n`, all its declared field types must be
    forgettable outside an indirection under the mandatory forget constraints, in
    the context `Γ_n` (`TypeDecl.ctorLftCtx`) where the existential lifetimes of
    `T_d.C_n` are live, and every type parameter the clause selects must be
    declared covariant or invariant.

    The variance condition is what gives `Subtype.forgettable_left` — if a
    supertype may be forgotten then so may the type itself. At a contravariant
    selected parameter the clause premise of `Forgettable-Adt` would have to
    travel the *wrong* way along `Subtype-Adt`. -/
def TypeDecl.WfForgettable (D : DeclCtx) (T_d : TypeDecl)
    (hconsistent : T_d.Consistent) : Prop :=
  (∀ n (hn : n < T_d.constructors.length), ∀ τ ∈ (T_d.ctor n).fields,
      Forgettable D T_d.tyVarCtx (T_d.ctorLftCtx n hconsistent)
        ∅ false τ) ∧
  (∀ j (hj : j < T_d.typeVars.length),
      T_d.forget[j]? = some true →
      (T_d.typeVars[j]).variance ≠ .contravariant)

/-! ### Well-formed existential lifetimes -/

/-- `α ∈ fn_lfts(𝒟, τ)`: the free lifetime `α` (may) be used in a function pointer
    in `τ`, layout annotations excluded (`doc/BC/15-adt.typ`, § Well-formed
    existential lifetimes). Every lifetime argument of an ADT counts.

    The reference defines `fn_lfts` by equations; it is mechanized, as `fn_vars`
    (`Value.InFnVars`), as an inductive membership judgement with one constructor
    per operand of each union (none for the `∅` equations), so that its lifetime
    metavariables range over optional *free* lifetimes (`doc/BC/01-grammar.typ`,
    ⚠ Convention) and the ADT equation only applies to a declared ADT. The `if`
    of the ADT equation is split into one constructor per branch. -/
@[rules "Lifetimes used in function pointers", "FnLfts",
  typst "jinfnlfts" [true, true, true] false]
inductive Value.InFnLfts (D : DeclCtx) : Value → Lifetime → Prop where
  | tuple : ∀ {v : Value} {α : Lifetime} {τs : List Value} {i : Nat},
      v = .tuple τs →
      (hi : i < τs.length) →
      InFnLfts D τs[i] α →
      InFnLfts D v α
  | box : ∀ {v : Value} {α : Lifetime} {τ : Value},
      v = .box τ →
      InFnLfts D τ α →
      InFnLfts D v α
  | shrBorrow : ∀ {v : Value} {α : Lifetime} {β : Option Lifetime} {τ : Value},
      v = .shrBorrow β τ →
      InFnLfts D τ α →
      InFnLfts D v α
  | mutLoan : ∀ {v : Value} {α : Lifetime} {β : Option Lifetime} {τ : Value},
      v = .mutLoan β τ →
      InFnLfts D τ α →
      InFnLfts D v α
  | shrLoan : ∀ {v : Value} {α : Lifetime} {β : Option Lifetime} {τ : Value},
      v = .shrLoan β τ →
      InFnLfts D τ α →
      InFnLfts D v α
  | mutBorrowPromised : ∀ {v : Value} {α : Lifetime} {β : Option Lifetime}
      {τ_p τ_c : Value},
      v = .mutBorrow β τ_p τ_c →
      InFnLfts D τ_p α →
      InFnLfts D v α
  | mutBorrowCurrent : ∀ {v : Value} {α : Lifetime} {β : Option Lifetime}
      {τ_p τ_c : Value},
      v = .mutBorrow β τ_p τ_c →
      InFnLfts D τ_c α →
      InFnLfts D v α
  | resBorrowPromised : ∀ {v : Value} {α : Lifetime} {β γ : Option Lifetime}
      {τ_p τ_f : Value},
      v = .resBorrow β τ_p γ τ_f →
      InFnLfts D τ_p α →
      InFnLfts D v α
  | resBorrowFuture : ∀ {v : Value} {α : Lifetime} {β γ : Option Lifetime}
      {τ_p τ_f : Value},
      v = .resBorrow β τ_p γ τ_f →
      InFnLfts D τ_f α →
      InFnLfts D v α
  | resLoanPromised : ∀ {v : Value} {α : Lifetime} {β γ : Option Lifetime}
      {τ_p τ_c τ_f : Value},
      v = .resLoan β τ_p τ_c γ τ_f →
      InFnLfts D τ_p α →
      InFnLfts D v α
  | resLoanCurrent : ∀ {v : Value} {α : Lifetime} {β γ : Option Lifetime}
      {τ_p τ_c τ_f : Value},
      v = .resLoan β τ_p τ_c γ τ_f →
      InFnLfts D τ_c α →
      InFnLfts D v α
  | resLoanFuture : ∀ {v : Value} {α : Lifetime} {β γ : Option Lifetime}
      {τ_p τ_c τ_f : Value},
      v = .resLoan β τ_p τ_c γ τ_f →
      InFnLfts D τ_f α →
      InFnLfts D v α
  | ifThenElseLeft : ∀ {v : Value} {α : Lifetime} {s : SymbolId} {τ₀ τ₁ : Value},
      v = .ifThenElse s τ₀ τ₁ →
      InFnLfts D τ₀ α →
      InFnLfts D v α
  | ifThenElseRight : ∀ {v : Value} {α : Lifetime} {s : SymbolId} {τ₀ τ₁ : Value},
      v = .ifThenElse s τ₀ τ₁ →
      InFnLfts D τ₁ α →
      InFnLfts D v α
  | adtLifetime : ∀ {v : Value} {α : Lifetime} {T : String} {T_d : TypeDecl}
      {αs : List (Option Lifetime)} {τs : List Value},
      v = .adt T (αs.map LftVar.ofOpt) τs →
      D.HasTypeDecl T T_d →
      some α ∈ αs →
      InFnLfts D v α
  | adtCallable : ∀ {v : Value} {α : Lifetime} {T : String} {T_d : TypeDecl}
      {αs : List (Option Lifetime)} {τs : List Value} {j : Nat},
      v = .adt T (αs.map LftVar.ofOpt) τs →
      D.HasTypeDecl T T_d →
      (hj : j < τs.length) →
      T_d.callable[j]? = some true →
      α ∈ τs[j].allLifetimes →
      InFnLfts D v α
  | adtNotCallable : ∀ {v : Value} {α : Lifetime} {T : String} {T_d : TypeDecl}
      {αs : List (Option Lifetime)} {τs : List Value} {j : Nat},
      v = .adt T (αs.map LftVar.ofOpt) τs →
      D.HasTypeDecl T T_d →
      (hj : j < τs.length) →
      ¬ T_d.callable[j]? = some true →
      InFnLfts D τs[j] α →
      InFnLfts D v α
  | cons : ∀ {v : Value} {α : Lifetime} {T : String} {n : Nat} {τs υs : List Value}
      {k : Nat},
      v = .cons T n τs υs →
      (hk : k < υs.length) →
      InFnLfts D υs[k] α →
      InFnLfts D v α
  | fnPtr : ∀ {v : Value} {α : Lifetime} {n : Nat} {C : List LftVarConstraint}
      {τs : List Value} {τ : Value},
      v = .fnPtr n C τs τ →
      α ∈ (Value.fnPtr n C τs τ).allLifetimes →
      InFnLfts D v α

/-! ### DocGen annotations -/
attribute [docRule "Tuple"] Value.InFnLfts.tuple
attribute [docRule "Box"] Value.InFnLfts.box
attribute [docRule "SharedBorrow"] Value.InFnLfts.shrBorrow
attribute [docRule "MutLoan"] Value.InFnLfts.mutLoan
attribute [docRule "SharedLoan"] Value.InFnLfts.shrLoan
attribute [docRule "MutBorrow-Promised"] Value.InFnLfts.mutBorrowPromised
attribute [docRule "MutBorrow-Current"] Value.InFnLfts.mutBorrowCurrent
attribute [docRule "ReservedBorrow-Promised"] Value.InFnLfts.resBorrowPromised
attribute [docRule "ReservedBorrow-Future"] Value.InFnLfts.resBorrowFuture
attribute [docRule "ReservedLoan-Promised"] Value.InFnLfts.resLoanPromised
attribute [docRule "ReservedLoan-Current"] Value.InFnLfts.resLoanCurrent
attribute [docRule "ReservedLoan-Future"] Value.InFnLfts.resLoanFuture
attribute [docRule "IfThenElse-Left"] Value.InFnLfts.ifThenElseLeft
attribute [docRule "IfThenElse-Right"] Value.InFnLfts.ifThenElseRight
attribute [docRule "Adt-Lifetime"] Value.InFnLfts.adtLifetime
attribute [docRule "Adt-Callable"] Value.InFnLfts.adtCallable
attribute [docRule "Adt-NotCallable"] Value.InFnLfts.adtNotCallable
attribute [docRule "Cons"] Value.InFnLfts.cons
attribute [docRule "FnPtr"] Value.InFnLfts.fnPtr

/-- `fn_lfts(𝒟, τ)`: the free lifetimes of `τ` (possibly) used in a function
    pointer (`Value.InFnLfts`). -/
@[typst "pfnlfts" [true, true] false]
def Value.fnLfts (D : DeclCtx) (τ : Value) : Set Lifetime :=
  { α | Value.InFnLfts D τ α }

/-- *Well-formed existential lifetimes*: no existential lifetime of a constructor
    is used in a function pointer in its fields:
    `∀ n k. {T_d.C_n.exists} ∩ fn_lfts(𝒟, T_d.C_n.fields[k]) = ∅`.
    See `doc/BC/15-adt.typ`. -/
def TypeDecl.WfExists (D : DeclCtx) (T_d : TypeDecl) : Prop :=
  ∀ n (hn : n < T_d.constructors.length) k (hk : k < T_d.constructors[n].fields.length),
    { γ | γ ∈ T_d.ctorExists n } ∩ Value.fnLfts D T_d.constructors[n].fields[k] = ∅

/-! ### Shared-covariant existential lifetimes -/

/-- *Shared-covariant existential lifetimes*: the existential lifetimes of every
    constructor are shared-covariant: `∀ n. exists_shared_covariant(𝒟, T_d, n)`.
    See `doc/BC/15-adt.typ`, § Shared-covariant existential lifetimes. -/
def TypeDecl.WfSharedCovariant (D : DeclCtx) (T_d : TypeDecl) : Prop :=
  ∀ n, T_d.ExistsSharedCovariant D n

/-! ### Well-formed constructors -/

/-- A declaration has *well-formed constructors* when every declared field of
    every constructor is well formed at the binders of the declaration, in
    `Δ(T_d)`. -/
def TypeDecl.WellFormedCtors (D : DeclCtx) (T_d : TypeDecl) : Prop :=
  ∀ C ∈ T_d.constructors, ∀ i (hi : i < C.fields.length),
    C.fields[i].WellFormed D T_d.tyVarCtx

/-! ### Well-formed type declaration -/

/-- A type declaration is *well formed* when it satisfies all the conditions
    above. -/
@[typst "pwfdecl" [true, true] false]
def TypeDecl.WellFormed (D : DeclCtx) (T_d : TypeDecl) : Prop :=
  ∃ hconsistent : T_d.Consistent,
  T_d.WellFormedCtors D ∧
  T_d.WfVarianceCond D ∧
  T_d.WfMoveable D ∧
  T_d.WfCallable D ∧
  T_d.WfForgettable D hconsistent ∧
  T_d.WfExists D ∧
  T_d.WfSharedCovariant D

/-! ### Well-formed function declarations

See `doc/BC/16-functions.typ` (§ Well-formed function declarations). -/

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
  rcases hwf with ⟨_, _, _, _, _, _, _, _, hbound, _⟩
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
attribute [docRule "SharedLoan"] WfVariance.shrLoan
attribute [docRule "Box"] WfVariance.box
attribute [docRule "Adt"] WfVariance.adt
attribute [docRule "Cons"] WfVariance.cons
attribute [docRule "FnPtr"] WfVariance.fnPtr
attribute [docRule "Bottom"] WfVariance.bot

end BorrowCheck.BC

end
