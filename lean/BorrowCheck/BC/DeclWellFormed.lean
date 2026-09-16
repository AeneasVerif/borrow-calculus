/-
  BorrowCheck.BC.DeclWellFormed — Well-formedness of type declarations

  See `doc/BC/14-adt.typ` for the canonical definitions.
-/
module

public import BorrowCheck.BC.WellFormed
public import BorrowCheck.BC.Subtyping
public import BorrowCheck.DocGen.Attr
public import BorrowCheck.BC.Moveable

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
  | .box τ => τ.typeVars
  | .adt _ _ τs => τs.foldl (fun acc τ => acc ∪ τ.typeVars) ∅
  | .cons _ _ _ τs υs =>
      τs.foldl (fun acc τ => acc ∪ τ.typeVars) ∅ ∪
        υs.foldl (fun acc υ => acc ∪ υ.typeVars) ∅
  | .bot τ => τ.typeVars

/-- Type variables in constructor type arguments and nested operands. -/
def Operand.typeVars : Operand → Finset String
  | .move _ | .copy _ | .lit _ => ∅
  | .tuple ops => ops.foldl (fun acc op => acc ∪ op.typeVars) ∅
  | .cons _ _ _ τs ops =>
      τs.foldl (fun acc τ => acc ∪ τ.typeVars) ∅ ∪
        ops.foldl (fun acc op => acc ∪ op.typeVars) ∅

def Rvalue.typeVars : Rvalue → Finset String
  | .op o | .unOp _ o | .new o => o.typeVars
  | .mutBorrow _ | .shrBorrow _ => ∅
  | .binOp _ op₀ op₁ => op₀.typeVars ∪ op₁.typeVars

mutual
/-- Type variables in all type arguments and nested blocks of a statement. -/
def Statement.typeVars : Statement → Finset String
  | .assign _ rv => rv.typeVars
  | .abort | .free _ | .return | .break _ | .continue _ | .nop => ∅
  | .call _ _ _ τs ops =>
      τs.foldl (fun acc τ => acc ∪ τ.typeVars) ∅ ∪
        ops.foldl (fun acc op => acc ∪ op.typeVars) ∅
  | .switch op branches fallback =>
      op.typeVars ∪ Statement.typeVarsLitBranches branches ∪
        Statement.typeVarsFallback fallback
  | .match _ branches => Statement.typeVarsCtorBranches branches
  | .loop b => Block.typeVars b

def Statement.typeVarsLitBranches : List (Literal.Val × List Statement) → Finset String
  | [] => ∅
  | (_, b) :: branches => Block.typeVars b ∪ Statement.typeVarsLitBranches branches

def Statement.typeVarsCtorBranches : List (Nat × List Statement) → Finset String
  | [] => ∅
  | (_, b) :: branches => Block.typeVars b ∪ Statement.typeVarsCtorBranches branches

def Statement.typeVarsFallback : Option (List Statement) → Finset String
  | none => ∅
  | some b => Block.typeVars b

def Block.typeVars : List Statement → Finset String
  | [] => ∅
  | s :: b => Statement.typeVars s ∪ Block.typeVars b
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
  | .box τ => τ.noEmptyLifetime
  | .adt _ αs τs =>
      (∀ α ∈ αs, α ≠ none) ∧ (∀ τ ∈ τs, τ.noEmptyLifetime)
  | .cons _ _ αs τs υs =>
      (∀ α ∈ αs, α ≠ none) ∧ (∀ τ ∈ τs, τ.noEmptyLifetime) ∧
        (∀ υ ∈ υs, υ.noEmptyLifetime)
  | .bot τ => τ.noEmptyLifetime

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
  (∀ C, T_d.forget = some C → C.vars.length = T_d.typeVars.length) ∧
  T_d.«end».length = T_d.typeVars.length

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
      (shared = false → WfVariance D shared p.reverse T_d τ_p) →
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
        WfVariance D shared (p.compose (U_d.tyVarVariance j)) T_d τs[j]) →
      WfVariance D shared p T_d τ
  /-- WfVariance-Cons -/
  | cons : ∀ {D shared p T_d} {τ : Value} {U : String} {n : Nat}
      {αs : List (Option Lifetime)} {τs υs : List Value},
      τ = .cons U n αs τs υs →
      WfVariance D shared p T_d (.adt U αs τs) →
      (∀ k (hk : k < υs.length), WfVariance D shared p T_d υs[k]) →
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
    the `Move` constraints of its move clause and the `Forget` constraints of its
    forget clause.

    The reference builds a separate context for each condition — one carrying
    the move clause, used for moveability, and one carrying the forget clause,
    used for forgettability. Here a single context carries both at once and is
    used for both. This is equivalent: moveability only ever reads `Move`
    constraints and the forgettable judgement only ever reads `Forget`
    constraints, so neither clause is observable by the other condition. -/
def TypeDecl.tyVarCtx (T_d : TypeDecl) : TyVarCtx :=
  { names := { a | a ∈ T_d.boundTypeVars }
    constraints :=
      { c |
        (∃ i, ∃ _ : i < T_d.typeVars.length, ∃ C, T_d.move = some C ∧
            C[i]? = some true ∧ c = ⟨(T_d.typeVars[i]).name, .move⟩) ∨
        (∃ i, ∃ _ : i < T_d.typeVars.length, ∃ C inside, T_d.forget = some C ∧
            C.vars[i]? = some (some inside) ∧
            c = ⟨(T_d.typeVars[i]).name, .forget inside⟩) } }

/-- The lifetime context of a consistent declaration: its bound lifetimes,
    live, together with its declared lifetime constraints. -/
noncomputable def TypeDecl.lftCtx (T_d : TypeDecl) (hconsistent : T_d.Consistent) : LftCtx :=
  { live := T_d.boundLifetimes
    frozen := ∅
    constraints := LftConstraint.toFinset T_d.boundLifetimes T_d.lifetimeConstraints
      hconsistent.2.2.1
    frozenLive := by grind
    liveValid := by grind }

/-! ### Well-formed moveability, forgettability and endability conditions -/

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

/-- If the declaration has a forget clause, all its declared field types must be
    forgettable at the declaration-level indirection level, and every type
    parameter the clause selects must be declared covariant or invariant.

    The variance condition is what gives `Subtype.forgettable_left` — if a
    supertype may be forgotten then so may the type itself. At a contravariant
    selected parameter the clause premise of `Forgettable-Adt` would have to
    travel the *wrong* way along `Subtype-Adt`. -/
def TypeDecl.WfForgettable (D : DeclCtx) (T_d : TypeDecl)
    (hconsistent : T_d.Consistent) : Prop :=
  (∀ C, T_d.forget = some C →
    ∀ Ctor ∈ T_d.constructors, ∀ τ ∈ Ctor.fields,
      Forgettable D T_d.tyVarCtx (T_d.lftCtx hconsistent)
        ∅ C.inside τ) ∧
  (∀ C, T_d.forget = some C →
    ∀ j (hj : j < T_d.typeVars.length) (inside_j : Bool),
      C.vars[j]? = some (some inside_j) →
      (T_d.typeVars[j]).variance ≠ .contravariant)

/-! `wf_endable(𝒟, Δ, Γ, τ)`: the lifetime constraints declared by an ADT are
    strong enough to end all the borrows it holds. -/
mutual

/-- `wf_endable(𝒟, Δ, Γ, T_d, τ)`.

    `T_d` is the *enclosing* declaration whose field type is being checked. It
    stays fixed through the recursion — every type reached is written in `T_d`'s
    scope — and is consulted at a type-variable leaf. -/
@[typst "pwfendable" [true, true, true, true, true] false]
def WfEndable (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (T_d : TypeDecl) :
    Value → Prop
  | .lit _ => True
  -- Reaching a type variable in a position that ending has to explore is only
  -- legitimate when `T_d` declares that parameter endable. This is what makes
  -- `Value.Endable`'s ADT case sound in ignoring the arguments a declaration's
  -- `end` clause does not select: no declared field can put a non-selected
  -- parameter where ending would have to look.
  | .var a => T_d.tyVarEndable a
  | .tuple τs => WfEndables D Δ Γ T_d τs
  | .shrBorrow _ _ => True
  | .mutBorrow α τ_p τ_c =>
      Subtype D Δ (Γ.kill α) ∅ τ_c τ_p ∧ WfEndable D Δ Γ T_d τ_c
  | .box τ => WfEndable D Δ Γ T_d τ
  | .mutLoan _ τ => WfEndable D Δ Γ T_d τ
  | .shrLoan _ τ => WfEndable D Δ Γ T_d τ
  | .bot _ => True
  -- The nested ADT must be declared, its declared lifetime constraints must be
  -- entailed by the enclosing declaration's own lifetime context, and we then
  -- only explore the type parameters selected by *its* endability clause.
  --
  -- Two clauses are in play and must not be confused: `U_d.end`
  -- selects which of the nested ADT's arguments to explore, while `T_d.end`
  -- (consulted at the `.var` leaf above) says whether a parameter we land on is
  -- endable.
  --
  -- The constraint-entailment conjunct is what makes endability stable under
  -- unfolding a declaration: `Value.Endable` at an ADT node requires
  -- `AdtLftOk`, i.e. exactly that the *instantiated* declared constraints hold
  -- in the ambient context. Without it, a declaration could hold a field whose
  -- type is an ADT imposing constraints that the enclosing declaration never
  -- promises, and the field type of an endable ADT would not be endable. See
  -- `BorrowCheck/BC/Proofs/Counterexamples.lean`.
  --
  -- This is the entailment of `AdtLftForgettable` (`BC/Subtyping.lean`), but
  -- required *directly at the arguments the field is applied to*: unlike the
  -- subtyping rules, which may pick any variance-compatible `αs'`, a
  -- declaration must promise exactly what its own fields need.
  | .adt U αs τs =>
      ∃ U_d, D.HasTypeDecl U U_d ∧
      WfEndablesSel D Δ Γ T_d τs U_d.«end» ∧
      (∀ c ∈ U_d.lifetimeConstraints,
        LftLe Γ (U_d.lftArg αs c.shorter)
          (U_d.lftArg αs c.longer)) ∧
      /- The declaration-level image of `Value.Endable`'s own forgettability
         conjunct. `Forgettable-Adt` requires the forget-constrained type
         arguments of an ADT to be forgettable; endability of a *use* of `U`
         therefore requires it too, and instantiating this field type has to
         reproduce it (`WfEndable.substDecl`). Like the entailment above it is
         unguarded here — the guard belongs at the use site, while a declaration
         must promise exactly what its own fields need. -/
      ∀ C, U_d.forget = some C →
        ∀ j (hj : j < τs.length) (inside_j : Bool),
          C.vars[j]? = some (some inside_j) →
          Forgettable D Δ Γ ∅ inside_j τs[j]
  -- as in the reference, the constructor case delegates the declaration checks
  -- to the ADT case (inlined here, so that the recursion stays structural)
  | .cons U _ αs τs υs =>
      (∃ U_d, D.HasTypeDecl U U_d ∧
      WfEndablesSel D Δ Γ T_d τs U_d.«end» ∧
      (∀ c ∈ U_d.lifetimeConstraints,
        LftLe Γ (U_d.lftArg αs c.shorter)
          (U_d.lftArg αs c.longer)) ∧
      /- The declaration-level image of `Value.Endable`'s own forgettability
         conjunct. `Forgettable-Adt` requires the forget-constrained type
         arguments of an ADT to be forgettable; endability of a *use* of `U`
         therefore requires it too, and instantiating this field type has to
         reproduce it (`WfEndable.substDecl`). Like the entailment above it is
         unguarded here — the guard belongs at the use site, while a declaration
         must promise exactly what its own fields need. -/
      ∀ C, U_d.forget = some C →
        ∀ j (hj : j < τs.length) (inside_j : Bool),
          C.vars[j]? = some (some inside_j) →
          Forgettable D Δ Γ ∅ inside_j τs[j]) ∧
        WfEndables D Δ Γ T_d υs

def WfEndables (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (T_d : TypeDecl) :
    List Value → Prop
  | [] => True
  | τ :: τs => WfEndable D Δ Γ T_d τ ∧ WfEndables D Δ Γ T_d τs

/-- `wf_endable` for the type parameters selected by an endability clause.

    As for `Values.isMoveableSel`, the two lists are walked in lockstep and
    surplus type parameters impose no condition; `TypeDecl.Consistent` and
    `Value.WellFormed` rule that case out in the well-formed regime. -/
def WfEndablesSel (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (T_d : TypeDecl) :
    List Value → List Bool → Prop
  | [], _ => True
  | _ :: _, [] => True
  | τ :: τs, b :: bs =>
      (b = true → WfEndable D Δ Γ T_d τ) ∧ WfEndablesSel D Δ Γ T_d τs bs

end

/-- All the declared field types satisfy `wf_endable` under the declaration's own
    contexts. -/
def TypeDecl.WfLftConstraints (D : DeclCtx) (T_d : TypeDecl)
    (hconsistent : T_d.Consistent) : Prop :=
  ∀ C ∈ T_d.constructors, ∀ τ ∈ C.fields,
    WfEndable D T_d.tyVarCtx (T_d.lftCtx hconsistent) T_d τ

/-! ### Well-formed constructors -/

/-- The bare type-variable context of a declaration: only the type variables it
    binds, with no constraint. `Value.WellFormed` only ever looks at the names,
    so the moveability and forgettability clauses that `TypeDecl.tyVarCtx` adds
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
  T_d.WfForgettable D hconsistent ∧
  T_d.WfLftConstraints D hconsistent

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
  Block.typeVars f_d.body ⊆ f_d.typeVars.toFinset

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
attribute [docRule "SharedLoan-Regular"] WfVariance.shrLoanRegular
attribute [docRule "SharedLoan-Shared"] WfVariance.shrLoanShared
attribute [docRule "Box"] WfVariance.box
attribute [docRule "Adt"] WfVariance.adt
attribute [docRule "Cons"] WfVariance.cons
attribute [docRule "Bottom"] WfVariance.bot

end BorrowCheck.BC

end
