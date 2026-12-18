/-
  BorrowCheck.BC.TypeDeclWellFormed — Well-formedness of type declarations

  See `doc/BC/15-adt.typ`.
-/
module

public import BorrowCheck.BC.WellFormed
public import BorrowCheck.BC.Subtyping
public import BorrowCheck.BC.Moveable
public import BorrowCheck.BC.Copy
public import BorrowCheck.DocGen.Attr

@[expose] public section

namespace BorrowCheck.BC

/-- `T_d.lifetimes`: the set of lifetimes bound by a type declaration. -/
@[typst "dlifetimes" [true] false]
def TypeDecl.boundLifetimes (T_d : TypeDecl) : Finset Lifetime :=
  (T_d.lifetimes.map LftBinder.name).toFinset

/-- The set of type variables bound by a type declaration. -/
def TypeDecl.boundTypeVars (T_d : TypeDecl) : Finset String :=
  (T_d.typeVars.map TyVarBinder.name).toFinset

/-! ### The type-variable context induced by the clauses -/

/-- `Δ(T_d)`: the type-variable context of a declaration — its bound type
    variables, with the `Forget` constraints of its (mandatory) forget clause
    (`doc/BC/15-adt.typ`). -/
@[typst "dtyvarctx" [true] false]
def TypeDecl.tyVarCtx (T_d : TypeDecl) : TyVarCtx :=
  { names := { a | a ∈ T_d.boundTypeVars }
    constraints :=
      { c |
        ∃ i, ∃ _ : i < T_d.typeVars.length,
            T_d.varIsForget i = true ∧
            c = ⟨(T_d.typeVars[i]).name, .forget⟩ } }

/-- `Δ(T_d) ∪ {T_d.move}`: `Δ(T_d)` extended with the `Move` constraints of the
    move clause, if any. -/
@[typst "dtyvarctxmove" [true] false]
def TypeDecl.tyVarCtxMove (T_d : TypeDecl) : TyVarCtx :=
  { names := T_d.tyVarCtx.names
    constraints := T_d.tyVarCtx.constraints ∪
      { c |
        ∃ i, ∃ _ : i < T_d.typeVars.length, ∃ C, T_d.move = some C ∧
            C[i]? = some true ∧ c = ⟨(T_d.typeVars[i]).name, .move⟩ } }

/-- `Δ(T_d) ∪ {T_d.copy}`: `Δ(T_d)` extended with the `Copy` constraints of the
    copy clause, if any. -/
@[typst "dtyvarctxcopy" [true] false]
def TypeDecl.tyVarCtxCopy (T_d : TypeDecl) : TyVarCtx :=
  { names := T_d.tyVarCtx.names
    constraints := T_d.tyVarCtx.constraints ∪
      { c |
        ∃ i, ∃ _ : i < T_d.typeVars.length, ∃ C, T_d.copy = some C ∧
            C[i]? = some true ∧ c = ⟨(T_d.typeVars[i]).name, .copy⟩ } }

/-! ### Consistency -/

/-- The type variables that occur in a type. -/
def Ty.allTypeVars : Ty → Finset String
  | .lit _ => ∅
  | .var a => {a}
  | .mutBorrow _ τ_p τ_c => τ_p.allTypeVars ∪ τ_c.allTypeVars
  | .mutLoan _ τ => τ.allTypeVars
  | .shrBorrow _ τ => τ.allTypeVars
  | .shrLoan _ τ => τ.allTypeVars
  | .resBorrow _ τ_p _ τ_f => τ_p.allTypeVars ∪ τ_f.allTypeVars
  | .resLoan _ τ_p τ_c _ τ_f => τ_p.allTypeVars ∪ τ_c.allTypeVars ∪ τ_f.allTypeVars
  | .box τ => τ.allTypeVars
  | .tuple τs => τs.foldl (fun acc τ => acc ∪ τ.allTypeVars) ∅
  | .adt _ _ τs => τs.foldl (fun acc τ => acc ∪ τ.allTypeVars) ∅
  | .cons _ _ τs υs =>
      τs.foldl (fun acc τ => acc ∪ τ.allTypeVars) ∅ ∪
        υs.foldl (fun acc υ => acc ∪ υ.allTypeVars) ∅
  | .bot τ => τ.allTypeVars
  | .fnPtr _ _ τs τ => τs.foldl (fun acc τ => acc ∪ τ.allTypeVars) ∅ ∪ τ.allTypeVars
  | .symbolic _ _ => ∅
  | .ifThenElse _ τ₀ τ₁ => τ₀.allTypeVars ∪ τ₁.allTypeVars
  | .variants _ τs V =>
      τs.foldl (fun acc τ => acc ∪ τ.allTypeVars) ∅ ∪
        V.foldl (fun acc υs? => acc ∪ match _ : υs? with
          | none => ∅
          | some υs => υs.foldl (fun acc υ => acc ∪ υ.allTypeVars) ∅) ∅

/-- No empty lifetime occurs anywhere in a type. -/
def Ty.noEmptyLifetime : Ty → Prop
  | .lit _ => True
  | .var _ => True
  | .mutBorrow α τ_p τ_c =>
      α ≠ none ∧ τ_p.noEmptyLifetime ∧ τ_c.noEmptyLifetime
  | .mutLoan α τ => α ≠ none ∧ τ.noEmptyLifetime
  | .shrBorrow α τ => α ≠ none ∧ τ.noEmptyLifetime
  | .shrLoan α τ => α ≠ none ∧ τ.noEmptyLifetime
  | .resBorrow α τ_p β τ_f =>
      α ≠ none ∧ β ≠ none ∧ τ_p.noEmptyLifetime ∧ τ_f.noEmptyLifetime
  | .resLoan α τ_p τ_c β τ_f =>
      α ≠ none ∧ β ≠ none ∧ τ_p.noEmptyLifetime ∧
        τ_c.noEmptyLifetime ∧ τ_f.noEmptyLifetime
  | .box τ => τ.noEmptyLifetime
  | .tuple τs => ∀ τ ∈ τs, τ.noEmptyLifetime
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
  | .variants _ τs V =>
      (∀ τ ∈ τs, τ.noEmptyLifetime) ∧
        (∀ υs, some υs ∈ V → ∀ υ ∈ υs, υ.noEmptyLifetime)

/-- *Consistency*: every free lifetime and type variable referred to by the
    constructor fields is bound (`Ty.lifetimes` only collects free
    lifetimes, ignoring layout annotations), except that the fields of a
    constructor may also refer to its existential lifetimes, the existential
    lifetimes of every constructor are pairwise distinct and distinct from the
    bound lifetimes, no empty lifetime occurs in a field, the lifetime constraints only
    relate bound lifetimes, the binders are pairwise distinct, the move and copy
    clauses have the right length, the forgettability and callability clauses only
    name bound type variables, and no symbolic identifier occurs in a field. -/
def TypeDecl.Consistent (T_d : TypeDecl) : Prop :=
  -- every lifetime and type variable of a field is bound, by the declaration or,
  -- for a lifetime, as an existential lifetime of the constructor
  (∀ C ∈ T_d.constructors, ∀ τ ∈ C.types,
      τ.lifetimes ⊆ T_d.boundLifetimes ∪ C.exists.toFinset ∧
      τ.allTypeVars ⊆ T_d.boundTypeVars) ∧
  -- the existential lifetimes of every constructor are pairwise distinct and
  -- distinct from the lifetimes bound by the declaration
  (∀ C ∈ T_d.constructors,
      C.exists.Nodup ∧ ∀ γ ∈ C.exists, γ ∉ T_d.boundLifetimes) ∧
  -- no empty lifetime appears in a constructor field
  (∀ C ∈ T_d.constructors, ∀ τ ∈ C.types, τ.noEmptyLifetime) ∧
  -- the declared lifetime constraints only relate bound lifetimes
  (∀ c ∈ T_d.lifetimeConstraints,
      c.shorter ∈ T_d.boundLifetimes ∧ c.longer ∈ T_d.boundLifetimes) ∧
  -- the binders are pairwise distinct
  (T_d.lifetimes.map LftBinder.name).Nodup ∧
  (T_d.typeVars.map TyVarBinder.name).Nodup ∧
  -- the move and copy clauses have one entry per type parameter
  (∀ C, T_d.move = some C → C.length = T_d.typeVars.length) ∧
  (∀ C, T_d.copy = some C → C.length = T_d.typeVars.length) ∧
  -- the forgettability and callability clauses only name bound type variables
  (∀ a ∈ T_d.forget, a ∈ T_d.boundTypeVars) ∧
  (∀ a ∈ T_d.call, a ∈ T_d.boundTypeVars) ∧
  -- no symbolic identifiers are used in the type declaration
  (∀ C ∈ T_d.constructors, ∀ τ ∈ C.types, τ.symbolicIds = ∅)

/-! ### Well-formed constructors -/

/-- A declaration has *well-formed constructors* when every declared field of
    every constructor is well formed at the binders of the declaration, in
    `Δ(T_d)`:
    `∀ n < |T_d.constructors|, ∀ k < |T_d.C_n.fields|, 𝒟, Δ(T_d) ⊢ T_d.C_n.fields[k]`. -/
def TypeDecl.WellFormedCtors (D : DeclCtx) (T_d : TypeDecl) : Prop :=
  ∀ n (hn : n < T_d.constructors.length) k (hk : k < (T_d.ctor n).fields.length),
    Ty.WellFormed D T_d.tyVarCtx (T_d.ctor n).fields[k]

/-! ### Well-formed variance conditions -/

/-- `lft_variance(T_d, α?, q)`: the lifetime `α?`, appearing at polarity `q`,
    is empty, is not a lifetime parameter of `T_d` (it was introduced by opening
    the binder of a function pointer), or is a lifetime parameter
    `T_d.lifetimes[i] = α^variance` of `T_d` whose declared variance
    accommodates `q` (`doc/BC/15-adt.typ`). -/
@[typst "pwfvarlft" [true, true, true] false]
def LftVariance (T_d : TypeDecl) : Option Lifetime → Variance → Prop
  | none, _ => True
  | some α, q =>
      α ∉ T_d.boundLifetimes ∨
        ∃ i, ∃ _ : i < T_d.lifetimes.length, ∃ variance : Variance,
          T_d.lifetimes[i] = ⟨α, variance⟩ ∧ q ≤ variance

/-- `wf_variance(𝒟, p, T_d, τ)`: `τ` uses the binders of `T_d` consistently
    with their declared variance; `p` is the current polarity
    (`doc/BC/15-adt.typ`, § Well-formed variance conditions).

    Every premise about a lifetime is a `lft_variance(T_d, α?, q)` premise, where
    `q` is the variance of the *position* the lifetime occupies composed with the
    polarity, i.e. the variance at which `LftComp` compares it in the subtyping
    rules: `p` for the lifetime of a borrow, `reverse(p)` for the lifetime of a
    loan (the two are dual), and `compose(p, U_d.lifetimes[i].variance)` for the
    `i`-th lifetime argument of an ADT `Υ`. A binder declared with `variance`
    only ever yields `LftComp Γ variance`, which entails `LftComp Γ q` exactly
    when `q ≤ variance`. WfVariance-Var reads the same way. -/
@[rules "Well-formed variance rules", "WfVariance",
  typst "pwfvariance" [true, true, true, true]]
inductive WfVariance (D : DeclCtx) : Variance → TypeDecl → Ty → Prop where
  /-- WfVariance-Literal: literal types use no binder. -/
  | lit : ∀ {p T_d} {v : Ty} {τ_lit : Literal.Ty},
      v = .lit τ_lit → WfVariance D p T_d v
  /-- WfVariance-Var: the type variable `a` is the `i`-th type variable
      `a^variance` of `T_d`, whose declared variance accommodates the polarity. -/
  | var : ∀ {p T_d} {v : Ty} {a : String} {i : Nat} {variance : Variance},
      v = .var a →
      (hi : i < T_d.typeVars.length) →
      T_d.typeVars[i] = ⟨a, variance⟩ →
      p ≤ variance →
      WfVariance D p T_d v
  /-- WfVariance-Tuple: every component is checked at the current polarity. -/
  | tuple : ∀ {p T_d} {v : Ty} {τs : List Ty},
      v = .tuple τs →
      (∀ i (hi : i < τs.length), WfVariance D p T_d τs[i]) →
      WfVariance D p T_d v
  /-- WfVariance-MutBorrow: the promised type is checked at the reversed
      polarity, the current type at the current one. -/
  | mutBorrow : ∀ {p T_d} {v : Ty} {α : Option Lifetime}
      {τ_p τ_c : Ty},
      v = .mutBorrow α τ_p τ_c →
      LftVariance T_d α p →
      WfVariance D p.reverse T_d τ_p →
      WfVariance D p T_d τ_c →
      WfVariance D p T_d v
  /-- WfVariance-SharedBorrow -/
  | shrBorrow : ∀ {p T_d} {v : Ty} {α : Option Lifetime} {τ : Ty},
      v = .shrBorrow α τ →
      LftVariance T_d α p →
      WfVariance D p T_d τ →
      WfVariance D p T_d v
  /-- WfVariance-ReservedBorrow: the lifetime `α?` of the borrow is checked at
      the reversed polarity and the lifetime `β?` of the future borrow at the
      current one; the future type is checked at the reversed polarity. -/
  | resBorrow : ∀ {p T_d} {v : Ty} {α β : Option Lifetime}
      {τ_p τ_f : Ty},
      v = .resBorrow α τ_p β τ_f →
      LftVariance T_d α p.reverse →
      LftVariance T_d β p →
      WfVariance D p T_d τ_p →
      WfVariance D p.reverse T_d τ_f →
      WfVariance D p T_d v
  /-- WfVariance-MutLoan: the lifetime of a loan is checked at the reversed
      polarity. -/
  | mutLoan : ∀ {p T_d} {v : Ty} {α : Option Lifetime} {τ : Ty},
      v = .mutLoan α τ →
      LftVariance T_d α p.reverse →
      WfVariance D p T_d τ →
      WfVariance D p T_d v
  /-- WfVariance-SharedLoan: the lifetime of a loan is checked at the reversed
      polarity. -/
  | shrLoan : ∀ {p T_d} {v : Ty} {α : Option Lifetime} {τ : Ty},
      v = .shrLoan α τ →
      LftVariance T_d α p.reverse →
      WfVariance D p T_d τ →
      WfVariance D p T_d v
  /-- WfVariance-ReservedLoan: dual of WfVariance-ReservedBorrow for the
      lifetimes; the promised type is checked at the reversed polarity. -/
  | resLoan : ∀ {p T_d} {v : Ty} {α β : Option Lifetime}
      {τ_p τ_c τ_f : Ty},
      v = .resLoan α τ_p τ_c β τ_f →
      LftVariance T_d α p →
      LftVariance T_d β p.reverse →
      WfVariance D p.reverse T_d τ_p →
      WfVariance D p T_d τ_c →
      WfVariance D p T_d τ_f →
      WfVariance D p T_d v
  /-- WfVariance-Box -/
  | box : ∀ {p T_d} {v τ : Ty},
      v = .box τ →
      WfVariance D p T_d τ →
      WfVariance D p T_d v
  /-- WfVariance-Adt: the `i`-th lifetime argument and the `j`-th type argument
      are checked at the polarity composed with the declared variance of the
      corresponding binder of `U_d`. -/
  | adt : ∀ {p T_d} {v : Ty} {Υ : String} {U_d : TypeDecl}
      {αs : List (Option Lifetime)} {τs : List Ty},
      v = .adt Υ (αs.map LftVar.ofOpt) τs →
      D.HasTypeDecl Υ U_d →
      (hlenα : U_d.lifetimes.length = αs.length) →
      (hlenτ : U_d.typeVars.length = τs.length) →
      (∀ i (hi : i < αs.length),
        LftVariance T_d αs[i] (p.compose (U_d.lftVariance i))) →
      (∀ j (hj : j < τs.length),
        WfVariance D (p.compose (U_d.tyVarVariance j)) T_d τs[j]) →
      WfVariance D p T_d v
  /-- WfVariance-Cons: every field is checked at the current polarity. -/
  | cons : ∀ {p T_d} {v : Ty} {Υ : String} {n : Nat}
      {τs υs : List Ty},
      v = .cons Υ n τs υs →
      (∀ k (hk : k < υs.length), WfVariance D p T_d υs[k]) →
      WfVariance D p T_d v
  /-- WfVariance-FnPtr: the binder is opened with fresh lifetimes; the inputs are
      checked at the reversed polarity, the output at the current one. In every
      constraint `γ? ≤ γ'?` the longer lifetime is checked at the current
      polarity and the shorter one at the reversed polarity: the supertype of a
      function pointer may only strengthen its constraints (Subtype-FnPtr).
      The constraints `γ? ≤ γ'?` of `open(βs, C)` range over optional free
      lifetimes (`doc/BC/01-grammar.typ`, ⚠ Convention): `open(βs, C)` is the
      coercion (`LftOptConstraint.toVar`) of such constraints `C_o`, over which
      the rule ranges instead (coercion artefact `open(βs, C) = ↑C_o`); the rule
      does not apply when `open` leaves a bound lifetime. -/
  | fnPtr : ∀ {p T_d} {v : Ty} {n : Nat} {C : List LftVarConstraint}
      {C_o : List LftOptConstraint}
      {τs : List Ty} {τ : Ty} {βs : List Lifetime},
      v = .fnPtr n C τs τ →
      Fresh n βs (T_d.boundLifetimes ∪ (Ty.fnPtr n C τs τ).lifetimes) →
      (∀ k (hk : k < τs.length),
        WfVariance D p.reverse T_d (τs[k].open (βs.map some))) →
      WfVariance D p T_d (τ.open (βs.map some)) →
      LftVarConstraint.open (βs.map some) 0 C = C_o.map LftOptConstraint.toVar →
      (∀ c ∈ C_o,
        LftVariance T_d c.shorter p.reverse ∧ LftVariance T_d c.longer p) →
      WfVariance D p T_d v
  /-- WfVariance-Bottom -/
  | bot : ∀ {p T_d} {v τ : Ty},
      v = .bot τ → WfVariance D p T_d v

/-- A declaration has *well-formed variance conditions* when, for every
    constructor `T_d.C_n`, `wf_variance(𝒟, +, T_d, T.C_n⟨as⟩(τs))`, where `as`
    are the type variables of `T_d` and `τs` the declared types of the fields of
    `T_d.C_n`. -/
def TypeDecl.WfVarianceCond (D : DeclCtx) (T_d : TypeDecl) : Prop :=
  ∀ n < T_d.constructors.length,
    WfVariance D .covariant T_d
      (.cons T_d.name n (T_d.typeVars.map (fun a => .var a.name)) (T_d.ctor n).types)

/-! ### Well-formed moveability, copyability and forgettability conditions -/

/-- *Well-formed moveability conditions*: if the declaration has a move clause,
    every declared field of every constructor is moveable under the clause. -/
def TypeDecl.WfMoveable (D : DeclCtx) (T_d : TypeDecl) : Prop :=
  ∀ C, T_d.move = some C →
    ∀ n (hn : n < T_d.constructors.length) k (hk : k < (T_d.ctor n).fields.length),
      Ty.Moveable D T_d.tyVarCtxMove (T_d.ctor n).fields[k]

/-- *Well-formed copyability conditions*: if the declaration has a copy clause,
    no constructor has existential lifetimes and every declared field of every
    constructor is copyable under the clause. -/
def TypeDecl.WfCopyable (D : DeclCtx) (T_d : TypeDecl) : Prop :=
  ∀ C, T_d.copy = some C →
    ∀ n (hn : n < T_d.constructors.length),
      T_d.ctorExists n = [] ∧
      ∀ k (hk : k < (T_d.ctor n).fields.length),
        Copyable D T_d.tyVarCtxCopy (T_d.ctor n).fields[k]

/-- `Γ := T_d.lifetimes ∪ T_d.lifetimeConstraints`: the lifetime context of a
    consistent declaration, with its bound lifetimes live, together with its
    declared lifetime constraints (`doc/BC/15-adt.typ`, § Well-formed
    forgettability conditions). The consistency of the declaration
    (`TypeDecl.Consistent`: its constraints only relate bound lifetimes) ensures
    that the lifetimes of every constraint of the context are live (`LftCtx`). -/
def TypeDecl.lftCtx (T_d : TypeDecl) (hconsistent : T_d.Consistent) : LftCtx :=
  { live := T_d.boundLifetimes
    frozen := ∅
    constraints := T_d.lifetimeConstraints.toFinset
    frozenLive := by grind
    liveValid := by grind [TypeDecl.Consistent] }

/-- `Γ_n := T_d.lifetimes ∪ T_d.C_n.exists ∪ T_d.lifetimeConstraints`: the lifetime
    context of the `n`-th constructor of a consistent declaration, in which the
    bound lifetimes and the existential lifetimes of `T_d.C_n` are live, together
    with the declared lifetime constraints (`doc/BC/15-adt.typ`, § Well-formed
    forgettability conditions). -/
def TypeDecl.ctorLftCtx (T_d : TypeDecl) (n : Nat)
    (hconsistent : T_d.Consistent) : LftCtx :=
  { live := T_d.boundLifetimes ∪ (T_d.ctorExists n).toFinset
    frozen := ∅
    constraints := T_d.lifetimeConstraints.toFinset
    frozenLive := by grind
    liveValid := by
      intro c hc
      have h := (T_d.lftCtx hconsistent).liveValid c hc
      exact ⟨Finset.mem_union_left _ h.1, Finset.mem_union_left _ h.2⟩ }

/-- *Well-formed forgettability conditions*: every declared field of every
    constructor `T_d.C_n` is forgettable outside an indirection, under the
    mandatory forget constraints, in the context `Γ_n` (`TypeDecl.ctorLftCtx`)
    where the existential lifetimes of `T_d.C_n` are live. -/
def TypeDecl.WfForgettable (D : DeclCtx) (T_d : TypeDecl)
    (hconsistent : T_d.Consistent) : Prop :=
  ∀ n (hn : n < T_d.constructors.length) k (hk : k < (T_d.ctor n).fields.length),
    Forgettable D T_d.tyVarCtx (T_d.ctorLftCtx n hconsistent) ∅ false
      (T_d.ctor n).fields[k]

/-! ### Well-formed callability conditions -/

/-- `type_vars(τ)`: the type variables that occur in a type, *ignoring layout
    annotations*: the type of a `⊥` and the type arguments of a constructor
    application or of a set of variants. Unlike `Ty.allTypeVars`, which collects every occurrence.
    See `doc/BC/15-adt.typ` (§ Well-formed callability conditions). -/
@[typst "ptyvars" [true] false]
def Ty.typeVars : Ty → Finset String
  | .lit _ => ∅
  | .var a => {a}
  | .mutBorrow _ τ_p τ_c => τ_p.typeVars ∪ τ_c.typeVars
  | .mutLoan _ τ => τ.typeVars
  | .shrBorrow _ τ => τ.typeVars
  | .shrLoan _ τ => τ.typeVars
  | .resBorrow _ τ_p _ τ_f => τ_p.typeVars ∪ τ_f.typeVars
  | .resLoan _ τ_p τ_c _ τ_f => τ_p.typeVars ∪ τ_c.typeVars ∪ τ_f.typeVars
  | .box τ => τ.typeVars
  | .tuple τs => τs.foldl (fun acc τ => acc ∪ τ.typeVars) ∅
  | .adt _ _ τs => τs.foldl (fun acc τ => acc ∪ τ.typeVars) ∅
  | .cons _ _ _ υs => υs.foldl (fun acc υ => acc ∪ υ.typeVars) ∅
  | .bot _ => ∅
  | .fnPtr _ _ τs τ => τs.foldl (fun acc τ => acc ∪ τ.typeVars) ∅ ∪ τ.typeVars
  | .symbolic _ _ => ∅
  | .ifThenElse _ τ₀ τ₁ => τ₀.typeVars ∪ τ₁.typeVars
  | .variants _ _ V =>
      V.foldl (fun acc υs? => acc ∪ match _ : υs? with
        | none => ∅
        | some υs => υs.foldl (fun acc υ => acc ∪ υ.typeVars) ∅) ∅

/-- `fn_vars(𝒟, τ) = A`: `A` is the set of the type variables that occur in `τ`
    at a position that `τ` compares in the `fnptr` mode: inside a
    function-pointer type, or inside an ADT argument at a `Call` parameter
    (`doc/BC/15-adt.typ`, § Well-formed callability conditions).

    The reference defines `fn_vars` by equations; it is mechanized as the graph
    of the function, with one constructor per equation, in the order of the
    reference (one per member of a chain of equations `= ∅`), so that its
    lifetime metavariables range over optional *free* lifetimes
    (`doc/BC/01-grammar.typ`, ⚠ Convention) and the ADT equation only applies to
    a declared ADT. An indexed union `⋃_i fn_vars(𝒟, τ_i)` is mechanized with a
    list `As` of sets, one per operand (`As.length = τs.length`). -/
@[rules "Type variables compared in the fnptr mode", "FnVars",
  typst "jfnvars" [true, true, true] false]
inductive Ty.FnVars (D : DeclCtx) : Ty → Set String → Prop where
  /-- FnVars-Literal: `fn_vars(𝒟, τ_lit) = ∅` -/
  | lit : ∀ {v : Ty} {A : Set String} {τ_lit : Literal.Ty},
      v = .lit τ_lit →
      A = ∅ →
      FnVars D v A
  /-- FnVars-Var: `fn_vars(𝒟, a) = ∅` -/
  | var : ∀ {v : Ty} {A : Set String} {a : String},
      v = .var a →
      A = ∅ →
      FnVars D v A
  /-- FnVars-Bottom: `fn_vars(𝒟, ⊥τ) = ∅` -/
  | bot : ∀ {v : Ty} {A : Set String} {τ : Ty},
      v = .bot τ →
      A = ∅ →
      FnVars D v A
  /-- FnVars-Symbolic: `fn_vars(𝒟, symb(s, τ_lit)) = ∅` -/
  | symbolic : ∀ {v : Ty} {A : Set String} {s : SymbolicId} {τ_lit : Literal.Ty},
      v = .symbolic s τ_lit →
      A = ∅ →
      FnVars D v A
  /-- FnVars-Tuple: `fn_vars(𝒟, (τs)) = ⋃_i fn_vars(𝒟, τ_i)` -/
  | tuple : ∀ {v : Ty} {A : Set String} {τs : List Ty} {As : List (Set String)},
      v = .tuple τs →
      (hlen : As.length = τs.length) →
      (∀ i (hi : i < τs.length), FnVars D τs[i] As[i]) →
      A = ⋃ i : Fin As.length, As[i] →
      FnVars D v A
  /-- FnVars-Box: `fn_vars(𝒟, box τ) = fn_vars(𝒟, τ)` -/
  | box : ∀ {v : Ty} {A : Set String} {τ : Ty},
      v = .box τ →
      FnVars D τ A →
      FnVars D v A
  /-- FnVars-MutBorrow: `fn_vars(𝒟, &α? mut (τ_p | τ_c)) = fn_vars(𝒟, τ_p) ∪ fn_vars(𝒟, τ_c)` -/
  | mutBorrow : ∀ {v : Ty} {A A_p A_c : Set String} {α : Option Lifetime}
      {τ_p τ_c : Ty},
      v = .mutBorrow α τ_p τ_c →
      FnVars D τ_p A_p →
      FnVars D τ_c A_c →
      A = A_p ∪ A_c →
      FnVars D v A
  /-- FnVars-SharedBorrow: `fn_vars(𝒟, &α? τ) = fn_vars(𝒟, τ)` -/
  | shrBorrow : ∀ {v : Ty} {A : Set String} {α : Option Lifetime} {τ : Ty},
      v = .shrBorrow α τ →
      FnVars D τ A →
      FnVars D v A
  /-- FnVars-ReservedBorrow:
      `fn_vars(𝒟, &α? res (τ_p | β? τ_f)) = fn_vars(𝒟, τ_p) ∪ fn_vars(𝒟, τ_f)` -/
  | resBorrow : ∀ {v : Ty} {A A_p A_f : Set String} {α β : Option Lifetime}
      {τ_p τ_f : Ty},
      v = .resBorrow α τ_p β τ_f →
      FnVars D τ_p A_p →
      FnVars D τ_f A_f →
      A = A_p ∪ A_f →
      FnVars D v A
  /-- FnVars-MutLoan: `fn_vars(𝒟, mut_loan α? τ) = fn_vars(𝒟, τ)` -/
  | mutLoan : ∀ {v : Ty} {A : Set String} {α : Option Lifetime} {τ : Ty},
      v = .mutLoan α τ →
      FnVars D τ A →
      FnVars D v A
  /-- FnVars-SharedLoan: `fn_vars(𝒟, shr_loan α? τ) = fn_vars(𝒟, τ)` -/
  | shrLoan : ∀ {v : Ty} {A : Set String} {α : Option Lifetime} {τ : Ty},
      v = .shrLoan α τ →
      FnVars D τ A →
      FnVars D v A
  /-- FnVars-ReservedLoan: `fn_vars(𝒟, res_loan α? (τ_p | τ_c | β? τ_f))
      = fn_vars(𝒟, τ_p) ∪ fn_vars(𝒟, τ_c) ∪ fn_vars(𝒟, τ_f)` -/
  | resLoan : ∀ {v : Ty} {A A_p A_c A_f : Set String} {α β : Option Lifetime}
      {τ_p τ_c τ_f : Ty},
      v = .resLoan α τ_p τ_c β τ_f →
      FnVars D τ_p A_p →
      FnVars D τ_c A_c →
      FnVars D τ_f A_f →
      A = A_p ∪ A_c ∪ A_f →
      FnVars D v A
  /-- FnVars-IfThenElse: `fn_vars(𝒟, ite(s, τ₀, τ₁)) = fn_vars(𝒟, τ₀) ∪ fn_vars(𝒟, τ₁)` -/
  | ifThenElse : ∀ {v : Ty} {A A₀ A₁ : Set String} {s : SymbolicId} {τ₀ τ₁ : Ty},
      v = .ifThenElse s τ₀ τ₁ →
      FnVars D τ₀ A₀ →
      FnVars D τ₁ A₁ →
      A = A₀ ∪ A₁ →
      FnVars D v A
  /-- FnVars-Adt: `fn_vars(𝒟, T⟨αs, τs⟩) = ⋃_j (if T_d.call[j] then type_vars(τ_j)
      else fn_vars(𝒟, τ_j))` where `𝒟[T] = T_d`. The `j`-th set `As[j]` of the
      union is given by two premises, one for each branch of the `if` (`then`
      first): Lean rejects the occurrence of `FnVars` nested in an `ite`. -/
  | adt : ∀ {v : Ty} {A : Set String} {T : String} {T_d : TypeDecl}
      {αs : List (Option Lifetime)} {τs : List Ty} {As : List (Set String)},
      v = .adt T (αs.map LftVar.ofOpt) τs →
      D.HasTypeDecl T T_d →
      (hlen : As.length = τs.length) →
      (∀ j (hj : j < τs.length), T_d.varIsCall j = true →
        As[j] = (τs[j].typeVars : Set String)) →
      (∀ j (hj : j < τs.length), ¬ T_d.varIsCall j = true →
        FnVars D τs[j] As[j]) →
      A = ⋃ j : Fin As.length, As[j] →
      FnVars D v A
  /-- FnVars-Cons: `fn_vars(𝒟, T.C_n⟨τs⟩(υs)) = ⋃_k fn_vars(𝒟, υ_k)` -/
  | cons : ∀ {v : Ty} {A : Set String} {T : String} {n : Nat} {τs υs : List Ty}
      {As : List (Set String)},
      v = .cons T n τs υs →
      (hlen : As.length = υs.length) →
      (∀ k (hk : k < υs.length), FnVars D υs[k] As[k]) →
      A = ⋃ k : Fin As.length, As[k] →
      FnVars D v A
  /-- FnVars-FnPtr: `fn_vars(𝒟, fnptr(n, C, τs, τ)) = type_vars(fnptr(n, C, τs, τ))` -/
  | fnPtr : ∀ {v : Ty} {A : Set String} {n : Nat} {C : List LftVarConstraint}
      {τs : List Ty} {τ : Ty},
      v = .fnPtr n C τs τ →
      A = ((Ty.fnPtr n C τs τ).typeVars : Set String) →
      FnVars D v A
  /-- FnVars-Variants: `fn_vars(𝒟, T⟨τs⟩.V) = ⋃_(n, υs | V(n) = some υs) ⋃_k fn_vars(𝒟, υ_k)`.
      The sets of the inner union of the constructor `n` are given by the
      partial function `As`, defined on the constructors of the set (as for
      `FnVars-Cons`, with a length premise); the bound `hk'` is Lean-only: it
      follows from the length premise. -/
  | variants : ∀ {v : Ty} {A : Set String} {T : String} {τs : List Ty}
      {V : List (Option (List Ty))}
      {As : (n : Nat) → (υs : List Ty) → Variants.lookup V n = some υs → List (Set String)},
      v = .variants T τs V →
      (∀ n υs (h : Variants.lookup V n = some υs), (As n υs h).length = υs.length) →
      (∀ n υs (h : Variants.lookup V n = some υs) k (hk : k < υs.length)
        (hk' : k < (As n υs h).length), FnVars D υs[k] (As n υs h)[k]) →
      A = ⋃ n, ⋃ υs, ⋃ (h : Variants.lookup V n = some υs),
        ⋃ k : Fin (As n υs h).length, (As n υs h)[k] →
      FnVars D v A

/-- *Well-formed callability conditions*: every type variable of a declared field
    compared in the `fnptr` mode is marked `Call`:
    `∀ n < |T_d.constructors|, ∀ k < |T_d.C_n.fields|,
      fn_vars(𝒟, T_d.C_n.fields[k]) ⊆ {T_d.typeVars[j] | j < |T_d.typeVars| ∧ T_d.call[j]}`
    (`doc/BC/15-adt.typ`). As `fn_vars` is mechanized as a relation
    (`Ty.FnVars`), `fn_vars(𝒟, τ) ⊆ S` reads `∀ A, fn_vars(𝒟, τ) = A → A ⊆ S`:
    the relation is functional, and it has no derivation exactly on the types
    outside the domain of the reference equations (an undeclared ADT, a borrow
    or a loan carrying a bound lifetime), which the other conditions (well-formed
    constructors) exclude. -/
def TypeDecl.WfCall (D : DeclCtx) (T_d : TypeDecl) : Prop :=
  ∀ n (hn : n < T_d.constructors.length) k (hk : k < (T_d.ctor n).fields.length),
    ∀ A, Ty.FnVars D (T_d.ctor n).fields[k] A →
      A ⊆ { a | ∃ j, ∃ _ : j < T_d.typeVars.length,
          (T_d.typeVars[j]).name = a ∧ T_d.varIsCall j = true }

/-! ### Well-formed existential lifetimes -/

/-- `restricted_lfts(τ)`: the free lifetimes of `τ` that occur in a function
    pointer, in a lifetime or type argument of an ADT, in the promised type of a
    mutable borrow, or in the promised or future type of a reserved borrow or
    reserved loan, layout annotations excluded (`doc/BC/15-adt.typ`, § Well-formed
    existential lifetimes).

    The equations of the reference cover every type (their lifetimes range over
    `ℓ^?`, free or bound, and are only read through `lifetimes(·)`, which keeps the
    free ones), so it is mechanized as a function, one clause per type former;
    the unions over the components are folds over the lists. -/
@[typst "prestrictedlfts" [true] false]
def Ty.restrictedLfts : Ty → Finset Lifetime
  | .lit _ => ∅
  | .var _ => ∅
  | .bot _ => ∅
  | .symbolic _ _ => ∅
  | .tuple τs => τs.foldl (fun acc τ => acc ∪ τ.restrictedLfts) ∅
  | .box τ => τ.restrictedLfts
  | .shrBorrow _ τ => τ.restrictedLfts
  | .mutLoan _ τ => τ.restrictedLfts
  | .shrLoan _ τ => τ.restrictedLfts
  | .mutBorrow _ τ_p τ_c => τ_p.lifetimes ∪ τ_c.restrictedLfts
  | .resBorrow _ τ_p _ τ_f => τ_p.lifetimes ∪ τ_f.lifetimes
  | .resLoan _ τ_p τ_c _ τ_f => τ_p.lifetimes ∪ τ_c.restrictedLfts ∪ τ_f.lifetimes
  | .ifThenElse _ τ₀ τ₁ => τ₀.restrictedLfts ∪ τ₁.restrictedLfts
  | .adt _ ℓs τs =>
      ℓs.foldl (fun acc ℓ => acc ∪ LftVar.freeLifetimes ℓ) ∅ ∪
        τs.foldl (fun acc τ => acc ∪ τ.lifetimes) ∅
  | .cons _ _ _ υs => υs.foldl (fun acc υ => acc ∪ υ.restrictedLfts) ∅
  | .fnPtr n C τs τ => (Ty.fnPtr n C τs τ).lifetimes
  /- As for a constructor application. -/
  | .variants _ _ V =>
      V.foldl (fun acc υs? => acc ∪ match _ : υs? with
        | none => ∅
        | some υs => υs.foldl (fun acc υ => acc ∪ υ.restrictedLfts) ∅) ∅

/-- *Well-formed existential lifetimes*: no existential lifetime of a constructor
    occurs at a restricted position in its fields:
    `∀ n k. {T_d.C_n.exists} ∩ restricted_lfts(T_d.C_n.fields[k]) = ∅`.
    See `doc/BC/15-adt.typ`. -/
def TypeDecl.WfExists (T_d : TypeDecl) : Prop :=
  ∀ n (hn : n < T_d.constructors.length) k (hk : k < (T_d.ctor n).fields.length),
    (T_d.ctorExists n).toFinset ∩ Ty.restrictedLfts (T_d.ctor n).fields[k] = ∅

/-! ### Well-formed type declaration -/

/-- A type declaration is *well formed* when it satisfies all the conditions
    above, in the order of the reference: consistency, well-formed constructors,
    well-formed variance, moveability, copyability, forgettability and
    callability conditions, and well-formed existential lifetimes. The
    forgettability conditions are stated in the
    lifetime context of the declaration, which needs its consistency
    (`TypeDecl.lftCtx`): the consistency is bound as `hconsistent`. -/
@[typst "pwfdecl" [true, true] false]
def TypeDecl.WellFormed (D : DeclCtx) (T_d : TypeDecl) : Prop :=
  ∃ hconsistent : T_d.Consistent,
    T_d.WellFormedCtors D ∧
    T_d.WfVarianceCond D ∧
    T_d.WfMoveable D ∧
    T_d.WfCopyable D ∧
    T_d.WfForgettable D hconsistent ∧
    T_d.WfCall D ∧
    T_d.WfExists

/-! ### DocGen annotations -/
attribute [docRule "Literal"] WfVariance.lit
attribute [docRule "Var"] WfVariance.var
attribute [docRule "Tuple"] WfVariance.tuple
attribute [docRule "MutBorrow"] WfVariance.mutBorrow
attribute [docRule "SharedBorrow"] WfVariance.shrBorrow
attribute [docRule "ReservedBorrow"] WfVariance.resBorrow
attribute [docRule "MutLoan"] WfVariance.mutLoan
attribute [docRule "SharedLoan"] WfVariance.shrLoan
attribute [docRule "ReservedLoan"] WfVariance.resLoan
attribute [docRule "Box"] WfVariance.box
attribute [docRule "Adt"] WfVariance.adt
attribute [docRule "Cons"] WfVariance.cons
attribute [docRule "FnPtr"] WfVariance.fnPtr
attribute [docRule "Bottom"] WfVariance.bot
attribute [docRule "Literal"] Ty.FnVars.lit
attribute [docRule "Var"] Ty.FnVars.var
attribute [docRule "Bottom"] Ty.FnVars.bot
attribute [docRule "Symbolic"] Ty.FnVars.symbolic
attribute [docRule "Tuple"] Ty.FnVars.tuple
attribute [docRule "Box"] Ty.FnVars.box
attribute [docRule "MutBorrow"] Ty.FnVars.mutBorrow
attribute [docRule "SharedBorrow"] Ty.FnVars.shrBorrow
attribute [docRule "ReservedBorrow"] Ty.FnVars.resBorrow
attribute [docRule "MutLoan"] Ty.FnVars.mutLoan
attribute [docRule "SharedLoan"] Ty.FnVars.shrLoan
attribute [docRule "ReservedLoan"] Ty.FnVars.resLoan
attribute [docRule "IfThenElse"] Ty.FnVars.ifThenElse
attribute [docRule "Adt"] Ty.FnVars.adt
attribute [docRule "Cons"] Ty.FnVars.cons
attribute [docRule "FnPtr"] Ty.FnVars.fnPtr
attribute [docRule "Variants"] Ty.FnVars.variants

end BorrowCheck.BC

end
