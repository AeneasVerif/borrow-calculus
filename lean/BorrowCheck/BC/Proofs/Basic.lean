/-
  BorrowCheck.BC.Proofs.Basic — Proof-only definitions and theorems moved out of the definition layer
-/
module

public import BorrowCheck.BC.FunDeclWellFormed
public import BorrowCheck.BC.StrongReorganization
public import BorrowCheck.BC.Proofs.Legacy
public import BorrowCheck.BC.Proofs.WfVarianceLegacy
public import BorrowCheck.BC.Proofs.EndLifetimesLegacy
public import BorrowCheck.BC.Proofs.ReorgLegacy
public import BorrowCheck.BC.Proofs.StrongEndLegacy

@[expose] public section

namespace BorrowCheck.BC

/-! ### Finite sets of lifetime constraints

Moved unchanged from the definition layer (`BC/Lifetime.lean`), where no
definition uses them anymore. -/

/-- Constraints whose lifetimes lie in a finite support form a finite set. -/
theorem LftConstraint.finite_of_endpoints (lifetimes : Finset Lifetime)
    (constraints : Set LftConstraint)
    (hvalid : ∀ c ∈ constraints,
      c.shorter ∈ lifetimes ∧ c.longer ∈ lifetimes) : constraints.Finite := by
  apply ((lifetimes.product lifetimes).image
    (fun (α, β) => (⟨α, β⟩ : LftConstraint))).finite_toSet.subset
  intro c hc
  exact (LftConstraint.mem_endpointPairs lifetimes lifetimes c).mpr (hvalid c hc)

/-- Convert supported declaration constraints exactly, without filtering away
    any stored constraint. The certificate on the lifetimes of the constraints
    supplies finiteness. -/
noncomputable def LftConstraint.toFinset (lifetimes : Finset Lifetime)
    (constraints : Set LftConstraint)
    (hvalid : ∀ c ∈ constraints,
      c.shorter ∈ lifetimes ∧ c.longer ∈ lifetimes := by grind) :
    Finset LftConstraint :=
  (LftConstraint.finite_of_endpoints lifetimes constraints hvalid).toFinset

@[grind =]
theorem LftConstraint.mem_toFinset (lifetimes : Finset Lifetime)
    (constraints : Set LftConstraint)
    (hvalid : ∀ c ∈ constraints,
      c.shorter ∈ lifetimes ∧ c.longer ∈ lifetimes) (c : LftConstraint) :
    c ∈ LftConstraint.toFinset lifetimes constraints hvalid ↔ c ∈ constraints :=
  Set.Finite.mem_toFinset _

/-! ### Former instantiation of the binders of a declaration

Moved unchanged from the definition layer (`BC/Substitution.lean`), where the
instantiation is now the substitution `TypeDecl.substParams` /
`FunDecl.substParams` (`Subst`). For every `τ`,
`Value.subst (T_d.substParams αs τs) τ = Value.substDecl T_d (αs.map LftVar.ofOpt) τs τ`
(bridge lemma, to be proved by the proof migration). -/

/-! ### Instantiating the binders of a declaration

The reference writes `σ = {T_d.lifetimes[i] ↦ α?_i, T_d.typeVars[j] ↦ τ_j}` and
applies `σ` to the *declared* type of a constructor field. We model `σ` by the
declaration together with the actual arguments. -/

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
  lifetimeConstraints := []

instance : Inhabited TypeDecl := ⟨TypeDecl.default⟩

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

/-- `σ(α)`: the actual lifetime argument substituted for a lifetime bound by
    `f_d`. A lifetime that `f_d` does not bind is mapped to `∅`; `FunDecl.WellFormed`
    rules that case out for the input, output and local types. -/
@[typst "lsubstfun" [true, true, true] false]
def FunDecl.lftSubst (f_d : FunDecl) (αs : List Lifetime)
    (α : Lifetime) : Option Lifetime :=
  match f_d.lifetimes.findIdx? (fun β => β = α) with
  | some i => αs[i]?
  | none => none

/-! ### The substitution `σ` of a declaration, read on a lifetime or a type
variable (bridge with the former `TypeDecl.lftArg`, `TypeDecl.tyArg`,
`FunDecl.lftSubst`) -/

theorem TypeDecl.substParams_lft (T_d : TypeDecl) (αs : List (Option Lifetime))
    (τs : List Value) (α : Lifetime) :
    (T_d.substParams αs τs).lft α = T_d.lftArg αs α := by
  simp only [TypeDecl.substParams, Subst.ofParams, TypeDecl.lftArg, List.findIdx?_map,
    Function.comp_def]
  cases T_d.lifetimes.findIdx? (fun b => decide (b.name = α)) with
  | none => rfl
  | some i => rfl

/-- `AdtLftForgettable`, with the instantiation of the lifetime parameters read through
    `TypeDecl.lftArg`. -/
theorem AdtLftForgettable.iff {D : DeclCtx} {Γ : LftCtx} {T : String}
    {αs : List (Option Lifetime)} :
    AdtLftForgettable D Γ T αs ↔ ∃ T_d : TypeDecl, D.HasTypeDecl T T_d ∧
      ∀ c ∈ T_d.lifetimeConstraints,
        LftLe Γ (T_d.lftArg αs c.shorter) (T_d.lftArg αs c.longer) := by
  simp only [AdtLftForgettable, TypeDecl.substParams_lft]

theorem TypeDecl.substParams_ty (T_d : TypeDecl) (αs : List (Option Lifetime))
    (τs : List Value) (a : String) :
    (T_d.substParams αs τs).ty a = (T_d.tyArg τs a).getD (.var a) := by
  simp only [TypeDecl.substParams, Subst.ofParams, TypeDecl.tyArg, List.findIdx?_map,
    Function.comp_def]
  cases T_d.typeVars.findIdx? (fun b => decide (b.name = a)) with
  | none => rfl
  | some j => rfl

theorem FunDecl.substParams_lft (f_d : FunDecl) (αs : List Lifetime) (τs : List Value)
    (α : Lifetime) :
    (f_d.substParams (αs.map some) τs).lft α = f_d.lftSubst αs α := by
  simp only [FunDecl.substParams, Subst.ofParams, FunDecl.lftSubst]
  cases f_d.lifetimes.findIdx? (fun β => decide (β = α)) with
  | none => rfl
  | some i =>
      simp only [List.getElem?_map]
      cases αs[i]? with
      | none => rfl
      | some a => rfl

/-- The static lifetime -/
def Lifetime.static : Lifetime := ⟨ "static" ⟩

/-- Derived Lft-Le-Dead, not a primitive rule. -/
@[grind →]
theorem LftDead.leDead {Γ : LftCtx} {α β : Option Lifetime}
    (hdead : LftDead Γ α) (hle : LftLe Γ β α) : LftDead Γ β := by
  induction hle with
  | refl heq => exact heq ▸ hdead
  | assum hc =>
      cases hdead with
      | mem hα hn =>
          cases hα
          exact False.elim (hn (Γ.liveValid _ hc).2)
      | empty hα => cases hα
  | trans h₁ h₂ ih₁ ih₂ => exact ih₁ (ih₂ hdead)
  | deadLe hd => exact hd

@[rules_ext LftLe "Lft" 3, docRule "Eq"]
theorem lftEqRule
    {Γ : LftCtx} {α β : Option Lifetime}
    (hleft : LftLe Γ α β)
    (hright : LftLe Γ β α) :
    LftEq Γ α β :=
  ⟨hleft, hright⟩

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

/-- Is this value a bottom? -/
def Value.isBot : Value → Bool
  | .bot _ => true
  | _ => false

abbrev Values.WellFormed (D : DeclCtx) (Δ : TyVarCtx) (τs : List Value) : Prop :=
  ∀ τ ∈ τs, τ.WellFormed D Δ

/-- Extend a path with further projections: `π ++ pe = ⟨π.pos, π.projs ++ pe⟩`. -/
instance : HAppend Path PathElems Path where
  hAppend π pe := ⟨π.pos, π.projs ++ pe⟩

/-! ### Path prefixes and disjointness

We reuse Mathlib's list prefix definition `π <+: π'` (`List.IsPrefix`) to define
the prefix relation between two `PathElems`. -/

/-- Two value paths are disjoint iff neither is a prefix of the other. -/
def PathElems.Disjoint (π π' : PathElems) : Prop :=
  ¬ (π <+: π') ∧ ¬ (π' <+: π)

/-- `p ≺ p'`: environment-path prefix. -/
def Path.IsPrefix (p p' : Path) : Prop :=
  p.pos = p'.pos ∧ p.projs <+: p'.projs

/-- Two environment paths are disjoint iff neither is a prefix of the other. -/
@[typst "pdisjoint" [true, true] false]
def Path.Disjoint (p p' : Path) : Prop :=
  ¬ p.IsPrefix p' ∧ ¬ p'.IsPrefix p

/-- Lifetime ending selects exactly the killed target context. -/
@[typst "lend" [true, true] false]
noncomputable def LftCtx.endLifetimes (Γ : LftCtx) (Alpha : Finset Lifetime) : LftCtx :=
  Γ.killSet Alpha

/-- `a ∈ fn_vars(𝒟, τ)`: the type variable `a` occurs in `τ` at a position that
    `τ` compares in the `fnptr` mode — inside a function-pointer type, or inside an
    ADT argument at a `Call` parameter (`doc/BC/15-adt.typ`, § Well-formed
    callability conditions).

    The reference defines `fn_vars` by equations; it is mechanized as an inductive
    membership judgement with one constructor per operand of each union (none for
    the `∅` equations), so that its lifetime metavariables range over optional
    *free* lifetimes (`doc/BC/01-grammar.typ`, ⚠ Convention) and the ADT equation
    only applies to a declared ADT. The `if` of the ADT equation is split into
    one constructor per branch.

    Proof-only: the definition layer mechanizes `fn_vars` as the graph relation
    `Value.FnVars` (`BC/TypeDeclWellFormed.lean`); this membership judgement is
    kept for the proofs until they are migrated. -/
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
  | adtCall : ∀ {v : Value} {a : String} {T : String} {T_d : TypeDecl}
      {αs : List (Option Lifetime)} {τs : List Value} {j : Nat},
      v = .adt T (αs.map LftVar.ofOpt) τs →
      D.HasTypeDecl T T_d →
      (hj : j < τs.length) →
      T_d.callClause j = true →
      a ∈ τs[j].tyvars →
      InFnVars D v a
  | adtNotCall : ∀ {v : Value} {a : String} {T : String} {T_d : TypeDecl}
      {αs : List (Option Lifetime)} {τs : List Value} {j : Nat},
      v = .adt T (αs.map LftVar.ofOpt) τs →
      D.HasTypeDecl T T_d →
      (hj : j < τs.length) →
      ¬ T_d.callClause j = true →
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

/-- `fn_vars(𝒟, τ)`: the type variables of `τ` compared in the `fnptr` mode
    (`Value.InFnVars`). -/
def Value.fnVars (D : DeclCtx) (τ : Value) : Set String :=
  { a | Value.InFnVars D τ a }

/-! ### Former inductive definitions of `valid(τ)` and `live(τ)`

Moved unchanged (renamed, without DocGen registrations) from the definition
layer (`BC/ValidLifetimes.lean`), where `Γ ⊢ valid(τ)` and `Γ ⊢ live(τ)` are
now `∀ α? ∈ τ, lft_valid(Γ, α?)` and `∀ α? ∈ τ, Γ ⊢ α?` (`Value.allLifetimes`,
`doc/BC/04-lifetimes.typ`), so that the proofs can be migrated. -/

/-- Former inductive definition of `Γ ⊢ valid(τ)` — every lifetime occurring
    in `τ` is empty or live under `Γ`. Bottom and unfolded constructor layout annotations are ignored. The binder of
    a function pointer is opened with fresh lifetimes, made live.
    See `doc/BC/04-lifetimes.typ`, *Definition (all lifetimes are valid)*.

    The reference defines `valid` by equations; it is mechanized as an
    inductive predicate with one constructor per equation, so that its lifetime
    metavariables range over optional *free* lifetimes (`doc/BC/01-grammar.typ`,
    ⚠ Convention). -/
inductive Value.AllValidLifetimesRec : LftCtx → Value → Prop where
  /-- Valid-Literal -/
  | lit : ∀ {Γ : LftCtx} {v : Value} {τ_lit : Literal.Ty},
      v = .lit τ_lit →
      AllValidLifetimesRec Γ v
  /-- Valid-Var -/
  | var : ∀ {Γ : LftCtx} {v : Value} {a : String},
      v = .var a →
      AllValidLifetimesRec Γ v
  /-- Valid-Tuple -/
  | tuple : ∀ {Γ : LftCtx} {v : Value} {τs : List Value},
      v = .tuple τs →
      (∀ i (hi : i < τs.length), AllValidLifetimesRec Γ τs[i]) →
      AllValidLifetimesRec Γ v
  /-- Valid-MutBorrow -/
  | mutBorrow : ∀ {Γ : LftCtx} {v : Value} {α : Option Lifetime} {τ_p τ_c : Value},
      v = .mutBorrow α τ_p τ_c →
      LftLiveOpt Γ α →
      AllValidLifetimesRec Γ τ_p →
      AllValidLifetimesRec Γ τ_c →
      AllValidLifetimesRec Γ v
  /-- Valid-SharedBorrow -/
  | shrBorrow : ∀ {Γ : LftCtx} {v : Value} {α : Option Lifetime} {τ : Value},
      v = .shrBorrow α τ →
      LftLiveOpt Γ α →
      AllValidLifetimesRec Γ τ →
      AllValidLifetimesRec Γ v
  /-- Valid-ReservedBorrow -/
  | resBorrow : ∀ {Γ : LftCtx} {v : Value} {α β : Option Lifetime} {τ_p τ_f : Value},
      v = .resBorrow α τ_p β τ_f →
      LftLiveOpt Γ α →
      LftLiveOpt Γ β →
      AllValidLifetimesRec Γ τ_p →
      AllValidLifetimesRec Γ τ_f →
      AllValidLifetimesRec Γ v
  /-- Valid-MutLoan -/
  | mutLoan : ∀ {Γ : LftCtx} {v : Value} {α : Option Lifetime} {τ : Value},
      v = .mutLoan α τ →
      LftLiveOpt Γ α →
      AllValidLifetimesRec Γ τ →
      AllValidLifetimesRec Γ v
  /-- Valid-SharedLoan -/
  | shrLoan : ∀ {Γ : LftCtx} {v : Value} {α : Option Lifetime} {τ : Value},
      v = .shrLoan α τ →
      LftLiveOpt Γ α →
      AllValidLifetimesRec Γ τ →
      AllValidLifetimesRec Γ v
  /-- Valid-ReservedLoan -/
  | resLoan : ∀ {Γ : LftCtx} {v : Value} {α β : Option Lifetime} {τ_p τ_c τ_f : Value},
      v = .resLoan α τ_p τ_c β τ_f →
      LftLiveOpt Γ α →
      LftLiveOpt Γ β →
      AllValidLifetimesRec Γ τ_p →
      AllValidLifetimesRec Γ τ_c →
      AllValidLifetimesRec Γ τ_f →
      AllValidLifetimesRec Γ v
  /-- Valid-Box -/
  | box : ∀ {Γ : LftCtx} {v τ : Value},
      v = .box τ →
      AllValidLifetimesRec Γ τ →
      AllValidLifetimesRec Γ v
  /-- Valid-Adt -/
  | adt : ∀ {Γ : LftCtx} {v : Value} {T : String} {αs : List (Option Lifetime)}
      {τs : List Value},
      v = .adt T (αs.map LftVar.ofOpt) τs →
      (∀ i (hi : i < αs.length), LftLiveOpt Γ αs[i]) →
      (∀ j (hj : j < τs.length), AllValidLifetimesRec Γ τs[j]) →
      AllValidLifetimesRec Γ v
  /-- Valid-Cons -/
  | cons : ∀ {Γ : LftCtx} {v : Value} {T : String} {n : Nat} {τs υs : List Value},
      v = .cons T n τs υs →
      (∀ k (hk : k < υs.length), AllValidLifetimesRec Γ υs[k]) →
      AllValidLifetimesRec Γ v
  /-- Valid-Bottom -/
  | bot : ∀ {Γ : LftCtx} {v τ : Value},
      v = .bot τ →
      AllValidLifetimesRec Γ v
  /-- Valid-Symbolic -/
  | symbolic : ∀ {Γ : LftCtx} {v : Value} {s : SymbolId} {τ_lit : Literal.Ty},
      v = .symbolic s τ_lit →
      AllValidLifetimesRec Γ v
  /-- Valid-IfThenElse -/
  | ifThenElse : ∀ {Γ : LftCtx} {v : Value} {s : SymbolId} {τ₀ τ₁ : Value},
      v = .ifThenElse s τ₀ τ₁ →
      AllValidLifetimesRec Γ τ₀ →
      AllValidLifetimesRec Γ τ₁ →
      AllValidLifetimesRec Γ v
  /-- Valid-FnPtr -/
  | fnPtr : ∀ {Γ : LftCtx} {v : Value} {n : Nat} {C : List LftVarConstraint}
      {τs : List Value} {τ : Value} {βs : List Lifetime},
      v = .fnPtr n C τs τ →
      Fresh n βs (Γ.lifetimes ∪ v.lifetimes) →
      LftVarConstraint.AllValid (Γ.addLives βs) (LftVarConstraint.openBody (βs.map some) C) →
      (∀ i (hi : i < τs.length),
        AllValidLifetimesRec (Γ.addLives βs) (τs[i].openBody (βs.map some))) →
      AllValidLifetimesRec (Γ.addLives βs) (τ.openBody (βs.map some)) →
      AllValidLifetimesRec Γ v

/-- Former `Γ ⊢ live(C)` (used by `Value.AllLiveLifetimesRec`): the lifetimes
    of the constraints `C` are live. As for `LftVarConstraint.AllValid`, the lifetimes of the
    constraints range over optional free lifetimes. -/
def LftVarConstraint.AllLive (Γ : LftCtx) (C : List LftVarConstraint) : Prop :=
  ∀ c ∈ C, ∃ α β : Option Lifetime, c = ⟨α, β⟩ ∧ LftLiveNonempty Γ α ∧ LftLiveNonempty Γ β

/-- Former inductive definition of `Γ ⊢ live(τ)` — like
    `Value.AllValidLifetimesRec`, except that every lifetime occurring in `τ` must be *live* (in particular, not `∅`) under `Γ`, including
    the lifetimes of the constraints of function pointers.
    See `doc/BC/04-lifetimes.typ`. The reference only spells out the
    function-pointer case and defines the others "similarly to `valid`": there is
    one constructor per equation of `valid`, liveness replacing validity. -/
inductive Value.AllLiveLifetimesRec : LftCtx → Value → Prop where
  /-- Live-Literal -/
  | lit : ∀ {Γ : LftCtx} {v : Value} {τ_lit : Literal.Ty},
      v = .lit τ_lit →
      AllLiveLifetimesRec Γ v
  /-- Live-Var -/
  | var : ∀ {Γ : LftCtx} {v : Value} {a : String},
      v = .var a →
      AllLiveLifetimesRec Γ v
  /-- Live-Tuple -/
  | tuple : ∀ {Γ : LftCtx} {v : Value} {τs : List Value},
      v = .tuple τs →
      (∀ i (hi : i < τs.length), AllLiveLifetimesRec Γ τs[i]) →
      AllLiveLifetimesRec Γ v
  /-- Live-MutBorrow -/
  | mutBorrow : ∀ {Γ : LftCtx} {v : Value} {α : Option Lifetime} {τ_p τ_c : Value},
      v = .mutBorrow α τ_p τ_c →
      LftLiveNonempty Γ α →
      AllLiveLifetimesRec Γ τ_p →
      AllLiveLifetimesRec Γ τ_c →
      AllLiveLifetimesRec Γ v
  /-- Live-SharedBorrow -/
  | shrBorrow : ∀ {Γ : LftCtx} {v : Value} {α : Option Lifetime} {τ : Value},
      v = .shrBorrow α τ →
      LftLiveNonempty Γ α →
      AllLiveLifetimesRec Γ τ →
      AllLiveLifetimesRec Γ v
  /-- Live-ReservedBorrow -/
  | resBorrow : ∀ {Γ : LftCtx} {v : Value} {α β : Option Lifetime} {τ_p τ_f : Value},
      v = .resBorrow α τ_p β τ_f →
      LftLiveNonempty Γ α →
      LftLiveNonempty Γ β →
      AllLiveLifetimesRec Γ τ_p →
      AllLiveLifetimesRec Γ τ_f →
      AllLiveLifetimesRec Γ v
  /-- Live-MutLoan -/
  | mutLoan : ∀ {Γ : LftCtx} {v : Value} {α : Option Lifetime} {τ : Value},
      v = .mutLoan α τ →
      LftLiveNonempty Γ α →
      AllLiveLifetimesRec Γ τ →
      AllLiveLifetimesRec Γ v
  /-- Live-SharedLoan -/
  | shrLoan : ∀ {Γ : LftCtx} {v : Value} {α : Option Lifetime} {τ : Value},
      v = .shrLoan α τ →
      LftLiveNonempty Γ α →
      AllLiveLifetimesRec Γ τ →
      AllLiveLifetimesRec Γ v
  /-- Live-ReservedLoan -/
  | resLoan : ∀ {Γ : LftCtx} {v : Value} {α β : Option Lifetime} {τ_p τ_c τ_f : Value},
      v = .resLoan α τ_p τ_c β τ_f →
      LftLiveNonempty Γ α →
      LftLiveNonempty Γ β →
      AllLiveLifetimesRec Γ τ_p →
      AllLiveLifetimesRec Γ τ_c →
      AllLiveLifetimesRec Γ τ_f →
      AllLiveLifetimesRec Γ v
  /-- Live-Box -/
  | box : ∀ {Γ : LftCtx} {v τ : Value},
      v = .box τ →
      AllLiveLifetimesRec Γ τ →
      AllLiveLifetimesRec Γ v
  /-- Live-Adt -/
  | adt : ∀ {Γ : LftCtx} {v : Value} {T : String} {αs : List (Option Lifetime)}
      {τs : List Value},
      v = .adt T (αs.map LftVar.ofOpt) τs →
      (∀ i (hi : i < αs.length), LftLiveNonempty Γ αs[i]) →
      (∀ j (hj : j < τs.length), AllLiveLifetimesRec Γ τs[j]) →
      AllLiveLifetimesRec Γ v
  /-- Live-Cons -/
  | cons : ∀ {Γ : LftCtx} {v : Value} {T : String} {n : Nat} {τs υs : List Value},
      v = .cons T n τs υs →
      (∀ k (hk : k < υs.length), AllLiveLifetimesRec Γ υs[k]) →
      AllLiveLifetimesRec Γ v
  /-- Live-Bottom -/
  | bot : ∀ {Γ : LftCtx} {v τ : Value},
      v = .bot τ →
      AllLiveLifetimesRec Γ v
  /-- Live-Symbolic -/
  | symbolic : ∀ {Γ : LftCtx} {v : Value} {s : SymbolId} {τ_lit : Literal.Ty},
      v = .symbolic s τ_lit →
      AllLiveLifetimesRec Γ v
  /-- Live-IfThenElse -/
  | ifThenElse : ∀ {Γ : LftCtx} {v : Value} {s : SymbolId} {τ₀ τ₁ : Value},
      v = .ifThenElse s τ₀ τ₁ →
      AllLiveLifetimesRec Γ τ₀ →
      AllLiveLifetimesRec Γ τ₁ →
      AllLiveLifetimesRec Γ v
  /-- Live-FnPtr -/
  | fnPtr : ∀ {Γ : LftCtx} {v : Value} {n : Nat} {C : List LftVarConstraint}
      {τs : List Value} {τ : Value} {βs : List Lifetime},
      v = .fnPtr n C τs τ →
      Fresh n βs (Γ.lifetimes ∪ v.lifetimes) →
      LftVarConstraint.AllLive (Γ.addLives βs) (LftVarConstraint.openBody (βs.map some) C) →
      (∀ i (hi : i < τs.length),
        AllLiveLifetimesRec (Γ.addLives βs) (τs[i].openBody (βs.map some))) →
      AllLiveLifetimesRec (Γ.addLives βs) (τ.openBody (βs.map some)) →
      AllLiveLifetimesRec Γ v

end BorrowCheck.BC

end
