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

/-! ### Lifetimes of constraints

Moved from the definition layer (`BC/Lifetime.lean`), where no definition uses
it (the borrow-checking tactics do). -/

/-- `lifetimes(C)`: the lifetimes occurring in stored constraints. -/
@[typst "plfts" [true] false]
def LftConstraint.lifetimes (C : Finset LftConstraint) : Finset Lifetime :=
  C.image LftConstraint.shorter ∪ C.image LftConstraint.longer

/-! ### Endability of lists of types

Moved from the definition layer (`BC/Reorganization.lean`), where no definition
uses it. -/

/-- `endable(𝒟, Δ, Γ, τs)`: endability lifted pointwise to lists of types. -/
abbrev Tys.Endable
    (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx)
    (τs : List Ty) : Prop :=
  ∀ τ ∈ τs, τ.Endable D Δ Γ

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
`Ty.subst (T_d.substParams αs τs) τ = Ty.substDecl T_d (αs.map LftVar.ofOpt) τs τ`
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
def TypeDecl.tyArg (T_d : TypeDecl) (τs : List Ty)
    (a : String) : Option Ty :=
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
def Ty.substDecl (T_d : TypeDecl) :
    List (Option LftVar) → List Ty → Ty → Ty
  | _, _, .lit l => .lit l
  | _, τs, .var a => (T_d.tyArg τs a).getD (.var a)
  | αs, τs, .tuple vs => .tuple (vs.map (Ty.substDecl T_d αs τs))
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
        (υs.map (Ty.substDecl T_d αs τs))
  | αs, τs, .cons U n υs ws =>
      .cons U n
        (υs.map (Ty.substDecl T_d αs τs))
        (ws.map (Ty.substDecl T_d αs τs))
  | αs, τs, .bot τ => .bot (τ.substDecl T_d αs τs)
  | αs, τs, .fnPtr n C υs τ =>
      let αs' := αs.map (·.map (LftVar.shift 0))
      let τs' := τs.map (Ty.shiftLft 0)
      .fnPtr n (T_d.substConstraints αs' C)
        (υs.map (Ty.substDecl T_d αs' τs')) (τ.substDecl T_d αs' τs')
  | _, _, .symbolic s τ => .symbolic s τ
  | αs, τs, .ifThenElse s τ₀ τ₁ =>
      .ifThenElse s (τ₀.substDecl T_d αs τs) (τ₁.substDecl T_d αs τs)
  | αs, τs, .variants U υs V =>
      .variants U (υs.map (Ty.substDecl T_d αs τs)) (V.map fun ws? => match _ : ws? with
        | none => none
        | some ws => some (ws.map (Ty.substDecl T_d αs τs)))

theorem Ty.substDecl_variants (T_d : TypeDecl) (αs : List (Option LftVar)) (τs : List Ty)
    (U : String) (υs : List Ty) (V : List (Option (List Ty))) :
    Ty.substDecl T_d αs τs (.variants U υs V) =
      .variants U (υs.map (Ty.substDecl T_d αs τs))
        (V.map (Option.map (List.map (Ty.substDecl T_d αs τs)))) := by
  simp only [Ty.substDecl, Ty.variants.injEq, true_and]
  congr 1
  funext ws?
  cases ws? <;> rfl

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

    `Ty.substDecl` reads only the *names* of the binders it substitutes, so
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
def Ty.substFunDecl (f_d : FunDecl) (αs : List Lifetime) (τs : List Ty)
    (τ : Ty) : Ty :=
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
    (τs : List Ty) (α : Lifetime) :
    (T_d.substParams αs τs).lftVars α = T_d.lftArg αs α := by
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
    (τs : List Ty) (a : String) :
    (T_d.substParams αs τs).tyVars a = (T_d.tyArg τs a).getD (.var a) := by
  simp only [TypeDecl.substParams, Subst.ofParams, TypeDecl.tyArg, List.findIdx?_map,
    Function.comp_def]
  cases T_d.typeVars.findIdx? (fun b => decide (b.name = a)) with
  | none => rfl
  | some j => rfl

theorem FunDecl.substParams_lft (f_d : FunDecl) (αs : List Lifetime) (τs : List Ty)
    (α : Lifetime) :
    (f_d.substParams (αs.map some) τs).lftVars α = f_d.lftSubst αs α := by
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
      | dead hα hn =>
          cases hα
          exact False.elim (hn (Γ.liveValid _ hc).2)
      | emptyDead hα => cases hα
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
def Ty.isBot : Ty → Bool
  | .bot _ => true
  | _ => false

abbrev Tys.WellFormed (D : DeclCtx) (Δ : TyVarCtx) (τs : List Ty) : Prop :=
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
  Γ.kill Alpha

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
    `Ty.FnVars` (`BC/TypeDeclWellFormed.lean`); this membership judgement is
    kept for the proofs until they are migrated. -/
inductive Ty.InFnVars (D : DeclCtx) : Ty → String → Prop where
  | tuple : ∀ {v : Ty} {a : String} {τs : List Ty} {i : Nat},
      v = .tuple τs →
      (hi : i < τs.length) →
      InFnVars D τs[i] a →
      InFnVars D v a
  | box : ∀ {v : Ty} {a : String} {τ : Ty},
      v = .box τ →
      InFnVars D τ a →
      InFnVars D v a
  | shrBorrow : ∀ {v : Ty} {a : String} {α : Option Lifetime} {τ : Ty},
      v = .shrBorrow α τ →
      InFnVars D τ a →
      InFnVars D v a
  | mutLoan : ∀ {v : Ty} {a : String} {α : Option Lifetime} {τ : Ty},
      v = .mutLoan α τ →
      InFnVars D τ a →
      InFnVars D v a
  | shrLoan : ∀ {v : Ty} {a : String} {α : Option Lifetime} {τ : Ty},
      v = .shrLoan α τ →
      InFnVars D τ a →
      InFnVars D v a
  | mutBorrowPromised : ∀ {v : Ty} {a : String} {α : Option Lifetime} {τ_p τ_c : Ty},
      v = .mutBorrow α τ_p τ_c →
      InFnVars D τ_p a →
      InFnVars D v a
  | mutBorrowCurrent : ∀ {v : Ty} {a : String} {α : Option Lifetime} {τ_p τ_c : Ty},
      v = .mutBorrow α τ_p τ_c →
      InFnVars D τ_c a →
      InFnVars D v a
  | resBorrowPromised : ∀ {v : Ty} {a : String} {α β : Option Lifetime} {τ_p τ_f : Ty},
      v = .resBorrow α τ_p β τ_f →
      InFnVars D τ_p a →
      InFnVars D v a
  | resBorrowFuture : ∀ {v : Ty} {a : String} {α β : Option Lifetime} {τ_p τ_f : Ty},
      v = .resBorrow α τ_p β τ_f →
      InFnVars D τ_f a →
      InFnVars D v a
  | resLoanPromised : ∀ {v : Ty} {a : String} {α β : Option Lifetime}
      {τ_p τ_c τ_f : Ty},
      v = .resLoan α τ_p τ_c β τ_f →
      InFnVars D τ_p a →
      InFnVars D v a
  | resLoanCurrent : ∀ {v : Ty} {a : String} {α β : Option Lifetime}
      {τ_p τ_c τ_f : Ty},
      v = .resLoan α τ_p τ_c β τ_f →
      InFnVars D τ_c a →
      InFnVars D v a
  | resLoanFuture : ∀ {v : Ty} {a : String} {α β : Option Lifetime}
      {τ_p τ_c τ_f : Ty},
      v = .resLoan α τ_p τ_c β τ_f →
      InFnVars D τ_f a →
      InFnVars D v a
  | ifThenElseLeft : ∀ {v : Ty} {a : String} {s : SymbolicId} {τ₀ τ₁ : Ty},
      v = .ifThenElse s τ₀ τ₁ →
      InFnVars D τ₀ a →
      InFnVars D v a
  | ifThenElseRight : ∀ {v : Ty} {a : String} {s : SymbolicId} {τ₀ τ₁ : Ty},
      v = .ifThenElse s τ₀ τ₁ →
      InFnVars D τ₁ a →
      InFnVars D v a
  | adtCall : ∀ {v : Ty} {a : String} {T : String} {T_d : TypeDecl}
      {αs : List (Option Lifetime)} {τs : List Ty} {j : Nat},
      v = .adt T (αs.map LftVar.ofOpt) τs →
      D.HasTypeDecl T T_d →
      (hj : j < τs.length) →
      T_d.varIsCall j = true →
      a ∈ τs[j].typeVars →
      InFnVars D v a
  | adtNotCall : ∀ {v : Ty} {a : String} {T : String} {T_d : TypeDecl}
      {αs : List (Option Lifetime)} {τs : List Ty} {j : Nat},
      v = .adt T (αs.map LftVar.ofOpt) τs →
      D.HasTypeDecl T T_d →
      (hj : j < τs.length) →
      ¬ T_d.varIsCall j = true →
      InFnVars D τs[j] a →
      InFnVars D v a
  | cons : ∀ {v : Ty} {a : String} {T : String} {n : Nat} {τs υs : List Ty}
      {k : Nat},
      v = .cons T n τs υs →
      (hk : k < υs.length) →
      InFnVars D υs[k] a →
      InFnVars D v a
  | fnPtr : ∀ {v : Ty} {a : String} {n : Nat} {C : List LftVarConstraint}
      {τs : List Ty} {τ : Ty},
      v = .fnPtr n C τs τ →
      a ∈ (Ty.fnPtr n C τs τ).typeVars →
      InFnVars D v a
  | variants : ∀ {v : Ty} {a : String} {T : String} {τs : List Ty}
      {V : List (Option (List Ty))} {n : Nat} {υs : List Ty} {k : Nat},
      v = .variants T τs V →
      Variants.lookup V n = some υs →
      (hk : k < υs.length) →
      InFnVars D υs[k] a →
      InFnVars D v a

/-- `fn_vars(𝒟, τ)`: the type variables of `τ` compared in the `fnptr` mode
    (`Ty.InFnVars`). -/
def Ty.fnVars (D : DeclCtx) (τ : Ty) : Set String :=
  { a | Ty.InFnVars D τ a }

/-! ### Former inductive definitions of `valid(τ)` and `live(τ)`

Moved unchanged (renamed, without DocGen registrations) from the definition
layer (`BC/ValidLifetimes.lean`), where `Γ ⊢ valid(τ)` and `Γ ⊢ live(τ)` are
now `∀ α? ∈ τ, lft_valid(Γ, α?)` and `∀ α? ∈ τ, Γ ⊢ α?` (`Ty.allLifetimes`,
`doc/BC/04-lifetimes.typ`), so that the proofs can be migrated. -/

/-- Former inductive definition of `Γ ⊢ valid(τ)` — every lifetime occurring
    in `τ` is empty or live under `Γ`. Bottom and unfolded constructor layout annotations are ignored. The binder of
    a function pointer is opened with fresh lifetimes, made live.
    See `doc/BC/04-lifetimes.typ`, *Definition (all lifetimes are valid)*.

    The reference defines `valid` by equations; it is mechanized as an
    inductive predicate with one constructor per equation, so that its lifetime
    metavariables range over optional *free* lifetimes (`doc/BC/01-grammar.typ`,
    ⚠ Convention). -/
inductive Ty.ValidLifetimesRec : LftCtx → Ty → Prop where
  /-- Valid-Literal -/
  | lit : ∀ {Γ : LftCtx} {v : Ty} {τ_lit : Literal.Ty},
      v = .lit τ_lit →
      ValidLifetimesRec Γ v
  /-- Valid-Var -/
  | var : ∀ {Γ : LftCtx} {v : Ty} {a : String},
      v = .var a →
      ValidLifetimesRec Γ v
  /-- Valid-Tuple -/
  | tuple : ∀ {Γ : LftCtx} {v : Ty} {τs : List Ty},
      v = .tuple τs →
      (∀ i (hi : i < τs.length), ValidLifetimesRec Γ τs[i]) →
      ValidLifetimesRec Γ v
  /-- Valid-MutBorrow -/
  | mutBorrow : ∀ {Γ : LftCtx} {v : Ty} {α : Option Lifetime} {τ_p τ_c : Ty},
      v = .mutBorrow α τ_p τ_c →
      LftValid Γ α →
      ValidLifetimesRec Γ τ_p →
      ValidLifetimesRec Γ τ_c →
      ValidLifetimesRec Γ v
  /-- Valid-SharedBorrow -/
  | shrBorrow : ∀ {Γ : LftCtx} {v : Ty} {α : Option Lifetime} {τ : Ty},
      v = .shrBorrow α τ →
      LftValid Γ α →
      ValidLifetimesRec Γ τ →
      ValidLifetimesRec Γ v
  /-- Valid-ReservedBorrow -/
  | resBorrow : ∀ {Γ : LftCtx} {v : Ty} {α β : Option Lifetime} {τ_p τ_f : Ty},
      v = .resBorrow α τ_p β τ_f →
      LftValid Γ α →
      LftValid Γ β →
      ValidLifetimesRec Γ τ_p →
      ValidLifetimesRec Γ τ_f →
      ValidLifetimesRec Γ v
  /-- Valid-MutLoan -/
  | mutLoan : ∀ {Γ : LftCtx} {v : Ty} {α : Option Lifetime} {τ : Ty},
      v = .mutLoan α τ →
      LftValid Γ α →
      ValidLifetimesRec Γ τ →
      ValidLifetimesRec Γ v
  /-- Valid-SharedLoan -/
  | shrLoan : ∀ {Γ : LftCtx} {v : Ty} {α : Option Lifetime} {τ : Ty},
      v = .shrLoan α τ →
      LftValid Γ α →
      ValidLifetimesRec Γ τ →
      ValidLifetimesRec Γ v
  /-- Valid-ReservedLoan -/
  | resLoan : ∀ {Γ : LftCtx} {v : Ty} {α β : Option Lifetime} {τ_p τ_c τ_f : Ty},
      v = .resLoan α τ_p τ_c β τ_f →
      LftValid Γ α →
      LftValid Γ β →
      ValidLifetimesRec Γ τ_p →
      ValidLifetimesRec Γ τ_c →
      ValidLifetimesRec Γ τ_f →
      ValidLifetimesRec Γ v
  /-- Valid-Box -/
  | box : ∀ {Γ : LftCtx} {v τ : Ty},
      v = .box τ →
      ValidLifetimesRec Γ τ →
      ValidLifetimesRec Γ v
  /-- Valid-Adt -/
  | adt : ∀ {Γ : LftCtx} {v : Ty} {T : String} {αs : List (Option Lifetime)}
      {τs : List Ty},
      v = .adt T (αs.map LftVar.ofOpt) τs →
      (∀ i (hi : i < αs.length), LftValid Γ αs[i]) →
      (∀ j (hj : j < τs.length), ValidLifetimesRec Γ τs[j]) →
      ValidLifetimesRec Γ v
  /-- Valid-Cons -/
  | cons : ∀ {Γ : LftCtx} {v : Ty} {T : String} {n : Nat} {τs υs : List Ty},
      v = .cons T n τs υs →
      (∀ k (hk : k < υs.length), ValidLifetimesRec Γ υs[k]) →
      ValidLifetimesRec Γ v
  /-- Valid-Bottom -/
  | bot : ∀ {Γ : LftCtx} {v τ : Ty},
      v = .bot τ →
      ValidLifetimesRec Γ v
  /-- Valid-Symbolic -/
  | symbolic : ∀ {Γ : LftCtx} {v : Ty} {s : SymbolicId} {τ_lit : Literal.Ty},
      v = .symbolic s τ_lit →
      ValidLifetimesRec Γ v
  /-- Valid-IfThenElse -/
  | ifThenElse : ∀ {Γ : LftCtx} {v : Ty} {s : SymbolicId} {τ₀ τ₁ : Ty},
      v = .ifThenElse s τ₀ τ₁ →
      ValidLifetimesRec Γ τ₀ →
      ValidLifetimesRec Γ τ₁ →
      ValidLifetimesRec Γ v
  /-- Valid-FnPtr -/
  | fnPtr : ∀ {Γ : LftCtx} {v : Ty} {n : Nat} {C : List LftVarConstraint}
      {τs : List Ty} {τ : Ty} {βs : List Lifetime},
      v = .fnPtr n C τs τ →
      Fresh n βs (Γ.lifetimes ∪ v.lifetimes) →
      LftVarConstraint.AllValid (Γ.addLives βs) (LftVarConstraint.open (βs.map some) 0 C) →
      (∀ i (hi : i < τs.length),
        ValidLifetimesRec (Γ.addLives βs) (τs[i].open (βs.map some))) →
      ValidLifetimesRec (Γ.addLives βs) (τ.open (βs.map some)) →
      ValidLifetimesRec Γ v

/-- Former `Γ ⊢ live(C)` (used by `Ty.LiveLifetimesRec`): the lifetimes
    of the constraints `C` are live. As for `LftVarConstraint.AllValid`, the lifetimes of the
    constraints range over optional free lifetimes. -/
def LftVarConstraint.AllLive (Γ : LftCtx) (C : List LftVarConstraint) : Prop :=
  ∀ c ∈ C, ∃ α β : Option Lifetime, c = ⟨α, β⟩ ∧ LftLiveOpt Γ α ∧ LftLiveOpt Γ β

/-- Former inductive definition of `Γ ⊢ live(τ)` — like
    `Ty.ValidLifetimesRec`, except that every lifetime occurring in `τ` must be *live* (in particular, not `∅`) under `Γ`, including
    the lifetimes of the constraints of function pointers.
    See `doc/BC/04-lifetimes.typ`. The reference only spells out the
    function-pointer case and defines the others "similarly to `valid`": there is
    one constructor per equation of `valid`, liveness replacing validity. -/
inductive Ty.LiveLifetimesRec : LftCtx → Ty → Prop where
  /-- Live-Literal -/
  | lit : ∀ {Γ : LftCtx} {v : Ty} {τ_lit : Literal.Ty},
      v = .lit τ_lit →
      LiveLifetimesRec Γ v
  /-- Live-Var -/
  | var : ∀ {Γ : LftCtx} {v : Ty} {a : String},
      v = .var a →
      LiveLifetimesRec Γ v
  /-- Live-Tuple -/
  | tuple : ∀ {Γ : LftCtx} {v : Ty} {τs : List Ty},
      v = .tuple τs →
      (∀ i (hi : i < τs.length), LiveLifetimesRec Γ τs[i]) →
      LiveLifetimesRec Γ v
  /-- Live-MutBorrow -/
  | mutBorrow : ∀ {Γ : LftCtx} {v : Ty} {α : Option Lifetime} {τ_p τ_c : Ty},
      v = .mutBorrow α τ_p τ_c →
      LftLiveOpt Γ α →
      LiveLifetimesRec Γ τ_p →
      LiveLifetimesRec Γ τ_c →
      LiveLifetimesRec Γ v
  /-- Live-SharedBorrow -/
  | shrBorrow : ∀ {Γ : LftCtx} {v : Ty} {α : Option Lifetime} {τ : Ty},
      v = .shrBorrow α τ →
      LftLiveOpt Γ α →
      LiveLifetimesRec Γ τ →
      LiveLifetimesRec Γ v
  /-- Live-ReservedBorrow -/
  | resBorrow : ∀ {Γ : LftCtx} {v : Ty} {α β : Option Lifetime} {τ_p τ_f : Ty},
      v = .resBorrow α τ_p β τ_f →
      LftLiveOpt Γ α →
      LftLiveOpt Γ β →
      LiveLifetimesRec Γ τ_p →
      LiveLifetimesRec Γ τ_f →
      LiveLifetimesRec Γ v
  /-- Live-MutLoan -/
  | mutLoan : ∀ {Γ : LftCtx} {v : Ty} {α : Option Lifetime} {τ : Ty},
      v = .mutLoan α τ →
      LftLiveOpt Γ α →
      LiveLifetimesRec Γ τ →
      LiveLifetimesRec Γ v
  /-- Live-SharedLoan -/
  | shrLoan : ∀ {Γ : LftCtx} {v : Ty} {α : Option Lifetime} {τ : Ty},
      v = .shrLoan α τ →
      LftLiveOpt Γ α →
      LiveLifetimesRec Γ τ →
      LiveLifetimesRec Γ v
  /-- Live-ReservedLoan -/
  | resLoan : ∀ {Γ : LftCtx} {v : Ty} {α β : Option Lifetime} {τ_p τ_c τ_f : Ty},
      v = .resLoan α τ_p τ_c β τ_f →
      LftLiveOpt Γ α →
      LftLiveOpt Γ β →
      LiveLifetimesRec Γ τ_p →
      LiveLifetimesRec Γ τ_c →
      LiveLifetimesRec Γ τ_f →
      LiveLifetimesRec Γ v
  /-- Live-Box -/
  | box : ∀ {Γ : LftCtx} {v τ : Ty},
      v = .box τ →
      LiveLifetimesRec Γ τ →
      LiveLifetimesRec Γ v
  /-- Live-Adt -/
  | adt : ∀ {Γ : LftCtx} {v : Ty} {T : String} {αs : List (Option Lifetime)}
      {τs : List Ty},
      v = .adt T (αs.map LftVar.ofOpt) τs →
      (∀ i (hi : i < αs.length), LftLiveOpt Γ αs[i]) →
      (∀ j (hj : j < τs.length), LiveLifetimesRec Γ τs[j]) →
      LiveLifetimesRec Γ v
  /-- Live-Cons -/
  | cons : ∀ {Γ : LftCtx} {v : Ty} {T : String} {n : Nat} {τs υs : List Ty},
      v = .cons T n τs υs →
      (∀ k (hk : k < υs.length), LiveLifetimesRec Γ υs[k]) →
      LiveLifetimesRec Γ v
  /-- Live-Bottom -/
  | bot : ∀ {Γ : LftCtx} {v τ : Ty},
      v = .bot τ →
      LiveLifetimesRec Γ v
  /-- Live-Symbolic -/
  | symbolic : ∀ {Γ : LftCtx} {v : Ty} {s : SymbolicId} {τ_lit : Literal.Ty},
      v = .symbolic s τ_lit →
      LiveLifetimesRec Γ v
  /-- Live-IfThenElse -/
  | ifThenElse : ∀ {Γ : LftCtx} {v : Ty} {s : SymbolicId} {τ₀ τ₁ : Ty},
      v = .ifThenElse s τ₀ τ₁ →
      LiveLifetimesRec Γ τ₀ →
      LiveLifetimesRec Γ τ₁ →
      LiveLifetimesRec Γ v
  /-- Live-FnPtr -/
  | fnPtr : ∀ {Γ : LftCtx} {v : Ty} {n : Nat} {C : List LftVarConstraint}
      {τs : List Ty} {τ : Ty} {βs : List Lifetime},
      v = .fnPtr n C τs τ →
      Fresh n βs (Γ.lifetimes ∪ v.lifetimes) →
      LftVarConstraint.AllLive (Γ.addLives βs) (LftVarConstraint.open (βs.map some) 0 C) →
      (∀ i (hi : i < τs.length),
        LiveLifetimesRec (Γ.addLives βs) (τs[i].open (βs.map some))) →
      LiveLifetimesRec (Γ.addLives βs) (τ.open (βs.map some)) →
      LiveLifetimesRec Γ v

end BorrowCheck.BC

end
