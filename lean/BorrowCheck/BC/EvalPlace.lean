/-
  BorrowCheck.BC.EvalPlace — Place evaluation

  See `doc/BC/09-place.typ`.
-/
module

public import BorrowCheck.BC.Path
public import BorrowCheck.BC.Rvalue
public import BorrowCheck.DocGen.Attr

@[expose] public section

namespace BorrowCheck.BC

/-- Capabilities `k ::= mut | immut | noShrDeref | deref(α)` of place evaluation. -/
inductive Capa where
  | mut : Capa
  | immut : Capa
  | noShrDeref : Capa
  | deref : Lifetime → Capa
  deriving DecidableEq, Inhabited

/-- Place-projection evaluation `Γ ⊢ τ ⟦P⟧ ⇒[k] (τ', Π)`: accessing type `τ` with place
projections `P` under capability `k` yields type `τ'` and path projections `Π`.

Note: the `Enter-*Loan` rules do not consume a place projection (the loan is entered
silently); they only record a `loan` path element. The `09-place.typ` rule figures do not
carry a `P ≠ []` premise, so we omit it here as well. -/
@[rules "Place evaluation rules", "PlaceProj", typst "jplacetyg" [true, false, true, true, true, true]]
inductive Access (Γ : LftCtx) : Value → List Proj → Capa → Value → PathElems → Prop where
  /-- PlaceProj-Base -/
  | base : ∀ {τ : Value} {ps : List Proj} {ps' : PathElems} {k : Capa},
      ps = [] →
      ps' = [] →
      Access Γ τ ps k τ ps'
  /-- PlaceProj-Deref-Box -/
  | derefBox : ∀ {v τ τ' : Value} {ps P : List Proj} {ps' Pi : PathElems} {k : Capa},
      v = .box τ →
      ps = Proj.deref :: P →
      ps' = PathElem.deref :: Pi →
      Access Γ τ P k τ' Pi →
      Access Γ v ps k τ' ps'
  /-- PlaceProj-Deref-MutableBorrow -/
  | derefMutBorrow : ∀ {v τ' : Value} {α : Lifetime} {τ_p τ_c : Value}
      {ps P : List Proj} {ps' Pi : PathElems} {k : Capa},
      v = .mutBorrow (some α) τ_p τ_c →
      ps = Proj.deref :: P →
      ps' = PathElem.deref :: Pi →
      Access Γ τ_c P k τ' Pi →
      (k ∈ ({Capa.mut, .immut, .noShrDeref} : Finset Capa) ∨
        ∃ β, k = .deref β ∧ LftLe Γ (some β) (some α)) →
      Access Γ v ps k τ' ps'
  /-- PlaceProj-Deref-SharedBorrow -/
  | derefSharedBorrow : ∀ {v τ τ' : Value} {α : Lifetime}
      {ps P : List Proj} {ps' Pi : PathElems} {k : Capa},
      v = .shrBorrow (some α) τ →
      ps = Proj.deref :: P →
      ps' = PathElem.deref :: Pi →
      Access Γ τ P k τ' Pi →
      (k = .immut ∨
        ∃ β, k = .deref β ∧ LftLe Γ (some β) (some α)) →
      Access Γ v ps k τ' ps'
  /-- PlaceProj-Enter-MutableLoan: a dead mutable loan is transparent and
      records a loan path element. -/
  | enterMutableLoan : ∀ {v τ τ' : Value} {α : Option Lifetime}
      {P : List Proj} {ps' Pi : PathElems} {k : Capa},
      v = .mutLoan α τ →
      ps' = PathElem.loan :: Pi →
      LftDead Γ α →
      Access Γ τ P k τ' Pi →
      Access Γ v P k τ' ps'
  /-- PlaceProj-Enter-SharedLoan: a shared loan is transparent for any
      capability other than `mut`. -/
  | enterSharedLoan : ∀ {v τ τ' : Value} {α : Option Lifetime}
      {P : List Proj} {ps' Pi : PathElems} {k : Capa},
      v = .shrLoan α τ →
      ps' = PathElem.loan :: Pi →
      k ≠ .mut →
      Access Γ τ P k τ' Pi →
      Access Γ v P k τ' ps'
  /-- PlaceProj-Enter-ReservedLoan -/
  | enterReservedLoan : ∀ {v τ τ_p τ_c τ_f : Value} {α β : Option Lifetime}
      {P : List Proj} {ps' Pi : PathElems} {k : Capa},
      v = .resLoan α τ_p τ_c β τ_f →
      ps' = PathElem.loan :: Pi →
      LftLiveNonempty Γ α →
      (k ∈ ({Capa.mut, .immut, .noShrDeref} : Finset Capa) ∨
        ∃ γ, k = .deref γ ∧ LftLe Γ (some γ) α) →
      Access Γ τ_c P k τ Pi →
      Access Γ v P k τ ps'
  /-- PlaceProj-Field-Tuple -/
  | fieldTuple : ∀ {v τ' : Value} {τs : List Value} {i : Nat}
      {ps P : List Proj} {ps' Pi : PathElems} {k : Capa},
      v = .tuple τs →
      ps = Proj.field i :: P →
      ps' = PathElem.field i :: Pi →
      (hi : i < τs.length) →
      Access Γ τs[i] P k τ' Pi →
      Access Γ v ps k τ' ps'
  /-- PlaceProj-Field-Cons -/
  | fieldCons : ∀ {v τ' : Value} {T : String} {n : Nat}
      {τs υs : List Value} {f : Nat}
      {ps P : List Proj} {ps' Pi : PathElems} {k : Capa},
      v = .cons T n τs υs →
      ps = Proj.consField T n f :: P →
      ps' = PathElem.field f :: Pi →
      (hf : f < υs.length) →
      Access Γ υs[f] P k τ' Pi →
      Access Γ v ps k τ' ps'

/-- Place evaluation: under `Γ`, the place `p` of `Ω` is accessible with
    capability `k`, resolves to the path `π` and has type `τ'`. -/
@[rules_ext Access "Place", typst "jplaceg" [true, true, true, true, true, true]]
inductive EnvAccess (Γ : LftCtx) (Ω : Env) (p : Place) (k : Capa)
    (τ' : Value) (π : Path) : Prop where
  /-- Place-Base -/
  | base : ∀ {x : String} {P : List Proj} {i : Nat} {τ : Value} {Pi : PathElems},
      p = ⟨x, P⟩ →
      π = ⟨i, Pi⟩ →
      Ω.findVarPos x = some i →
      Ω.lookup i = some τ →
      Access Γ τ P k τ' Pi →
      EnvAccess Γ Ω p k τ' π

/-! ### DocGen annotations -/
attribute [typst "kmut"] Capa.mut
attribute [typst "kimmut"] Capa.immut
attribute [typst "knoshrderef"] Capa.noShrDeref
attribute [typst "kderef"] Capa.deref
attribute [docRule "Base"] Access.base
attribute [docRule "Deref-Box"] Access.derefBox
attribute [docRule "Deref-MutableBorrow"] Access.derefMutBorrow
attribute [docRule "Deref-SharedBorrow"] Access.derefSharedBorrow
attribute [docRule "Enter-MutableLoan"] Access.enterMutableLoan
attribute [docRule "Enter-SharedLoan"] Access.enterSharedLoan
attribute [docRule "Enter-ReservedLoan"] Access.enterReservedLoan
attribute [docRule "Field-Tuple"] Access.fieldTuple
attribute [docRule "Field-Cons"] Access.fieldCons
attribute [docRule "Base"] EnvAccess.base

end BorrowCheck.BC

end
