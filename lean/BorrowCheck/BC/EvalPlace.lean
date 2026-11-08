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
  | noDerefShr : Capa
  | deref : Lifetime → Capa
  deriving DecidableEq, Inhabited

/-- Place-projection evaluation `Γ ⊢ τ ⟦P⟧ ⇒[k] (τ', Π)`: accessing type `τ` with place
projections `P` under capability `k` yields type `τ'` and path projections `Π`.

Note: the `Enter-*Loan` rules do not consume a place projection (the loan is entered
silently); they only record a `loan` path element. The `09-place.typ` rule figures do not
carry a `P ≠ []` premise, so we omit it here as well. -/
@[rules "Place evaluation rules", "PlaceProj", typst "jplacetyg" [true, false, true, true, true, true]]
inductive Ty.PlaceProj (Γ : LftCtx) : Ty → List Proj → Capa → Ty → PathElems → Prop where
  /-- PlaceProj-Base -/
  | base : ∀ {τ : Ty} {ps : List Proj} {ps' : PathElems} {k : Capa},
      ps = [] →
      ps' = [] →
      Ty.PlaceProj Γ τ ps k τ ps'
  /-- PlaceProj-Deref-Box -/
  | derefBox : ∀ {v τ τ' : Ty} {ps P : List Proj} {ps' Pi : PathElems} {k : Capa},
      v = .box τ →
      ps = Proj.deref :: P →
      ps' = PathElem.deref :: Pi →
      Ty.PlaceProj Γ τ P k τ' Pi →
      Ty.PlaceProj Γ v ps k τ' ps'
  /-- PlaceProj-Deref-MutableBorrow -/
  | derefMutBorrow : ∀ {v τ' : Ty} {α : Lifetime} {τ_p τ_c : Ty}
      {ps P : List Proj} {ps' Pi : PathElems} {k : Capa},
      v = .mutBorrow (some α) τ_p τ_c →
      ps = Proj.deref :: P →
      ps' = PathElem.deref :: Pi →
      Ty.PlaceProj Γ τ_c P k τ' Pi →
      (k ∈ ({Capa.mut, .immut, .noDerefShr} : Finset Capa) ∨
        ∃ β, k = .deref β ∧ LftLe Γ (some β) (some α)) →
      Ty.PlaceProj Γ v ps k τ' ps'
  /-- PlaceProj-Deref-SharedBorrow -/
  | derefShrBorrow : ∀ {v τ τ' : Ty} {α : Lifetime}
      {ps P : List Proj} {ps' Pi : PathElems} {k : Capa},
      v = .shrBorrow (some α) τ →
      ps = Proj.deref :: P →
      ps' = PathElem.deref :: Pi →
      Ty.PlaceProj Γ τ P k τ' Pi →
      (k = .immut ∨
        ∃ β, k = .deref β ∧ LftLe Γ (some β) (some α)) →
      Ty.PlaceProj Γ v ps k τ' ps'
  /-- PlaceProj-Enter-MutableLoan: a dead mutable loan is transparent and
      records a loan path element. -/
  | enterMutLoan : ∀ {v τ τ' : Ty} {α : Option Lifetime}
      {P : List Proj} {ps' Pi : PathElems} {k : Capa},
      v = .mutLoan α τ →
      ps' = PathElem.loan :: Pi →
      LftDead Γ α →
      Ty.PlaceProj Γ τ P k τ' Pi →
      Ty.PlaceProj Γ v P k τ' ps'
  /-- PlaceProj-Enter-SharedLoan: a shared loan is transparent for any
      capability other than `mut`. -/
  | enterShrLoan : ∀ {v τ τ' : Ty} {α : Option Lifetime}
      {P : List Proj} {ps' Pi : PathElems} {k : Capa},
      v = .shrLoan α τ →
      ps' = PathElem.loan :: Pi →
      k ≠ .mut →
      Ty.PlaceProj Γ τ P k τ' Pi →
      Ty.PlaceProj Γ v P k τ' ps'
  /-- PlaceProj-Enter-ReservedLoan -/
  | enterResLoan : ∀ {v τ τ_p τ_c τ_f : Ty} {α β : Option Lifetime}
      {P : List Proj} {ps' Pi : PathElems} {k : Capa},
      v = .resLoan α τ_p τ_c β τ_f →
      ps' = PathElem.loan :: Pi →
      LftLiveOpt Γ α →
      (k ∈ ({Capa.mut, .immut, .noDerefShr} : Finset Capa) ∨
        ∃ γ, k = .deref γ ∧ LftLe Γ (some γ) α) →
      Ty.PlaceProj Γ τ_c P k τ Pi →
      Ty.PlaceProj Γ v P k τ ps'
  /-- PlaceProj-Field-Tuple -/
  | fieldTuple : ∀ {v τ' : Ty} {τs : List Ty} {i : Nat}
      {ps P : List Proj} {ps' Pi : PathElems} {k : Capa},
      v = .tuple τs →
      ps = Proj.tupleField i :: P →
      ps' = PathElem.field i :: Pi →
      (hi : i < τs.length) →
      Ty.PlaceProj Γ τs[i] P k τ' Pi →
      Ty.PlaceProj Γ v ps k τ' ps'
  /-- PlaceProj-Field-Cons -/
  | fieldCons : ∀ {v τ' : Ty} {T : String} {n : Nat}
      {τs υs : List Ty} {f : Nat}
      {ps P : List Proj} {ps' Pi : PathElems} {k : Capa},
      v = .cons T n τs υs →
      ps = Proj.consField T n f :: P →
      ps' = PathElem.field f :: Pi →
      (hf : f < υs.length) →
      Ty.PlaceProj Γ υs[f] P k τ' Pi →
      Ty.PlaceProj Γ v ps k τ' ps'

/-- Place evaluation: under `Γ`, the place `p` of `Ω` is accessible with
    capability `k`, resolves to the path `π` and has type `τ'`. -/
@[rules_ext Ty.PlaceProj "Place", typst "jplaceg" [true, true, true, true, true, true]]
inductive Env.PlaceProj (Γ : LftCtx) (Ω : Env) (p : Place) (k : Capa)
    (τ' : Ty) (π : Path) : Prop where
  /-- Place-Base -/
  | base : ∀ {x : String} {P : List Proj} {i : Nat} {τ : Ty} {Pi : PathElems},
      p = ⟨x, P⟩ →
      π = ⟨i, Pi⟩ →
      Ω.pos x = some i →
      Ω.lookup i = some τ →
      Ty.PlaceProj Γ τ P k τ' Pi →
      Env.PlaceProj Γ Ω p k τ' π

/-! ### DocGen annotations -/
attribute [typst "kmut"] Capa.mut
attribute [typst "kimmut"] Capa.immut
attribute [typst "knoshrderef"] Capa.noDerefShr
attribute [typst "kderef"] Capa.deref
attribute [docRule "Base"] Ty.PlaceProj.base
attribute [docRule "Deref-Box"] Ty.PlaceProj.derefBox
attribute [docRule "Deref-MutableBorrow"] Ty.PlaceProj.derefMutBorrow
attribute [docRule "Deref-SharedBorrow"] Ty.PlaceProj.derefShrBorrow
attribute [docRule "Enter-MutableLoan"] Ty.PlaceProj.enterMutLoan
attribute [docRule "Enter-SharedLoan"] Ty.PlaceProj.enterShrLoan
attribute [docRule "Enter-ReservedLoan"] Ty.PlaceProj.enterResLoan
attribute [docRule "Field-Tuple"] Ty.PlaceProj.fieldTuple
attribute [docRule "Field-Cons"] Ty.PlaceProj.fieldCons
attribute [docRule "Base"] Env.PlaceProj.base

end BorrowCheck.BC

end
