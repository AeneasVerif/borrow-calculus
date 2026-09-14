module

public import BorrowCheck.LLBCA.Path
public import BorrowCheck.BC.EvalRvalue
public import BorrowCheck.LLBCA.Subtyping
public import BorrowCheck.LLBCA.ToBC

@[expose] public section

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)

/-- Rebuild the BC-visible projection spine, choosing an exact physical
    conversion or writing the stored shared view. No invariant is asserted. -/
@[rules "LLBCα view update rules", "UpdateView",
  typst "jupdateview" [true, true, true, true, true, false, true, false, false]]
inductive RawUpdateView (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) :
    BC.LftSet → Finset LoanId → Value → Projs → BC.Value → Value → Prop where
  | base : ∀ {Α : BC.LftSet} {Λ : Finset LoanId}
      {v v' : Value} {P : Projs} {τ_n : BC.Value},
      P = [] →
      Subtype D Δ Γ Α Λ v v' →
      v'.toBC = τ_n →
      RawUpdateView D Δ Γ Α Λ v P τ_n v'
  | derefShrBorrow : ∀ {Α : BC.LftSet} {Λ : Finset LoanId}
      {v v' : Value} {P Q : Projs}
      {ℓ : LoanId} {P_b : Projs} {α₀ : Lifetime} {α : Option Lifetime}
      {τ₀ τ τ_n τ' τ'₀ τ_p : BC.Value} {Pi : BC.PathElems},
      v = .shrBorrow ℓ P_b α₀ τ₀ α τ →
      P = BC.Proj.deref :: Q →
      α ≠ none →
      BC.Access Γ τ Q .immut τ_p Pi →
      BC.Write τ Pi τ_n τ' →
      v' = .shrBorrow ℓ P_b α₀ τ'₀ α τ' →
      RawUpdateView D Δ Γ Α Λ v P τ_n v'
  | derefBox : ∀ {Α : BC.LftSet} {Λ : Finset LoanId}
      {v v' w w' : Value} {P Q : Projs} {τ_n : BC.Value},
      v = .box w →
      P = BC.Proj.deref :: Q →
      RawUpdateView D Δ Γ Α Λ w Q τ_n w' →
      v' = .box w' →
      RawUpdateView D Δ Γ Α Λ v P τ_n v'
  | derefMutBorrow : ∀ {Α : BC.LftSet} {Λ : Finset LoanId}
      {v v' v_c v'_c : Value} {P Q : Projs}
      {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p τ_n : BC.Value},
      v = .mutBorrow ℓ α₀ α τ_p v_c →
      P = BC.Proj.deref :: Q →
      RawUpdateView D Δ Γ ∅ Λ v_c Q τ_n v'_c →
      v' = .mutBorrow ℓ α₀ α τ_p v'_c →
      RawUpdateView D Δ Γ Α Λ v P τ_n v'
  | enterShrLoan : ∀ {Α : BC.LftSet} {Λ : Finset LoanId}
      {v v' w w' : Value} {P : Projs}
      {vis : Bool} {ℓ : LoanId} {α : Option Lifetime} {τ_n : BC.Value},
      v = .shrLoan vis ℓ α w →
      RawUpdateView D Δ Γ (if vis then insert α Α else Α) Λ w P τ_n w' →
      v' = .shrLoan vis ℓ α w' →
      RawUpdateView D Δ Γ Α Λ v P τ_n v'
  | enterFakeMutLoan : ∀ {Α : BC.LftSet} {Λ : Finset LoanId}
      {v v' w w' : Value} {P : Projs}
      {α : Option Lifetime} {τ_n : BC.Value},
      v = .fakeMutLoan α w →
      BC.LftDead Γ α →
      RawUpdateView D Δ Γ Α Λ w P τ_n w' →
      v' = .fakeMutLoan α w' →
      RawUpdateView D Δ Γ Α Λ v P τ_n v'
  | fieldTuple : ∀ {Α : BC.LftSet} {Λ : Finset LoanId}
      {v v' v_i v'_i : Value} {P Q : Projs}
      {vs : List Value} {i : Nat} {τ_n : BC.Value},
      v = .tuple vs →
      P = BC.Proj.field i :: Q →
      vs[i]? = some v_i →
      RawUpdateView D Δ Γ Α Λ v_i Q τ_n v'_i →
      v' = .tuple (vs.set i v'_i) →
      RawUpdateView D Δ Γ Α Λ v P τ_n v'
  | fieldAdt : ∀ {Α : BC.LftSet} {Λ : Finset LoanId}
      {v v' υ_f υ'_f : Value} {P Q : Projs}
      {T : String} {n? : Option Nat} {αs : List (Option Lifetime)}
      {τs : List BC.Value} {υs : List Value} {f : Nat} {τ_n : BC.Value},
      v = .adt T n? true αs τs υs →
      P = BC.Proj.field f :: Q →
      υs[f]? = some υ_f →
      RawUpdateView D Δ Γ Α Λ υ_f Q τ_n υ'_f →
      v' = .adt T n? true αs τs (υs.set f υ'_f) →
      RawUpdateView D Δ Γ Α Λ v P τ_n v'

/-- The indexed helper's single environment write, at the named binding. -/
@[rules_ext RawUpdateView "UpdateView",
  typst "jupdateviewp" [true, true, true, true, true, false, true]]
inductive RawUpdateViewPlace (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (Ω : Env)
    (place : BC.Place) (τ_n : BC.Value) (Ω' : Env) : Prop where
  | place : ∀ {i : Nat} {v v' : Value},
      Ω.findVarPos place.var = some i →
      Ω.lookup i = some v →
      RawUpdateView D Δ Γ ∅ Ω.loanSet v place.elems τ_n v' →
      EnvWrite Ω ⟨i, []⟩ v' Ω' →
      RawUpdateViewPlace D Δ Γ Ω place τ_n Ω'

attribute [docRule "Base"] RawUpdateView.base
attribute [docRule "Deref-SharedBorrow"] RawUpdateView.derefShrBorrow
attribute [docRule "Deref-Box"] RawUpdateView.derefBox
attribute [docRule "Deref-MutableBorrow"] RawUpdateView.derefMutBorrow
attribute [docRule "Enter-SharedLoan"] RawUpdateView.enterShrLoan
attribute [docRule "Enter-FakeMutableLoan"] RawUpdateView.enterFakeMutLoan
attribute [docRule "Field-Tuple"] RawUpdateView.fieldTuple
attribute [docRule "Field-Adt"] RawUpdateView.fieldAdt
attribute [docRule "Place"] RawUpdateViewPlace.place

end BorrowCheck.LLBCA

end
