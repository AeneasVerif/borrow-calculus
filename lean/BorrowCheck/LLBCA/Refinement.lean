module

public import BorrowCheck.LLBCA.Path
public import BorrowCheck.LLBCA.Subtyping
public import BorrowCheck.LLBCA.CyclicRefinement

@[expose] public section

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)

/-- A compatibility-constrained representation change. Invariant-preserving choices are
    supplied by the simulation proof, not required by this judgement. -/
@[rules "LLBCα environment refinement", "Refine",
  typst "jrefine" [true, true, true, false, false]]
inductive RawDirectRefine (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx)
    (Ω Ω' : Env) : Prop where
  | physical : ∀ {i : Nat} {v v' : Value},
      Ω.lookup i = some v →
      Subtype D Δ Γ ∅ Ω.loanSet v v' →
      EnvWrite Ω ⟨i, []⟩ v' Ω' →
      RawDirectRefine D Δ Γ Ω Ω'
  | initial : ∀ {i : Nat} {v v' : Value} {Pi : PathElems}
      {ℓ : LoanId} {P_b : Projs} {α₀ : Lifetime} {τ₀ τ'₀ τ : BC.Value}
      {α : Option Lifetime},
      Ω.lookup i = some v →
      Read v Pi (.shrBorrow ℓ P_b α₀ τ₀ α τ) →
      BC.Compat D τ₀ τ'₀ →
      Write v Pi (.shrBorrow ℓ P_b α₀ τ'₀ α τ) v' →
      EnvWrite Ω ⟨i, []⟩ v' Ω' →
      RawDirectRefine D Δ Γ Ω Ω'
  | current : ∀ {i : Nat} {v v' : Value} {Pi : PathElems}
      {ℓ : LoanId} {P_b : Projs} {α₀ : Lifetime} {τ₀ τ τ' : BC.Value}
      {α : Option Lifetime},
      Ω.lookup i = some v →
      Read v Pi (.shrBorrow ℓ P_b α₀ τ₀ α τ) →
      BC.Compat D τ τ' →
      Write v Pi (.shrBorrow ℓ P_b α₀ τ₀ α τ') v' →
      EnvWrite Ω ⟨i, []⟩ v' Ω' →
      RawDirectRefine D Δ Γ Ω Ω'
  | cyclic : ∀ {i : Nat} {v v' : Value},
      Ω.lookup i = some v →
      RawCyclicRepr D v v' →
      EnvWrite Ω ⟨i, []⟩ v' Ω' →
      RawDirectRefine D Δ Γ Ω Ω'

/-- Reflexive-transitive closure of the reference's representation changes. -/
@[rules_ext RawDirectRefine "Refine" 4,
  typst "jrefinestar" [true, true, true, false, false]]
inductive RawRefine (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) :
    Env → Env → Prop where
  | refl : ∀ {Ω Ω' : Env},
      Ω' = Ω →
      RawRefine D Δ Γ Ω Ω'
  | step : ∀ {Ω₀ Ω₁ Ω₂ : Env},
      RawDirectRefine D Δ Γ Ω₀ Ω₁ →
      RawRefine D Δ Γ Ω₁ Ω₂ →
      RawRefine D Δ Γ Ω₀ Ω₂

attribute [docRule "Physical"] RawDirectRefine.physical
attribute [docRule "Initial"] RawDirectRefine.initial
attribute [docRule "Current"] RawDirectRefine.current
attribute [docRule "Cyclic"] RawDirectRefine.cyclic
attribute [docRule "Refl"] RawRefine.refl
attribute [docRule "Step"] RawRefine.step

end BorrowCheck.LLBCA

end
