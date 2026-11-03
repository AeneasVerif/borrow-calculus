/-
  BorrowCheck.LLBCA.Proofs.CheckedRefinement — Checked environment refinement

  Proof-side witnesses for the lightweight rules in
  `doc/Proofs/llbca.typ`, § Environment refinement.
-/
module

public import BorrowCheck.LLBCA.WellFormed
public import BorrowCheck.LLBCA.Proofs.Linkage
public import BorrowCheck.LLBCA.Proofs.CheckedCyclicRefinement

@[expose] public section

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)

/-- Check one complete replacement against the source `Ω`. The root is strict;
    named payloads retain their stronger frozen check through `WellFormed`. A root outside
    the current frame keeps the framing rule (`doc/Proofs/llbca.typ`, § Environments): if the
    replaced value satisfies its three conditions at `hidden(Γ) ∖ lists(Ω)`, so does `v'`. -/
@[typst "pcheckbinding" [true, true, true, true, true, true] false]
def CheckBinding (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx)
    (Ω : Env) (i : Nat) (v' : Value) : Prop :=
  ∃ b v, Ω.bindings[i]? = some (b, v) ∧
    v'.WellFormed D Δ Γ ∅ false ∧
    v'.AllValidLifetimes Γ ∧
    v'.MutBorrowLinked D Δ Γ Ω ∧
    v'.SharedBorrowLinked D Δ Γ Ω ∧
    (b = .anon → Forgettable D Δ Γ ∅ false v') ∧
    (Ω.curFrame.bindings.length ≤ i →
      v.toBC.lifetimes ⊆ Γ.frozen → v.InitsFrozen Γ.toLftCtx (Γ.hidden \ Ω.hiddenLists) →
      v.InitsKept Γ.toLftCtx (Γ.hidden \ Ω.hiddenLists) →
      v'.toBC.lifetimes ⊆ Γ.frozen ∧ v'.InitsFrozen Γ.toLftCtx (Γ.hidden \ Ω.hiddenLists) ∧
        v'.InitsKept Γ.toLftCtx (Γ.hidden \ Ω.hiddenLists))

/-- The exact physical spine `R_Γ(v, Pi, w)` used only by current-view refinement.
    Initial-view refinement instead uses unrestricted physical `Read`/`Write`. -/
@[typst "pcurrentviewspine" [true, true, true, true] false]
def CurrentViewSpine (Γ : LftCtx) : Value → PathElems → Value → Prop
  | v, [], w => v = w
  | .box v, .deref :: Pi, w => CurrentViewSpine Γ v Pi w
  | .mutBorrow _ _ _ _ _ v, .deref :: Pi, w => CurrentViewSpine Γ v Pi w
  | .shrLoan _ _ _ v, .loan :: Pi, w => CurrentViewSpine Γ v Pi w
  | .fakeMutLoan α v, .loan :: Pi, w =>
      BC.LftDead Γ α ∧ CurrentViewSpine Γ v Pi w
  | .tuple vs, .field f :: Pi, w =>
      ∃ h : f < vs.length, CurrentViewSpine Γ vs[f] Pi w
  | .adt _ _ true _ _ vs _ _, .field f :: Pi, w =>
      ∃ h : f < vs.length, CurrentViewSpine Γ vs[f] Pi w
  | _, _, _ => False

/-- One checked representation or shared-view refinement of a complete binding. -/
@[typst "jcheckedrefine" [true, true, true, false, false]]
inductive DirectRefine (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx)
    (Ω Ω' : Env) : Prop where
  | physical : ∀ {i : Nat} {v v' : Value},
      Ω.lookup i = some v →
      Subtype D Δ Γ ∅ Ω.loanSet v v' →
      CheckBinding D Δ Γ Ω i v' →
      EnvWrite Ω ⟨i, []⟩ v' Ω' →
      DirectRefine D Δ Γ Ω Ω'
  | initial : ∀ {i : Nat} {v v' : Value} {Pi : PathElems}
      {ℓ : LoanId} {α₀ : Lifetime} {τ₀ τ'₀ τ : BC.Value}
      {α : Option Lifetime},
      Ω.lookup i = some v →
      Read v Pi (.shrBorrow ℓ α₀ τ₀ α τ) →
      BC.SharedSubtype D Δ.toBC Γ τ'₀ τ₀ →
      BC.SharedSubtype D Δ.toBC Γ τ'₀ τ →
      Write v Pi (.shrBorrow ℓ α₀ τ'₀ α τ) v' →
      CheckBinding D Δ Γ Ω i v' →
      EnvWrite Ω ⟨i, []⟩ v' Ω' →
      DirectRefine D Δ Γ Ω Ω'
  | current : ∀ {i : Nat} {v v' : Value} {Pi : PathElems}
      {ℓ : LoanId} {α₀ : Lifetime} {τ₀ τ τ' : BC.Value}
      {α : Option Lifetime},
      Ω.lookup i = some v →
      CurrentViewSpine Γ v Pi (.shrBorrow ℓ α₀ τ₀ α τ) →
      α ≠ none →
      BC.SharedSubtype D Δ.toBC Γ τ₀ τ' →
      BC.SharedSubtype D Δ.toBC Γ τ' τ →
      Write v Pi (.shrBorrow ℓ α₀ τ₀ α τ') v' →
      CheckBinding D Δ Γ Ω i v' →
      EnvWrite Ω ⟨i, []⟩ v' Ω' →
      DirectRefine D Δ Γ Ω Ω'
  | cyclic : ∀ {i : Nat} {v v' : Value},
      Ω.lookup i = some v →
      CyclicRepr D Δ Γ v v' →
      CheckBinding D Δ Γ Ω i v' →
      CyclicPairs D Δ Γ v' →
      EnvWrite Ω ⟨i, []⟩ v' Ω' →
      DirectRefine D Δ Γ Ω Ω'

/-- The reflexive-transitive closure of checked environment refinement. -/
@[typst "jcheckedrefinestar" [true, true, true, false, false]]
inductive Refine (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) :
    Env → Env → Prop where
  | refl : ∀ {Ω Ω' : Env},
      Ω' = Ω →
      Refine D Δ Γ Ω Ω'
  | step : ∀ {Ω₀ Ω₁ Ω₂ : Env},
      DirectRefine D Δ Γ Ω₀ Ω₁ →
      Refine D Δ Γ Ω₁ Ω₂ →
      Refine D Δ Γ Ω₀ Ω₂

end BorrowCheck.LLBCA

end
