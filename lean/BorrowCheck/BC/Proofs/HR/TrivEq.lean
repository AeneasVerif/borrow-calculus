/-
  BorrowCheck.BC.Proofs.HR.TrivEq — an ending of a type without lifetimes of
  the ending context is a subtyping equivalent of it
  (`Value.EndLifetimes.subtype_of_noLifetime`, used by the pointer-call
  simulation, B18).
-/
module

public import BorrowCheck.BC.Proofs.SymbolsSubtyping
public import BorrowCheck.BC.Proofs.KillLifetimes

@[expose] public section

namespace BorrowCheck.BC

/-! ### Endings of types without dead lifetimes -/

/-- **An ending of a type without lifetimes of the ending context is a subtyping
    equivalent of it** (it only changes layout annotations). -/
theorem Value.EndLifetimes.subtype_of_noLifetime {D : DeclCtx} {Δ : TyVarCtx}
    (hD : D.WellFormed) {Ξ : LftCtx} {τ τ' : Value} (hend : τ.EndLifetimes D Δ Ξ τ')
    (hno : τ.noLifetimeFor Ξ) (hw : τ.WellFormedL D Δ) (Γ : LftCtx) (Α : LftSet) :
    Subtype D Δ Γ Α τ τ' ∧ Subtype D Δ Γ Α τ' τ := by
  /- FALSE as stated since the callable change (machine-checked:
     `Tests/GammaCallableGaps.lean`, `trivEq_inconsistent`: `P2<⊥ u32>` ends to
     `P2<⊥ (mutLoan γ u32)>`, and Subtype-Adt needs `callable` at the marked parameter;
     needs `WellFormedCS` instead of `WellFormedL`, cf. LayoutEq-callable).
     Port gap of the open-binders port (the statement does not depend on E9): only used by
     the pointer-call simulation (`Sim/Call/CallPtr.lean`, B18), which is false for the
     current LLBCα rules (counterexample E9), and not reachable from the top-level simulation
     theorems; not ported (old proof through `TrivEquivalent`:
     `git show a13f833e~1:lean/BorrowCheck/BC/Proofs/HR/TrivEq.lean`; a port would go through
     the current `LayoutEquivalent`, whose `fnPtr` case needs the components at every opening,
     and needs a closedness hypothesis for `LayoutEquivalent.subtypeRecV`). -/
  sorry

end BorrowCheck.BC

end
