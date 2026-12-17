module

public import BorrowCheck.BL.Spec.InterpLft
public import BorrowCheck.BL.Spec.Congr
public import BorrowCheck.BC.Proofs.AllValid

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.concreteInstances false

/-! Two namings whose atoms die together give equivalent shares; with a renaming of the names, the shares of a type
    and of its renaming. -/

namespace BorrowCheck.BL

open BorrowCheck.BC

/-- Liveness of a type's lifetimes transports along a renaming that sends live names to live names. -/
theorem Ty.LiveLifetimes.rename {Γ Γ' : LftCtx} {c : Lifetime → Lifetime} (hc : ∀ a ∈ Γ.live, c a ∈ Γ'.live)
    {τ : Ty} (h : τ.LiveLifetimes Γ) : (τ.substLifetimes c).LiveLifetimes Γ' := by
  rw [Ty.allLiveLifetimes_iff, Ty.allLifetimes_substLifetimes]
  refine Ty.allLifetimes_mono (fun α hα => ?_) τ h
  rcases α with _ | (a | b)
  · exact hα
  · exact hc a hα
  · trivial

end BorrowCheck.BL
