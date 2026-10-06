module

public import BorrowCheck.LLBC.Proofs.Sim.Weak.Subtyping.LoanUniqueness
public import BorrowCheck.LLBC.Proofs.Sim.Weak.Preservation
public import BorrowCheck.LLBCA.Proofs.RawRepresentationWrites
public import BorrowCheck.LLBCA.Proofs.ReadWriteSelf
public import BorrowCheck.LLBCA.Refinement

@[expose] public section

namespace BorrowCheck.LLBCA

theorem RawRefine.simInv_preservation {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω Ω' : Env} (h : RawRefine D Δ Γ Ω Ω')
    (hs : LLBC.SimInv D Δ Γ Ω) : LLBC.SimInv D Δ Γ Ω' := by
  induction h with
  | subtype hsub => exact ⟨hsub.weak_preservation hs.1, hsub.closedCycles hs.2⟩
  | eqModComp hrepr => exact ⟨hrepr.weak_preservation hs.1, hrepr.closedCycles hs.2⟩
  | refl he => subst he; exact hs
  | trans h₁ h₂ ih₁ ih₂ => exact ih₂ (ih₁ hs)

end BorrowCheck.LLBCA

end
