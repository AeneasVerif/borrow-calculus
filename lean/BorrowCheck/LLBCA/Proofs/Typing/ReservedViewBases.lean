module

public import BorrowCheck.LLBCA.Proofs.Typing.SharedReservedAccess
public import BorrowCheck.LLBCA.Proofs.Typing.ReservedInitialProjection
public import BorrowCheck.LLBCA.Proofs.Typing.SharedSpineInversion

@[expose] public section

namespace BorrowCheck.LLBCA

/-- A pending reserved borrow with a live initial lifetime is not seen as a mutable
    borrow. In `shared-exists(ρ^?)` the reserved-borrow view is anchored at
    `ρ^?` (SharedSubtype-ReservedBorrow-Exists), which must then not be dead. -/
theorem SharedSubtypeVT.pendingBorrow_not_live_mutBorrow
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {m : BC.ExtSubtypeMode}
    {ℓ : LoanId} {α₀ α β₀ γ : Lifetime} {β : Option Lifetime}
    {p f₀ f promise current : BC.Value} {ts : List BC.Value}
    (hm : m.IsShared) (hρ : ∀ ρ, m = .sharedExists ρ → ¬ BC.LftDead Γ ρ)
    (hv : (Value.resBorrow res_b ℓ α₀ α p ts β₀ β f₀ f).AllValidLifetimes Γ)
    (h : SharedSubtypeVT D Δ Γ m (.resBorrow res_b ℓ α₀ α p ts β₀ β f₀ f)
      (.mutBorrow (some γ) promise current)) : False := by
  exact h.resBorrow_not_mutBorrowSpine (fun hd => hd.not_live hv.1) rfl (BC.Ctx.Le.refl _) hm
    hρ trivial

end BorrowCheck.LLBCA

end
