module

public import BorrowCheck.LLBCA.Proofs.Typing.SharedReservedAccess
public import BorrowCheck.LLBCA.Proofs.Typing.ReservedInitialProjection
public import BorrowCheck.LLBCA.Proofs.Ghost.MixedBorrowCurrent

@[expose] public section

namespace BorrowCheck.LLBCA

theorem SharedSubtypeVTP.pendingBorrow_not_live_mutBorrow
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ_b Γ : LLBCA.LftCtx}
    {ℓ : LoanId} {α₀ α β₀ γ : Lifetime} {β : Option Lifetime}
    {p f₀ f promise current : BC.Value} {ts : List BC.Value}
    (hv : (Value.resBorrow res_b ℓ α₀ α p ts β₀ β f₀ f).AllValidLifetimes Γ)
    (hγ : BC.LftLive Γ γ)
    (h : SharedSubtypeVTP Γ_b D Δ Γ (.resBorrow res_b ℓ α₀ α p ts β₀ β f₀ f)
      (.mutBorrow (some γ) promise current)) : False := by
  cases h with
  | resBorrow he hα hβ hm hf hs =>
      cases he
      exact ((hs.pkill.resBorrow_view hγ).1.leDead hα).not_live hv.1
  | lit he | var he | mutBorrow he | cyclicMutBorrow he | deadMutBorrow he
  | shrBorrow he | deadShrBorrow he
  | mutLoan he | virtualMutLoan he | cyclicMutLoan he | fakeMutLoan he
  | virtualMutLoanSkip he | fakeMutLoanSkip he | shrLoan he | cyclicResBorrow he
  | activatedResBorrow he | activatedResBorrowSkip he | resBorrowRight he
  | resLoan he | cyclicResLoan he | activatedResLoan he | activatedResLoanSkip he
  | resLoanDeadRight he | box he | tuple he | botBot he | botEnter he | bot he
  | shrLoanLeft he | mutLoanRight he | shrLoanRight he
  | adt he | cons he | symbolicElim he | symbolicSubtype he
  | ifThenElseTrue he | ifThenElseFalse he | fnPtr he => cases he



end BorrowCheck.LLBCA

end
