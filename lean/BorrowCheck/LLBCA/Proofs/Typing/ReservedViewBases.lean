module

public import BorrowCheck.LLBCA.Proofs.Typing.SharedReservedAccess
public import BorrowCheck.LLBCA.Proofs.Typing.ReservedInitialProjection
public import BorrowCheck.BC.Proofs.Basic

@[expose] public section

namespace BorrowCheck.LLBCA

theorem SharedSubtypeVT.pendingBorrow_not_live_mutBorrow
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {ℓ : LoanId} {α₀ α β₀ γ : Lifetime} {β : Option Lifetime}
    {p f₀ f promise current : BC.Ty} {ts : List BC.Ty}
    (hv : (Value.resBorrow res_b ℓ α₀ α p ts β₀ β f₀ f).AllValidLifetimes Γ)
    (hγ : BC.LftLive Γ γ)
    (h : SharedSubtypeVT D Δ Γ (.resBorrow res_b ℓ α₀ α p ts β₀ β f₀ f)
      (.mutBorrow (some γ) promise current)) : False := by
  cases h with
  | resBorrow he hα hβ hm hf hs =>
      cases he
      exact ((hs.resBorrow_view hγ).1.leDead hα).not_live hv.1
  | @mutBorrowDeadRight _ _ _ α' _ _ he hd hc =>
      injection he with hα
      cases α' with
      | none => simp at hα
      | some a =>
          simp at hα
          subst hα
          exact hd.not_live hγ
  | lit he | var he | mutBorrow he | cyclicMutBorrow he | pinnedMutBorrow he | deadMutBorrow he
  | shrBorrow he | deadShrBorrow he
  | mutLoan he | virtualMutLoan he | cyclicMutLoan he | fakeMutLoan he
  | virtualMutLoanSkip he | fakeMutLoanSkip he | shrLoan he | cyclicResBorrow he
  | activatedResBorrow he | activatedResBorrowSkip he | resBorrowRight he
  | resLoan he | cyclicResLoan he | activatedResLoan he | activatedResLoanSkip he
  | resLoanDeadRight he | box he | tuple he | botBot he | botEnter he | deadMutBorrowEnter he
  | deadShrBorrowEnter he | bot he | shrBorrowDeadRight he
  | shrLoanLeft he | mutLoanRight he | shrLoanRight he
  | adt he | folded he | cons he | symbolicElim he | symbolicSubtype he
  | ifThenElseTrue he | ifThenElseFalse he | fnPtr he
  | variants he | consVariants he | variantsAdt he | variantsCons he => cases he



end BorrowCheck.LLBCA

end
