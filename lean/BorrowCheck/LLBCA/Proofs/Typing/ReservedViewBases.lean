module

public import BorrowCheck.LLBCA.Proofs.Typing.SharedReservedAccess
public import BorrowCheck.LLBCA.Proofs.Typing.ReservedInitialProjection

@[expose] public section

namespace BorrowCheck.LLBCA

theorem SharedSubtypeVT.pendingBorrow_not_live_mutBorrow
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {S : SymbolFacts}
    {ℓ : LoanId} {α₀ α β₀ γ : Lifetime} {β : Option Lifetime}
    {p f promise current : BC.Value} {ts : List BC.Value}
    (hv : (Value.resBorrow res_b ℓ α₀ α p ts β₀ β f).AllValidLifetimes Γ)
    (hγ : BC.LftLive Γ γ)
    (h : SharedSubtypeVT D Δ Γ S (.resBorrow res_b ℓ α₀ α p ts β₀ β f)
      (.mutBorrow (some γ) promise current)) : False := by
  cases h with
  | resBorrow he hα hβ hm hf hs =>
      cases he
      unfold ResolvedSharedSubtype at hs
      simp only [SymbolFacts.resolve] at hs
      exact ((hs.resBorrow_view hγ).1.leDead hα).not_live hv.1
  | mutBorrowDeadRight he hd hc =>
      cases he
      exact hd.not_live hγ
  | lit he | var he | mutBorrow he | cyclicMutBorrow he | deadMutBorrow he
  | deadMutBorrowSkip he | shrBorrow he | deadShrBorrow he | deadShrBorrowSkip he
  | mutLoan he | virtualMutLoan he | cyclicMutLoan he | fakeMutLoan he
  | virtualMutLoanSkip he | fakeMutLoanSkip he | shrLoan he | cyclicResBorrow he
  | activatedResBorrow he | activatedResBorrowSkip he | resBorrowDeadRight he
  | resLoan he | cyclicResLoan he | activatedResLoan he | activatedResLoanSkip he
  | resLoanDeadRight he | box he | tuple he | botBot he | botEnter he | bot he
  | shrLoanLeft he | mutLoanRight he | shrLoanRight he | shrBorrowDeadRight he
  | adt he | cons he | symbolicElim he | symbolicSubtype he
  | ifThenElseTrue he | ifThenElseFalse he | ifThenElseElim he
  | ifThenElseKnownElim he | ifThenElseKnownIntroTrue he | ifThenElseKnownIntroFalse he =>
      cases he

theorem SharedSubtypeVT.pendingBorrow_initial_current
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {S : SymbolFacts} {Α : BC.LftSet} {allow : Bool}
    {ℓ : LoanId} {α₀ α β₀ γ : Lifetime} {β reservation : Option Lifetime}
    {p f promise future : BC.Value} {ts : List BC.Value}
    (hD : D.WellFormed)
    (hw : (Value.resBorrow res_b ℓ α₀ α p ts β₀ β f).WellFormed D Δ Γ S Α allow)
    (hv : (Value.resBorrow res_b ℓ α₀ α p ts β₀ β f).AllValidLifetimes Γ)
    (hγ : BC.LftLive Γ γ)
    (h : SharedSubtypeVT D Δ Γ S (.resBorrow res_b ℓ α₀ α p ts β₀ β f)
      (.resBorrow reservation promise (some γ) future)) :
    ResolvedSharedSubtype D Δ.toBC Γ S p promise := by
  cases h with
  | resBorrow he hα hβ hm hf hs =>
      cases he
      have hwp := hw.2.2.2.2.2.2.1
      have hp := (hw.2.2.2.2.1.mem_subtype hm).toShared hD hwp
      unfold ResolvedSharedSubtype at hs
      simp only [SymbolFacts.resolve] at hs
      exact BC.SharedSubtype.transRule (ResolvedSharedSubtype.of_sharedSubtype hD S hp hwp)
        (hs.resBorrow_components hγ).2.2.2
  | resBorrowDeadRight he hi =>
      cases he
      exact (hi.pendingBorrow_not_live_mutBorrow hv hγ).elim
  | lit he | var he | mutBorrow he | cyclicMutBorrow he | deadMutBorrow he
  | deadMutBorrowSkip he | shrBorrow he | deadShrBorrow he | deadShrBorrowSkip he
  | mutLoan he | virtualMutLoan he | cyclicMutLoan he | fakeMutLoan he
  | virtualMutLoanSkip he | fakeMutLoanSkip he | shrLoan he | cyclicResBorrow he
  | activatedResBorrow he | activatedResBorrowSkip he | mutBorrowDeadRight he
  | resLoan he | cyclicResLoan he | activatedResLoan he | activatedResLoanSkip he
  | resLoanDeadRight he | box he | tuple he | botBot he | botEnter he | bot he
  | shrLoanLeft he | mutLoanRight he | shrLoanRight he | shrBorrowDeadRight he
  | adt he | cons he | symbolicElim he | symbolicSubtype he
  | ifThenElseTrue he | ifThenElseFalse he | ifThenElseElim he
  | ifThenElseKnownElim he | ifThenElseKnownIntroTrue he | ifThenElseKnownIntroFalse he =>
      cases he

theorem SharedSubtypeVT.cyclicBorrow_live_current
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {S : SymbolFacts} {Α : BC.LftSet} {allow : Bool}
    {ℓ : LoanId} {β₀ γ : Lifetime} {β : Option Lifetime}
    {p f promise current : BC.Value} {ts : List BC.Value}
    (hD : D.WellFormed)
    (hw : (Value.cyclicResBorrow ℓ β₀ β f p ts).WellFormed D Δ Γ S Α allow)
    (hγ : BC.LftLive Γ γ)
    (h : SharedSubtypeVT D Δ Γ S (.cyclicResBorrow ℓ β₀ β f p ts)
      (.mutBorrow (some γ) promise current)) :
    ResolvedSharedSubtype D Δ.toBC Γ S p current := by
  cases h with
  | cyclicResBorrow he ht hβ hm hf hs =>
      cases he; cases ht
      have hwp := hw.2.2.2.2.1
      exact BC.SharedSubtype.transRule
        (ResolvedSharedSubtype.of_sharedSubtype hD S ((hw.2.2.1.mem_subtype hm).toShared hD hwp) hwp)
        hs
  | mutBorrowDeadRight he hd hc =>
      cases he
      exact (hd.not_live hγ).elim
  | lit he | var he | mutBorrow he | cyclicMutBorrow he | deadMutBorrow he
  | deadMutBorrowSkip he | shrBorrow he | deadShrBorrow he | deadShrBorrowSkip he
  | mutLoan he | virtualMutLoan he | cyclicMutLoan he | fakeMutLoan he
  | virtualMutLoanSkip he | fakeMutLoanSkip he | shrLoan he | resBorrow he
  | activatedResBorrow he | activatedResBorrowSkip he | resBorrowDeadRight he
  | resLoan he | cyclicResLoan he | activatedResLoan he | activatedResLoanSkip he
  | resLoanDeadRight he | box he | tuple he | botBot he | botEnter he | bot he
  | shrLoanLeft he | mutLoanRight he | shrLoanRight he | shrBorrowDeadRight he
  | adt he | cons he | symbolicElim he | symbolicSubtype he
  | ifThenElseTrue he | ifThenElseFalse he | ifThenElseElim he
  | ifThenElseKnownElim he | ifThenElseKnownIntroTrue he | ifThenElseKnownIntroFalse he =>
      cases he

end BorrowCheck.LLBCA

end
