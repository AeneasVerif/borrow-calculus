module

public import BorrowCheck.LLBCA.Proofs.Typing.SharedReservedAccess
public import BorrowCheck.LLBCA.Proofs.Typing.ReservedInitialProjection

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
  generalize hv₀ : Value.resBorrow res_b ℓ α₀ α p ts β₀ β f₀ f = v at h
  generalize ht₀ : BC.Value.mutBorrow (some γ) promise current = τ at h
  induction h with
  | resBorrow he hα hβ hmem hf hs =>
      subst hv₀ ht₀
      cases he
      exact ((BC.ExtSubtype.resBorrow_mutBorrow_dead hm hρ hs).leDead hα).not_live hv.1
  | resBorrowExists he hmρ hα hβ hmem hf hs =>
      subst hv₀ ht₀
      cases he
      exact hρ _ hmρ ((BC.ExtSubtype.resBorrow_mutBorrow_dead hm hρ hs).leDead hα)
  | existsSubsume =>
      /- TODO(exadt-w1): SharedSubtype-Exists-Subsume: the reserved borrow is seen at `τ₁` with
         `τ₁ ≤ &γ mut (promise | current)` in `shared-exists(ρ^?)`. Needs the statement
         generalised to a view followed by a BC chain (modes decreasing outwards through the
         SharedSubtype-Lower nodes): at SharedSubtype-ReservedBorrow(-Exists) the chain starts
         at the reserved-borrow head of live lifetime, so it lowers
         (`ExtSubtype.lower_loanHead`) and composes; the rules whose conclusion is a loan or
         reserved-borrow type (MutableLoan-Right, ReservedBorrow-Right, ReservedLoan-Dead-Right,
         Bot) then need the inversion of the chain (`ExtSubtype.mutBorrow_target_chain`). -/
      sorry
  | lower hm' hle _ ih =>
      exact ih (BC.ExtSubtypeMode.isShared_sharedExists _)
        (fun _ h hd => by cases h; exact hρ _ hm' (hd.leDead hle)) hv hv₀ ht₀
  | lit he | var he | mutBorrow he | mutBorrowExists he | cyclicMutBorrow he
  | cyclicMutBorrowExists he | deadMutBorrow he | deadMutBorrowExists he
  | shrBorrow he | deadShrBorrow he
  | mutLoan he | mutLoanExists he | virtualMutLoan he | virtualMutLoanExists he
  | cyclicMutLoan he | fakeMutLoan he | fakeMutLoanExists he
  | virtualMutLoanSkip he | fakeMutLoanSkip he | shrLoan he | cyclicResBorrow he
  | cyclicResBorrowExists he
  | activatedResBorrow he | activatedResBorrowSkip he
  | resLoan he | resLoanExists he | cyclicResLoan he | cyclicResLoanExists he
  | activatedResLoan he | activatedResLoanSkip he
  | box he | tuple he | botBot he | botEnter he
  | shrLoanLeft he
  | adt he | adtView he | cons he | symbolicElim he | symbolicSubtype he
  | ifThenElseTrue he | ifThenElseFalse he | fnPtr he | ghost he =>
      subst hv₀
      cases he
  | resBorrowRight he | resLoanDeadRight he | bot he | mutLoanRight he | shrLoanRight he =>
      subst ht₀
      cases he



end BorrowCheck.LLBCA

end
