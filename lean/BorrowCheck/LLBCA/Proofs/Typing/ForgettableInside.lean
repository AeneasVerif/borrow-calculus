module

public import BorrowCheck.LLBCA.Proofs.WellFormed

@[expose] public section

/-! LLBCα forgettability outside a borrow implies forgettability inside one (moved out of
ForgettableNative.lean so that the N3 transport, TransportHasTypeForget.lean, does not depend on
the backward transport of forgettability). Proof-only. -/

namespace BorrowCheck.LLBCA

/-- **Forgettability outside a borrow implies forgettability inside one** (LLBCα): the
    counterpart of `BC.ExtForgettable.inside_true`. -/
theorem ForgettableU.inside_true {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.ExtLftCtx}
    {μ : Option Lifetime} {Α : BC.LftSet} {Y U : Multiset Lifetime} {inside : Bool} {v : Value}
    (h : ForgettableU D Δ Γ μ Α Y U inside v) :
    ForgettableU D Δ Γ μ Α Y U true v := by
  apply ForgettableU.rec (t := h)
    (motive := fun Γ μ Α Y U _ v _ => ForgettableU D Δ Γ μ Α Y U true v)
  case fnPtr => intros; exact .fnPtr (by assumption)
  case ifThenElse =>
    intros
    rename_i hv _ hbc ih
    exact .ifThenElse hv ih hbc.inside_true
  case lit =>
    intros
    rename_i hv
    exact .lit hv
  case var =>
    intros
    rename_i hv htv
    exact .var hv htv
  case tuple =>
    intros
    rename_i hv hlenY hsumY hfund hlenU hsumU hUs _ ih
    exact .tuple hv hlenY hsumY hfund hlenU hsumU hUs ih
  case mutBorrow =>
    intros
    rename_i hv hY hcs hch hnf hc _
    exact .mutBorrow hv hY hcs hch hnf hc
  case deadMutBorrow =>
    intros
    rename_i hv hnf
    exact .deadMutBorrow hv hnf
  case mutLoan =>
    intros
    rename_i hv hbc
    exact .mutLoan hv hbc.inside_true
  case cyclicMutLoan =>
    intros
    rename_i hv hbc
    exact .cyclicMutLoan hv hbc.inside_true
  case cyclicMutBorrow =>
    intros
    rename_i hv hY hcs hch hin _
    exact .cyclicMutBorrow hv hY hcs hch hin
  case virtualMutLoan =>
    intros
    rename_i hv hbc _ ih
    exact .virtualMutLoan hv hbc.inside_true ih
  case fakeMutLoan =>
    intros
    rename_i hv _ _ ih
    exact .fakeMutLoan hv (Or.inl rfl) ih
  case shrLoan =>
    intros
    rename_i hv _ _ ih
    exact .shrLoan hv (fun _ => Or.inl rfl) ih
  case shrBorrow =>
    intros
    rename_i hv
    exact .shrBorrow hv
  case deadShrBorrow =>
    intros
    rename_i hv
    exact .deadShrBorrow hv
  case resLoan =>
    intros
    rename_i hv hY hcs hch hnf hc hbc _
    exact .resLoan hv hY hcs hch hnf hc hbc.inside_true
  case resBorrow =>
    intros
    rename_i hv hbcT hbcF
    exact .resBorrow hv (fun h => (hbcT h).inside_true) (fun h => (hbcF h).inside_true)
  case activatedResLoan =>
    intros
    rename_i hv hnf hbc _ ih
    exact .activatedResLoan hv hnf hbc.inside_true ih
  case ghost =>
    intros
    rename_i hv _ ih
    exact .ghost hv ih
  case activatedResBorrow =>
    intros
    rename_i hv hbc _ ih
    exact .activatedResBorrow hv hbc.inside_true ih
  case cyclicResLoan =>
    intros
    rename_i hv hbc
    exact .cyclicResLoan hv hbc.inside_true
  case cyclicResBorrow =>
    intros
    rename_i hv hbc
    exact .cyclicResBorrow hv hbc.inside_true
  case box =>
    intros
    rename_i hv hin _
    exact .box hv hin
  case adt =>
    intros
    rename_i hv hd hshape hlenτ hm hlenvs hclause hnil hγ hγcs hΓ' hlenY hlenU hconsY hnconsY hUs
      _ ih
    exact .adt hv hd hshape hlenτ hm hlenvs
      (fun hc => by
        obtain ⟨αs, hsome, hlenα, hforget⟩ := hclause hc
        exact ⟨αs, hsome, hlenα, hforget.inside_true⟩)
      hnil hγ hγcs hΓ' hlenY hlenU hconsY hnconsY hUs ih
  case bot =>
    intros
    rename_i hv
    exact .bot hv

end BorrowCheck.LLBCA

end
