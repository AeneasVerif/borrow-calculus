module

public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Constructors.ConstructorObservation
public import BorrowCheck.LLBCA.Proofs.Typing.ReservedViewBases

@[expose] public section

namespace BorrowCheck.LLBCA



/-- A reserved view can be observed as a mutable-borrow view when this actual
    value already supports a live mutable-borrow observation. -/
theorem SharedSubtypeVT.resBorrow_to_mutBorrow_of_live
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Α : BC.LftSet} {allow : Bool}
    {v : Value} {α : Option BC.LftVar} {β γ : Lifetime}
    {p f oldPromise oldCurrent : BC.Value}
    (hD : D.WellFormed) (hw : v.WellFormed D Δ Γ Α allow)
    (hv : v.AllValidLifetimes Γ)
    (hold : SharedSubtypeVT D Δ Γ v (.mutBorrow (some γ) oldPromise oldCurrent))
    (hlold : (BC.Value.mutBorrow (some γ) oldPromise oldCurrent).AllValidLifetimes Γ)
    (hlnew : (BC.Value.resBorrow α p (some β) f).AllValidLifetimes Γ)
    (hnew : SharedSubtypeVT D Δ Γ v (.resBorrow α p (some β) f)) :
    SharedSubtypeVT D Δ Γ v (.mutBorrow (some β) f p) := by
  have hwhole := hnew
  cases hnew with
  | symbolicElim he ht | symbolicSubtype he ht | ifThenElseTrue he ht | ifThenElseFalse he ht =>
      cases ht
  | resBorrow he ha hb hm hf hs =>
    -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
    sorry
  | resBorrowRight he hs =>
      cases he
      exact hs
  | activatedResBorrow he ht hs =>
      subst v; cases ht
      exact .activatedResBorrowSkip rfl hs
  | activatedResBorrowSkip he hs =>
      subst v
      have hold' := hold.activatedResBorrow_constructor hlold trivial (hold.wellFormed hD hw)
      exact .activatedResBorrowSkip rfl
        (SharedSubtypeVT.resBorrow_to_mutBorrow_of_live hD hw.2.1 hv.2.2.1 hold' hlold hlnew hs)
  | activatedResLoanSkip he hs =>
      subst v
      have hold' := hold.activatedResLoan_constructor hlold trivial (hold.wellFormed hD hw)
      exact .activatedResLoanSkip rfl
        (SharedSubtypeVT.resBorrow_to_mutBorrow_of_live hD hw.2.2.1 hv.2.2.1 hold' hlold hlnew hs)
  | virtualMutLoanSkip he hs
  | fakeMutLoanSkip he hs | botEnter he hs | shrLoanLeft he hs =>
      subst v
      have hold' := hold.constructor_child rfl hw hv hlold trivial
      have hc := hw.read_at (Value.preparationChild_read rfl)
      have hl := hv.read (Value.preparationChild_read rfl)
      exact (SharedSubtypeVT.resBorrow_to_mutBorrow_of_live hD hc hl hold' hlold hlnew hs).preparation_parent rfl
  | cyclicMutLoan he hm hs =>
    -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
    sorry
  | mutLoan he hle hm hs | virtualMutLoan he hle hm hs | cyclicResLoan he hle hm hs =>
    -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
    sorry
  | resLoan he hge hle hc hi hm hs =>
    -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
    sorry
  | lit he ht => cases ht
  | var he ht | mutBorrow he ht | cyclicMutBorrow he ht | deadMutBorrow he ht
  | shrBorrow he ht | deadShrBorrow he ht | fakeMutLoan he ht | shrLoan he ht
  | cyclicResBorrow he ht | activatedResLoan he ht | box he ht | tuple he ht
  | botBot he ht | adt he ht | cons he ht => cases ht
  | fnPtr he ht => cases ht
  | resLoanDeadRight ht | bot ht | mutLoanRight ht | shrLoanRight ht => cases ht
termination_by sizeOf v
decreasing_by
  all_goals
    remove_invImage_assumptions
    subst_vars
    simp_wf
    omega

theorem SharedSubtypeVT.activatedBorrow_reserved_current
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Α : BC.LftSet} {allow : Bool}
    {α β : Option Lifetime} {reservation : Option BC.LftVar} {observer : Lifetime}
    {p f promise future : BC.Value} {child : Value}
    (hD : D.WellFormed)
    (hw : (Value.activatedResBorrow α p β f child).WellFormed D Δ Γ Α allow)
    (hv : (Value.activatedResBorrow α p β f child).AllValidLifetimes Γ)
    (hβ : BC.LftLiveNonempty Γ β)
    (ht : (BC.Value.resBorrow reservation promise (some observer) future).AllValidLifetimes Γ)
    (h : SharedSubtypeVT D Δ Γ (.activatedResBorrow α p β f child)
      (.resBorrow reservation promise (some observer) future)) :
    SharedSubtypeVT D Δ Γ child (.mutBorrow (some observer) future promise) := by
  cases β with
  | none => cases hβ
  | some β =>
    -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
    sorry

end BorrowCheck.LLBCA

end
