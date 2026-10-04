module

public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Constructors.ConstructorObservation
public import BorrowCheck.LLBCA.Proofs.Typing.ReservedViewBases

@[expose] public section

namespace BorrowCheck.LLBCA

/-- A reserved view can be observed as a mutable-borrow view when this actual
    value already supports a live mutable-borrow observation. -/
theorem SharedSubtypeVT.resBorrow_to_mutBorrow_of_live
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Α : BC.LftSet} {allow : Bool}
    {v : Value} {α : Option Lifetime} {β γ : Lifetime}
    {p f oldPromise oldCurrent : BC.Value}
    (hD : D.WellFormed) (hw : v.WellFormed D Δ Γ S Α allow)
    (hv : v.AllValidLifetimes Γ)
    (hold : SharedSubtypeVT D Δ Γ S v (.mutBorrow (some γ) oldPromise oldCurrent))
    (hlold : (BC.Value.mutBorrow (some γ) oldPromise oldCurrent).AllValidLifetimes Γ)
    (hlnew : (BC.Value.resBorrow α p (some β) f).AllValidLifetimes Γ)
    (hnew : SharedSubtypeVT D Δ Γ S v (.resBorrow α p (some β) f)) :
    SharedSubtypeVT D Δ Γ S v (.mutBorrow (some β) f p) := by
  have hwhole := hnew
  cases hnew with
  | symbolicElim he ht | symbolicSubtype he ht | ifThenElseTrue he ht | ifThenElseFalse he ht
  | ifThenElseKnownIntroTrue ht | ifThenElseKnownIntroFalse ht =>
      cases ht
  | ifThenElseElim he hs ho =>
      subst he
      cases hold with
      | ifThenElseElim he hc ht =>
          cases he
          simp only [ResolvedSharedSubtype, SymbolFacts.resolve] at ho ht
          have hother := BC.SharedSubtype.resBorrow_to_mutBorrow ho
            (SymbolFacts.wellFormed_resolve hD _ hw.2.1) hlnew.2.1 ht hlold.1
          exact .ifThenElseElim rfl
            (SharedSubtypeVT.resBorrow_to_mutBorrow_of_live hD hw.1 hv.1 hc hlold hlnew hs)
            (by simp only [ResolvedSharedSubtype, SymbolFacts.resolve]; exact hother)
      | ifThenElseKnownElim he hg hc =>
          cases he
          exact .ifThenElseKnownElim rfl hg
            (SharedSubtypeVT.resBorrow_to_mutBorrow_of_live hD hw.1 hv.1 hc hlold hlnew hs)
      | mutBorrowDeadRight he hd hc =>
          cases he
          exact (hd.not_live hlold.1).elim
      | ifThenElseTrue he ht | ifThenElseFalse he ht | ifThenElseKnownIntroTrue ht
      | ifThenElseKnownIntroFalse ht => cases ht
      | lit he | var he | tuple he | mutBorrow he | cyclicMutBorrow he
      | deadMutBorrow he | deadMutBorrowSkip he | shrBorrow he | deadShrBorrow he
      | deadShrBorrowSkip he | mutLoan he | virtualMutLoan he | cyclicMutLoan he
      | fakeMutLoan he | virtualMutLoanSkip he | fakeMutLoanSkip he
      | shrLoan he | box he | botBot he | botEnter he | adt he | cons he | shrLoanLeft he
      | resLoan he | resBorrow he | cyclicResLoan he | cyclicResBorrow he
      | activatedResLoan he | activatedResBorrow he | activatedResLoanSkip he
      | activatedResBorrowSkip he | symbolicElim he | symbolicSubtype he => cases he
      | bot he | mutLoanRight he | shrLoanRight he | shrBorrowDeadRight he
      | resLoanDeadRight he | resBorrowDeadRight he => cases he
  | ifThenElseKnownElim he hg hs =>
      subst he
      exact .ifThenElseKnownElim rfl hg
        (SharedSubtypeVT.resBorrow_to_mutBorrow_of_live hD hw.1 hv.1
          (hold.conditional_constructor_child rfl hlold trivial) hlold hlnew hs)
  | resBorrow he ha hb hm hf hs =>
      subst v
      exact (hold.pendingBorrow_not_live_mutBorrow hv hlold.1).elim
  | resBorrowDeadRight he hs =>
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
  | deadMutBorrowSkip he hs | deadShrBorrowSkip he hs | virtualMutLoanSkip he hs
  | fakeMutLoanSkip he hs | botEnter he hs | shrLoanLeft he hs =>
      subst v
      have hold' := hold.constructor_child rfl hw hv hlold trivial
      have hc := hw.read_at (Value.preparationChild_read rfl)
      have hl := hv.read (Value.preparationChild_read rfl)
      exact (SharedSubtypeVT.resBorrow_to_mutBorrow_of_live hD hc hl hold' hlold hlnew hs).preparation_parent rfl
  | cyclicMutLoan he hm hs =>
      subst v
      have hbaseOld := hold.cml_constructor_base rfl hw hD hlold trivial
      have hbaseNew := hwhole.cml_constructor_base rfl hw hD hlnew trivial
      simp only [ResolvedSharedSubtype, SymbolFacts.resolve] at hbaseOld hbaseNew
      have hbase := hbaseNew.resBorrow_to_mutBorrow
        (SymbolFacts.wellFormed_resolve hD _ hw.2.2.1) hlnew.2.1 hbaseOld hlold.1
      have hnewW := BC.Value.WellFormed.resBorrow_iff.mp (hwhole.wellFormed hD hw)
      exact .cyclicMutLoan (β := none) rfl (List.mem_cons_self)
        (by
          simp only [ResolvedSharedSubtype, SymbolFacts.resolve]
          exact .mutLoanDeadLeft rfl rfl .empty hbase)
        (BC.Value.WellFormed.mutBorrow_iff.mpr ⟨hnewW.1.symm, hnewW.2.2, hnewW.2.1⟩)
  | mutLoan he hle hm hs | virtualMutLoan he hle hm hs | cyclicResLoan he hle hm hs =>
      subst v
      simp only [ResolvedSharedSubtype, SymbolFacts.resolve] at hs
      exact (((hs.mutLoan_to_resBorrow_dead hlnew.2.1).leDead hle).not_live hv.1).elim
  | resLoan he hge hle hc hi hm hs =>
      subst v
      simp only [ResolvedSharedSubtype, SymbolFacts.resolve] at hs
      exact (((hs.resLoan_to_resBorrow_dead hlnew.2.1).leDead hle).not_live hv.2.2.1).elim
  | lit he ht => cases ht
  | var he ht | mutBorrow he ht | cyclicMutBorrow he ht | deadMutBorrow he ht
  | shrBorrow he ht | deadShrBorrow he ht | fakeMutLoan he ht | shrLoan he ht
  | cyclicResBorrow he ht | activatedResLoan he ht | box he ht | tuple he ht
  | botBot he ht | adt he ht | cons he ht => cases ht
  | resLoanDeadRight ht | bot ht | mutLoanRight ht | shrLoanRight ht
  | mutBorrowDeadRight ht | shrBorrowDeadRight ht => cases ht
termination_by sizeOf v
decreasing_by
  all_goals
    remove_invImage_assumptions
    subst_vars
    simp_wf
    omega

theorem SharedSubtypeVT.activatedBorrow_reserved_current
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Α : BC.LftSet} {allow : Bool}
    {α β reservation : Option Lifetime} {observer : Lifetime}
    {p f promise future : BC.Value} {child : Value}
    (hD : D.WellFormed)
    (hw : (Value.activatedResBorrow α p β f child).WellFormed D Δ Γ S Α allow)
    (hv : (Value.activatedResBorrow α p β f child).AllValidLifetimes Γ)
    (hβ : BC.LftLiveNonempty Γ β)
    (ht : (BC.Value.resBorrow reservation promise (some observer) future).AllValidLifetimes Γ)
    (h : SharedSubtypeVT D Δ Γ S (.activatedResBorrow α p β f child)
      (.resBorrow reservation promise (some observer) future)) :
    SharedSubtypeVT D Δ Γ S child (.mutBorrow (some observer) future promise) := by
  cases β with
  | none => cases hβ
  | some β =>
      have hold : SharedSubtypeVT D Δ Γ S child (.mutBorrow (some β) f p) :=
        SharedSubtypeVT.trans hD hw.2.1 (hw.2.1.shared_toBC hD)
          (hw.2.2.toShared hD hw.2.1.toBC)
      have hlold : (BC.Value.mutBorrow (some β) f p).AllValidLifetimes Γ :=
        ⟨hv.2.1, hv.2.2.2.2, hv.2.2.2.1⟩
      cases h with
      | symbolicElim he | symbolicSubtype he | ifThenElseTrue he | ifThenElseFalse he
      | ifThenElseElim he | ifThenElseKnownElim he | ifThenElseKnownIntroTrue he
      | ifThenElseKnownIntroFalse he => cases he
      | activatedResBorrow he htarget hc => cases he; cases htarget; exact hc
      | activatedResBorrowSkip he hc =>
          cases he
          exact SharedSubtypeVT.resBorrow_to_mutBorrow_of_live hD hw.2.1 hv.2.2.1 hold hlold ht hc
      | resBorrowDeadRight he hc =>
          cases he
          exact hc.activatedResBorrow_constructor ⟨ht.2.1, ht.2.2.2, ht.2.2.1⟩
            trivial (hc.wellFormed hD hw)
      | lit he htarget => cases htarget
      | var he htarget | mutBorrow he htarget | cyclicMutBorrow he htarget
      | deadMutBorrow he htarget | shrBorrow he htarget | deadShrBorrow he htarget
      | fakeMutLoan he htarget | shrLoan he htarget | cyclicResBorrow he htarget
      | activatedResLoan he htarget | box he htarget | tuple he htarget
      | botBot he htarget | adt he htarget | cons he htarget => cases htarget
      | resBorrow he | resLoan he | cyclicResLoan he | cyclicMutLoan he
      | mutLoan he | virtualMutLoan he | activatedResLoanSkip he
      | deadMutBorrowSkip he | deadShrBorrowSkip he | virtualMutLoanSkip he
      | fakeMutLoanSkip he | botEnter he | shrLoanLeft he => cases he
      | resLoanDeadRight he | bot he | mutLoanRight he | shrLoanRight he
      | mutBorrowDeadRight he | shrBorrowDeadRight he => cases he

end BorrowCheck.LLBCA

end
