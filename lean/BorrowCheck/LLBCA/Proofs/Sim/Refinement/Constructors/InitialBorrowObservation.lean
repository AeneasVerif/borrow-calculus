module

public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Constructors.ConstructorObservation
public import BorrowCheck.LLBCA.Proofs.Typing.ReservedViewBases
public import BorrowCheck.LLBCA.Proofs.Sim.Paths.BCUnfold
public import BorrowCheck.BC.Proofs.Basic

@[expose] public section

namespace BorrowCheck.LLBCA



private theorem resBorrow_observer_inj {α : Option BC.LftVar} {p f q g : BC.Ty}
    {β : Lifetime} {α' β' : Option Lifetime}
    (h : BC.Ty.resBorrow α p (some (.free β)) f =
      .resBorrow (α' >>= fun a => pure (BC.LftVar.free a)) q
        (β' >>= fun a => pure (BC.LftVar.free a)) g) :
    q = p ∧ β' = some β ∧ g = f := by
  injection h with h₁ h₂ h₃ h₄
  exact ⟨h₂.symm, (BC.LftVar.some_free_eq_monadLift.mp h₃).symm, h₄.symm⟩

/-- A reserved view can be observed as a mutable-borrow view when this actual
    value already supports a live mutable-borrow observation. -/
theorem SharedSubtypeVT.resBorrow_to_mutBorrow_of_live
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Α : BC.LftSet} {allow : Bool}
    {v : Value} {α : Option BC.LftVar} {β γ : Lifetime}
    {p f oldPromise oldCurrent : BC.Ty}
    (hD : D.WellFormed) (hw : v.WellFormed D Δ Γ Α allow)
    (hv : v.AllValidLifetimes Γ)
    (hold : SharedSubtypeVT D Δ Γ v (.mutBorrow (some γ) oldPromise oldCurrent))
    (hlold : (BC.Ty.mutBorrow (some γ) oldPromise oldCurrent).ValidLifetimes Γ)
    (hlnew : (BC.Ty.resBorrow α p (some β) f).ValidLifetimes Γ)
    (hnew : SharedSubtypeVT D Δ Γ v (.resBorrow α p (some β) f)) :
    SharedSubtypeVT D Δ Γ v (.mutBorrow (some β) f p) := by
  obtain ⟨a, rfl⟩ := BC.LftVar.exists_monadLift_of_closed (hnew.closed hD hw).1
  have hβl : BC.LftLive Γ β := BC.LftValidV_free.mp hlnew.unfoldStep.2.1
  have hwhole := hnew
  cases hnew with
  | symbolicElim he ht | symbolicSubtype he ht | ifThenElseTrue he ht | ifThenElseFalse he ht =>
      cases ht
  | resBorrow he ha hb hm hf hs =>
      subst v
      exact (hold.pendingBorrow_not_live_mutBorrow hv
        (BC.LftValidV_free.mp hlold.unfoldStep.1)).elim
  | resBorrowRight he hs =>
      obtain ⟨rfl, rfl, rfl⟩ := resBorrow_observer_inj he
      exact hs
  | activatedResBorrow he ht hs =>
      subst v
      obtain ⟨rfl, rfl, rfl⟩ := resBorrow_observer_inj ht
      exact .activatedResBorrowSkip rfl hs
  | activatedResBorrowSkip he hs =>
      subst v
      have hold' := hold.activatedResBorrow_constructor hlold trivial (hold.wellFormedWF hD hw)
      exact .activatedResBorrowSkip rfl
        (SharedSubtypeVT.resBorrow_to_mutBorrow_of_live hD hw.2.1 hv.2.2.1 hold' hlold hlnew hs)
  | activatedResLoanSkip he hs =>
      subst v
      have hold' := hold.activatedResLoan_constructor hlold trivial (hold.wellFormedWF hD hw)
      exact .activatedResLoanSkip rfl
        (SharedSubtypeVT.resBorrow_to_mutBorrow_of_live hD hw.2.2.1 hv.2.2.1 hold' hlold hlnew hs)
  | virtualMutLoanSkip he hs
  | fakeMutLoanSkip he hs | botEnter he hs | shrLoanLeft he hs
  | deadMutBorrowEnter he hs | deadShrBorrowEnter he hs =>
      subst v
      have hold' := hold.constructor_child rfl hw hv hlold (hold.closed hD hw) trivial
      have hc := hw.read_at (Value.preparationChild_read rfl)
      have hl := hv.read (Value.preparationChild_read rfl)
      exact (SharedSubtypeVT.resBorrow_to_mutBorrow_of_live hD hc hl hold' hlold hlnew hs).preparation_parent rfl
  | cyclicMutLoan he hm hs =>
      subst v
      have hbaseOld := hold.cml_constructor_base rfl hw hD hlold trivial
      have hbaseNew := hwhole.cml_constructor_base rfl hw hD hlnew trivial
      have hbase := hbaseNew.resBorrow_to_mutBorrow hD hw.2.2.2.1
        (BC.Ty.ClosedIn.toLCv hw.2.2.2.1.closed) hβl hbaseOld
        (BC.LftValidV_free.mp hlold.unfoldStep.1)
      exact .cyclicMutLoan (β := none) rfl (List.mem_cons_self)
        (.mutLoanDeadLeftOld rfl rfl (by decide) (.emptyDead rfl) hbase)
  | mutLoan he hle hm hs | virtualMutLoan he hle hm hs | cyclicResLoan he hle hm hs =>
      subst v
      exact (((hs.mutLoan_to_resBorrow_dead hβl).leDead hle).not_live hv.1).elim
  | resLoan he hge hle hc hi hm hs =>
      subst v
      exact (((hs.resLoan_to_resBorrow_dead hβl).leDead hle).not_live hv.2.2.1).elim
  | lit he ht => cases ht
  | var he ht | mutBorrow he ht | cyclicMutBorrow he ht | pinnedMutBorrow he ht
  | deadMutBorrow he ht
  | shrBorrow he ht | deadShrBorrow he ht | fakeMutLoan he ht | shrLoan he ht
  | cyclicResBorrow he ht | activatedResLoan he ht | box he ht | tuple he ht
  | botBot he ht | adt he ht | cons he ht | variants he ht | consVariants he ht
  | variantsAdt he ht | variantsCons he ht => cases ht
  | fnPtr he ht => cases ht
  | folded he hne hs =>
      subst v
      obtain ⟨αs₀, τs₀, rfl⟩ := hw.pinnedHeader_adt
      exact absurd hs.toShape (by simp [BC.Ty.shape])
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
    {α β : Option Lifetime} {reservation : Option BC.LftVar} {observer : Lifetime}
    {p f promise future : BC.Ty} {child : Value}
    (hD : D.WellFormed)
    (hw : (Value.activatedResBorrow α p β f child).WellFormed D Δ Γ Α allow)
    (hv : (Value.activatedResBorrow α p β f child).AllValidLifetimes Γ)
    (hβ : BC.LftLiveOpt Γ β)
    (ht : (BC.Ty.resBorrow reservation promise (some observer) future).ValidLifetimes Γ)
    (h : SharedSubtypeVT D Δ Γ (.activatedResBorrow α p β f child)
      (.resBorrow reservation promise (some observer) future)) :
    SharedSubtypeVT D Δ Γ child (.mutBorrow (some observer) future promise) := by
  cases β with
  | none => cases hβ
  | some β =>
      have hold : SharedSubtypeVT D Δ Γ child (.mutBorrow (some β) f p) :=
        SharedSubtypeVT.trans hD hw.2.1 (hw.2.1.shared_toBC hD)
          (hw.2.2.toSharedRec)
      have hlold : (BC.Ty.mutBorrow (some β) f p).ValidLifetimes Γ :=
        (BC.Ty.ValidLifetimes.ofUnfoldStep
          ⟨BC.LftValidV_free.mpr (BC.LftValid_some.mp (hv.2.1)), hv.2.2.2.2, hv.2.2.2.1⟩)
      cases h with
      | symbolicElim he | symbolicSubtype he | ifThenElseTrue he | ifThenElseFalse he => cases he
      | activatedResBorrow he htarget hc =>
          cases he
          obtain ⟨rfl, rfl, rfl⟩ := resBorrow_observer_inj htarget
          exact hc
      | activatedResBorrowSkip he hc =>
          cases he
          exact SharedSubtypeVT.resBorrow_to_mutBorrow_of_live hD hw.2.1 hv.2.2.1 hold hlold ht hc
      | resBorrowRight he hc =>
          obtain ⟨rfl, rfl, rfl⟩ := resBorrow_observer_inj he
          exact hc.activatedResBorrow_constructor (BC.Ty.ValidLifetimes.ofUnfoldStep ⟨ht.unfoldStep.2.1, ht.unfoldStep.2.2.2, ht.unfoldStep.2.2.1⟩)
            trivial (hc.wellFormedWF hD hw)
      | lit he htarget => cases htarget
      | var he htarget | mutBorrow he htarget | cyclicMutBorrow he htarget
      | pinnedMutBorrow he htarget
      | deadMutBorrow he htarget | shrBorrow he htarget | deadShrBorrow he htarget
      | fakeMutLoan he htarget | shrLoan he htarget | cyclicResBorrow he htarget
      | activatedResLoan he htarget | box he htarget | tuple he htarget
      | botBot he htarget | adt he htarget | cons he htarget | variants he htarget
      | consVariants he htarget | variantsAdt he htarget | variantsCons he htarget => cases htarget
      | fnPtr he htarget => cases he
      | folded he hne hs => cases he
      | resBorrow he | resLoan he | cyclicResLoan he | cyclicMutLoan he
      | mutLoan he | virtualMutLoan he | activatedResLoanSkip he
      | virtualMutLoanSkip he
      | fakeMutLoanSkip he | botEnter he | shrLoanLeft he
      | deadMutBorrowEnter he | deadShrBorrowEnter he => cases he
      | resLoanDeadRight he | bot he | mutLoanRight he | shrLoanRight he
      | mutBorrowDeadRight he | shrBorrowDeadRight he => cases he

end BorrowCheck.LLBCA

end
