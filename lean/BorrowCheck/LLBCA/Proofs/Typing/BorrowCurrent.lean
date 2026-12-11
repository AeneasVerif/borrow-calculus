module

public import BorrowCheck.BC.Proofs.TransFree
public import BorrowCheck.LLBCA.Frozen
public import BorrowCheck.BC.Proofs.AllValid
public import BorrowCheck.BC.Proofs.LifetimeMaps
public import BorrowCheck.Tactics.SubstFree
public import BorrowCheck.BC.Proofs.Basic

@[expose] public section

namespace BorrowCheck.BC

/-- The current annotation of a borrow head after peeling type-level loans. -/
def Ty.borrowCurrent : Ty → Option Ty
  | .mutBorrow _ _ c => some c
  | .resBorrow _ p _ _ => some p
  | .mutLoan _ c | .shrLoan _ c => c.borrowCurrent
  | .resLoan _ _ _ _ f => f.borrowCurrent
  | _ => none

theorem Ty.borrowCurrent_allValid {Γ : LftCtx} {source current : Ty}
    (h : source.ValidLifetimes Γ) (he : source.borrowCurrent = some current) :
    current.ValidLifetimes Γ := by
  match source with
  | .symbolic .. | .ifThenElse .. => cases he
  | .mutBorrow α p c =>
      cases Option.some.inj he
      rw [Ty.ValidLifetimes_mutBorrow] at h
      exact h.2.2
  | .resBorrow α p β f =>
      cases Option.some.inj he
      rw [Ty.ValidLifetimes_resBorrow] at h
      exact h.2.2.1
  | .mutLoan α c =>
      rw [Ty.ValidLifetimes_mutLoan] at h
      exact Ty.borrowCurrent_allValid h.2 he
  | .shrLoan α c =>
      rw [Ty.ValidLifetimes_shrLoan] at h
      exact Ty.borrowCurrent_allValid h.2 he
  | .resLoan α p c β f =>
      rw [Ty.ValidLifetimes_resLoan] at h
      exact Ty.borrowCurrent_allValid h.2.2.2.2 he
  | .lit .. | .var .. | .tuple .. | .box .. | .shrBorrow .. | .adt .. | .cons .. | .bot ..
  | .fnPtr .. | .variants .. => cases he
termination_by sizeOf source

/-- The current annotation of a well-formed borrow head is well formed. -/
theorem Ty.borrowCurrent_wellFormed {D : DeclCtx} {Δ : TyVarCtx} {source current : Ty}
    (h : source.WellFormed D Δ) (he : source.borrowCurrent = some current) :
    current.WellFormed D Δ := by
  match source with
  | .symbolic .. | .ifThenElse .. => cases he
  | .mutBorrow α p c =>
      cases Option.some.inj he
      exact (Ty.WellFormed.mutBorrow_iff.mp h).2.2.1
  | .resBorrow α p β f =>
      cases Option.some.inj he
      exact (Ty.WellFormed.resBorrow_iff.mp h).2.1
  | .mutLoan α c =>
      exact Ty.borrowCurrent_wellFormed (Ty.WellFormed.mutLoan_iff.mp h).1 he
  | .shrLoan α c =>
      exact Ty.borrowCurrent_wellFormed (Ty.WellFormed.shrLoan_iff.mp h).1 he
  | .resLoan α p c β f =>
      exact Ty.borrowCurrent_wellFormed (Ty.WellFormed.resLoan_iff.mp h).2.2.2.2.1 he
  | .lit .. | .var .. | .tuple .. | .box .. | .shrBorrow .. | .adt .. | .cons .. | .bot ..
  | .fnPtr .. | .variants .. => cases he
termination_by sizeOf source

theorem Ty.borrowCurrent_frozen {Γ : LftCtx} {source current : Ty}
    (h : LLBCA.BCValueAllFrozenDeep Γ source) (he : source.borrowCurrent = some current) :
    LLBCA.BCValueAllFrozenDeep Γ current := by
  cases source with
  | symbolic | ifThenElse => cases he
  | mutBorrow α p c =>
      cases Option.some.inj he
      simp only [LLBCA.BCValueAllFrozenDeep] at h
      exact h.2.2
  | resBorrow α p β f =>
      cases Option.some.inj he
      simp only [LLBCA.BCValueAllFrozenDeep] at h
      exact h.2.2.1
  | mutLoan α c | shrLoan α c =>
      simp only [LLBCA.BCValueAllFrozenDeep] at h
      exact Ty.borrowCurrent_frozen h.2 he
  | resLoan α p c β f =>
      simp only [LLBCA.BCValueAllFrozenDeep] at h
      exact Ty.borrowCurrent_frozen h.2.2.2.2 he
  | lit | var | tuple | box | shrBorrow | adt | cons | bot | fnPtr | variants => cases he
termination_by sizeOf source

/-- Invert a live borrow subtype when the source's loan-spine projection exists. -/
theorem SubtypeTF.borrowCurrent {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α : LftSet} {source promise current selected : Ty} {β : Lifetime}
    (h : SubtypeTF D Δ Γ Α source (.mutBorrow (some β) promise current))
    (hβ : LftLive Γ β) (hproj : source.borrowCurrent = some selected) :
    SubtypeTF D Δ Γ Α source (.mutBorrow (some β) promise selected) ∧
      SubtypeTF D Δ Γ Α selected current := by
  generalize ht : Ty.mutBorrow (some β) promise current = target at h
  induction h using SubtypeTF.rec (motive_2 := fun _ _ _ _ _ => True)
      generalizing β promise current selected with
  | literalValue hs ho =>
      have he := ht.trans ho
      simp [Literal.Val.toType] at he
  | symbolicElim hs ho | symbolicSubtype hs ho | ifThenElse hs ho =>
      cases ht.trans ho
  | symbolicLeft hs hi ih =>
      subst hs
      cases hproj
  | refl he =>
      cases he
      cases ht
      cases Option.some.inj hproj
      exact ⟨.refl rfl, .refl rfl⟩
  | mutBorrow hs ho hl hp hc hwf ihp ihc =>
      subst hs
      have hx := ht.trans ho
      injection hx
      subst_free
      cases Option.some.inj hproj
      refine ⟨.mutBorrow rfl rfl hl hp (.refl rfl) hwf, hc.retarget_alpha ?_⟩
      intro γ hγ
      obtain ⟨_, _, δ, hδ, hγδ⟩ := LftSet.mem_filterLe.mp hγ
      exact Or.inr ⟨δ, hδ, hγδ⟩
  | resLoanLeft hs hpc hcf hcs hce hf hi hwL ih =>
      subst hs
      obtain ⟨hi', hout⟩ := ih hβ hproj ht
      exact ⟨.resLoanLeft rfl hpc hcf hcs hce hf hi' hwL, hout⟩
  | resBorrowLeft hs hd hi ih =>
      subst hs
      obtain ⟨hi', hout⟩ := ih hβ hproj ht
      exact ⟨.resBorrowLeft rfl hd hi', hout⟩
  | mutLoanDeadLeft hs ho hd hi ih =>
      subst hs
      obtain ⟨hi', hout⟩ := ih hβ hproj (ht.trans ho)
      exact ⟨.mutLoanDeadLeft rfl rfl hd hi', hout⟩
  | shrLoanDeadLeft hs ho hd hi ih =>
      subst hs
      obtain ⟨hi', hout⟩ := ih hβ hproj (ht.trans ho)
      exact ⟨.shrLoanDeadLeft rfl rfl hd hi', hout⟩
  | shrLoanSubsumed hs ho hm hl hi ih =>
      subst hs
      obtain ⟨hi', hout⟩ := ih hβ hproj (ht.trans ho)
      exact ⟨.shrLoanSubsumed rfl rfl hm hl hi', hout⟩
  | shrBorrow hs ho | mutLoan hs ho | shrLoan hs ho | resLoan hs ho | resBorrow hs ho
  | resLoanRight ho | resBorrowRight ho | box hs ho | tuple hs ho | bot hs ho
  | mutLoanRightForget hs ho | mutLoanRight hs ho | shrLoanRight hs ho
  | adt hs ho | cons hs ho | consAdt _ hs ho | adtStruct _ hs ho | adtStructAdt _ hs ho
  | fnPtr hs ho | variants hs ho | consVariants hs ho | variantsAdt hs ho | adtVariants hs ho
  | variantsStruct hs ho | variantsCons hs ho =>
      cases ht.trans ho
  | mutBorrowDeadRight ho hd =>
      have hx := ht.trans ho
      injection hx with hα
      subst_free
      exact absurd hβ (LftDead.not_live hd)
  | shrBorrowDeadRight ho =>
      cases ht.trans ho
  | covariant hi ih | contravariant hi ih | invariant hi hi' ih ih' => trivial

/-- Ordinary subtyping inversion for an existing loan-spine current projection. -/
theorem Subtype.borrowCurrent {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α : LftSet} {source promise current selected : Ty} {β : Lifetime}
    (hD : D.WellFormed) (hw : source.WellFormed D Δ)
    (h : Subtype D Δ Γ Α source (.mutBorrow (some β) promise current))
    (hβ : LftLive Γ β) (hproj : source.borrowCurrent = some selected) :
    Subtype D Δ Γ Α source (.mutBorrow (some β) promise selected) ∧
      Subtype D Δ Γ Α selected current := by
  obtain ⟨hs, ht⟩ := (h.toTransFree hD hw).borrowCurrent hβ hproj
  exact ⟨hs.toSubtype, ht.toSubtype⟩

/-- The index at which the loan-spine current projection of a borrow head is
    compared with the current of a live mutable borrow type: the filter by the
    head's own lifetime, under the type-level loans peeled by `Ty.borrowCurrent`. -/
noncomputable def Ty.currentIdx (Γ : LftCtx) (Α : LftSet) : Ty → LftSet
  | .mutBorrow α _ _ => LftSet.filterLe Γ (LftVar.toFree? α) Α
  | .resBorrow _ _ β _ => LftSet.filterLe Γ (LftVar.toFree? β) Α
  | .mutLoan _ c | .shrLoan _ c => c.currentIdx Γ Α
  | .resLoan _ _ _ _ f => f.currentIdx Γ Α
  | _ => Α

/-- Invert a live borrow subtype at the exact index of the current projection, and
    replace the projected current by any type above it at that index. -/
theorem SubtypeTF.borrowCurrent_idx {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α : LftSet} {source promise current selected : Ty} {β : Lifetime}
    (h : SubtypeTF D Δ Γ Α source (.mutBorrow (some β) promise current))
    (hβ : LftLive Γ β) (hproj : source.borrowCurrent = some selected)
    (hwp : promise.WellFormed D Δ) :
    Subtype D Δ Γ (source.currentIdx Γ Α) selected current ∧
      ∀ c', Subtype D Δ Γ (source.currentIdx Γ Α) selected c' →
        Subtype D Δ Γ Α source (.mutBorrow (some β) promise c') := by
  generalize ht : Ty.mutBorrow (some β) promise current = target at h
  induction h using SubtypeTF.rec (motive_2 := fun _ _ _ _ _ => True)
      generalizing β promise current selected with
  | literalValue hs ho =>
      have he := ht.trans ho
      simp [Literal.Val.toType] at he
  | symbolicElim hs ho | symbolicSubtype hs ho | ifThenElse hs ho =>
      cases ht.trans ho
  | symbolicLeft hs hi ih =>
      subst hs
      cases hproj
  | refl he =>
      cases he
      cases ht
      cases Option.some.inj hproj
      exact ⟨.refl, fun c' hc' => .mutBorrow rfl rfl (.refl) (.refl) hc'⟩
  | mutBorrow hs ho hl hp hc hwf ihp ihc =>
      subst hs
      have hx := ht.trans ho
      injection hx
      subst_free
      cases Option.some.inj hproj
      simp only [Ty.currentIdx, LftVar.toFree?_monadLift]
      exact ⟨hc.toSubtype, fun c' hc' => .mutBorrow rfl rfl hl hp.toSubtype hc'⟩
  | resLoanLeft hs hpc hcf hcs hce hf hi hwL ih =>
      subst hs
      obtain ⟨hcur, hrep⟩ := ih hβ hproj hwp ht
      refine ⟨hcur, fun c' hc' => SubtypeM.trans ?_ (hrep c' hc')⟩
      exact (SubtypeTF.resLoanLeft rfl hpc hcf hcs hce hf (.refl rfl) hwL).toSubtype
  | resBorrowLeft hs hd hi ih =>
      subst hs
      obtain ⟨hcur, hrep⟩ := ih hβ hproj hwp ht
      refine ⟨hcur, fun c' hc' => SubtypeM.trans ?_ (hrep c' hc')⟩
      exact (SubtypeTF.resBorrowLeft rfl hd (.refl rfl)).toSubtype
  | mutLoanDeadLeft hs ho hd hi ih =>
      subst hs
      obtain ⟨hcur, hrep⟩ := ih hβ hproj hwp (ht.trans ho)
      refine ⟨hcur, fun c' hc' => SubtypeM.trans ?_ (hrep c' hc')⟩
      exact (SubtypeTF.mutLoanDeadLeft rfl rfl hd (.refl rfl)).toSubtype
  | shrLoanDeadLeft hs ho hd hi ih =>
      subst hs
      obtain ⟨hcur, hrep⟩ := ih hβ hproj hwp (ht.trans ho)
      refine ⟨hcur, fun c' hc' => SubtypeM.trans ?_ (hrep c' hc')⟩
      exact (SubtypeTF.shrLoanDeadLeft rfl rfl hd (.refl rfl)).toSubtype
  | shrLoanSubsumed hs ho hm hl hi ih =>
      subst hs
      obtain ⟨hcur, hrep⟩ := ih hβ hproj hwp (ht.trans ho)
      refine ⟨hcur, fun c' hc' => SubtypeM.trans ?_ (hrep c' hc')⟩
      exact (SubtypeTF.shrLoanSubsumed rfl rfl hm hl (.refl rfl)).toSubtype
  | shrBorrow hs ho | mutLoan hs ho | shrLoan hs ho | resLoan hs ho | resBorrow hs ho
  | resLoanRight ho | resBorrowRight ho | box hs ho | tuple hs ho | bot hs ho
  | mutLoanRightForget hs ho | mutLoanRight hs ho | shrLoanRight hs ho
  | adt hs ho | cons hs ho | consAdt _ hs ho | adtStruct _ hs ho | adtStructAdt _ hs ho
  | fnPtr hs ho | variants hs ho | consVariants hs ho | variantsAdt hs ho | adtVariants hs ho
  | variantsStruct hs ho | variantsCons hs ho =>
      cases ht.trans ho
  | mutBorrowDeadRight ho hd =>
      have hx := ht.trans ho
      injection hx with hα
      subst_free
      exact absurd hβ (LftDead.not_live hd)
  | shrBorrowDeadRight ho =>
      cases ht.trans ho
  | covariant hi ih | contravariant hi ih | invariant hi hi' ih ih' => trivial

/-- `SubtypeTF.borrowCurrent_idx` for ordinary subtyping. -/
theorem Subtype.borrowCurrent_idx {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α : LftSet} {source promise current selected : Ty} {β : Lifetime}
    (hD : D.WellFormed) (hw : source.WellFormed D Δ)
    (h : Subtype D Δ Γ Α source (.mutBorrow (some β) promise current))
    (hβ : LftLive Γ β) (hproj : source.borrowCurrent = some selected)
    (hwp : promise.WellFormed D Δ) :
    Subtype D Δ Γ (source.currentIdx Γ Α) selected current ∧
      ∀ c', Subtype D Δ Γ (source.currentIdx Γ Α) selected c' →
        Subtype D Δ Γ Α source (.mutBorrow (some β) promise c') :=
  (h.toTransFree hD hw).borrowCurrent_idx hβ hproj hwp

private def CurrentObservation (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx)
    (observer : Lifetime) (promise current : Ty) : Ty → Prop
  | .mutBorrow α p c =>
      ¬ LftDead Γ (LftVar.toFree? α) ∧ LftGe Γ (LftVar.toFree? α) (some observer) ∧
        SharedSubtype D Δ Γ promise p ∧ SharedSubtype D Δ Γ c current
  | .resBorrow α p β f =>
      LftDead Γ (LftVar.toFree? α) ∧ ¬ LftDead Γ (LftVar.toFree? β) ∧
        LftGe Γ (LftVar.toFree? β) (some observer) ∧
        SharedSubtype D Δ Γ promise f ∧ SharedSubtype D Δ Γ p current
  | .mutLoan α c =>
      LftDead Γ (LftVar.toFree? α) ∧ CurrentObservation D Δ Γ observer promise current c
  | .shrLoan _ c => CurrentObservation D Δ Γ observer promise current c
  | .resLoan _ _ _ β f =>
      LftDead Γ (LftVar.toFree? β) ∧ CurrentObservation D Δ Γ observer promise current f
  | _ => False

private theorem CurrentObservation.backward
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {source target promise current : Ty}
    {observer : Lifetime}
    (h : SharedSubtype D Δ Γ source target)
    (ho : CurrentObservation D Δ Γ observer promise current target) :
    CurrentObservation D Δ Γ observer promise current source := by
  revert ho
  have hₘ : SubtypeM _ _ _ ∅ .shared _ _ := h
  clear h
  generalize (∅ : LftSet) = Α at hₘ
  induction hₘ using SharedSubtype.recShared (motive_2 := fun _ _ _ _ _ => True) with
  | literalValue hs ht =>
      subst ht
      intro ho
      simp only [Literal.Val.toType, CurrentObservation] at ho
  | symbolicElim hs ht | symbolicSubtype hs ht =>
      subst ht
      exact fun ho => ho.elim
  | ifThenElse hs ht h₀ h₁ ih₀ ih₁ =>
      subst ht
      exact fun ho => ho.elim
  | refl he => subst he; exact id
  | transRule h₀ h₁ ih₀ ih₁ => exact fun ho => ih₀ (ih₁ ho)
  | mutBorrow hs ht hl hc hi ihc ih =>
      subst hs; subst ht
      simp only [CurrentObservation, LftVar.toFree?_monadLift]
      exact fun ho => ⟨fun hd => ho.1 (hd.leDead hl), .trans ho.2.1 hl,
        SubtypeM.trans ho.2.2.1 hc, SubtypeM.trans (hi.shared_change_alpha ∅) ho.2.2.2⟩
  | resBorrow hs ht hα hβ hp hf ihp ihf =>
      subst hs; subst ht
      simp only [CurrentObservation, LftVar.toFree?_monadLift]
      exact fun ho => ⟨ho.1.leDead hα, fun hd => ho.2.1 (hd.leDead hβ),
        .trans ho.2.2.1 hβ, SubtypeM.trans ho.2.2.2.1 hf, SubtypeM.trans (hp.shared_change_alpha ∅)
            ho.2.2.2.2⟩
  | mutLoan hs ht hl hi ih =>
      subst hs; subst ht
      simp only [CurrentObservation, LftVar.toFree?_monadLift]
      exact fun ho => ⟨ho.1.leDead hl, ih ho.2⟩
  | shrLoan hs ht _ hi ih =>
      subst hs; subst ht
      exact ih
  | sharedResLoan hs ht hα hβ hp hc hf ihc ihf =>
      subst hs; subst ht
      simp only [CurrentObservation, LftVar.toFree?_monadLift]
      exact fun ho => ⟨ho.1.leDead hβ, ihf ho.2⟩
  | sharedResLoanActivate hs ht hd hp hf =>
      subst hs; subst ht
      exact id
  | resBorrowActivate hs ht hd =>
      subst hs; subst ht
      simp only [CurrentObservation, LftVar.toFree?_monadLift]
      exact fun ho => ⟨hd, ho⟩
  | resLoanDeadRight hs ht hd hp hf =>
      subst hs; subst ht
      exact id
  | resBorrowRight hs ht =>
      subst hs; subst ht
      simp only [CurrentObservation, LftVar.toFree?_monadLift]
      exact fun ho => ho.2
  | mutLoanDeadLeft hs ht hd hi ih =>
      subst hs; subst ht
      simp only [CurrentObservation, LftVar.toFree?_monadLift]
      exact fun ho => ⟨hd, ih ho⟩
  | sharedShrLoanLeft hs ht hi ih =>
      subst hs; subst ht
      exact ih
  | sharedMutLoanRight hs ht hi ih =>
      subst hs; subst ht
      simp only [CurrentObservation, LftVar.toFree?_monadLift]
      intro ho
      rw [LftCtx.kill_eq_of_dead ho.1] at ih
      exact ih ho.2
  | shrLoanRight hs ht hi ih =>
      subst hs; subst ht
      exact ih
  | shrBorrow hs ht hl hi ih | box hs ht hi ih | tuple hs ht hn hi ih
  | adt hs ht | cons hs ht | consAdt hs ht | adtStruct hs ht
  | variants hs ht | consVariants hs ht | variantsCons hs ht | variantsAdt hs ht =>
      subst ht
      intro ho
      exact ho.elim
  | sharedBot hs ht =>
      subst ht
      intro ho
      exact ho.elim
  | bot hs ht =>
      subst ht
      intro ho
      exact ho.elim
  | fnPtr _ _ _ hv₁ =>
      obtain ⟨_, _, _, rfl⟩ := BorrowCheck.BC.Ty.eq_fnPtr_of_mapOptLifetimes hv₁
      intro ho
      exact ho.elim
  | mutBorrowDeadRight hs ht hd =>
      subst ht
      simp only [CurrentObservation, LftVar.toFree?_monadLift]
      intro ho
      exact absurd hd ho.1
  | shrBorrowDeadRight hs ht =>
      subst ht
      intro ho
      exact ho.elim
  | sharedMutBorrowDeadRight hs ht hd =>
      subst ht
      simp only [CurrentObservation, LftVar.toFree?_monadLift]
      intro ho
      exact absurd hd ho.1
  | sharedShrBorrowDeadRight hs ht =>
      subst ht
      intro ho
      exact ho.elim
  | covariant hs ih | contravariant hs ih | invariant hs hs' ih ih' => trivial

  | shrLoanSubsumed hs ht _ _ hi ih =>
      subst hs; subst ht
      exact ih
  | shrLoanDeadLeft hs ht _ hi ih =>
      subst hs; subst ht
      exact ih
  | mutLoanRight hs ht hi ih =>
      subst hs; subst ht
      simp only [CurrentObservation, LftVar.toFree?_monadLift]
      intro ho
      exact ih ho.2
  | mutLoanRightForget hs ht hi _ ih =>
      subst hs; subst ht
      simp only [CurrentObservation, LftVar.toFree?_monadLift]
      intro ho
      rw [LftCtx.kill_eq_of_dead ho.1] at ih
      exact ih ho.2
  | resLoanActivate hs ht hd hp hf =>
      subst hs; subst ht
      exact id
  | resLoan hs ht hα hβ hp hc hf _ ihc ihf =>
      subst hs; subst ht
      simp only [CurrentObservation, LftVar.toFree?_monadLift]
      exact fun ho => ⟨ho.1.leDead hβ, ihf ho.2⟩
private theorem CurrentObservation.project
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {source promise current : Ty}
    {observer : Lifetime} (h : CurrentObservation D Δ Γ observer promise current source) :
    ∃ c, source.borrowCurrent = some c ∧ SharedSubtype D Δ Γ c current := by
  cases source with
  | symbolic => exact h.elim
  | ifThenElse s a b => exact h.elim
  | mutBorrow α p c => exact ⟨c, rfl, h.2.2.2⟩
  | resBorrow α p β f => exact ⟨p, rfl, h.2.2.2.2⟩
  | mutLoan α c => exact CurrentObservation.project (source := c) h.2
  | shrLoan α c => exact CurrentObservation.project (source := c) h
  | resLoan α p c β f => exact CurrentObservation.project (source := f) h.2
  | lit | var | tuple | box | shrBorrow | adt | cons | bot | fnPtr | variants => exact h.elim
termination_by sizeOf source

theorem SharedSubtype.borrowCurrent
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {source promise current : Ty} {β : Lifetime}
    (h : SharedSubtype D Δ Γ source (.mutBorrow (some β) promise current))
    (hβ : LftLive Γ β) :
    ∃ c, source.borrowCurrent = some c ∧ SharedSubtype D Δ Γ c current :=
  CurrentObservation.project (CurrentObservation.backward h
    ⟨fun hd => hd.not_live hβ, .refl, .refl, .refl⟩)

theorem SharedSubtype.resBorrow_view
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {α β : Option Lifetime} {γ : Lifetime}
    {p f promise current : Ty}
    (h : SharedSubtype D Δ Γ (.resBorrow α p β f) (.mutBorrow (some γ) promise current))
    (hγ : LftLive Γ γ) :
    LftDead Γ α ∧ LftGe Γ β (some γ) ∧ SharedSubtype D Δ Γ promise f ∧
      SharedSubtype D Δ Γ p current := by
  have ho := CurrentObservation.backward h
    ⟨fun hd => hd.not_live hγ, .refl, .refl, .refl⟩
  simp only [CurrentObservation, LftVar.toFree?_monadLift] at ho
  exact ⟨ho.1, ho.2.2⟩

/-- `SharedSubtype.borrowCurrent` for an observer that is not dead. -/
theorem SharedSubtype.borrowCurrentVar
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {source promise current : Ty} {β : Lifetime}
    (h : SharedSubtype D Δ Γ source (.mutBorrow (some β) promise current))
    (hβ : ¬ LftDead Γ (some β)) :
    ∃ c, source.borrowCurrent = some c ∧ SharedSubtype D Δ Γ c current :=
  CurrentObservation.project (CurrentObservation.backward h
    ⟨hβ, .refl, .refl, .refl⟩)

/-- `SharedSubtype.resBorrow_view` for an observer that is not dead. -/
theorem SharedSubtype.resBorrow_viewVar
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {α β : Option Lifetime} {γ : Lifetime}
    {p f promise current : Ty}
    (h : SharedSubtype D Δ Γ (.resBorrow α p β f) (.mutBorrow (some γ) promise current))
    (hγ : ¬ LftDead Γ (some γ)) :
    LftDead Γ α ∧ LftGe Γ β (some γ) ∧ SharedSubtype D Δ Γ promise f ∧
      SharedSubtype D Δ Γ p current := by
  have ho := CurrentObservation.backward h ⟨hγ, .refl, .refl, .refl⟩
  simp only [CurrentObservation, LftVar.toFree?_monadLift] at ho
  exact ⟨ho.1, ho.2.2⟩

/-- A live mutable-borrow view of a mutable borrow: the source lifetime is live
    and outlives the observer, the view's promise is below the source promise,
    and the source current is below the view's current. -/
theorem SharedSubtype.mutBorrow_view
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {α : Option Lifetime} {γ : Lifetime}
    {p c promise current : Ty}
    (h : SharedSubtype D Δ Γ (.mutBorrow α p c) (.mutBorrow (some γ) promise current))
    (hγ : LftLive Γ γ) :
    ¬ LftDead Γ α ∧ LftGe Γ α (some γ) ∧ SharedSubtype D Δ Γ promise p ∧
      SharedSubtype D Δ Γ c current := by
  have ho := CurrentObservation.backward h
    ⟨fun hd => hd.not_live hγ, .refl, .refl, .refl⟩
  simp only [CurrentObservation, LftVar.toFree?_monadLift] at ho
  exact ho

def Ty.BorrowReady (Γ : LftCtx) : Ty → Prop
  | .mutBorrow α _ _ => ¬ LftDead Γ (LftVar.toFree? α)
  | .resBorrow α _ β _ => LftDead Γ (LftVar.toFree? α) ∧ ¬ LftDead Γ (LftVar.toFree? β)
  | .mutLoan α c => LftDead Γ (LftVar.toFree? α) ∧ c.BorrowReady Γ
  | .shrLoan _ c => c.BorrowReady Γ
  | .resLoan _ _ _ β f => LftDead Γ (LftVar.toFree? β) ∧ f.BorrowReady Γ
  | .ifThenElse _ a b => a.BorrowReady Γ ∧ b.BorrowReady Γ
  | _ => False

private theorem CurrentObservation.ready
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {observer : Lifetime}
    {promise current source : Ty}
    (h : CurrentObservation D Δ Γ observer promise current source) : source.BorrowReady Γ := by
  cases source with
  | symbolic => exact h.elim
  | ifThenElse s a b => exact h.elim
  | mutBorrow => exact h.1
  | resBorrow => exact ⟨h.1, h.2.1⟩
  | mutLoan α c => exact ⟨h.1, CurrentObservation.ready h.2⟩
  | shrLoan α c => exact CurrentObservation.ready (source := c) h
  | resLoan α p c β f => exact ⟨h.1, CurrentObservation.ready h.2⟩
  | lit | var | tuple | box | shrBorrow | adt | cons | bot | fnPtr | variants => exact h.elim
termination_by sizeOf source

theorem SharedSubtype.borrowReady
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {source promise current : Ty} {β : Lifetime}
    (h : SharedSubtype D Δ Γ source (.mutBorrow (some β) promise current))
    (hβ : LftLive Γ β) : source.BorrowReady Γ :=
  CurrentObservation.ready (CurrentObservation.backward h
    ⟨fun hd => hd.not_live hβ, .refl, .refl, .refl⟩)

end BorrowCheck.BC

end
