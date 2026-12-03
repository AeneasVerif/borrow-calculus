module

public import BorrowCheck.LLBCA.Proofs.Sim.Rvalue.SharedAccessHelpers
public import BorrowCheck.BC.Proofs.Basic

@[expose] public section

namespace BorrowCheck.LLBCA

/-- A proof-only root observation. An accessible reserved current retains its
    shared relation and observer bound to the source; all other pointer heads
    are blocked. A pending RB can remain live but has no direct access rule. -/
def SharedReservedRoot (D : BC.DeclCtx) (Δ : BC.TyVarCtx) (Γ : BC.LftCtx)
    (observe : Bool) (observer : Option Lifetime) (current : BC.Ty) : BC.Ty → Prop
  | .resLoan α _ c β f =>
      (BC.LftDead Γ (BC.LftVar.toFree? α) ∨
        (observe = true ∧ BC.SharedSubtype D Δ Γ current c ∧
          BC.LftLe Γ (BC.LftVar.toFree? α) observer)) ∧
        (BC.LftDead Γ (BC.LftVar.toFree? β) → SharedReservedRoot D Δ Γ observe observer current f)
  | .resBorrow α _ β _ =>
      (¬ BC.LftDead Γ (BC.LftVar.toFree? α)) ∨ BC.LftDead Γ (BC.LftVar.toFree? β)
  | .mutLoan α τ =>
      BC.LftDead Γ (BC.LftVar.toFree? α) → SharedReservedRoot D Δ Γ observe observer current τ
  | .shrLoan _ τ => SharedReservedRoot D Δ Γ observe observer current τ
  | .mutBorrow α _ _ | .shrBorrow α _ => BC.LftDead Γ (BC.LftVar.toFree? α)
  | .bot _ => True
  | _ => False

theorem SharedReservedRoot.transport {D : BC.DeclCtx} {Δ : BC.TyVarCtx}
    {Γ : BC.LftCtx} {observe : Bool} {observer : Option Lifetime}
    {current a b : BC.Ty} (h : BC.SharedSubtype D Δ Γ a b)
    (ha : SharedReservedRoot D Δ Γ observe observer current a) :
    SharedReservedRoot D Δ Γ observe observer current b := by
  revert ha
  have hₘ : BC.SubtypeM _ _ _ ∅ .shared _ _ := h
  clear h
  generalize (∅ : BC.LftSet) = Α at hₘ
  induction hₘ using BC.SharedSubtype.recShared (motive_2 := fun _ _ _ _ _ => True) with
  | refl he => subst he; exact id
  | transRule h₀ h₁ ih₀ ih₁ => exact fun ha => ih₁ (ih₀ ha)
  | sharedResLoan hs ht hα hβ hp hc hf ihc ihf =>
      subst hs; subst ht
      simp only [SharedReservedRoot, BC.LftVar.toFree?_monadLift]
      intro ha
      refine ⟨?_, fun hd => ihf (ha.2 (BC.LftDead.leDead hd hβ))⟩
      rcases ha.1 with hd | hc₀
      · exact Or.inl (BC.LftDead.leDead hd hα)
      · exact Or.inr ⟨hc₀.1, BC.SubtypeM.trans hc₀.2.1 (hc.shared_change_alpha ∅), .trans hα hc₀.2.2⟩
  | resBorrow hs ht hα hβ hc hf ih =>
      subst hs; subst ht
      simp only [SharedReservedRoot, BC.LftVar.toFree?_monadLift]
      intro ha
      rcases ha with ha | hb
      · exact Or.inl (fun hd => ha (BC.LftDead.leDead hd hα))
      · exact Or.inr (BC.LftDead.leDead hb hβ)
  | sharedResLoanActivate hs ht hd hpc hcf =>
      subst hs; subst ht
      simp only [SharedReservedRoot, BC.LftVar.toFree?_monadLift]
      exact fun ha => ha.2
  | resBorrowActivate hs ht hd =>
      subst hs; subst ht
      simp only [SharedReservedRoot, BC.LftVar.toFree?_monadLift]
      intro ha
      exact ha.resolve_left (fun hn => hn hd)
  | resLoanDeadRight hs ht hd hpc hcf =>
      subst hs; subst ht
      simp only [SharedReservedRoot, BC.LftVar.toFree?_monadLift]
      exact fun ha => ⟨Or.inl hd, ha⟩
  | resBorrowRight hs ht =>
      subst hs; subst ht
      simp only [SharedReservedRoot, BC.LftVar.toFree?_monadLift]
      exact Or.inr
  | mutLoan hs ht hl hi ih =>
      subst hs; subst ht
      simp only [SharedReservedRoot, BC.LftVar.toFree?_monadLift]
      exact fun ha hd => ih (ha (BC.LftDead.leDead hd hl))
  | shrLoan hs ht _ hi ih =>
      subst hs; subst ht
      simp only [SharedReservedRoot]
      exact ih
  | mutLoanDeadLeft hs ht hd hi ih =>
      subst hs; subst ht
      simp only [SharedReservedRoot, BC.LftVar.toFree?_monadLift]
      exact fun ha => ih (ha hd)
  | sharedShrLoanLeft hs ht hi ih =>
      subst hs; subst ht
      simp only [SharedReservedRoot]
      exact ih
  | sharedMutLoanRight hs ht hi ih =>
      subst hs; subst ht
      simp only [SharedReservedRoot, BC.LftVar.toFree?_monadLift]
      intro ha hd
      rw [BC.LftCtx.kill_eq_of_dead hd] at ih
      exact ih ha
  | shrLoanRight hs ht hi ih =>
      subst hs; subst ht
      simp only [SharedReservedRoot]
      exact ih
  | mutBorrow hs ht hl hc hi ih | shrBorrow hs ht hl hi ih =>
      subst hs; subst ht
      simp only [SharedReservedRoot, BC.LftVar.toFree?_monadLift]
      exact fun ha => BC.LftDead.leDead ha hl
  | sharedBot hs ht hc => subst ht; exact fun _ => trivial
  | mutBorrowDeadRight hs ht hd _ _ _ | sharedMutBorrowDeadRight hs ht hd _ =>
      subst ht
      simp only [SharedReservedRoot, BC.LftVar.toFree?_monadLift]
      exact fun _ => hd
  | shrBorrowDeadRight hs ht hd _ _ | sharedShrBorrowDeadRight hs ht hd _ =>
      subst ht
      simp only [SharedReservedRoot, BC.LftVar.toFree?_monadLift]
      exact fun _ => hd
  | box hs | tuple hs | adt hs | cons hs | consAdt hs | adtStruct hs
  | literalValue hs | symbolicElim hs | symbolicSubtype hs | ifThenElse hs
  | variants hs | consVariants hs | variantsCons hs | variantsAdt hs =>
      subst hs
      simp only [SharedReservedRoot, false_implies]
  | fnPtr _ _ hv₀ =>
      obtain ⟨_, _, _, rfl⟩ := BC.Ty.eq_fnPtr_of_mapOptLifetimes hv₀
      simp only [SharedReservedRoot, false_implies]
  | covariant hs ih | contravariant hs ih | invariant hs hs' ih ih' => trivial

  | shrLoanSubsumed hs ht _ _ hi ih =>
      subst hs; subst ht
      simp only [SharedReservedRoot]
      exact ih
  | shrLoanDeadLeft hs ht _ hi ih =>
      subst hs; subst ht
      simp only [SharedReservedRoot]
      exact ih
  | mutLoanRight hs ht hi ih =>
      subst hs; subst ht
      simp only [SharedReservedRoot, BC.LftVar.toFree?_monadLift]
      intro ha hd
      exact ih ha
  | mutLoanRightForget hs ht hi _ ih =>
      subst hs; subst ht
      simp only [SharedReservedRoot, BC.LftVar.toFree?_monadLift]
      intro ha hd
      rw [BC.LftCtx.kill_eq_of_dead hd] at ih
      exact ih ha
  | bot hs ht _ hc => subst ht; exact fun _ => trivial
  | resLoanActivate hs ht hd hpc hcf =>
      subst hs; subst ht
      simp only [SharedReservedRoot, BC.LftVar.toFree?_monadLift]
      exact fun ha => ha.2
  | resLoan hs ht hα hβ hp hc hf _ ihc ihf =>
      subst hs; subst ht
      simp only [SharedReservedRoot, BC.LftVar.toFree?_monadLift]
      intro ha
      refine ⟨?_, fun hd => ihf (ha.2 (BC.LftDead.leDead hd hβ))⟩
      rcases ha.1 with hd | hc₀
      · exact Or.inl (BC.LftDead.leDead hd hα)
      · exact Or.inr ⟨hc₀.1, BC.SubtypeM.trans hc₀.2.1 (hc.shared_change_alpha ∅), .trans hα hc₀.2.2⟩
theorem SharedReservedRoot.resLoan {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    {α β : Option Lifetime} {p c f τ : BC.Ty}
    (hb : ¬ BC.LftDead Γ β)
    (h : BC.SharedSubtype D Δ Γ (.resLoan α p c β f) τ) :
    SharedReservedRoot D Δ Γ true α c τ :=
  SharedReservedRoot.transport h (by
    simp only [SharedReservedRoot, BC.LftVar.toFree?_monadLift]
    exact ⟨Or.inr ⟨trivial, .refl, .refl⟩, fun hd => (hb hd).elim⟩)

theorem SharedReservedRoot.resBorrow {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    {α β : Option Lifetime} {p f τ current : BC.Ty}
    (ha : ¬ BC.LftDead Γ α)
    (h : BC.SharedSubtype D Δ Γ (.resBorrow α p β f) τ) :
    SharedReservedRoot D Δ Γ false none current τ :=
  SharedReservedRoot.transport h (by
    simp only [SharedReservedRoot, BC.LftVar.toFree?_monadLift]
    exact Or.inl ha)


theorem SharedReservedRoot.copy {D D' : BC.DeclCtx} {Δ Δc : BC.TyVarCtx} {Γ : BC.LftCtx}
    {observe : Bool} {observer : Option Lifetime} {current σ τ : BC.Ty}
    (hr : SharedReservedRoot D Δ Γ observe observer current σ)
    (hal : σ.ValidLifetimes Γ) (hcp : BC.Copy D' Δc σ τ) : False := by
  induction hcp with
  | shrLoan hv hi ih =>
      subst hv
      rw [BC.Ty.ValidLifetimes_shrLoan] at hal
      exact ih hr hal.2
  | lit hv ho | var hv ho ht | tuple hv ho hn hi ih
  | symbolic hv ho | ifThenElse hv ho hi₀ hi₁ ih₀ ih₁ | fnPtr hv ho
  | adt hv ho _ _ _ _ | cons hv ho _ _ _ | variants hv ho _ _ _ _ =>
      subst hv
      simp only [SharedReservedRoot] at hr
  | shrBorrow hv ho =>
      subst hv
      rw [BC.Ty.ValidLifetimes_shrBorrow] at hal
      simp only [SharedReservedRoot] at hr
      exact (hr.not_live (by simpa using hal.1)).elim

theorem SharedReservedRoot.no_adt_access {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    {current σ : BC.Ty} {T : String} {αs : List (Option BC.LftVar)} {τs : List BC.Ty}
    {P : BC.Projs} {Pi : BC.PathElems} {k : BC.Capa}
    {observer : Option Lifetime}
    (hr : SharedReservedRoot D Δ Γ false observer current σ) (hal : σ.ValidLifetimes Γ)
    (ha : BC.Ty.PlaceProj Γ σ P k (.adt T αs τs) Pi) : False := by
  generalize ht : BC.Ty.adt T αs τs = target at ha
  induction ha with
  | base hp hv hi => rw [hv] at ht; rw [← ht] at hr; exact hr
  | enterMutLoan hv hd hp hi ha ih =>
      subst hv
      rw [BC.Ty.ValidLifetimes_mutLoan] at hal
      simp only [SharedReservedRoot, BC.LftVar.toFree?_monadLift] at hr
      exact ih (hr hd) hal.2 ht
  | enterShrLoan hv hk hp hi ha ih =>
      subst hv
      rw [BC.Ty.ValidLifetimes_shrLoan] at hal
      exact ih hr hal.2 ht
  | enterResLoan hv hl hk hp hi ha ih =>
      subst hv
      simp only [SharedReservedRoot, BC.LftVar.toFree?_monadLift] at hr
      rcases hr.1 with hd | ⟨ho, hc, hbound⟩
      · exact hl.not_dead hd
      · cases ho
  | derefMutBorrow hv hp hi hc ha ih =>
      subst hv
      rw [BC.Ty.ValidLifetimes_mutBorrow] at hal
      simp only [SharedReservedRoot] at hr
      exact hr.not_live (by simpa using hal.1)
  | derefShrBorrow hv hp hi hc ha ih =>
      subst hv
      rw [BC.Ty.ValidLifetimes_shrBorrow] at hal
      simp only [SharedReservedRoot] at hr
      exact hr.not_live (by simpa using hal.1)
  | derefBox hv hp hi ha ih | fieldTuple hv hg hp hi ha ih | fieldCons hv hg hp hi ha ih =>
      subst hv
      exact hr

end BorrowCheck.LLBCA

end
