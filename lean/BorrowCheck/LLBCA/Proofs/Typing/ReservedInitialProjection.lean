/- Reserved initial-borrow views: a shared subtyping into a live reserved
   borrow exposes a unique physical loan-spine current in its source. -/
module

public import BorrowCheck.LLBCA.Proofs.Typing.BorrowCurrent
public import BorrowCheck.BC.Proofs.Basic

@[expose] public section

namespace BorrowCheck.BC

private def InitialBorrowView (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx)
    (reservation : Option Lifetime) (observer : Lifetime) (future current : Value) :
    Value → Prop
  | .mutBorrow α p c =>
      ¬ LftDead Γ (LftVar.toFree? α) ∧ LftGe Γ (LftVar.toFree? α) (some observer) ∧
        SharedSubtype D Δ Γ future p ∧ SharedSubtype D Δ Γ c current
  | .resBorrow α p β f =>
      LftLe Γ (LftVar.toFree? α) reservation ∧ ¬ LftDead Γ (LftVar.toFree? β) ∧
        LftGe Γ (LftVar.toFree? β) (some observer) ∧
        SharedSubtype D Δ Γ future f ∧ SharedSubtype D Δ Γ p current
  | .mutLoan α c =>
      LftDead Γ (LftVar.toFree? α) ∧ InitialBorrowView D Δ Γ reservation observer future current c
  | .shrLoan _ c => InitialBorrowView D Δ Γ reservation observer future current c
  | .resLoan _ _ _ β f =>
      LftDead Γ (LftVar.toFree? β) ∧
        InitialBorrowView D Δ Γ reservation observer future current f
  | _ => False

private theorem InitialBorrowView.backward
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {reservation : Option Lifetime} {observer : Lifetime}
    {source target future current : Value}
    (h : SharedSubtype D Δ Γ source target)
    (ho : InitialBorrowView D Δ Γ reservation observer future current target) :
    InitialBorrowView D Δ Γ reservation observer future current source := by
  revert ho
  have hₘ : SubtypeM _ _ _ ∅ .shared _ _ := h
  clear h
  generalize (∅ : LftSet) = Α at hₘ
  induction hₘ using SharedSubtype.recShared (motive_2 := fun _ _ _ _ _ => True) with
  | literalValue hs ht =>
      subst ht
      intro ho
      simp only [Literal.Val.toType, InitialBorrowView] at ho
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
      simp only [InitialBorrowView, LftVar.toFree?_monadLift]
      exact fun ho => ⟨fun hd => ho.1 (hd.leDead hl), .trans ho.2.1 hl,
        .transRule ho.2.2.1 hc, .transRule (hi.shared_change_alpha ∅) ho.2.2.2⟩
  | resBorrow hs ht hα hβ hp hf ihp ihf =>
      subst hs; subst ht
      simp only [InitialBorrowView, LftVar.toFree?_monadLift]
      exact fun ho => ⟨.trans hα ho.1, fun hd => ho.2.1 (hd.leDead hβ),
        .trans ho.2.2.1 hβ, .transRule ho.2.2.2.1 hf, .transRule (hp.shared_change_alpha ∅)
            ho.2.2.2.2⟩
  | mutLoan hs ht hl hi ih =>
      subst hs; subst ht
      simp only [InitialBorrowView, LftVar.toFree?_monadLift]
      exact fun ho => ⟨ho.1.leDead hl, ih ho.2⟩
  | shrLoan hs ht _ hi ih =>
      subst hs; subst ht
      exact ih
  | sharedResLoan hs ht hα hβ hp hc hf ihc ihf =>
      subst hs; subst ht
      simp only [InitialBorrowView, LftVar.toFree?_monadLift]
      exact fun ho => ⟨ho.1.leDead hβ, ihf ho.2⟩
  | sharedResLoanActivate hs ht hd hp hf =>
      subst hs; subst ht
      exact id
  | resBorrowActivate hs ht hd =>
      subst hs; subst ht
      simp only [InitialBorrowView, LftVar.toFree?_monadLift]
      exact fun ho => ⟨.deadLe hd, ho⟩
  | resLoanDeadRight hs ht hd hp hf =>
      subst hs; subst ht
      exact id
  | resBorrowRight hs ht =>
      subst hs; subst ht
      simp only [InitialBorrowView, LftVar.toFree?_monadLift]
      exact fun ho => ho.2
  | mutLoanDeadLeft hs ht hd hi ih =>
      subst hs; subst ht
      simp only [InitialBorrowView, LftVar.toFree?_monadLift]
      exact fun ho => ⟨hd, ih ho⟩
  | sharedShrLoanLeft hs ht hi ih =>
      subst hs; subst ht
      exact ih
  | sharedMutLoanRight hs ht hi ih =>
      subst hs; subst ht
      simp only [InitialBorrowView, LftVar.toFree?_monadLift]
      intro ho
      rw [LftCtx.kill_eq_of_dead ho.1] at ih
      exact ih ho.2
  | shrLoanRight hs ht hi ih =>
      subst hs; subst ht
      exact ih
  | shrBorrow hs ht hl hi ih | box hs ht hi ih | tuple hs ht hn hi ih
  | adt hs ht | cons hs ht | consAdt hs ht | adtStruct hs ht | sharedBot hs ht hc | bot hs ht _ hc =>
      subst ht
      intro ho
      exact ho.elim
  | fnPtr _ _ _ hv₁ =>
      obtain ⟨_, _, _, rfl⟩ := BorrowCheck.BC.Value.eq_fnPtr_of_mapOptLifetimes hv₁
      intro ho
      exact ho.elim
  | mutBorrowDeadRight hs ht hd =>
      subst ht
      simp only [InitialBorrowView, LftVar.toFree?_monadLift]
      intro ho
      exact absurd hd ho.1
  | shrBorrowDeadRight hs ht =>
      subst ht
      intro ho
      exact ho.elim
  | sharedMutBorrowDeadRight hs ht hd =>
      subst ht
      simp only [InitialBorrowView, LftVar.toFree?_monadLift]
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
      simp only [InitialBorrowView, LftVar.toFree?_monadLift]
      intro ho
      exact ih ho.2
  | mutLoanRightForget hs ht hi _ ih =>
      subst hs; subst ht
      simp only [InitialBorrowView, LftVar.toFree?_monadLift]
      intro ho
      rw [LftCtx.kill_eq_of_dead ho.1] at ih
      exact ih ho.2
  | resLoanActivate hs ht hd hp hf =>
      subst hs; subst ht
      exact id
  | resLoan hs ht hα hβ hp hc hf _ ihc ihf =>
      subst hs; subst ht
      simp only [InitialBorrowView, LftVar.toFree?_monadLift]
      exact fun ho => ⟨ho.1.leDead hβ, ihf ho.2⟩
private theorem InitialBorrowView.project
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {reservation : Option Lifetime} {observer : Lifetime}
    {source future current : Value}
    (h : InitialBorrowView D Δ Γ reservation observer future current source) :
    ∃ c, source.borrowCurrent = some c ∧ SharedSubtype D Δ Γ c current := by
  cases source with
  | symbolic => exact h.elim
  | ifThenElse s a b => exact h.elim
  | mutBorrow α p c => exact ⟨c, rfl, h.2.2.2⟩
  | resBorrow α p β f => exact ⟨p, rfl, h.2.2.2.2⟩
  | mutLoan α c => exact InitialBorrowView.project (source := c) h.2
  | shrLoan α c => exact InitialBorrowView.project (source := c) h
  | resLoan α p c β f => exact InitialBorrowView.project (source := f) h.2
  | lit | var | tuple | box | shrBorrow | adt | cons | bot | fnPtr => exact h.elim
termination_by sizeOf source

private theorem InitialBorrowView.replace
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {reservation : Option Lifetime} {observer : Lifetime}
    {source future current selected new : Value}
    (h : InitialBorrowView D Δ Γ reservation observer future current source)
    (he : source.borrowCurrent = some selected)
    (hn : SharedSubtype D Δ Γ selected new) :
    InitialBorrowView D Δ Γ reservation observer future new source := by
  cases source with
  | symbolic => exact h.elim
  | ifThenElse s a b => cases he
  | mutBorrow α p c =>
      cases Option.some.inj he
      exact ⟨h.1, h.2.1, h.2.2.1, hn⟩
  | resBorrow α p β f =>
      cases Option.some.inj he
      exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, hn⟩
  | mutLoan α c => exact ⟨h.1, InitialBorrowView.replace (source := c) h.2 he hn⟩
  | shrLoan α c => exact InitialBorrowView.replace (source := c) h he hn
  | resLoan α p c β f => exact ⟨h.1, InitialBorrowView.replace (source := f) h.2 he hn⟩
  | lit | var | tuple | box | shrBorrow | adt | cons | bot | fnPtr => exact h.elim
termination_by sizeOf source

private theorem InitialBorrowView.realize
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {reservation : Option Lifetime} {observer : Lifetime} {source future current : Value}
    (h : InitialBorrowView D Δ Γ reservation observer future current source)
    (hw : source.WellFormedL D Δ) (hlc : source.LCv []) (hW : source.WellFormed D Δ)
    (hF : future.WellFormed D Δ) :
    SharedSubtype D Δ Γ source (.resBorrow reservation current (some observer) future) := by
  cases source with
  | symbolic => exact h.elim
  | ifThenElse s a b => exact h.elim
  | mutBorrow α p c =>
      simp only [Value.LCv] at hlc
      obtain ⟨a, rfl⟩ := LftVar.closed_iff_exists_ofOpt.mp hlc.1
      simp only [InitialBorrowView, LftVar.toFree?_ofOpt] at h
      rw [← LftVar.monadLift_eq_ofOpt]
      apply SubtypeM.transRule (.mutBorrow rfl rfl h.2.1 h.2.2.1 h.2.2.2.of_empty_alpha)
      exact .transRule (.resBorrowRight rfl rfl)
        (.resBorrow rfl rfl (.deadLe .empty) (.refl rfl) (.refl rfl) (.refl rfl))
  | resBorrow α p β f =>
      simp only [Value.LCv] at hlc
      obtain ⟨a, rfl⟩ := LftVar.closed_iff_exists_ofOpt.mp hlc.1
      obtain ⟨b, rfl⟩ := LftVar.closed_iff_exists_ofOpt.mp hlc.2.2.1
      simp only [InitialBorrowView, LftVar.toFree?_ofOpt] at h
      rw [← LftVar.monadLift_eq_ofOpt, ← LftVar.monadLift_eq_ofOpt]
      exact .resBorrow rfl rfl h.1 h.2.2.1 h.2.2.2.2.of_empty_alpha h.2.2.2.1
  | mutLoan α c =>
      simp only [Value.LCv] at hlc
      obtain ⟨a, rfl⟩ := LftVar.closed_iff_exists_ofOpt.mp hlc.1
      simp only [InitialBorrowView, LftVar.toFree?_ofOpt] at h
      rw [← LftVar.monadLift_eq_ofOpt]
      exact .mutLoanDeadLeft rfl rfl (by decide) h.1
        (InitialBorrowView.realize h.2 (Value.WellFormedL.mutLoan_iff.mp hw) hlc.2
          (Value.WellFormed.mutLoan_iff.mp hW).1 hF)
  | shrLoan α c =>
      simp only [Value.LCv] at hlc
      obtain ⟨a, rfl⟩ := LftVar.closed_iff_exists_ofOpt.mp hlc.1
      simp only [InitialBorrowView] at h
      rw [← LftVar.monadLift_eq_ofOpt]
      exact .sharedShrLoanLeft rfl rfl rfl
        (InitialBorrowView.realize h (Value.WellFormedL.shrLoan_iff.mp hw) hlc.2
          (Value.WellFormed.shrLoan_iff.mp hW).1 hF)
  | resLoan α p c β f =>
      have hh := Value.WellFormedL.resLoan_iff.mp hw
      simp only [Value.LCv] at hlc
      obtain ⟨a, rfl⟩ := LftVar.closed_iff_exists_ofOpt.mp hlc.1
      obtain ⟨b, rfl⟩ := LftVar.closed_iff_exists_ofOpt.mp hlc.2.2.2.1
      simp only [InitialBorrowView, LftVar.toFree?_ofOpt] at h
      rw [← LftVar.monadLift_eq_ofOpt, ← LftVar.monadLift_eq_ofOpt]
      have hW' := Value.WellFormed.resLoan_iff.mp hW
      apply SubtypeM.transRule
        (.resLoan rfl rfl (.deadLe .empty) (.refl rfl) (.refl rfl) (.refl rfl) (.refl rfl))
      exact .transRule (.sharedResLoanActivate rfl rfl rfl .empty hh.1 (hh.1.symm.trans hh.2.1))
        (.mutLoanDeadLeft rfl rfl (by decide) h.1
          (InitialBorrowView.realize h.2 hh.2.2.2.2 hlc.2.2.2.2 hW'.2.2.2.2.1 hF))
  | lit | var | tuple | box | shrBorrow | adt | cons | bot | fnPtr => exact h.elim
termination_by sizeOf source

/-- Recover a source current and rebuild the same reserved initial header
    after any justified shared refinement of that current. -/
theorem SharedSubtype.resBorrow_initial_projectionRec
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {α : Option Lifetime} {β : Lifetime} {source p f : Value} (hD : D.WellFormed)
    (hW : source.WellFormed D Δ) (hlc : source.LCv []) (hβ : LftLive Γ β)
    (h : SharedSubtype D Δ Γ source (.resBorrow α p (some β) f)) :
    ∃ c, source.borrowCurrent = some c ∧ SharedSubtype D Δ Γ c p ∧
      ∀ p', SharedSubtype D Δ Γ c p' →
        SharedSubtype D Δ Γ source (.resBorrow α p' (some β) f) := by
  have ho := InitialBorrowView.backward h
    ⟨.refl (LftVar.toFree?_monadLift _), fun hd => hd.not_live hβ, .refl rfl, .refl rfl, .refl rfl⟩
  obtain ⟨c, hc, hp⟩ := ho.project
  exact ⟨c, hc, hp, fun p' hh => (ho.replace hc hh).realize hW.toL hlc hW
    (Value.WellFormed.resBorrow_iff.mp (h.wf_fwd hD hW)).2.2.1⟩

theorem SharedSubtype.resBorrow_initial_projection
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {α : Option Lifetime} {β : Lifetime} {source p f : Value}
    (hD : D.WellFormed) (hw : source.WellFormed D Δ) (hβ : LftLive Γ β)
    (h : SharedSubtype D Δ Γ source (.resBorrow α p (some β) f)) :
    ∃ c, source.borrowCurrent = some c ∧ SharedSubtype D Δ Γ c p ∧
      ∀ p', SharedSubtype D Δ Γ c p' →
        SharedSubtype D Δ Γ source (.resBorrow α p' (some β) f) :=
  h.resBorrow_initial_projectionRec hD hw (Value.ClosedIn.toLCv hw.closed) hβ

theorem SharedSubtype.resBorrow_components
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {α α' β : Option Lifetime} {β' : Lifetime} {p p' f f' : Value}
    (hβ : LftLive Γ β')
    (h : SharedSubtype D Δ Γ (.resBorrow α p β f) (.resBorrow α' p' (some β') f')) :
    LftLe Γ α α' ∧ LftGe Γ β (some β') ∧ SharedSubtype D Δ Γ f' f ∧
      SharedSubtype D Δ Γ p p' := by
  have ho := InitialBorrowView.backward h
    ⟨.refl (LftVar.toFree?_monadLift _), fun hd => hd.not_live hβ, .refl rfl, .refl rfl, .refl rfl⟩
  simp only [InitialBorrowView, LftVar.toFree?_monadLift] at ho
  exact ⟨ho.1, ho.2.2⟩

theorem SharedSubtype.resLoan_resBorrow_future
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {α β reservation : Option Lifetime} {observer : Lifetime}
    {p c f promise future : Value}
    (hD : D.WellFormed) (hw : (Value.resLoan α p c β f).WellFormed D Δ)
    (hlc : (Value.resLoan α p c β f).LCv [])
    (hl : LftLive Γ observer)
    (h : SharedSubtype D Δ Γ (.resLoan α p c β f) (.resBorrow reservation promise (some observer) future)) :
    SharedSubtype D Δ Γ f (.resBorrow reservation promise (some observer) future) := by
  have ho := InitialBorrowView.backward h
    ⟨.refl (LftVar.toFree?_monadLift _), fun hd => hd.not_live hl, .refl rfl, .refl rfl, .refl rfl⟩
  simp only [InitialBorrowView] at ho
  simp only [Value.LCv] at hlc
  exact ho.2.realize (Value.WellFormedL.resLoan_iff.mp hw.toL).2.2.2.2 hlc.2.2.2.2
    (Value.WellFormed.resLoan_iff.mp hw).2.2.2.2.1
    (Value.WellFormed.resBorrow_iff.mp (h.wf_fwd hD hw)).2.2.1

theorem SharedSubtype.resBorrow_nonloan_source
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {reservation : Option Lifetime} {observer : Lifetime} {source promise future : Value}
    (hl : LftLive Γ observer)
    (h : SharedSubtype D Δ Γ source (.resBorrow reservation promise (some observer) future))
    (hm : ∀ α c, source ≠ .mutLoan α c)
    (hs : ∀ α c, source ≠ .shrLoan α c)
    (hr : ∀ α p c β f, source ≠ .resLoan α p c β f)
    (hb : ∀ α p β f, source ≠ .resBorrow α p β f) :
    ∃ (α : Lifetime) (p c : Value), source = .mutBorrow (some α) p c ∧ LftGe Γ (some α) (some observer) ∧
      SharedSubtype D Δ Γ future p ∧ SharedSubtype D Δ Γ c promise := by
  have ho := InitialBorrowView.backward h
    ⟨.refl (LftVar.toFree?_monadLift _), fun hd => hd.not_live hl, .refl rfl, .refl rfl, .refl rfl⟩
  cases source with
  | symbolic => exact ho.elim
  | ifThenElse s a b => exact ho.elim
  | mutBorrow α p c =>
      rcases α with _ | (α | b)
      · exact (ho.1 .empty).elim
      · exact ⟨α, p, c, rfl, ho.2⟩
      · exact (ho.1 .empty).elim
  | mutLoan α c => exact (hm α c rfl).elim
  | shrLoan α c => exact (hs α c rfl).elim
  | resLoan α p c β f => exact (hr α p c β f rfl).elim
  | resBorrow α p β f => exact (hb α p β f rfl).elim
  | lit | var | tuple | box | shrBorrow | adt | cons | bot | fnPtr => exact ho.elim

theorem SharedSubtype.mutLoan_to_resBorrow_dead
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {α reservation : Option Lifetime}
    {observer : Lifetime} {c promise future : Value}
    (hl : LftLive Γ observer)
    (h : SharedSubtype D Δ Γ (.mutLoan α c) (.resBorrow reservation promise (some observer) future)) :
    LftDead Γ α := by
  have ho := InitialBorrowView.backward h
    ⟨.refl (LftVar.toFree?_monadLift _), fun hd => hd.not_live hl, .refl rfl, .refl rfl, .refl rfl⟩
  simp only [InitialBorrowView, LftVar.toFree?_monadLift] at ho
  exact ho.1

theorem SharedSubtype.resLoan_to_resBorrow_dead
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {α β reservation : Option Lifetime}
    {observer : Lifetime} {p c f promise future : Value}
    (hl : LftLive Γ observer)
    (h : SharedSubtype D Δ Γ (.resLoan α p c β f) (.resBorrow reservation promise (some observer) future)) :
    LftDead Γ β := by
  have ho := InitialBorrowView.backward h
    ⟨.refl (LftVar.toFree?_monadLift _), fun hd => hd.not_live hl, .refl rfl, .refl rfl, .refl rfl⟩
  simp only [InitialBorrowView, LftVar.toFree?_monadLift] at ho
  exact ho.1

private theorem InitialBorrowView.realize_mutBorrow
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {reservation : Option Lifetime}
    {observer : Lifetime} {source future current : Value}
    (h : InitialBorrowView D Δ Γ reservation observer future current source)
    (hr : source.BorrowReady Γ) (hw : source.WellFormedL D Δ) (hlc : source.LCv [])
    (hW : source.WellFormed D Δ) (hF : future.WellFormed D Δ) :
    SharedSubtype D Δ Γ source (.mutBorrow (some observer) future current) := by
  cases source with
  | symbolic => exact h.elim
  | ifThenElse s a b => exact h.elim
  | mutBorrow α p c =>
      simp only [Value.LCv] at hlc
      obtain ⟨a, rfl⟩ := LftVar.closed_iff_exists_ofOpt.mp hlc.1
      simp only [InitialBorrowView, LftVar.toFree?_ofOpt] at h
      rw [← LftVar.monadLift_eq_ofOpt]
      exact .mutBorrow rfl rfl h.2.1 h.2.2.1 h.2.2.2.of_empty_alpha
  | resBorrow α p β f =>
      simp only [Value.LCv] at hlc
      obtain ⟨a, rfl⟩ := LftVar.closed_iff_exists_ofOpt.mp hlc.1
      obtain ⟨b, rfl⟩ := LftVar.closed_iff_exists_ofOpt.mp hlc.2.2.1
      simp only [InitialBorrowView, LftVar.toFree?_ofOpt] at h
      simp only [Value.BorrowReady, LftVar.toFree?_ofOpt] at hr
      rw [← LftVar.monadLift_eq_ofOpt, ← LftVar.monadLift_eq_ofOpt]
      exact .transRule (.resBorrowActivate rfl rfl (by decide) hr.1)
        (.mutBorrow rfl rfl h.2.2.1 h.2.2.2.1 h.2.2.2.2.of_empty_alpha)
  | mutLoan α c =>
      simp only [Value.LCv] at hlc
      obtain ⟨a, rfl⟩ := LftVar.closed_iff_exists_ofOpt.mp hlc.1
      simp only [InitialBorrowView, LftVar.toFree?_ofOpt] at h
      simp only [Value.BorrowReady] at hr
      rw [← LftVar.monadLift_eq_ofOpt]
      exact .mutLoanDeadLeft rfl rfl (by decide) h.1
        (InitialBorrowView.realize_mutBorrow h.2 hr.2 (Value.WellFormedL.mutLoan_iff.mp hw) hlc.2
          (Value.WellFormed.mutLoan_iff.mp hW).1 hF)
  | shrLoan α c =>
      simp only [Value.LCv] at hlc
      obtain ⟨a, rfl⟩ := LftVar.closed_iff_exists_ofOpt.mp hlc.1
      simp only [InitialBorrowView] at h
      simp only [Value.BorrowReady] at hr
      rw [← LftVar.monadLift_eq_ofOpt]
      exact .sharedShrLoanLeft rfl rfl rfl
        (InitialBorrowView.realize_mutBorrow (source := c) h hr
          (Value.WellFormedL.shrLoan_iff.mp hw) hlc.2 (Value.WellFormed.shrLoan_iff.mp hW).1 hF)
  | resLoan α p c β f =>
      have hh := Value.WellFormedL.resLoan_iff.mp hw
      simp only [Value.LCv] at hlc
      obtain ⟨a, rfl⟩ := LftVar.closed_iff_exists_ofOpt.mp hlc.1
      obtain ⟨b, rfl⟩ := LftVar.closed_iff_exists_ofOpt.mp hlc.2.2.2.1
      simp only [InitialBorrowView, LftVar.toFree?_ofOpt] at h
      simp only [Value.BorrowReady] at hr
      rw [← LftVar.monadLift_eq_ofOpt, ← LftVar.monadLift_eq_ofOpt]
      have hW' := Value.WellFormed.resLoan_iff.mp hW
      apply SubtypeM.transRule
        (.resLoan rfl rfl (.deadLe .empty) (.refl rfl) (.refl rfl) (.refl rfl) (.refl rfl))
      exact .transRule (.sharedResLoanActivate rfl rfl rfl .empty hh.1 (hh.1.symm.trans hh.2.1))
        (.mutLoanDeadLeft rfl rfl (by decide) h.1
          (InitialBorrowView.realize_mutBorrow h.2 hr.2 hh.2.2.2.2 hlc.2.2.2.2 hW'.2.2.2.2.1 hF))
  | lit | var | tuple | box | shrBorrow | adt | cons | bot | fnPtr => exact h.elim
termination_by sizeOf source

theorem SharedSubtype.resBorrow_to_mutBorrow
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {reservation : Option Lifetime}
    {observer oldObserver : Lifetime} {source promise future oldPromise oldCurrent : Value}
    (h : SharedSubtype D Δ Γ source (.resBorrow reservation promise (some observer) future))
    (hD : D.WellFormed) (hw : source.WellFormed D Δ) (hlc : source.LCv []) (hl : LftLive Γ observer)
    (hold : SharedSubtype D Δ Γ source (.mutBorrow (some oldObserver) oldPromise oldCurrent))
    (hlold : LftLive Γ oldObserver) :
    SharedSubtype D Δ Γ source (.mutBorrow (some observer) future promise) := by
  have ho := InitialBorrowView.backward h
    ⟨.refl (LftVar.toFree?_monadLift _), fun hd => hd.not_live hl, .refl rfl, .refl rfl, .refl rfl⟩
  exact ho.realize_mutBorrow (hold.borrowReady hlold) hw.toL hlc hw
    (Value.WellFormed.resBorrow_iff.mp (h.wf_fwd hD hw)).2.2.1

theorem SharedSubtype.mutBorrow_resBorrow_components
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {α reservation : Option Lifetime} {observer : Lifetime} {p c promise future : Value}
    (hl : LftLive Γ observer)
    (h : SharedSubtype D Δ Γ (.mutBorrow α p c) (.resBorrow reservation promise (some observer) future)) :
    LftGe Γ α (some observer) ∧ SharedSubtype D Δ Γ future p ∧
      SharedSubtype D Δ Γ c promise := by
  have ho := InitialBorrowView.backward h
    ⟨.refl (LftVar.toFree?_monadLift _), fun hd => hd.not_live hl, .refl rfl, .refl rfl, .refl rfl⟩
  simp only [InitialBorrowView, LftVar.toFree?_monadLift] at ho
  exact ho.2

theorem SharedSubtype.resBorrow_nonloan_to_mutBorrow
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {reservation : Option Lifetime} {observer : Lifetime} {source promise future : Value}
    (hl : LftLive Γ observer)
    (h : SharedSubtype D Δ Γ source (.resBorrow reservation promise (some observer) future))
    (hm : ∀ α c, source ≠ .mutLoan α c)
    (hs : ∀ α c, source ≠ .shrLoan α c)
    (hr : ∀ α p c β f, source ≠ .resLoan α p c β f)
    (hb : ∀ α p β f, source ≠ .resBorrow α p β f) :
    SharedSubtype D Δ Γ source (.mutBorrow (some observer) future promise) := by
  obtain ⟨α, p, c, he, hα, hf, hc⟩ := h.resBorrow_nonloan_source hl hm hs hr hb
  exact .mutBorrow he rfl hα hf hc.of_empty_alpha

end BorrowCheck.BC

end
