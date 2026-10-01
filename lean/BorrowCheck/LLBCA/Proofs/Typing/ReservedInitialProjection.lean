/- Logical initial-view observations are branchwise; extracting a single
   physical loan-spine current remains a separate, stricter obligation. -/
module

public import BorrowCheck.LLBCA.Proofs.Typing.BorrowCurrent

@[expose] public section

namespace BorrowCheck.BC

private def InitialBorrowView (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx)
    (reservation : Option Lifetime) (observer : Lifetime) (future current : Value) :
    Value → Prop
  | .mutBorrow α p c =>
      ¬ LftDead Γ α ∧ LftGe Γ α (some observer) ∧
        Compat D p future ∧ SharedSubtype D Δ Γ c current
  | .resBorrow α p β f =>
      LftLe Γ α reservation ∧ ¬ LftDead Γ β ∧ LftGe Γ β (some observer) ∧
        Compat D f future ∧ SharedSubtype D Δ Γ p current
  | .mutLoan α c =>
      LftDead Γ α ∧ InitialBorrowView D Δ Γ reservation observer future current c
  | .shrLoan _ c => InitialBorrowView D Δ Γ reservation observer future current c
  | .resLoan _ _ _ β f =>
      LftDead Γ β ∧ InitialBorrowView D Δ Γ reservation observer future current f
  | .ifThenElse _ a b =>
      InitialBorrowView D Δ Γ reservation observer future current a ∧
      InitialBorrowView D Δ Γ reservation observer future current b
  | _ => False

private theorem conditionalInitialProjectionCounterexample
    (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (β : Lifetime) (hβ : LftLive Γ β) :
    SharedSubtype D Δ Γ
      (.ifThenElse ⟨0⟩ (.resBorrow none (.lit .bool) (some β) (.lit .bool))
        (.resBorrow none (.lit .bool) (some β) (.lit .bool)))
      (.resBorrow none (.lit .bool) (some β) (.lit .bool)) ∧
    InitialBorrowView D Δ Γ none β (.lit .bool) (.lit .bool)
      (.ifThenElse ⟨0⟩ (.resBorrow none (.lit .bool) (some β) (.lit .bool))
        (.resBorrow none (.lit .bool) (some β) (.lit .bool))) ∧
    ∀ c, (Value.ifThenElse ⟨0⟩ (.resBorrow none (.lit .bool) (some β) (.lit .bool))
      (.resBorrow none (.lit .bool) (some β) (.lit .bool))).borrowCurrent ≠ some c := by
  have ho : InitialBorrowView D Δ Γ none β (.lit .bool) (.lit .bool)
      (.resBorrow none (.lit .bool) (some β) (.lit .bool)) :=
    ⟨.refl rfl, fun hd => hd.not_live hβ, .refl rfl, .refl rfl, .refl rfl⟩
  exact ⟨.ifThenElseElim rfl (.refl rfl) (.refl rfl),
    ⟨ho, ho⟩, fun c => by simp [Value.borrowCurrent]⟩

private theorem InitialBorrowView.backward
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {reservation : Option Lifetime} {observer : Lifetime}
    {source target future current : Value}
    (h : SharedSubtype D Δ Γ source target)
    (ho : InitialBorrowView D Δ Γ reservation observer future current target) :
    InitialBorrowView D Δ Γ reservation observer future current source := by
  revert ho
  induction h using SharedSubtype.rec (motive_2 := fun _ _ _ _ _ => True) with
  | literalValue hs ht =>
      subst ht
      intro ho
      simp only [Literal.Val.toType, InitialBorrowView] at ho
  | symbolicElim hs ht | symbolicSubtype hs ht =>
      subst ht
      exact fun ho => ho.elim
  | ifThenElse hs ht h₀ h₁ ih₀ ih₁ =>
      subst hs; subst ht
      exact fun ho => ⟨ih₀ ho.1, ih₁ ho.2⟩
  | ifThenElseElim hs h₀ h₁ ih₀ ih₁ =>
      subst hs
      exact fun ho => ⟨ih₀ ho, ih₁ ho⟩
  | refl he => subst he; exact id
  | transRule h₀ h₁ ih₀ ih₁ => exact fun ho => ih₀ (ih₁ ho)
  | mutBorrow hs ht hl hc hi ih =>
      subst hs; subst ht
      exact fun ho => ⟨fun hd => ho.1 (hd.leDead hl), .trans ho.2.1 hl,
        hc.trans ho.2.2.1, .transRule hi ho.2.2.2⟩
  | resBorrow hs ht hα hβ hp hf ih =>
      subst hs; subst ht
      exact fun ho => ⟨.trans hα ho.1, fun hd => ho.2.1 (hd.leDead hβ),
        .trans ho.2.2.1 hβ, hf.trans ho.2.2.2.1, .transRule hp ho.2.2.2.2⟩
  | mutLoan hs ht hl hi ih =>
      subst hs; subst ht
      exact fun ho => ⟨ho.1.leDead hl, ih ho.2⟩
  | shrLoan hs ht hi ih =>
      subst hs; subst ht
      exact ih
  | resLoan hs ht hα hβ hp hc hf ihc ihf =>
      subst hs; subst ht
      exact fun ho => ⟨ho.1.leDead hβ, ihf ho.2⟩
  | resLoanActivate hs ht hd hp hf =>
      subst hs; subst ht
      exact id
  | resBorrowActivate hs ht hd =>
      subst hs; subst ht
      exact fun ho => ⟨.deadLe hd, ho⟩
  | resLoanDeadRight hs ht hd hp hf =>
      subst hs; subst ht
      exact id
  | resBorrowDeadRight hs ht hd =>
      subst hs; subst ht
      exact fun ho => ho.2
  | mutLoanDeadLeft hs ht hd hi ih =>
      subst hs; subst ht
      exact fun ho => ⟨hd, ih ho⟩
  | shrLoanLeft hs ht hi ih =>
      subst hs; subst ht
      exact ih
  | mutLoanRight hs ht hi ih =>
      subst hs; subst ht
      intro ho
      rw [LftCtx.kill_eq_of_dead ho.1] at ih
      exact ih ho.2
  | shrLoanRight hs ht hi ih =>
      subst hs; subst ht
      exact ih
  | mutBorrowDeadRight ht hd hc =>
      subst ht
      exact fun ho => (ho.1 hd).elim
  | shrBorrow hs ht hl hi ih | box hs ht hi ih | tuple hs ht hn hi ih
  | adt hs ht | cons hs ht | consAdt hs ht | adtStruct hs ht | bot hs ht hc =>
      subst ht
      intro ho
      exact ho.elim
  | shrBorrowDeadRight ht hd hc =>
      subst ht
      intro ho
      exact ho.elim
  | covariant hs ih | contravariant hs ih | invariant hs hs' ih ih' => trivial

private theorem InitialBorrowView.project
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {reservation : Option Lifetime} {observer : Lifetime}
    {source future current : Value}
    (h : InitialBorrowView D Δ Γ reservation observer future current source) :
    ∃ c, source.borrowCurrent = some c ∧ SharedSubtype D Δ Γ c current := by
  cases source with
  | symbolic => exact h.elim
  | ifThenElse s a b =>
      /- TODO(conditional_initial_projection): Both branches can satisfy
         InitialBorrowView while borrowCurrent returns none for the root.
         conditionalInitialProjectionCounterexample gives identical reserved
         branches with a live observer, so no single current is extractable.
         The public statement is not weakened with a source restriction. -/
      sorry
  | mutBorrow α p c => exact ⟨c, rfl, h.2.2.2⟩
  | resBorrow α p β f => exact ⟨p, rfl, h.2.2.2.2⟩
  | mutLoan α c => exact InitialBorrowView.project (source := c) h.2
  | shrLoan α c => exact InitialBorrowView.project (source := c) h
  | resLoan α p c β f => exact InitialBorrowView.project (source := f) h.2
  | lit | var | tuple | box | shrBorrow | adt | cons | bot => exact h.elim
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
  | lit | var | tuple | box | shrBorrow | adt | cons | bot => exact h.elim
termination_by sizeOf source

private theorem InitialBorrowView.realize
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {reservation : Option Lifetime} {observer : Lifetime} {source future current : Value}
    (h : InitialBorrowView D Δ Γ reservation observer future current source)
    (hw : source.WellFormed D Δ) :
    SharedSubtype D Δ Γ source (.resBorrow reservation current (some observer) future) := by
  cases source with
  | symbolic => exact h.elim
  | ifThenElse s a b =>
      have hr := Value.WellFormed.ifThenElse_iff.mp hw
      exact .ifThenElseElim rfl (InitialBorrowView.realize h.1 hr.2.1)
        (InitialBorrowView.realize h.2 hr.2.2)
  | mutBorrow α p c =>
      apply SharedSubtype.transRule (.mutBorrow rfl rfl h.2.1 h.2.2.1 h.2.2.2)
      exact .transRule (.resBorrowDeadRight rfl rfl .empty)
        (.resBorrow rfl rfl (.deadLe .empty) (.refl rfl) (.refl rfl) (.refl rfl))
  | resBorrow α p β f =>
      exact .resBorrow rfl rfl h.1 h.2.2.1 h.2.2.2.2 h.2.2.2.1
  | mutLoan α c =>
      exact .mutLoanDeadLeft rfl rfl h.1
        (InitialBorrowView.realize h.2 (Value.WellFormed.mutLoan_iff.mp hw))
  | shrLoan α c =>
      exact .shrLoanLeft rfl rfl
        (InitialBorrowView.realize h (Value.WellFormed.shrLoan_iff.mp hw))
  | resLoan α p c β f =>
      have hh := Value.WellFormed.resLoan_iff.mp hw
      apply SharedSubtype.transRule
        (.resLoan rfl rfl (.deadLe .empty) (.refl rfl) (.refl rfl) (.refl rfl) (.refl rfl))
      exact .transRule (.resLoanActivate rfl rfl .empty hh.1 (hh.1.symm.trans hh.2.1))
        (.mutLoanDeadLeft rfl rfl h.1 (InitialBorrowView.realize h.2 hh.2.2.2.2))
  | lit | var | tuple | box | shrBorrow | adt | cons | bot => exact h.elim
termination_by sizeOf source

/-- Recover a source current and rebuild the same reserved initial header
    after any justified shared refinement of that current. -/
theorem SharedSubtype.resBorrow_initial_projection
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {α : Option Lifetime} {β : Lifetime} {source p f : Value}
    (hw : source.WellFormed D Δ) (hβ : LftLive Γ β)
    (h : SharedSubtype D Δ Γ source (.resBorrow α p (some β) f)) :
    ∃ c, source.borrowCurrent = some c ∧ SharedSubtype D Δ Γ c p ∧
      ∀ p', SharedSubtype D Δ Γ c p' →
        SharedSubtype D Δ Γ source (.resBorrow α p' (some β) f) := by
  have ho := InitialBorrowView.backward h
    ⟨.refl rfl, fun hd => hd.not_live hβ, .refl rfl, .refl rfl, .refl rfl⟩
  obtain ⟨c, hc, hp⟩ := ho.project
  exact ⟨c, hc, hp, fun p' hh => (ho.replace hc hh).realize hw⟩

theorem SharedSubtype.resBorrow_components
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {α α' β : Option Lifetime} {β' : Lifetime} {p p' f f' : Value}
    (hβ : LftLive Γ β')
    (h : SharedSubtype D Δ Γ (.resBorrow α p β f) (.resBorrow α' p' (some β') f')) :
    LftLe Γ α α' ∧ LftGe Γ β (some β') ∧ Compat D f f' ∧ SharedSubtype D Δ Γ p p' := by
  have ho := InitialBorrowView.backward h
    ⟨.refl rfl, fun hd => hd.not_live hβ, .refl rfl, .refl rfl, .refl rfl⟩
  exact ⟨ho.1, ho.2.2⟩

theorem SharedSubtype.resLoan_resBorrow_future
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {α β reservation : Option Lifetime} {observer : Lifetime}
    {p c f promise future : Value}
    (hw : (Value.resLoan α p c β f).WellFormed D Δ) (hl : LftLive Γ observer)
    (h : SharedSubtype D Δ Γ (.resLoan α p c β f) (.resBorrow reservation promise (some observer) future)) :
    SharedSubtype D Δ Γ f (.resBorrow reservation promise (some observer) future) := by
  have ho := InitialBorrowView.backward h
    ⟨.refl rfl, fun hd => hd.not_live hl, .refl rfl, .refl rfl, .refl rfl⟩
  exact ho.2.realize (Value.WellFormed.resLoan_iff.mp hw).2.2.2.2

private theorem conditionalNonloanSourceCounterexample
    (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (β : Lifetime) (hβ : LftLive Γ β) :
    let source : Value := .ifThenElse ⟨0⟩
      (.resBorrow (some β) (.lit .bool) (some β) (.lit .bool))
      (.resBorrow (some β) (.lit .bool) (some β) (.lit .bool))
    LftLive Γ β ∧ source.WellFormed D Δ ∧
    SharedSubtype D Δ Γ source (.resBorrow (some β) (.lit .bool) (some β) (.lit .bool)) ∧
    (∀ α c, source ≠ .mutLoan α c) ∧
    (∀ α c, source ≠ .shrLoan α c) ∧
    (∀ α p c γ f, source ≠ .resLoan α p c γ f) ∧
    (∀ α p γ f, source ≠ .resBorrow α p γ f) ∧
    ¬ ∃ α p c, source = .mutBorrow (some α) p c := by
  dsimp only
  refine ⟨hβ, ?_, .ifThenElseElim rfl (.refl rfl) (.refl rfl), ?_⟩
  · simp only [Value.WellFormed.ifThenElse_iff, Value.WellFormed.resBorrow_iff,
      Value.WellFormed.lit_iff, and_true]
    exact ⟨.refl rfl, .refl rfl, .refl rfl⟩
  · simp

theorem SharedSubtype.resBorrow_nonloan_source
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {reservation : Option Lifetime} {observer : Lifetime} {source promise future : Value}
    (hl : LftLive Γ observer)
    (h : SharedSubtype D Δ Γ source (.resBorrow reservation promise (some observer) future))
    (hm : ∀ α c, source ≠ .mutLoan α c)
    (hs : ∀ α c, source ≠ .shrLoan α c)
    (hr : ∀ α p c β f, source ≠ .resLoan α p c β f)
    (hb : ∀ α p β f, source ≠ .resBorrow α p β f) :
    ∃ α p c, source = .mutBorrow (some α) p c ∧ LftGe Γ (some α) (some observer) ∧
      Compat D p future ∧ SharedSubtype D Δ Γ c promise := by
  have ho := InitialBorrowView.backward h
    ⟨.refl rfl, fun hd => hd.not_live hl, .refl rfl, .refl rfl, .refl rfl⟩
  cases source with
  | symbolic => exact ho.elim
  | ifThenElse s a b =>
      /- TODO(conditional_reserved_nonloan_source): A conditional of two
         identical reserved borrows eliminates to that borrow and is not
         any excluded loan/reserved-borrow root, yet is not a mutable-borrow
         root. The hypotheses do not exclude conditionals; see the verified
         conditionalNonloanSourceCounterexample and report. -/
      sorry
  | mutBorrow α p c =>
      cases α with
      | none => exact (ho.1 .empty).elim
      | some α => exact ⟨α, p, c, rfl, ho.2⟩
  | mutLoan α c => exact (hm α c rfl).elim
  | shrLoan α c => exact (hs α c rfl).elim
  | resLoan α p c β f => exact (hr α p c β f rfl).elim
  | resBorrow α p β f => exact (hb α p β f rfl).elim
  | lit | var | tuple | box | shrBorrow | adt | cons | bot => exact ho.elim

theorem SharedSubtype.mutLoan_to_resBorrow_dead
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {α reservation : Option Lifetime}
    {observer : Lifetime} {c promise future : Value}
    (hl : LftLive Γ observer)
    (h : SharedSubtype D Δ Γ (.mutLoan α c) (.resBorrow reservation promise (some observer) future)) :
    LftDead Γ α :=
  (InitialBorrowView.backward h
    ⟨.refl rfl, fun hd => hd.not_live hl, .refl rfl, .refl rfl, .refl rfl⟩).1

theorem SharedSubtype.resLoan_to_resBorrow_dead
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {α β reservation : Option Lifetime}
    {observer : Lifetime} {p c f promise future : Value}
    (hl : LftLive Γ observer)
    (h : SharedSubtype D Δ Γ (.resLoan α p c β f) (.resBorrow reservation promise (some observer) future)) :
    LftDead Γ β :=
  (InitialBorrowView.backward h
    ⟨.refl rfl, fun hd => hd.not_live hl, .refl rfl, .refl rfl, .refl rfl⟩).1

private theorem InitialBorrowView.realize_mutBorrow
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {reservation : Option Lifetime}
    {observer : Lifetime} {source future current : Value}
    (h : InitialBorrowView D Δ Γ reservation observer future current source)
    (hr : source.BorrowReady Γ) (hw : source.WellFormed D Δ) :
    SharedSubtype D Δ Γ source (.mutBorrow (some observer) future current) := by
  cases source with
  | symbolic => exact h.elim
  | ifThenElse s a b =>
      have hw' := Value.WellFormed.ifThenElse_iff.mp hw
      exact .ifThenElseElim rfl
        (InitialBorrowView.realize_mutBorrow h.1 hr.1 hw'.2.1)
        (InitialBorrowView.realize_mutBorrow h.2 hr.2 hw'.2.2)
  | mutBorrow => exact .mutBorrow rfl rfl h.2.1 h.2.2.1 h.2.2.2
  | resBorrow =>
      exact .transRule (.resBorrowActivate rfl rfl hr.1)
        (.mutBorrow rfl rfl h.2.2.1 h.2.2.2.1 h.2.2.2.2)
  | mutLoan α c =>
      exact .mutLoanDeadLeft rfl rfl h.1
        (InitialBorrowView.realize_mutBorrow h.2 hr.2 (Value.WellFormed.mutLoan_iff.mp hw))
  | shrLoan α c =>
      exact .shrLoanLeft rfl rfl
        (InitialBorrowView.realize_mutBorrow (source := c) h hr (Value.WellFormed.shrLoan_iff.mp hw))
  | resLoan α p c β f =>
      have hh := Value.WellFormed.resLoan_iff.mp hw
      apply SharedSubtype.transRule
        (.resLoan rfl rfl (.deadLe .empty) (.refl rfl) (.refl rfl) (.refl rfl) (.refl rfl))
      exact .transRule (.resLoanActivate rfl rfl .empty hh.1 (hh.1.symm.trans hh.2.1))
        (.mutLoanDeadLeft rfl rfl h.1 (InitialBorrowView.realize_mutBorrow h.2 hr.2 hh.2.2.2.2))
  | lit | var | tuple | box | shrBorrow | adt | cons | bot => exact h.elim
termination_by sizeOf source

theorem SharedSubtype.resBorrow_to_mutBorrow
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {reservation : Option Lifetime}
    {observer oldObserver : Lifetime} {source promise future oldPromise oldCurrent : Value}
    (h : SharedSubtype D Δ Γ source (.resBorrow reservation promise (some observer) future))
    (hw : source.WellFormed D Δ) (hl : LftLive Γ observer)
    (hold : SharedSubtype D Δ Γ source (.mutBorrow (some oldObserver) oldPromise oldCurrent))
    (hlold : LftLive Γ oldObserver) :
    SharedSubtype D Δ Γ source (.mutBorrow (some observer) future promise) := by
  have ho := InitialBorrowView.backward h
    ⟨.refl rfl, fun hd => hd.not_live hl, .refl rfl, .refl rfl, .refl rfl⟩
  exact ho.realize_mutBorrow (hold.borrowReady hlold) hw

theorem SharedSubtype.mutBorrow_resBorrow_components
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {α reservation : Option Lifetime} {observer : Lifetime} {p c promise future : Value}
    (hl : LftLive Γ observer)
    (h : SharedSubtype D Δ Γ (.mutBorrow α p c) (.resBorrow reservation promise (some observer) future)) :
    LftGe Γ α (some observer) ∧ Compat D p future ∧ SharedSubtype D Δ Γ c promise :=
  (InitialBorrowView.backward h
    ⟨.refl rfl, fun hd => hd.not_live hl, .refl rfl, .refl rfl, .refl rfl⟩).2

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
  exact .mutBorrow he rfl hα hf hc

end BorrowCheck.BC

end
