/-
  BorrowCheck.LLBCA.Proofs.Ghost.MixedBorrowCurrent — the current observed through a
  mutable-borrow view, along the mixed shared subtyping (BC's `SharedSubtype.borrowCurrent`,
  `resBorrow_view`, `mutBorrow_view`, `borrowReady` of `Typing/BorrowCurrent.lean`, over
  `SharedSubtypeMixed`).
-/
module

public import BorrowCheck.LLBCA.Proofs.Ghost.MixedMeta
public import BorrowCheck.Tactics.PolarityCirc
public import BorrowCheck.LLBCA.Proofs.LftCtx
public import BorrowCheck.LLBCA.Proofs.Typing.BorrowCurrent

@[expose] public section

namespace BorrowCheck.BC

open BorrowCheck.LLBCA (SharedSubtypeMixed)

/-- Killing a dead lifetime leaves an LLBCα context unchanged. -/
theorem _root_.BorrowCheck.LLBCA.LftCtx.kill_eq_of_dead {Γ : LLBCA.LftCtx}
    {α : Option Lifetime} (h : LftDead Γ.toLftCtx α) : Γ.kill α = Γ := by
  rcases α with _ | a
  · exact LLBCA.LftCtx.kill_none Γ
  · have h1 : Γ.toLftCtx.kill (some a) = Γ.toLftCtx := LftCtx.kill_eq_of_dead h
    obtain ⟨Γ₀, gh, hgl, anc, haf⟩ := Γ
    simp only [LLBCA.LftCtx.kill] at h1 ⊢
    simp only [h1, LLBCA.LftCtx.mk.injEq, true_and]
    exact ⟨Finset.inter_eq_left.mpr hgl, Finset.inter_eq_left.mpr haf⟩

/-- The observation of a current through a live mutable-borrow view, along `⊢_G`. -/
private def CurrentObservationM (D : DeclCtx) (Δ : LLBCA.TyVarCtx) (Γ : LLBCA.LftCtx)
    (G : Finset Lifetime) (observer : Lifetime) (promise current : Value) : Value → Prop
  | .mutBorrow α p c =>
      ¬ LftDead Γ.toLftCtx (LftVar.toFree? α) ∧
        LftGe Γ.toLftCtx (LftVar.toFree? α) (some observer) ∧
        SharedSubtypeMixed D Δ Γ G .circ promise p ∧ SharedSubtypeMixed D Δ Γ G .circ c current
  | .resBorrow α p β f =>
      LftDead Γ.toLftCtx (LftVar.toFree? α) ∧ ¬ LftDead Γ.toLftCtx (LftVar.toFree? β) ∧
        LftGe Γ.toLftCtx (LftVar.toFree? β) (some observer) ∧
        SharedSubtypeMixed D Δ Γ G .circ promise f ∧ SharedSubtypeMixed D Δ Γ G .circ p current
  | .mutLoan α c =>
      LftDead Γ.toLftCtx (LftVar.toFree? α) ∧
        CurrentObservationM D Δ Γ G observer promise current c
  | .shrLoan _ c => CurrentObservationM D Δ Γ G observer promise current c
  | .resLoan _ _ _ β f =>
      LftDead Γ.toLftCtx (LftVar.toFree? β) ∧
        CurrentObservationM D Δ Γ G observer promise current f
  | _ => False

private theorem CurrentObservationM.backward
    {D : DeclCtx} {Δ : LLBCA.TyVarCtx} {Γ : LLBCA.LftCtx} {G : Finset Lifetime}
    {source target promise current : Value} {observer : Lifetime}
    (h : SharedSubtypeMixed D Δ Γ G .circ source target)
    (ho : CurrentObservationM D Δ Γ G observer promise current target) :
    CurrentObservationM D Δ Γ G observer promise current source := by
  refine @SharedSubtypeMixed.rec D Δ
    (motive_1 := fun Γ G ε source target _ => ε = .circ →
      CurrentObservationM D Δ Γ G observer promise current target →
        CurrentObservationM D Δ Γ G observer promise current source)
    (motive_2 := fun _ _ _ _ _ _ _ => True)
    ?refl ?transRule ?literalValue ?mutBorrow ?shrBorrow ?mutLoan ?shrLoan ?resBorrow
    ?resBorrowActivate ?resBorrowRight ?resLoan ?resLoanActivate ?resLoanDeadRight ?box ?bot
    ?mutLoanDeadLeft ?shrLoanLeft ?mutLoanRight ?shrLoanRight ?tuple ?adt ?cons ?consAdt
    ?adtStruct ?fnPtr ?fnPtrPos ?fnPtrLink ?fnPtrNegKill ?fnPtrNegLocal ?symbolicElim ?symbolicSubtype ?ifThenElse ?covariant ?contravariant
    ?invariant _ _ _ _ _ h rfl ho
  case refl =>
      pn_circ_intros; rename_i he ho
      subst he; exact ho
  case transRule =>
      pn_circ_intros; rename_i ih₀ ih₁ ho
      exact ih₀ (ih₁ ho)
  case literalValue =>
      pn_circ_intros; rename_i hs ht ho
      subst ht
      simp only [Literal.Val.toType, CurrentObservationM] at ho
  case mutBorrow =>
      pn_circ_intros; rename_i hs ht hl hc hi _ _ ho
      subst hs; subst ht
      simp only [CurrentObservationM, LftVar.toFree?_monadLift] at ho ⊢
      exact ⟨fun hd => ho.1 (hd.leDead hl), .trans ho.2.1 hl,
        .transRule ho.2.2.1 hc, .transRule hi ho.2.2.2⟩
  case resBorrow =>
      pn_circ_intros; rename_i hs ht hα hβ hp hf _ _ ho
      subst hs; subst ht
      simp only [CurrentObservationM, LftVar.toFree?_monadLift] at ho ⊢
      exact ⟨ho.1.leDead hα, fun hd => ho.2.1 (hd.leDead hβ),
        .trans ho.2.2.1 hβ, .transRule ho.2.2.2.1 hf, .transRule hp ho.2.2.2.2⟩
  case mutLoan =>
      pn_circ_intros; rename_i hs ht hl _ ih ho
      subst hs; subst ht
      simp only [CurrentObservationM, LftVar.toFree?_monadLift] at ho ⊢
      exact ⟨ho.1.leDead hl, ih ho.2⟩
  case shrLoan =>
      pn_circ_intros; rename_i hs ht _ ih ho
      subst hs; subst ht
      exact ih ho
  case resLoan =>
      pn_circ_intros; rename_i hs ht hα hβ _ _ _ _ ihf ho
      subst hs; subst ht
      simp only [CurrentObservationM, LftVar.toFree?_monadLift] at ho ⊢
      exact ⟨ho.1.leDead hβ, ihf ho.2⟩
  case resLoanActivate =>
      pn_circ_intros; rename_i hs ht _ _ _ ho
      subst hs; subst ht
      exact ho
  case resBorrowActivate =>
      pn_circ_intros; rename_i hs ht hd ho
      subst hs; subst ht
      simp only [CurrentObservationM, LftVar.toFree?_monadLift] at ho ⊢
      exact ⟨hd, ho⟩
  case resLoanDeadRight =>
      pn_circ_intros; rename_i hs ht _ _ _ ho
      subst hs; subst ht
      exact ho
  case resBorrowRight =>
      pn_circ_intros; rename_i hs ht ho
      subst hs; subst ht
      simp only [CurrentObservationM, LftVar.toFree?_monadLift] at ho ⊢
      exact ho.2
  case mutLoanDeadLeft =>
      pn_circ_intros; rename_i hs ht hd _ ih ho
      subst hs; subst ht
      simp only [CurrentObservationM, LftVar.toFree?_monadLift]
      exact ⟨hd, ih ho⟩
  case shrLoanLeft =>
      pn_circ_intros; rename_i hs ht _ ih ho
      subst hs; subst ht
      exact ih ho
  case mutLoanRight =>
      pn_circ_intros; rename_i hs ht _ ih ho
      subst hs; subst ht
      simp only [CurrentObservationM, LftVar.toFree?_monadLift] at ho
      rw [LLBCA.LftCtx.kill_eq_of_dead ho.1] at ih
      exact ih ho.2
  case shrLoanRight =>
      pn_circ_intros; rename_i hs ht _ ih ho
      subst hs; subst ht
      exact ih ho
  case shrBorrow | box | tuple | adt | cons | consAdt | adtStruct | bot | fnPtr | ifThenElse | symbolicElim | symbolicSubtype =>
      intros; rename_i ho
      subst_vars
      simp only [CurrentObservationM] at ho
  case fnPtrPos => pn_circ_absurd
  case fnPtrLink => pn_circ_absurd
  case fnPtrNegKill => pn_circ_absurd
  case fnPtrNegLocal => pn_circ_absurd
  case covariant | contravariant | invariant => intros; trivial

private theorem CurrentObservationM.project
    {D : DeclCtx} {Δ : LLBCA.TyVarCtx} {Γ : LLBCA.LftCtx} {G : Finset Lifetime}
    {source promise current : Value} {observer : Lifetime}
    (h : CurrentObservationM D Δ Γ G observer promise current source) :
    ∃ c, source.borrowCurrent = some c ∧ SharedSubtypeMixed D Δ Γ G .circ c current := by
  cases source with
  | symbolic => exact h.elim
  | ifThenElse s a b => exact h.elim
  | mutBorrow α p c => exact ⟨c, rfl, h.2.2.2⟩
  | resBorrow α p β f => exact ⟨p, rfl, h.2.2.2.2⟩
  | mutLoan α c => exact CurrentObservationM.project (source := c) h.2
  | shrLoan α c => exact CurrentObservationM.project (source := c) h
  | resLoan α p c β f => exact CurrentObservationM.project (source := f) h.2
  | lit | var | tuple | box | shrBorrow | adt | cons | bot | fnPtr => exact h.elim
termination_by sizeOf source

theorem _root_.BorrowCheck.LLBCA.SharedSubtypeMixed.borrowCurrent
    {D : DeclCtx} {Δ : LLBCA.TyVarCtx} {Γ : LLBCA.LftCtx} {G : Finset Lifetime}
    {source promise current : Value} {β : Lifetime}
    (h : SharedSubtypeMixed D Δ Γ G .circ source (.mutBorrow (some β) promise current))
    (hβ : LftLive Γ.toLftCtx β) :
    ∃ c, source.borrowCurrent = some c ∧ SharedSubtypeMixed D Δ Γ G .circ c current :=
  CurrentObservationM.project (CurrentObservationM.backward h
    ⟨fun hd => hd.not_live hβ, .refl rfl, .refl rfl, .refl rfl⟩)

theorem _root_.BorrowCheck.LLBCA.SharedSubtypeMixed.resBorrow_view
    {D : DeclCtx} {Δ : LLBCA.TyVarCtx} {Γ : LLBCA.LftCtx} {G : Finset Lifetime}
    {α β : Option Lifetime} {γ : Lifetime} {p f promise current : Value}
    (h : SharedSubtypeMixed D Δ Γ G .circ (.resBorrow α p β f) (.mutBorrow (some γ) promise current))
    (hγ : LftLive Γ.toLftCtx γ) :
    LftDead Γ.toLftCtx α ∧ LftGe Γ.toLftCtx β (some γ) ∧ SharedSubtypeMixed D Δ Γ G .circ promise f ∧
      SharedSubtypeMixed D Δ Γ G .circ p current := by
  have ho := CurrentObservationM.backward h
    ⟨fun hd => hd.not_live hγ, .refl rfl, .refl rfl, .refl rfl⟩
  simp only [CurrentObservationM, LftVar.toFree?_monadLift] at ho
  exact ⟨ho.1, ho.2.2⟩

/-- `SharedSubtypeMixed.borrowCurrent` for an observer that is not dead. -/
theorem _root_.BorrowCheck.LLBCA.SharedSubtypeMixed.borrowCurrentVar
    {D : DeclCtx} {Δ : LLBCA.TyVarCtx} {Γ : LLBCA.LftCtx} {G : Finset Lifetime}
    {source promise current : Value} {β : Lifetime}
    (h : SharedSubtypeMixed D Δ Γ G .circ source (.mutBorrow (some β) promise current))
    (hβ : ¬ LftDead Γ.toLftCtx (some β)) :
    ∃ c, source.borrowCurrent = some c ∧ SharedSubtypeMixed D Δ Γ G .circ c current :=
  CurrentObservationM.project (CurrentObservationM.backward h
    ⟨hβ, .refl rfl, .refl rfl, .refl rfl⟩)

/-- `SharedSubtypeMixed.resBorrow_view` for an observer that is not dead. -/
theorem _root_.BorrowCheck.LLBCA.SharedSubtypeMixed.resBorrow_viewVar
    {D : DeclCtx} {Δ : LLBCA.TyVarCtx} {Γ : LLBCA.LftCtx} {G : Finset Lifetime}
    {α β : Option Lifetime} {γ : Lifetime} {p f promise current : Value}
    (h : SharedSubtypeMixed D Δ Γ G .circ (.resBorrow α p β f) (.mutBorrow (some γ) promise current))
    (hγ : ¬ LftDead Γ.toLftCtx (some γ)) :
    LftDead Γ.toLftCtx α ∧ LftGe Γ.toLftCtx β (some γ) ∧ SharedSubtypeMixed D Δ Γ G .circ promise f ∧
      SharedSubtypeMixed D Δ Γ G .circ p current := by
  have ho := CurrentObservationM.backward h ⟨hγ, .refl rfl, .refl rfl, .refl rfl⟩
  simp only [CurrentObservationM, LftVar.toFree?_monadLift] at ho
  exact ⟨ho.1, ho.2.2⟩

/-- A live mutable-borrow view of a mutable borrow, along `⊢_G`. -/
theorem _root_.BorrowCheck.LLBCA.SharedSubtypeMixed.mutBorrow_view
    {D : DeclCtx} {Δ : LLBCA.TyVarCtx} {Γ : LLBCA.LftCtx} {G : Finset Lifetime}
    {α : Option Lifetime} {γ : Lifetime} {p c promise current : Value}
    (h : SharedSubtypeMixed D Δ Γ G .circ (.mutBorrow α p c) (.mutBorrow (some γ) promise current))
    (hγ : LftLive Γ.toLftCtx γ) :
    ¬ LftDead Γ.toLftCtx α ∧ LftGe Γ.toLftCtx α (some γ) ∧
      SharedSubtypeMixed D Δ Γ G .circ promise p ∧ SharedSubtypeMixed D Δ Γ G .circ c current := by
  have ho := CurrentObservationM.backward h
    ⟨fun hd => hd.not_live hγ, .refl rfl, .refl rfl, .refl rfl⟩
  simp only [CurrentObservationM, LftVar.toFree?_monadLift] at ho
  exact ho

private theorem CurrentObservationM.ready
    {D : DeclCtx} {Δ : LLBCA.TyVarCtx} {Γ : LLBCA.LftCtx} {G : Finset Lifetime}
    {observer : Lifetime} {promise current source : Value}
    (h : CurrentObservationM D Δ Γ G observer promise current source) :
    source.BorrowReady Γ.toLftCtx := by
  cases source with
  | symbolic => exact h.elim
  | ifThenElse s a b => exact h.elim
  | mutBorrow => exact h.1
  | resBorrow => exact ⟨h.1, h.2.1⟩
  | mutLoan α c => exact ⟨h.1, CurrentObservationM.ready h.2⟩
  | shrLoan α c => exact CurrentObservationM.ready (source := c) h
  | resLoan α p c β f => exact ⟨h.1, CurrentObservationM.ready h.2⟩
  | lit | var | tuple | box | shrBorrow | adt | cons | bot | fnPtr => exact h.elim
termination_by sizeOf source

theorem _root_.BorrowCheck.LLBCA.SharedSubtypeMixed.borrowReady
    {D : DeclCtx} {Δ : LLBCA.TyVarCtx} {Γ : LLBCA.LftCtx} {G : Finset Lifetime}
    {source promise current : Value} {β : Lifetime}
    (h : SharedSubtypeMixed D Δ Γ G .circ source (.mutBorrow (some β) promise current))
    (hβ : LftLive Γ.toLftCtx β) : source.BorrowReady Γ.toLftCtx :=
  CurrentObservationM.ready (CurrentObservationM.backward h
    ⟨fun hd => hd.not_live hβ, .refl rfl, .refl rfl, .refl rfl⟩)

/-! ### Reserved initial-borrow views along `⊢_G ≤ˢ`

The mixed port of `Typing/ReservedInitialProjection.lean`'s `InitialBorrowView` analysis
(`mutLoan_to_resBorrow_dead`, `resLoan_to_resBorrow_dead`, `resBorrow_to_mutBorrow`). -/

private def InitialBorrowViewM (D : DeclCtx) (Δ : LLBCA.TyVarCtx) (Γ : LLBCA.LftCtx)
    (G : Finset Lifetime) (ε : LLBCA.Polarity) (reservation : Option Lifetime) (observer : Lifetime)
    (future current : Value) : Value → Prop
  | .mutBorrow α p c =>
      ¬ LftDead Γ.toLftCtx (LftVar.toFree? α) ∧
        LftGe Γ.toLftCtx (LftVar.toFree? α) (some observer) ∧
        SharedSubtypeMixed D Δ Γ G ε future p ∧ SharedSubtypeMixed D Δ Γ G ε c current
  | .resBorrow α p β f =>
      LftLe Γ.toLftCtx (LftVar.toFree? α) reservation ∧ ¬ LftDead Γ.toLftCtx (LftVar.toFree? β) ∧
        LftGe Γ.toLftCtx (LftVar.toFree? β) (some observer) ∧
        SharedSubtypeMixed D Δ Γ G ε future f ∧ SharedSubtypeMixed D Δ Γ G ε p current
  | .mutLoan α c =>
      LftDead Γ.toLftCtx (LftVar.toFree? α) ∧
        InitialBorrowViewM D Δ Γ G ε reservation observer future current c
  | .shrLoan _ c => InitialBorrowViewM D Δ Γ G ε reservation observer future current c
  | .resLoan _ _ _ β f =>
      LftDead Γ.toLftCtx (LftVar.toFree? β) ∧
        InitialBorrowViewM D Δ Γ G ε reservation observer future current f
  | _ => False

private theorem InitialBorrowViewM.backward
    {D : DeclCtx} {Δ : LLBCA.TyVarCtx} {Γ : LLBCA.LftCtx} {G : Finset Lifetime} {ε : LLBCA.Polarity}
    {reservation : Option Lifetime} {observer : Lifetime}
    {source target future current : Value}
    (h : SharedSubtypeMixed D Δ Γ G ε source target)
    (ho : InitialBorrowViewM D Δ Γ G ε reservation observer future current target) :
    InitialBorrowViewM D Δ Γ G ε reservation observer future current source := by
  refine @SharedSubtypeMixed.rec D Δ
    (motive_1 := fun Γ G ε source target _ =>
      InitialBorrowViewM D Δ Γ G ε reservation observer future current target →
        InitialBorrowViewM D Δ Γ G ε reservation observer future current source)
    (motive_2 := fun _ _ _ _ _ _ _ => True)
    ?refl ?transRule ?literalValue ?mutBorrow ?shrBorrow ?mutLoan ?shrLoan ?resBorrow
    ?resBorrowActivate ?resBorrowRight ?resLoan ?resLoanActivate ?resLoanDeadRight ?box ?bot
    ?mutLoanDeadLeft ?shrLoanLeft ?mutLoanRight ?shrLoanRight ?tuple ?adt ?cons ?consAdt
    ?adtStruct ?fnPtr ?fnPtrPos ?fnPtrLink ?fnPtrNegKill ?fnPtrNegLocal ?symbolicElim ?symbolicSubtype ?ifThenElse ?covariant ?contravariant
    ?invariant _ _ _ _ _ h ho
  case refl =>
      intros; rename_i he ho
      subst he; exact ho
  case transRule =>
      intros; rename_i ih₀ ih₁ ho
      exact ih₀ (ih₁ ho)
  case literalValue =>
      intros; rename_i hs ht ho
      subst ht
      simp only [Literal.Val.toType, InitialBorrowViewM] at ho
  case mutBorrow =>
      intros; rename_i hs ht hl hc hi _ _ ho
      subst hs; subst ht
      simp only [InitialBorrowViewM, LftVar.toFree?_monadLift] at ho ⊢
      exact ⟨fun hd => ho.1 (hd.leDead hl), .trans ho.2.1 hl,
        .transRule ho.2.2.1 hc, .transRule hi ho.2.2.2⟩
  case resBorrow =>
      intros; rename_i hs ht hα hβ hp hf _ _ ho
      subst hs; subst ht
      simp only [InitialBorrowViewM, LftVar.toFree?_monadLift] at ho ⊢
      exact ⟨.trans hα ho.1, fun hd => ho.2.1 (hd.leDead hβ),
        .trans ho.2.2.1 hβ, .transRule ho.2.2.2.1 hf, .transRule hp ho.2.2.2.2⟩
  case mutLoan =>
      intros; rename_i hs ht hl _ ih ho
      subst hs; subst ht
      simp only [InitialBorrowViewM, LftVar.toFree?_monadLift] at ho ⊢
      exact ⟨ho.1.leDead hl, ih ho.2⟩
  case shrLoan =>
      intros; rename_i hs ht _ ih ho
      subst hs; subst ht
      exact ih ho
  case resLoan =>
      intros; rename_i hs ht hα hβ _ _ _ _ ihf ho
      subst hs; subst ht
      simp only [InitialBorrowViewM, LftVar.toFree?_monadLift] at ho ⊢
      exact ⟨ho.1.leDead hβ, ihf ho.2⟩
  case resLoanActivate =>
      intros; rename_i hs ht _ _ _ ho
      subst hs; subst ht
      exact ho
  case resBorrowActivate =>
      intros; rename_i hs ht hd ho
      subst hs; subst ht
      simp only [InitialBorrowViewM, LftVar.toFree?_monadLift] at ho ⊢
      exact ⟨.deadLe hd, ho⟩
  case resLoanDeadRight =>
      intros; rename_i hs ht _ _ _ ho
      subst hs; subst ht
      exact ho
  case resBorrowRight =>
      intros; rename_i hs ht ho
      subst hs; subst ht
      simp only [InitialBorrowViewM, LftVar.toFree?_monadLift] at ho ⊢
      exact ho.2
  case mutLoanDeadLeft =>
      intros; rename_i hs ht hd _ ih ho
      subst hs; subst ht
      simp only [InitialBorrowViewM, LftVar.toFree?_monadLift]
      exact ⟨hd, ih ho⟩
  case shrLoanLeft =>
      intros; rename_i hs ht _ ih ho
      subst hs; subst ht
      exact ih ho
  case mutLoanRight =>
      intros; rename_i hs ht _ ih ho
      subst hs; subst ht
      simp only [InitialBorrowViewM, LftVar.toFree?_monadLift] at ho
      rw [LLBCA.LftCtx.kill_eq_of_dead ho.1] at ih
      exact ih ho.2
  case shrLoanRight =>
      intros; rename_i hs ht _ ih ho
      subst hs; subst ht
      exact ih ho
  case shrBorrow | box | tuple | adt | cons | consAdt | adtStruct | bot | fnPtr | ifThenElse
    | symbolicElim | symbolicSubtype =>
      intros; rename_i ho
      subst_vars
      simp only [InitialBorrowViewM] at ho
  case fnPtrPos => intros; subst_vars; simp only [InitialBorrowViewM] at *
  case fnPtrLink => intros; subst_vars; simp only [InitialBorrowViewM] at *
  case fnPtrNegKill => intros; subst_vars; simp only [InitialBorrowViewM] at *
  case fnPtrNegLocal => intros; subst_vars; simp only [InitialBorrowViewM] at *
  case covariant | contravariant | invariant => intros; trivial

private theorem InitialBorrowViewM.realize_mutBorrow
    {D : DeclCtx} {Δ : LLBCA.TyVarCtx} {Γ : LLBCA.LftCtx} {G : Finset Lifetime} {ε : LLBCA.Polarity}
    {reservation : Option Lifetime} {observer : Lifetime} {source future current : Value}
    (h : InitialBorrowViewM D Δ Γ G ε reservation observer future current source)
    (hr : source.BorrowReady Γ.toLftCtx) (hw : source.WellFormedL D Δ.toBC)
    (hlc : source.LCv []) :
    SharedSubtypeMixed D Δ Γ G ε source (.mutBorrow (some observer) future current) := by
  cases source with
  | symbolic => exact h.elim
  | ifThenElse s a b => exact h.elim
  | mutBorrow α p c =>
      simp only [Value.LCv] at hlc
      obtain ⟨a, rfl⟩ := LftVar.closed_iff_exists_ofOpt.mp hlc.1
      simp only [InitialBorrowViewM, LftVar.toFree?_ofOpt] at h
      rw [← LftVar.monadLift_eq_ofOpt]
      exact .mutBorrow rfl rfl h.2.1 h.2.2.1 h.2.2.2
  | resBorrow α p β f =>
      simp only [Value.LCv] at hlc
      obtain ⟨a, rfl⟩ := LftVar.closed_iff_exists_ofOpt.mp hlc.1
      obtain ⟨b, rfl⟩ := LftVar.closed_iff_exists_ofOpt.mp hlc.2.2.1
      simp only [InitialBorrowViewM, LftVar.toFree?_ofOpt] at h
      simp only [Value.BorrowReady, LftVar.toFree?_ofOpt] at hr
      rw [← LftVar.monadLift_eq_ofOpt, ← LftVar.monadLift_eq_ofOpt]
      exact .transRule (.resBorrowActivate rfl rfl hr.1)
        (.mutBorrow rfl rfl h.2.2.1 h.2.2.2.1 h.2.2.2.2)
  | mutLoan α c =>
      simp only [Value.LCv] at hlc
      obtain ⟨a, rfl⟩ := LftVar.closed_iff_exists_ofOpt.mp hlc.1
      simp only [InitialBorrowViewM, LftVar.toFree?_ofOpt] at h
      simp only [Value.BorrowReady] at hr
      rw [← LftVar.monadLift_eq_ofOpt]
      exact .mutLoanDeadLeft rfl rfl h.1
        (InitialBorrowViewM.realize_mutBorrow h.2 hr.2 (Value.WellFormedL.mutLoan_iff.mp hw)
          hlc.2)
  | shrLoan α c =>
      simp only [Value.LCv] at hlc
      obtain ⟨a, rfl⟩ := LftVar.closed_iff_exists_ofOpt.mp hlc.1
      simp only [InitialBorrowViewM] at h
      simp only [Value.BorrowReady] at hr
      rw [← LftVar.monadLift_eq_ofOpt]
      exact .shrLoanLeft rfl rfl
        (InitialBorrowViewM.realize_mutBorrow (source := c) h hr
          (Value.WellFormedL.shrLoan_iff.mp hw) hlc.2)
  | resLoan α p c β f =>
      have hh := Value.WellFormedL.resLoan_iff.mp hw
      simp only [Value.LCv] at hlc
      obtain ⟨a, rfl⟩ := LftVar.closed_iff_exists_ofOpt.mp hlc.1
      obtain ⟨b, rfl⟩ := LftVar.closed_iff_exists_ofOpt.mp hlc.2.2.2.1
      simp only [InitialBorrowViewM, LftVar.toFree?_ofOpt] at h
      simp only [Value.BorrowReady] at hr
      rw [← LftVar.monadLift_eq_ofOpt, ← LftVar.monadLift_eq_ofOpt]
      apply SharedSubtypeMixed.transRule
        (.resLoan rfl rfl (.deadLe .empty) (.refl rfl) (.refl rfl) (.refl rfl) (.refl rfl))
      exact .transRule (.resLoanActivate rfl rfl .empty hh.1 (hh.1.symm.trans hh.2.1))
        (.mutLoanDeadLeft rfl rfl h.1
          (InitialBorrowViewM.realize_mutBorrow h.2 hr.2 hh.2.2.2.2 hlc.2.2.2.2))
  | lit | var | tuple | box | shrBorrow | adt | cons | bot | fnPtr => exact h.elim
termination_by sizeOf source

/-- `BC.SharedSubtype.mutLoan_to_resBorrow_dead` under `⊢_G ≤ˢ`. -/
theorem _root_.BorrowCheck.LLBCA.SharedSubtypeMixed.mutLoan_to_resBorrow_dead
    {D : DeclCtx} {Δ : LLBCA.TyVarCtx} {Γ : LLBCA.LftCtx} {G : Finset Lifetime} {ε : LLBCA.Polarity}
    {α reservation : Option Lifetime} {observer : Lifetime} {c promise future : Value}
    (hl : LftLive Γ.toLftCtx observer)
    (h : SharedSubtypeMixed D Δ Γ G ε (.mutLoan α c)
      (.resBorrow reservation promise (some observer) future)) :
    LftDead Γ.toLftCtx α := by
  have ho := InitialBorrowViewM.backward h
    ⟨.refl (LftVar.toFree?_monadLift _), fun hd => hd.not_live hl, .refl rfl, .refl rfl,
      .refl rfl⟩
  simp only [InitialBorrowViewM, LftVar.toFree?_monadLift] at ho
  exact ho.1

/-- `BC.SharedSubtype.resLoan_to_resBorrow_dead` under `⊢_G ≤ˢ`. -/
theorem _root_.BorrowCheck.LLBCA.SharedSubtypeMixed.resLoan_to_resBorrow_dead
    {D : DeclCtx} {Δ : LLBCA.TyVarCtx} {Γ : LLBCA.LftCtx} {G : Finset Lifetime} {ε : LLBCA.Polarity}
    {α β reservation : Option Lifetime} {observer : Lifetime} {p c f promise future : Value}
    (hl : LftLive Γ.toLftCtx observer)
    (h : SharedSubtypeMixed D Δ Γ G ε (.resLoan α p c β f)
      (.resBorrow reservation promise (some observer) future)) :
    LftDead Γ.toLftCtx β := by
  have ho := InitialBorrowViewM.backward h
    ⟨.refl (LftVar.toFree?_monadLift _), fun hd => hd.not_live hl, .refl rfl, .refl rfl,
      .refl rfl⟩
  simp only [InitialBorrowViewM, LftVar.toFree?_monadLift] at ho
  exact ho.1

/-- `BC.SharedSubtype.resBorrow_to_mutBorrow` under `⊢_G ≤ˢ`. -/
theorem _root_.BorrowCheck.LLBCA.SharedSubtypeMixed.resBorrow_to_mutBorrow
    {D : DeclCtx} {Δ : LLBCA.TyVarCtx} {Γ : LLBCA.LftCtx} {G : Finset Lifetime} {ε : LLBCA.Polarity}
    {reservation : Option Lifetime} {observer oldObserver : Lifetime}
    {source promise future oldPromise oldCurrent : Value}
    (h : SharedSubtypeMixed D Δ Γ G ε source
      (.resBorrow reservation promise (some observer) future))
    (hw : source.WellFormedL D Δ.toBC) (hlc : source.LCv []) (hl : LftLive Γ.toLftCtx observer)
    (hold : SharedSubtypeMixed D Δ Γ G .circ source
      (.mutBorrow (some oldObserver) oldPromise oldCurrent))
    (hlold : LftLive Γ.toLftCtx oldObserver) :
    SharedSubtypeMixed D Δ Γ G ε source (.mutBorrow (some observer) future promise) := by
  have ho := InitialBorrowViewM.backward h
    ⟨.refl (LftVar.toFree?_monadLift _), fun hd => hd.not_live hl, .refl rfl, .refl rfl,
      .refl rfl⟩
  exact ho.realize_mutBorrow (hold.borrowReady hlold) hw hlc

private theorem InitialBorrowViewM.project
    {D : DeclCtx} {Δ : LLBCA.TyVarCtx} {Γ : LLBCA.LftCtx} {G : Finset Lifetime} {ε : LLBCA.Polarity}
    {reservation : Option Lifetime} {observer : Lifetime}
    {source future current : Value}
    (h : InitialBorrowViewM D Δ Γ G ε reservation observer future current source) :
    ∃ c, source.borrowCurrent = some c ∧ SharedSubtypeMixed D Δ Γ G ε c current := by
  cases source with
  | symbolic => exact h.elim
  | ifThenElse s a b => exact h.elim
  | mutBorrow α p c => exact ⟨c, rfl, h.2.2.2⟩
  | resBorrow α p β f => exact ⟨p, rfl, h.2.2.2.2⟩
  | mutLoan α c => exact InitialBorrowViewM.project (source := c) h.2
  | shrLoan α c => exact InitialBorrowViewM.project (source := c) h
  | resLoan α p c β f => exact InitialBorrowViewM.project (source := f) h.2
  | lit | var | tuple | box | shrBorrow | adt | cons | bot | fnPtr => exact h.elim
termination_by sizeOf source

private theorem InitialBorrowViewM.replace
    {D : DeclCtx} {Δ : LLBCA.TyVarCtx} {Γ : LLBCA.LftCtx} {G : Finset Lifetime} {ε : LLBCA.Polarity}
    {reservation : Option Lifetime} {observer : Lifetime}
    {source future current selected new : Value}
    (h : InitialBorrowViewM D Δ Γ G ε reservation observer future current source)
    (he : source.borrowCurrent = some selected)
    (hn : SharedSubtypeMixed D Δ Γ G ε selected new) :
    InitialBorrowViewM D Δ Γ G ε reservation observer future new source := by
  cases source with
  | symbolic => exact h.elim
  | ifThenElse s a b => cases he
  | mutBorrow α p c =>
      cases Option.some.inj he
      exact ⟨h.1, h.2.1, h.2.2.1, hn⟩
  | resBorrow α p β f =>
      cases Option.some.inj he
      exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, hn⟩
  | mutLoan α c => exact ⟨h.1, InitialBorrowViewM.replace (source := c) h.2 he hn⟩
  | shrLoan α c => exact InitialBorrowViewM.replace (source := c) h he hn
  | resLoan α p c β f => exact ⟨h.1, InitialBorrowViewM.replace (source := f) h.2 he hn⟩
  | lit | var | tuple | box | shrBorrow | adt | cons | bot | fnPtr => exact h.elim
termination_by sizeOf source

private theorem InitialBorrowViewM.realize
    {D : DeclCtx} {Δ : LLBCA.TyVarCtx} {Γ : LLBCA.LftCtx} {G : Finset Lifetime} {ε : LLBCA.Polarity}
    {reservation : Option Lifetime} {observer : Lifetime} {source future current : Value}
    (h : InitialBorrowViewM D Δ Γ G ε reservation observer future current source)
    (hw : source.WellFormedL D Δ.toBC) (hlc : source.LCv []) :
    SharedSubtypeMixed D Δ Γ G ε source (.resBorrow reservation current (some observer) future) := by
  cases source with
  | symbolic => exact h.elim
  | ifThenElse s a b => exact h.elim
  | mutBorrow α p c =>
      simp only [Value.LCv] at hlc
      obtain ⟨a, rfl⟩ := LftVar.closed_iff_exists_ofOpt.mp hlc.1
      simp only [InitialBorrowViewM, LftVar.toFree?_ofOpt] at h
      rw [← LftVar.monadLift_eq_ofOpt]
      apply SharedSubtypeMixed.transRule (.mutBorrow rfl rfl h.2.1 h.2.2.1 h.2.2.2)
      exact .transRule (.resBorrowRight rfl rfl)
        (.resBorrow rfl rfl (.deadLe .empty) (.refl rfl) (.refl rfl) (.refl rfl))
  | resBorrow α p β f =>
      simp only [Value.LCv] at hlc
      obtain ⟨a, rfl⟩ := LftVar.closed_iff_exists_ofOpt.mp hlc.1
      obtain ⟨b, rfl⟩ := LftVar.closed_iff_exists_ofOpt.mp hlc.2.2.1
      simp only [InitialBorrowViewM, LftVar.toFree?_ofOpt] at h
      rw [← LftVar.monadLift_eq_ofOpt, ← LftVar.monadLift_eq_ofOpt]
      exact .resBorrow rfl rfl h.1 h.2.2.1 h.2.2.2.2 h.2.2.2.1
  | mutLoan α c =>
      simp only [Value.LCv] at hlc
      obtain ⟨a, rfl⟩ := LftVar.closed_iff_exists_ofOpt.mp hlc.1
      simp only [InitialBorrowViewM, LftVar.toFree?_ofOpt] at h
      rw [← LftVar.monadLift_eq_ofOpt]
      exact .mutLoanDeadLeft rfl rfl h.1
        (InitialBorrowViewM.realize h.2 (Value.WellFormedL.mutLoan_iff.mp hw) hlc.2)
  | shrLoan α c =>
      simp only [Value.LCv] at hlc
      obtain ⟨a, rfl⟩ := LftVar.closed_iff_exists_ofOpt.mp hlc.1
      simp only [InitialBorrowViewM] at h
      rw [← LftVar.monadLift_eq_ofOpt]
      exact .shrLoanLeft rfl rfl
        (InitialBorrowViewM.realize h (Value.WellFormedL.shrLoan_iff.mp hw) hlc.2)
  | resLoan α p c β f =>
      have hh := Value.WellFormedL.resLoan_iff.mp hw
      simp only [Value.LCv] at hlc
      obtain ⟨a, rfl⟩ := LftVar.closed_iff_exists_ofOpt.mp hlc.1
      obtain ⟨b, rfl⟩ := LftVar.closed_iff_exists_ofOpt.mp hlc.2.2.2.1
      simp only [InitialBorrowViewM, LftVar.toFree?_ofOpt] at h
      rw [← LftVar.monadLift_eq_ofOpt, ← LftVar.monadLift_eq_ofOpt]
      apply SharedSubtypeMixed.transRule
        (.resLoan rfl rfl (.deadLe .empty) (.refl rfl) (.refl rfl) (.refl rfl) (.refl rfl))
      exact .transRule (.resLoanActivate rfl rfl .empty hh.1 (hh.1.symm.trans hh.2.1))
        (.mutLoanDeadLeft rfl rfl h.1 (InitialBorrowViewM.realize h.2 hh.2.2.2.2 hlc.2.2.2.2))
  | lit | var | tuple | box | shrBorrow | adt | cons | bot | fnPtr => exact h.elim
termination_by sizeOf source

/-- `BC.SharedSubtype.resBorrow_initial_projectionRec` under `⊢_G ≤ˢ`. -/
theorem _root_.BorrowCheck.LLBCA.SharedSubtypeMixed.resBorrow_initial_projectionRec
    {D : DeclCtx} {Δ : LLBCA.TyVarCtx} {Γ : LLBCA.LftCtx} {G : Finset Lifetime} {ε : LLBCA.Polarity}
    {α : Option Lifetime} {β : Lifetime} {source p f : Value}
    (hw : source.WellFormedL D Δ.toBC) (hlc : source.LCv []) (hβ : LftLive Γ.toLftCtx β)
    (h : SharedSubtypeMixed D Δ Γ G ε source (.resBorrow α p (some β) f)) :
    ∃ c, source.borrowCurrent = some c ∧ SharedSubtypeMixed D Δ Γ G ε c p ∧
      ∀ p', SharedSubtypeMixed D Δ Γ G ε c p' →
        SharedSubtypeMixed D Δ Γ G ε source (.resBorrow α p' (some β) f) := by
  have ho := InitialBorrowViewM.backward h
    ⟨.refl (LftVar.toFree?_monadLift _), fun hd => hd.not_live hβ, .refl rfl, .refl rfl,
      .refl rfl⟩
  obtain ⟨c, hc, hp⟩ := ho.project
  exact ⟨c, hc, hp, fun p' hh => (ho.replace hc hh).realize hw hlc⟩

/-- `BC.SharedSubtype.resBorrow_components` under `⊢_G ≤ˢ`. -/
theorem _root_.BorrowCheck.LLBCA.SharedSubtypeMixed.resBorrow_components
    {D : DeclCtx} {Δ : LLBCA.TyVarCtx} {Γ : LLBCA.LftCtx} {G : Finset Lifetime} {ε : LLBCA.Polarity}
    {α α' β : Option Lifetime} {β' : Lifetime} {p p' f f' : Value}
    (hβ : LftLive Γ.toLftCtx β')
    (h : SharedSubtypeMixed D Δ Γ G ε (.resBorrow α p β f) (.resBorrow α' p' (some β') f')) :
    LftLe Γ.toLftCtx α α' ∧ LftGe Γ.toLftCtx β (some β') ∧ SharedSubtypeMixed D Δ Γ G ε f' f ∧
      SharedSubtypeMixed D Δ Γ G ε p p' := by
  have ho := InitialBorrowViewM.backward h
    ⟨.refl (LftVar.toFree?_monadLift _), fun hd => hd.not_live hβ, .refl rfl, .refl rfl,
      .refl rfl⟩
  simp only [InitialBorrowViewM, LftVar.toFree?_monadLift] at ho
  exact ⟨ho.1, ho.2.2⟩

/-- `BC.SharedSubtype.mutBorrow_resBorrow_components` under `⊢_G ≤ˢ`. -/
theorem _root_.BorrowCheck.LLBCA.SharedSubtypeMixed.mutBorrow_resBorrow_components
    {D : DeclCtx} {Δ : LLBCA.TyVarCtx} {Γ : LLBCA.LftCtx} {G : Finset Lifetime} {ε : LLBCA.Polarity}
    {α reservation : Option Lifetime} {observer : Lifetime} {p c promise future : Value}
    (hl : LftLive Γ.toLftCtx observer)
    (h : SharedSubtypeMixed D Δ Γ G ε (.mutBorrow α p c)
      (.resBorrow reservation promise (some observer) future)) :
    LftGe Γ.toLftCtx α (some observer) ∧ SharedSubtypeMixed D Δ Γ G ε future p ∧
      SharedSubtypeMixed D Δ Γ G ε c promise := by
  have ho := InitialBorrowViewM.backward h
    ⟨.refl (LftVar.toFree?_monadLift _), fun hd => hd.not_live hl, .refl rfl, .refl rfl,
      .refl rfl⟩
  simp only [InitialBorrowViewM, LftVar.toFree?_monadLift] at ho
  exact ho.2

/-- `BC.SharedSubtype.resBorrow_nonloan_source` under `⊢_G ≤ˢ`. -/
theorem _root_.BorrowCheck.LLBCA.SharedSubtypeMixed.resBorrow_nonloan_source
    {D : DeclCtx} {Δ : LLBCA.TyVarCtx} {Γ : LLBCA.LftCtx} {G : Finset Lifetime} {ε : LLBCA.Polarity}
    {reservation : Option Lifetime} {observer : Lifetime} {source promise future : Value}
    (hl : LftLive Γ.toLftCtx observer)
    (h : SharedSubtypeMixed D Δ Γ G ε source
      (.resBorrow reservation promise (some observer) future))
    (hm : ∀ α c, source ≠ .mutLoan α c)
    (hs : ∀ α c, source ≠ .shrLoan α c)
    (hr : ∀ α p c β f, source ≠ .resLoan α p c β f)
    (hb : ∀ α p β f, source ≠ .resBorrow α p β f) :
    ∃ (α : Lifetime) (p c : Value), source = .mutBorrow (some α) p c ∧
      LftGe Γ.toLftCtx (some α) (some observer) ∧
      SharedSubtypeMixed D Δ Γ G ε future p ∧ SharedSubtypeMixed D Δ Γ G ε c promise := by
  have ho := InitialBorrowViewM.backward h
    ⟨.refl (LftVar.toFree?_monadLift _), fun hd => hd.not_live hl, .refl rfl, .refl rfl,
      .refl rfl⟩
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

/-- `BC.SharedSubtype.resBorrow_nonloan_to_mutBorrow` under `⊢_G ≤ˢ`. -/
theorem _root_.BorrowCheck.LLBCA.SharedSubtypeMixed.resBorrow_nonloan_to_mutBorrow
    {D : DeclCtx} {Δ : LLBCA.TyVarCtx} {Γ : LLBCA.LftCtx} {G : Finset Lifetime} {ε : LLBCA.Polarity}
    {reservation : Option Lifetime} {observer : Lifetime} {source promise future : Value}
    (hl : LftLive Γ.toLftCtx observer)
    (h : SharedSubtypeMixed D Δ Γ G ε source
      (.resBorrow reservation promise (some observer) future))
    (hm : ∀ α c, source ≠ .mutLoan α c)
    (hs : ∀ α c, source ≠ .shrLoan α c)
    (hr : ∀ α p c β f, source ≠ .resLoan α p c β f)
    (hb : ∀ α p β f, source ≠ .resBorrow α p β f) :
    SharedSubtypeMixed D Δ Γ G ε source (.mutBorrow (some observer) future promise) := by
  obtain ⟨α, p, c, he, hα, hf, hc⟩ := h.resBorrow_nonloan_source hl hm hs hr hb
  exact .mutBorrow he rfl hα hf hc


/-- `BC.SharedSubtype.resLoan_resBorrow_future` under `⊢_G ≤ˢ`. -/
theorem _root_.BorrowCheck.LLBCA.SharedSubtypeMixed.resLoan_resBorrow_future
    {D : DeclCtx} {Δ : LLBCA.TyVarCtx} {Γ : LLBCA.LftCtx} {G : Finset Lifetime} {ε : LLBCA.Polarity}
    {α β reservation : Option Lifetime} {observer : Lifetime}
    {p c f promise future : Value}
    (hw : (Value.resLoan α p c β f).WellFormedL D Δ.toBC)
    (hlc : (Value.resLoan α p c β f).LCv [])
    (hl : LftLive Γ.toLftCtx observer)
    (h : SharedSubtypeMixed D Δ Γ G ε (.resLoan α p c β f)
      (.resBorrow reservation promise (some observer) future)) :
    SharedSubtypeMixed D Δ Γ G ε f (.resBorrow reservation promise (some observer) future) := by
  have ho := InitialBorrowViewM.backward h
    ⟨.refl (LftVar.toFree?_monadLift _), fun hd => hd.not_live hl, .refl rfl, .refl rfl,
      .refl rfl⟩
  simp only [InitialBorrowViewM] at ho
  simp only [Value.LCv] at hlc
  exact ho.2.realize (Value.WellFormedL.resLoan_iff.mp hw).2.2.2.2 hlc.2.2.2.2
end BorrowCheck.BC

end
