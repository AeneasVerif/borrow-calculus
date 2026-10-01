module

public import BorrowCheck.BC.Proofs.TransFree
public import BorrowCheck.LLBCA.Frozen

@[expose] public section

namespace BorrowCheck.BC

/-- The current annotation of a borrow head after peeling type-level loans. -/
def Value.borrowCurrent : Value → Option Value
  | .mutBorrow _ _ c => some c
  | .resBorrow _ p _ _ => some p
  | .mutLoan _ c | .shrLoan _ c => c.borrowCurrent
  | .resLoan _ _ _ _ f => f.borrowCurrent
  | _ => none

theorem Value.borrowCurrent_allValid {Γ : LftCtx} {source current : Value}
    (h : source.AllValidLifetimes Γ) (he : source.borrowCurrent = some current) :
    current.AllValidLifetimes Γ := by
  cases source with
  | symbolic | ifThenElse => cases he
  | mutBorrow α p c =>
      cases Option.some.inj he
      exact h.2.2
  | resBorrow α p β f =>
      cases Option.some.inj he
      exact h.2.2.1
  | mutLoan α c | shrLoan α c => exact Value.borrowCurrent_allValid h.2 he
  | resLoan α p c β f => exact Value.borrowCurrent_allValid h.2.2.2.2 he
  | lit | var | tuple | box | shrBorrow | adt | cons | bot => cases he
termination_by sizeOf source

theorem Value.borrowCurrent_frozen {Γ : LftCtx} {source current : Value}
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
      exact Value.borrowCurrent_frozen h.2 he
  | resLoan α p c β f =>
      simp only [LLBCA.BCValueAllFrozenDeep] at h
      exact Value.borrowCurrent_frozen h.2.2.2.2 he
  | lit | var | tuple | box | shrBorrow | adt | cons | bot => cases he
termination_by sizeOf source

theorem SubtypeTF.borrowCurrent {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α : LftSet} {source promise current : Value} {β : Lifetime}
    (h : SubtypeTF D Δ Γ Α source (.mutBorrow (some β) promise current))
    (hβ : LftLive Γ β) :
    ∃ c, source.borrowCurrent = some c ∧
      SubtypeTF D Δ Γ Α source (.mutBorrow (some β) promise c) ∧
      SubtypeTF D Δ Γ ∅ c current := by
  generalize ht : Value.mutBorrow (some β) promise current = target at h
  induction h using SubtypeTF.rec (motive_2 := fun _ _ _ _ _ => True)
      generalizing β promise current with
  | literalValue hs ho =>
      have he := ht.trans ho
      simp [Literal.Val.toType] at he
  | symbolicElim hs ho | symbolicSubtype hs ho | ifThenElse hs ho =>
      cases ht.trans ho
  | symbolicLeft hs hi ih =>
      obtain ⟨c, hc, -⟩ := ih hβ ht
      cases hc
  | ifThenElseElim hs h₀ h₁ ih₀ ih₁ =>
      /- TODO(conditional_borrow_current): A conditional containing two
         identical live mutable-borrow branches subtypes to that borrow by
         IfThenElse-Elim, but borrowCurrent returns none at a conditional
         root. No single loan-only spine current exists. See the independent
         conditionalBorrowCurrentCounterexample below; the statement and
         observer are retained rather than choosing an arbitrary branch. -/
      sorry
  | refl he =>
      cases he
      cases ht
      exact ⟨current, rfl, .refl rfl, .refl rfl⟩
  | mutBorrow hs ho hl hp hc ihp ihc =>
      subst hs
      cases ht.trans ho
      exact ⟨_, rfl, .mutBorrow rfl rfl hl hp (.refl rfl), hc⟩
  | resLoanLeft hs hpc hcf hf hi ih =>
      subst hs
      obtain ⟨c, hc, hi', hout⟩ := ih hβ ht
      exact ⟨c, hc, .resLoanLeft rfl hpc hcf hf hi', hout⟩
  | resBorrowLeft hs hd hi ih =>
      subst hs
      obtain ⟨c, hc, hi', hout⟩ := ih hβ ht
      exact ⟨c, hc, .resBorrowLeft rfl hd hi', hout⟩
  | mutLoanDeadLeft hs ho hd hi ih =>
      subst hs
      obtain ⟨c, hc, hi', hout⟩ := ih hβ (ht.trans ho)
      exact ⟨c, hc, .mutLoanDeadLeft rfl rfl hd hi', hout⟩
  | shrLoanDeadLeft hs ho hd hi ih =>
      subst hs
      obtain ⟨c, hc, hi', hout⟩ := ih hβ (ht.trans ho)
      exact ⟨c, hc, .shrLoanDeadLeft rfl rfl hd hi', hout⟩
  | shrLoanSubsumed hs ho hm hl hi ih =>
      subst hs
      obtain ⟨c, hc, hi', hout⟩ := ih hβ (ht.trans ho)
      exact ⟨c, hc, .shrLoanSubsumed rfl rfl hm hl hi', hout⟩
  | mutBorrowDeadRight ho hd hc =>
      cases ht.trans ho
      exact (hd.not_live hβ).elim
  | shrBorrow hs ho | mutLoan hs ho | shrLoan hs ho | resLoan hs ho | resBorrow hs ho
  | resLoanRight ho | resBorrowRight ho | box hs ho | tuple hs ho | bot hs ho
  | shrBorrowDeadRight ho | mutLoanRight hs ho | mutLoanSame hs ho | shrLoanRight hs ho
  | adt hs ho | cons hs ho | consAdt hs ho | adtStruct hs ho | adtStructAdt hs ho =>
      cases ht.trans ho
  | covariant hi ih | contravariant hi ih | invariant hi hi' ih ih' => trivial

private theorem conditionalBorrowCurrentCounterexample
    (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (β : Lifetime) :
    SubtypeTF D Δ Γ ∅
      (.ifThenElse ⟨0⟩ (.mutBorrow (some β) (.lit .bool) (.lit .bool))
        (.mutBorrow (some β) (.lit .bool) (.lit .bool)))
      (.mutBorrow (some β) (.lit .bool) (.lit .bool)) ∧
    (Value.ifThenElse ⟨0⟩ (.mutBorrow (some β) (.lit .bool) (.lit .bool))
      (.mutBorrow (some β) (.lit .bool) (.lit .bool))).WellFormed D Δ ∧
    ∀ c, (Value.ifThenElse ⟨0⟩ (.mutBorrow (some β) (.lit .bool) (.lit .bool))
      (.mutBorrow (some β) (.lit .bool) (.lit .bool))).borrowCurrent ≠ some c := by
  refine ⟨.ifThenElseElim rfl (.refl rfl) (.refl rfl), ?_, ?_⟩
  · simp only [Value.WellFormed.ifThenElse_iff, Value.WellFormed.mutBorrow_iff,
      Value.WellFormed.lit_iff, and_true]
    exact ⟨.refl rfl, .refl rfl, .refl rfl⟩
  · intro c
    simp [Value.borrowCurrent]

theorem Subtype.borrowCurrent {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α : LftSet} {source promise current : Value} {β : Lifetime}
    (hD : D.WellFormed) (hw : source.WellFormed D Δ)
    (h : Subtype D Δ Γ Α source (.mutBorrow (some β) promise current))
    (hβ : LftLive Γ β) :
    ∃ c, source.borrowCurrent = some c ∧
      Subtype D Δ Γ Α source (.mutBorrow (some β) promise c) ∧
      Subtype D Δ Γ ∅ c current := by
  obtain ⟨c, hc, hs, ht⟩ := (h.toTransFree hD hw).borrowCurrent hβ
  exact ⟨c, hc, hs.toSubtype, ht.toSubtype⟩

private def CurrentObservation (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx)
    (observer : Lifetime) (promise current : Value) : Value → Prop
  | .mutBorrow α p c =>
      ¬ LftDead Γ α ∧ LftGe Γ α (some observer) ∧ Compat D p promise ∧ SharedSubtype D Δ Γ c current
  | .resBorrow α p β f =>
      LftDead Γ α ∧ ¬ LftDead Γ β ∧ LftGe Γ β (some observer) ∧
        Compat D f promise ∧ SharedSubtype D Δ Γ p current
  | .mutLoan α c => LftDead Γ α ∧ CurrentObservation D Δ Γ observer promise current c
  | .shrLoan _ c => CurrentObservation D Δ Γ observer promise current c
  | .resLoan _ _ _ β f => LftDead Γ β ∧ CurrentObservation D Δ Γ observer promise current f
  | .ifThenElse _ a b =>
      CurrentObservation D Δ Γ observer promise current a ∧
      CurrentObservation D Δ Γ observer promise current b
  | _ => False

private theorem conditionalCurrentProjectionCounterexample
    (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (β : Lifetime) (hβ : LftLive Γ β) :
    SharedSubtype D Δ Γ
      (.ifThenElse ⟨0⟩ (.mutBorrow (some β) (.lit .bool) (.lit .bool))
        (.mutBorrow (some β) (.lit .bool) (.lit .bool)))
      (.mutBorrow (some β) (.lit .bool) (.lit .bool)) ∧
    CurrentObservation D Δ Γ β (.lit .bool) (.lit .bool)
      (.ifThenElse ⟨0⟩ (.mutBorrow (some β) (.lit .bool) (.lit .bool))
        (.mutBorrow (some β) (.lit .bool) (.lit .bool))) ∧
    ∀ c, (Value.ifThenElse ⟨0⟩ (.mutBorrow (some β) (.lit .bool) (.lit .bool))
      (.mutBorrow (some β) (.lit .bool) (.lit .bool))).borrowCurrent ≠ some c := by
  have ho : CurrentObservation D Δ Γ β (.lit .bool) (.lit .bool)
      (.mutBorrow (some β) (.lit .bool) (.lit .bool)) :=
    ⟨fun hd => hd.not_live hβ, .refl rfl, .refl rfl, .refl rfl⟩
  exact ⟨.ifThenElseElim rfl (.refl rfl) (.refl rfl),
    ⟨ho, ho⟩, fun c => by simp [Value.borrowCurrent]⟩

private theorem CurrentObservation.backward
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {source target promise current : Value}
    {observer : Lifetime}
    (h : SharedSubtype D Δ Γ source target)
    (ho : CurrentObservation D Δ Γ observer promise current target) :
    CurrentObservation D Δ Γ observer promise current source := by
  revert ho
  induction h using SharedSubtype.rec (motive_2 := fun _ _ _ _ _ => True) with
  | literalValue hs ht =>
      subst ht
      intro ho
      simp only [Literal.Val.toType, CurrentObservation] at ho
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
      exact fun ho => ⟨ho.1.leDead hα, fun hd => ho.2.1 (hd.leDead hβ),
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
      exact fun ho => ⟨hd, ho⟩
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

private theorem CurrentObservation.project
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {source promise current : Value}
    {observer : Lifetime} (h : CurrentObservation D Δ Γ observer promise current source) :
    ∃ c, source.borrowCurrent = some c ∧ SharedSubtype D Δ Γ c current := by
  cases source with
  | symbolic => exact h.elim
  | ifThenElse s a b =>
      /- TODO(conditional_current_projection): Logical current observations
         hold on both branches, but borrowCurrent is a loan-only spine and
         returns none for a conditional. conditionalCurrentProjectionCounterexample
         supplies two identical live-borrow branches refuting this extraction.
         No branch is arbitrarily selected and the conclusion is unchanged. -/
      sorry
  | mutBorrow α p c => exact ⟨c, rfl, h.2.2.2⟩
  | resBorrow α p β f => exact ⟨p, rfl, h.2.2.2.2⟩
  | mutLoan α c => exact CurrentObservation.project (source := c) h.2
  | shrLoan α c => exact CurrentObservation.project (source := c) h
  | resLoan α p c β f => exact CurrentObservation.project (source := f) h.2
  | lit | var | tuple | box | shrBorrow | adt | cons | bot => exact h.elim
termination_by sizeOf source

theorem SharedSubtype.borrowCurrent
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {source promise current : Value} {β : Lifetime}
    (h : SharedSubtype D Δ Γ source (.mutBorrow (some β) promise current))
    (hβ : LftLive Γ β) :
    ∃ c, source.borrowCurrent = some c ∧ SharedSubtype D Δ Γ c current :=
  CurrentObservation.project (CurrentObservation.backward h
    ⟨fun hd => hd.not_live hβ, .refl rfl, .refl rfl, .refl rfl⟩)

theorem SharedSubtype.resBorrow_view
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {α β : Option Lifetime} {γ : Lifetime}
    {p f promise current : Value}
    (h : SharedSubtype D Δ Γ (.resBorrow α p β f) (.mutBorrow (some γ) promise current))
    (hγ : LftLive Γ γ) :
    LftDead Γ α ∧ LftGe Γ β (some γ) ∧ Compat D f promise ∧ SharedSubtype D Δ Γ p current := by
  have ho := CurrentObservation.backward h
    ⟨fun hd => hd.not_live hγ, .refl rfl, .refl rfl, .refl rfl⟩
  exact ⟨ho.1, ho.2.2⟩

def Value.BorrowReady (Γ : LftCtx) : Value → Prop
  | .mutBorrow α _ _ => ¬ LftDead Γ α
  | .resBorrow α _ β _ => LftDead Γ α ∧ ¬ LftDead Γ β
  | .mutLoan α c => LftDead Γ α ∧ c.BorrowReady Γ
  | .shrLoan _ c => c.BorrowReady Γ
  | .resLoan _ _ _ β f => LftDead Γ β ∧ f.BorrowReady Γ
  | .ifThenElse _ a b => a.BorrowReady Γ ∧ b.BorrowReady Γ
  | _ => False

private theorem CurrentObservation.ready
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {observer : Lifetime}
    {promise current source : Value}
    (h : CurrentObservation D Δ Γ observer promise current source) : source.BorrowReady Γ := by
  cases source with
  | symbolic => exact h.elim
  | ifThenElse s a b => exact ⟨CurrentObservation.ready h.1, CurrentObservation.ready h.2⟩
  | mutBorrow => exact h.1
  | resBorrow => exact ⟨h.1, h.2.1⟩
  | mutLoan α c => exact ⟨h.1, CurrentObservation.ready h.2⟩
  | shrLoan α c => exact CurrentObservation.ready (source := c) h
  | resLoan α p c β f => exact ⟨h.1, CurrentObservation.ready h.2⟩
  | lit | var | tuple | box | shrBorrow | adt | cons | bot => exact h.elim
termination_by sizeOf source

theorem SharedSubtype.borrowReady
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {source promise current : Value} {β : Lifetime}
    (h : SharedSubtype D Δ Γ source (.mutBorrow (some β) promise current))
    (hβ : LftLive Γ β) : source.BorrowReady Γ :=
  CurrentObservation.ready (CurrentObservation.backward h
    ⟨fun hd => hd.not_live hβ, .refl rfl, .refl rfl, .refl rfl⟩)

end BorrowCheck.BC

end
