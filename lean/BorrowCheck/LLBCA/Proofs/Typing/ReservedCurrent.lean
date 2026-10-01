module

public import BorrowCheck.LLBCA.Proofs.Typing.InitialLoanPath

@[expose] public section

namespace BorrowCheck.BC

private def CurrentReservedRoot (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx)
    (observer : Lifetime) (promise current : Value) (futureLifetime : Option Lifetime) (future : Value) :
    Value → Prop
  | .resLoan α p c β f =>
      (¬ LftDead Γ α ∧ LftGe Γ α (some observer) ∧ LftLe Γ β futureLifetime ∧
        Compat D p promise ∧ SharedSubtype D Δ Γ c current ∧ SharedSubtype D Δ Γ f future) ∨
      (LftDead Γ β ∧ CurrentReservedRoot D Δ Γ observer promise current futureLifetime future f)
  | .mutLoan α c =>
      LftDead Γ α ∧ CurrentReservedRoot D Δ Γ observer promise current futureLifetime future c
  | .shrLoan _ c => CurrentReservedRoot D Δ Γ observer promise current futureLifetime future c
  | .ifThenElse _ a b =>
      CurrentReservedRoot D Δ Γ observer promise current futureLifetime future a ∧
      CurrentReservedRoot D Δ Γ observer promise current futureLifetime future b
  | _ => False

private theorem CurrentReservedRoot.backward
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {observer : Lifetime}
    {promise current future source target : Value} {futureLifetime : Option Lifetime}
    (h : SharedSubtype D Δ Γ source target)
    (ho : CurrentReservedRoot D Δ Γ observer promise current futureLifetime future target) :
    CurrentReservedRoot D Δ Γ observer promise current futureLifetime future source := by
  revert ho
  induction h using SharedSubtype.rec (motive_2 := fun _ _ _ _ _ => True) with
  | literalValue hs ht =>
      subst ht
      intro ho
      simp only [Literal.Val.toType, CurrentReservedRoot] at ho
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
  | resLoan hs ht hα hβ hp hc hf ihc ihf =>
      subst hs; subst ht
      intro ho
      rcases ho with ho | ⟨hd, ho⟩
      · exact .inl ⟨fun hd => ho.1 (hd.leDead hα), .trans ho.2.1 hα,
          .trans hβ ho.2.2.1, hp.trans ho.2.2.2.1,
          .transRule hc ho.2.2.2.2.1, .transRule hf ho.2.2.2.2.2⟩
      · exact .inr ⟨hd.leDead hβ, ihf ho⟩
  | resLoanActivate hs ht hd hp hf =>
      subst hs; subst ht
      exact Or.inr
  | resLoanDeadRight hs ht hd hp hf =>
      subst hs; subst ht
      intro ho
      rcases ho with ho | ho
      · exact (ho.1 hd).elim
      · exact ho
  | mutLoan hs ht hl hi ih =>
      subst hs; subst ht
      exact fun ho => ⟨ho.1.leDead hl, ih ho.2⟩
  | shrLoan hs ht hi ih =>
      subst hs; subst ht
      exact ih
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
  | mutBorrow hs ht | shrBorrow hs ht | resBorrow hs ht
  | resBorrowActivate hs ht | resBorrowDeadRight hs ht
  | box hs ht | tuple hs ht | adt hs ht | cons hs ht | consAdt hs ht
  | adtStruct hs ht | bot hs ht =>
      subst ht
      intro ho
      exact ho.elim
  | mutBorrowDeadRight ht | shrBorrowDeadRight ht =>
      subst ht
      intro ho
      exact ho.elim
  | covariant hs ih | contravariant hs ih | invariant hs hs' ih ih' => trivial

theorem SharedSubtype.live_reserved_current
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {α β β' : Option Lifetime} {α' : Lifetime}
    {p c f p' c' f' : Value}
    (h : SharedSubtype D Δ Γ (.resLoan α p c β f) (.resLoan (some α') p' c' β' f'))
    (hα : LftLive Γ α') (hβ : ¬ LftDead Γ β) :
    LftGe Γ α (some α') ∧ LftLe Γ β β' ∧ Compat D p p' ∧
      SharedSubtype D Δ Γ c c' ∧ SharedSubtype D Δ Γ f f' := by
  have ho := CurrentReservedRoot.backward h
    (.inl ⟨fun hd => hd.not_live hα, .refl rfl, .refl rfl, .refl rfl, .refl rfl, .refl rfl⟩)
  rcases ho with ho | ⟨hd, ho⟩
  · exact ho.2
  · exact (hβ hd).elim

private theorem conditionalReservedRootCounterexample
    (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (β : Lifetime) (hβ : LftLive Γ β) :
    LftLive Γ β ∧
    SharedSubtype D Δ Γ
      (.ifThenElse ⟨0⟩ (.resLoan (some β) (.lit .bool) (.lit .bool) (some β) (.lit .bool))
        (.resLoan (some β) (.lit .bool) (.lit .bool) (some β) (.lit .bool)))
      (.resLoan (some β) (.lit .bool) (.lit .bool) (some β) (.lit .bool)) ∧
    ¬ ((∃ a p c b f,
        Value.ifThenElse ⟨0⟩ (.resLoan (some β) (.lit .bool) (.lit .bool) (some β) (.lit .bool))
          (.resLoan (some β) (.lit .bool) (.lit .bool) (some β) (.lit .bool)) = .resLoan a p c b f) ∨
      (∃ a c,
        Value.ifThenElse ⟨0⟩ (.resLoan (some β) (.lit .bool) (.lit .bool) (some β) (.lit .bool))
          (.resLoan (some β) (.lit .bool) (.lit .bool) (some β) (.lit .bool)) = .mutLoan a c) ∨
      (∃ a c,
        Value.ifThenElse ⟨0⟩ (.resLoan (some β) (.lit .bool) (.lit .bool) (some β) (.lit .bool))
          (.resLoan (some β) (.lit .bool) (.lit .bool) (some β) (.lit .bool)) = .shrLoan a c)) := by
  exact ⟨hβ, .ifThenElseElim rfl (.refl rfl) (.refl rfl), by simp⟩

theorem SharedSubtype.live_reserved_source
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {source p c f : Value}
    {α : Lifetime} {β : Option Lifetime}
    (h : SharedSubtype D Δ Γ source (.resLoan (some α) p c β f)) (hα : LftLive Γ α) :
    (∃ a p c b f, source = .resLoan a p c b f) ∨
      (∃ a c, source = .mutLoan a c) ∨ (∃ a c, source = .shrLoan a c) := by
  have ho := CurrentReservedRoot.backward h
    (.inl ⟨fun hd => hd.not_live hα, .refl rfl, .refl rfl, .refl rfl, .refl rfl, .refl rfl⟩)
  cases source with
  | symbolic => exact ho.elim
  | ifThenElse s a b =>
      /- TODO(conditional_live_reserved_source): IfThenElse-Elim permits a
         conditional of two identical live reserved-loan branches to reach
         that loan. Its source root is neither reserved, mutable, nor shared
         loan. conditionalReservedRootCounterexample verifies all premises
         and negates this classification; no root restriction is added. -/
      sorry
  | resLoan a p c b f => exact .inl ⟨a, p, c, b, f, rfl⟩
  | mutLoan a c => exact .inr (.inl ⟨a, c, rfl⟩)
  | shrLoan a c => exact .inr (.inr ⟨a, c, rfl⟩)
  | lit | var | tuple | box | mutBorrow | shrBorrow | resBorrow | adt | cons | bot => exact ho.elim

end BorrowCheck.BC

end
