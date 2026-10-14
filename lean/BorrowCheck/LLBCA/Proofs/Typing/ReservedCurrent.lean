module

public import BorrowCheck.LLBCA.Proofs.Typing.InitialLoanPath

@[expose] public section

namespace BorrowCheck.BC

private def CurrentReservedRoot (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx)
    (observer : Lifetime) (promise current : Value) (futureLifetime : Option LftVar) (future : Value) :
    Value → Prop
  | .resLoan α p c β f =>
      (¬ LftDead Γ α ∧ LftGe Γ α (some observer) ∧ LftLe Γ β futureLifetime ∧
        Compat D p promise ∧ SharedSubtype D Δ Γ c current ∧ SharedSubtype D Δ Γ f future) ∨
      (LftDead Γ β ∧ CurrentReservedRoot D Δ Γ observer promise current futureLifetime future f)
  | .mutLoan α c =>
      LftDead Γ α ∧ CurrentReservedRoot D Δ Γ observer promise current futureLifetime future c
  | .shrLoan _ c => CurrentReservedRoot D Δ Γ observer promise current futureLifetime future c
  | _ => False

private theorem CurrentReservedRoot.backward
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {observer : Lifetime}
    {promise current future source target : Value} {futureLifetime : Option LftVar}
    (h : SharedSubtype D Δ Γ source target)
    (ho : CurrentReservedRoot D Δ Γ observer promise current futureLifetime future target) :
    CurrentReservedRoot D Δ Γ observer promise current futureLifetime future source := by
  revert ho
  induction h using SharedSubtype.recShared (motive_2 := fun _ _ _ _ _ => True) with
  | literalValue hs ht =>
      subst ht
      intro ho
      simp only [Literal.Val.toType, CurrentReservedRoot] at ho
  | symbolicElim hs ht | symbolicSubtype hs ht =>
      subst ht
      exact fun ho => ho.elim
  | ifThenElse hs ht h₀ h₁ ih₀ ih₁ =>
      subst ht
      exact fun ho => ho.elim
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
  | resBorrowActivate hs ht | resBorrowRight hs ht
  | box hs ht | tuple hs ht | adt hs ht | cons hs ht | consAdt hs ht
  | adtStruct hs ht | bot hs ht =>
      subst ht
      intro ho
      exact ho.elim
  | fnPtr hs ht =>
      subst ht
      exact fun ho => ho.elim
  | covariant hs ih | contravariant hs ih | invariant hs hs' ih ih' => trivial

theorem SharedSubtype.live_reserved_current
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {α β β' : Option LftVar} {α' : Lifetime}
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

theorem SharedSubtype.resBorrow_not_live_resLoan
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {a' β' : Option LftVar} {τ τ' : Value}
    {a : Lifetime} {b : Option LftVar} {p c f : Value}
    (h : SharedSubtype D Δ Γ (.resBorrow a' τ β' τ') (.resLoan (some a) p c b f))
    (ha : LftLive Γ a) : False :=
  CurrentReservedRoot.backward h
    (.inl ⟨fun hd => hd.not_live ha, .refl rfl, .refl rfl, .refl rfl, .refl rfl, .refl rfl⟩)

theorem SharedSubtype.live_reserved_mutLoan_dead
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {a : Lifetime}
    {β b : Option LftVar} {child p c f : Value}
    (ha : LftLive Γ a)
    (h : SharedSubtype D Δ Γ (.mutLoan β child) (.resLoan (some a) p c b f)) :
    LftDead Γ β :=
  (CurrentReservedRoot.backward h
    (.inl ⟨fun hd => hd.not_live ha, .refl rfl, .refl rfl, .refl rfl, .refl rfl, .refl rfl⟩)).1

theorem SharedSubtype.live_reserved_source
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {source p c f : Value}
    {α : Lifetime} {β : Option LftVar}
    (h : SharedSubtype D Δ Γ source (.resLoan (some α) p c β f)) (hα : LftLive Γ α) :
    (∃ a p c b f, source = .resLoan a p c b f) ∨
      (∃ a c, source = .mutLoan a c) ∨ (∃ a c, source = .shrLoan a c) := by
  have ho := CurrentReservedRoot.backward h
    (.inl ⟨fun hd => hd.not_live hα, .refl rfl, .refl rfl, .refl rfl, .refl rfl, .refl rfl⟩)
  cases source with
  | symbolic => exact ho.elim
  | ifThenElse s a b => exact ho.elim
  | resLoan a p c b f => exact .inl ⟨a, p, c, b, f, rfl⟩
  | mutLoan a c => exact .inr (.inl ⟨a, c, rfl⟩)
  | shrLoan a c => exact .inr (.inr ⟨a, c, rfl⟩)
  | lit | var | tuple | box | mutBorrow | shrBorrow | resBorrow | adt | cons | bot | fnPtr => exact ho.elim

/-- A value whose reserved root matches a reserved loan is a shared subtype of
    that loan: the root is reached by eliding dead mutable loans, shared loans,
    and reserved loans with a dead future lifetime (first weakened to the
    empty loan lifetime, then activated). -/
private theorem CurrentReservedRoot.toSharedSubtype
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {observer : Lifetime}
    {promise current future : Value} {futureLifetime : Option LftVar} :
    ∀ {x : Value}, x.WellFormedRec D Δ →
      CurrentReservedRoot D Δ Γ observer promise current futureLifetime future x →
      SharedSubtype D Δ Γ x (.resLoan (some observer) promise current futureLifetime future)
  | .resLoan α p c β f, hw, ho => by
      have hh := Value.WellFormedRec.resLoan_iff.mp hw
      rcases ho with ⟨_, hge, hβ, hp, hc, hf⟩ | ⟨hd, ho⟩
      · exact .resLoan rfl rfl hge hβ hp hc hf
      · have hweak : SharedSubtype D Δ Γ (.resLoan α p c β f) (.resLoan none p c β f) :=
          .resLoan rfl rfl (.deadLe .empty) (.refl rfl) (.refl rfl) (.refl rfl) (.refl rfl)
        exact .transRule hweak (.transRule
          (.resLoanActivate rfl rfl .empty hh.1 (hh.1.symm.trans hh.2.1))
          (.mutLoanDeadLeft rfl rfl hd (CurrentReservedRoot.toSharedSubtype hh.2.2.2.2 ho)))
  | .mutLoan _ c, hw, ho =>
      .mutLoanDeadLeft rfl rfl ho.1
        (CurrentReservedRoot.toSharedSubtype (Value.WellFormedRec.mutLoan_iff.mp hw) ho.2)
  | .shrLoan _ c, hw, ho =>
      .shrLoanLeft rfl rfl
        (CurrentReservedRoot.toSharedSubtype (Value.WellFormedRec.shrLoan_iff.mp hw) ho)
  | .lit _, _, ho | .var _, _, ho | .tuple _, _, ho | .box _, _, ho
  | .mutBorrow .., _, ho | .shrBorrow .., _, ho | .resBorrow .., _, ho | .adt .., _, ho
  | .cons .., _, ho | .bot _, _, ho | .fnPtr .., _, ho | .symbolic .., _, ho
  | .ifThenElse .., _, ho => ho.elim

/-- A reserved loan with a bound loan lifetime and the empty observer is only
    below a reserved loan observed by a live lifetime through its future: a
    bound lifetime is never above a live one, so the root of the target must
    be found in `f₀`. -/
theorem SharedSubtype.live_reserved_bound_future
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {a : Lifetime} {b : BoundLft}
    {β : Option LftVar} {p₀ c₀ f₀ p c f : Value}
    (h : SharedSubtype D Δ Γ (.resLoan (some (.bound b)) p₀ c₀ none f₀)
      (.resLoan (some a) p c β f))
    (ha : LftLive Γ a) (hw : f₀.WellFormedRec D Δ) :
    SharedSubtype D Δ Γ f₀ (.resLoan (some a) p c β f) := by
  have ho := CurrentReservedRoot.backward h
    (.inl ⟨fun hd => hd.not_live ha, .refl rfl, .refl rfl, .refl rfl, .refl rfl, .refl rfl⟩)
  rcases ho with ⟨_, hge, -⟩ | ⟨_, ho⟩
  · obtain ⟨_, hfree⟩ := hge.free_of_live ha
    cases hfree
  · exact CurrentReservedRoot.toSharedSubtype hw ho

end BorrowCheck.BC

end
