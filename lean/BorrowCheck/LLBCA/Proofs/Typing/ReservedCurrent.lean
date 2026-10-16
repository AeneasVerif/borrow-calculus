module

public import BorrowCheck.LLBCA.Proofs.Typing.InitialLoanPath

@[expose] public section

namespace BorrowCheck.BC

private def CurrentReservedRoot (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx)
    (observer : Lifetime) (promise current : Value) (futureLifetime : Option Lifetime)
    (future : Value) : Value → Prop
  | .resLoan α p c β f =>
      ∃ a b, α = LftVar.ofOpt a ∧ β = LftVar.ofOpt b ∧
        ((¬ LftDead Γ a ∧ LftGe Γ a (some observer) ∧ LftLe Γ b futureLifetime ∧
          Compat D p promise ∧ SharedSubtype D Δ Γ c current ∧ SharedSubtype D Δ Γ f future) ∨
        (LftDead Γ b ∧ CurrentReservedRoot D Δ Γ observer promise current futureLifetime future f))
  | .mutLoan α c =>
      (∃ a, α = LftVar.ofOpt a ∧ LftDead Γ a) ∧
        CurrentReservedRoot D Δ Γ observer promise current futureLifetime future c
  | .shrLoan α c =>
      LftVar.Closed α ∧ CurrentReservedRoot D Δ Γ observer promise current futureLifetime future c
  | _ => False

private theorem CurrentReservedRoot.backward
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {observer : Lifetime}
    {promise current future source target : Value} {futureLifetime : Option Lifetime}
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
      obtain ⟨a, b, ha, hb, ho⟩ := ho
      obtain rfl := LftVar.monadLift_eq_ofOpt_iff.mp ha
      obtain rfl := LftVar.monadLift_eq_ofOpt_iff.mp hb
      refine ⟨_, _, LftVar.monadLift_eq_ofOpt _, LftVar.monadLift_eq_ofOpt _, ?_⟩
      rcases ho with ho | ⟨hd, ho⟩
      · exact .inl ⟨fun hd => ho.1 (hd.leDead hα), .trans ho.2.1 hα,
          .trans hβ ho.2.2.1, hp.trans ho.2.2.2.1,
          .transRule hc ho.2.2.2.2.1, .transRule hf ho.2.2.2.2.2⟩
      · exact .inr ⟨hd.leDead hβ, ihf ho⟩
  | resLoanActivate hs ht hd hp hf =>
      subst hs; subst ht
      exact fun ho => ⟨_, _, LftVar.monadLift_eq_ofOpt _, LftVar.monadLift_eq_ofOpt _,
        .inr ⟨LftVar.exists_monadLift_iff.mp ho.1, ho.2⟩⟩
  | resLoanDeadRight hs ht hd hp hf =>
      subst hs; subst ht
      intro ho
      obtain ⟨a, b, ha, hb, ho⟩ := ho
      obtain rfl := LftVar.monadLift_eq_ofOpt_iff.mp ha
      obtain rfl := LftVar.monadLift_eq_ofOpt_iff.mp hb
      rcases ho with ho | ho
      · exact (ho.1 hd).elim
      · exact ⟨LftVar.exists_monadLift_iff.mpr ho.1, ho.2⟩
  | mutLoan hs ht hl hi ih =>
      subst hs; subst ht
      exact fun ho => ⟨LftVar.exists_monadLift_iff.mpr
        ((LftVar.exists_monadLift_iff.mp ho.1).leDead hl), ih ho.2⟩
  | shrLoan hs ht hi ih =>
      subst hs; subst ht
      exact fun ho => ⟨LftVar.closed_monadLift _, ih ho.2⟩
  | mutLoanDeadLeft hs ht hd hi ih =>
      subst hs; subst ht
      exact fun ho => ⟨LftVar.exists_monadLift_iff.mpr hd, ih ho⟩
  | shrLoanLeft hs ht hi ih =>
      subst hs; subst ht
      exact fun ho => ⟨LftVar.closed_monadLift _, ih ho⟩
  | mutLoanRight hs ht hi ih =>
      subst hs; subst ht
      intro ho
      rw [LftCtx.kill_eq_of_dead (LftVar.exists_monadLift_iff.mp ho.1)] at ih
      exact ih ho.2
  | shrLoanRight hs ht hi ih =>
      subst hs; subst ht
      exact fun ho => ih ho.2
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
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {α β β' : Option Lifetime} {α' : Lifetime}
    {p c f p' c' f' : Value}
    (h : SharedSubtype D Δ Γ (.resLoan α p c β f) (.resLoan (some α') p' c' β' f'))
    (hα : LftLive Γ α') (hβ : ¬ LftDead Γ β) :
    LftGe Γ α (some α') ∧ LftLe Γ β β' ∧ Compat D p p' ∧
      SharedSubtype D Δ Γ c c' ∧ SharedSubtype D Δ Γ f f' := by
  have ho := CurrentReservedRoot.backward h ⟨some α', β', rfl, LftVar.monadLift_eq_ofOpt _,
    .inl ⟨fun hd => hd.not_live hα, .refl rfl, .refl rfl, .refl rfl, .refl rfl, .refl rfl⟩⟩
  obtain ⟨a, b, ha, hb, ho⟩ := ho
  obtain rfl := LftVar.monadLift_eq_ofOpt_iff.mp ha
  obtain rfl := LftVar.monadLift_eq_ofOpt_iff.mp hb
  rcases ho with ho | ⟨hd, ho⟩
  · exact ho.2
  · exact (hβ hd).elim

theorem SharedSubtype.resBorrow_not_live_resLoan
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {a' β' : Option LftVar} {τ τ' : Value}
    {a : Lifetime} {b : Option Lifetime} {p c f : Value}
    (h : SharedSubtype D Δ Γ (.resBorrow a' τ β' τ') (.resLoan (some a) p c b f))
    (ha : LftLive Γ a) : False :=
  CurrentReservedRoot.backward h ⟨some a, b, rfl, LftVar.monadLift_eq_ofOpt _,
    .inl ⟨fun hd => hd.not_live ha, .refl rfl, .refl rfl, .refl rfl, .refl rfl, .refl rfl⟩⟩

theorem SharedSubtype.live_reserved_mutLoan_dead
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {a : Lifetime}
    {β b : Option Lifetime} {child p c f : Value}
    (ha : LftLive Γ a)
    (h : SharedSubtype D Δ Γ (.mutLoan β child) (.resLoan (some a) p c b f)) :
    LftDead Γ β :=
  LftVar.exists_monadLift_iff.mp (CurrentReservedRoot.backward h ⟨some a, b, rfl,
    LftVar.monadLift_eq_ofOpt _,
    .inl ⟨fun hd => hd.not_live ha, .refl rfl, .refl rfl, .refl rfl, .refl rfl, .refl rfl⟩⟩).1

theorem SharedSubtype.live_reserved_source
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {source p c f : Value}
    {α : Lifetime} {β : Option Lifetime}
    (h : SharedSubtype D Δ Γ source (.resLoan (some α) p c β f)) (hα : LftLive Γ α) :
    (∃ (a : Option Lifetime) (p c : Value) (b : Option Lifetime) (f : Value),
        source = .resLoan a p c b f) ∨
      (∃ (a : Option Lifetime) (c : Value), source = .mutLoan a c) ∨
      (∃ (a : Option Lifetime) (c : Value), source = .shrLoan a c) := by
  have ho := CurrentReservedRoot.backward h ⟨some α, β, rfl, LftVar.monadLift_eq_ofOpt _,
    .inl ⟨fun hd => hd.not_live hα, .refl rfl, .refl rfl, .refl rfl, .refl rfl, .refl rfl⟩⟩
  cases source with
  | symbolic => exact ho.elim
  | ifThenElse s a b => exact ho.elim
  | resLoan a p c b f =>
      obtain ⟨a', b', rfl, rfl, -⟩ := ho
      exact .inl ⟨a', p, c, b', f, by simp only [LftVar.monadLift_eq_ofOpt]⟩
  | mutLoan a c =>
      obtain ⟨a', rfl, -⟩ := ho.1
      exact .inr (.inl ⟨a', c, by simp only [LftVar.monadLift_eq_ofOpt]⟩)
  | shrLoan a c =>
      obtain ⟨a', rfl⟩ := LftVar.closed_iff_exists_ofOpt.mp ho.1
      exact .inr (.inr ⟨a', c, by simp only [LftVar.monadLift_eq_ofOpt]⟩)
  | lit | var | tuple | box | mutBorrow | shrBorrow | resBorrow | adt | cons | bot | fnPtr => exact ho.elim

/-- A value whose reserved root matches a reserved loan is a shared subtype of
    that loan: the root is reached by eliding dead mutable loans, shared loans,
    and reserved loans with a dead future lifetime (first weakened to the
    empty loan lifetime, then activated). -/
private theorem CurrentReservedRoot.toSharedSubtype
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {observer : Lifetime}
    {promise current future : Value} {futureLifetime : Option Lifetime} :
    ∀ {x : Value}, x.WellFormedL D Δ →
      CurrentReservedRoot D Δ Γ observer promise current futureLifetime future x →
      SharedSubtype D Δ Γ x (.resLoan (some observer) promise current futureLifetime future)
  | .resLoan α p c β f, hw, ho => by
      have hh := Value.WellFormedL.resLoan_iff.mp hw
      obtain ⟨a, b, rfl, rfl, ho⟩ := ho
      rw [← LftVar.monadLift_eq_ofOpt a, ← LftVar.monadLift_eq_ofOpt b]
      rcases ho with ⟨_, hge, hβ, hp, hc, hf⟩ | ⟨hd, ho⟩
      · exact .resLoan (α' := some observer) rfl rfl hge hβ hp hc hf
      · have hweak : SharedSubtype D Δ Γ (.resLoan a p c b f) (.resLoan none p c b f) :=
          .resLoan (α' := none) rfl rfl (.deadLe .empty) (.refl rfl) (.refl rfl) (.refl rfl)
            (.refl rfl)
        exact .transRule hweak (.transRule
          (.resLoanActivate rfl rfl .empty hh.1 (hh.1.symm.trans hh.2.1))
          (.mutLoanDeadLeft rfl rfl hd (CurrentReservedRoot.toSharedSubtype hh.2.2.2.2 ho)))
  | .mutLoan α c, hw, ho => by
      obtain ⟨a, rfl, hd⟩ := ho.1
      rw [← LftVar.monadLift_eq_ofOpt a]
      exact .mutLoanDeadLeft rfl rfl hd
        (CurrentReservedRoot.toSharedSubtype (Value.WellFormedL.mutLoan_iff.mp hw) ho.2)
  | .shrLoan α c, hw, ho => by
      obtain ⟨a, rfl⟩ := LftVar.closed_iff_exists_ofOpt.mp ho.1
      rw [← LftVar.monadLift_eq_ofOpt a]
      exact .shrLoanLeft rfl rfl
        (CurrentReservedRoot.toSharedSubtype (Value.WellFormedL.shrLoan_iff.mp hw) ho.2)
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
    {β : Option Lifetime} {p₀ c₀ f₀ p c f : Value}
    (h : SharedSubtype D Δ Γ (.resLoan (some (.bound b)) p₀ c₀ none f₀)
      (.resLoan (some a) p c β f))
    (ha : LftLive Γ a) :
    SharedSubtype D Δ Γ f₀ (.resLoan (some a) p c β f) := by
  obtain ⟨a', -, ha', -⟩ := CurrentReservedRoot.backward h ⟨some a, β, rfl,
    LftVar.monadLift_eq_ofOpt _,
    .inl ⟨fun hd => hd.not_live ha, .refl rfl, .refl rfl, .refl rfl, .refl rfl, .refl rfl⟩⟩
  exact absurd ha'.symm LftVar.ofOpt_ne_some_bound

end BorrowCheck.BC

end
