module

public import BorrowCheck.LLBCA.Proofs.Typing.InitialLoanPath
public import BorrowCheck.BC.Proofs.Basic

@[expose] public section

namespace BorrowCheck.BC

private def CurrentReservedRoot (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx)
    (observer : Lifetime) (promise current : Value) (futureLifetime : Option Lifetime)
    (future : Value) : Value → Prop
  | .resLoan α p c β f =>
      ∃ a b, α = LftVar.ofOpt a ∧ β = LftVar.ofOpt b ∧
        ((¬ LftDead Γ a ∧ LftGe Γ a (some observer) ∧ LftLe Γ b futureLifetime ∧
          (promise.WellFormed D Δ → Compat D p promise) ∧ SharedSubtype D Δ Γ c current ∧
          SharedSubtype D Δ Γ f future) ∨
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
    (h : SharedSubtype D Δ Γ source target) (hD : D.WellFormed)
    (ho : CurrentReservedRoot D Δ Γ observer promise current futureLifetime future target) :
    CurrentReservedRoot D Δ Γ observer promise current futureLifetime future source := by
  revert ho
  have hₘ : SubtypeM _ _ _ ∅ .shared _ _ := h
  clear h
  generalize (∅ : LftSet) = Α at hₘ
  induction hₘ using SharedSubtype.recShared (motive_2 := fun _ _ _ _ _ => True) with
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
  | sharedResLoan hs ht hα hβ hp hc hf ihc ihf =>
      subst hs; subst ht
      intro ho
      obtain ⟨a, b, ha, hb, ho⟩ := ho
      obtain rfl := LftVar.monadLift_eq_ofOpt_iff.mp ha
      obtain rfl := LftVar.monadLift_eq_ofOpt_iff.mp hb
      refine ⟨_, _, LftVar.monadLift_eq_ofOpt _, LftVar.monadLift_eq_ofOpt _, ?_⟩
      rcases ho with ho | ⟨hd, ho⟩
      · exact .inl ⟨fun hd => ho.1 (hd.leDead hα), .trans ho.2.1 hα,
          .trans hβ ho.2.2.1, fun hwp => hp.trans (ho.2.2.2.1 hwp),
          .transRule (hc.shared_change_alpha ∅) ho.2.2.2.2.1, .transRule (hf.shared_change_alpha
              ∅) ho.2.2.2.2.2⟩
      · exact .inr ⟨hd.leDead hβ, ihf ho⟩
  | sharedResLoanActivate hs ht hd hp hf =>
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
  | shrLoan hs ht _ hi ih =>
      subst hs; subst ht
      exact fun ho => ⟨LftVar.closed_monadLift _, ih ho.2⟩
  | mutLoanDeadLeft hs ht hd hi ih =>
      subst hs; subst ht
      exact fun ho => ⟨LftVar.exists_monadLift_iff.mpr hd, ih ho⟩
  | sharedShrLoanLeft hs ht hi ih =>
      subst hs; subst ht
      exact fun ho => ⟨LftVar.closed_monadLift _, ih ho⟩
  | sharedMutLoanRight hs ht hi ih =>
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
  | adtStruct hs ht | sharedBot hs ht | bot hs ht _
  | mutBorrowDeadRight hs ht | sharedMutBorrowDeadRight hs ht
  | shrBorrowDeadRight hs ht | sharedShrBorrowDeadRight hs ht =>
      subst ht
      intro ho
      exact ho.elim
  | fnPtr _ _ _ hv₁ =>
      obtain ⟨_, _, _, rfl⟩ := Value.eq_fnPtr_of_mapOptLifetimes hv₁
      exact fun ho => ho.elim
  | covariant hs ih | contravariant hs ih | invariant hs hs' ih ih' => trivial

  | shrLoanSubsumed hs ht _ _ hi ih =>
      subst hs; subst ht
      exact fun ho => ⟨LftVar.closed_monadLift _, ih ho⟩
  | shrLoanDeadLeft hs ht _ hi ih =>
      subst hs; subst ht
      exact fun ho => ⟨LftVar.closed_monadLift _, ih ho⟩
  | mutLoanRight hs ht hi ih =>
      subst hs; subst ht
      intro ho
      exact ih ho.2
  | mutLoanRightForget hs ht hi _ ih =>
      subst hs; subst ht
      intro ho
      rw [LftCtx.kill_eq_of_dead (LftVar.exists_monadLift_iff.mp ho.1)] at ih
      exact ih ho.2
  | resLoanActivate hs ht hd hp hf =>
      subst hs; subst ht
      exact fun ho => ⟨_, _, LftVar.monadLift_eq_ofOpt _, LftVar.monadLift_eq_ofOpt _,
        .inr ⟨LftVar.exists_monadLift_iff.mp ho.1, ho.2⟩⟩
  | resLoan hs ht hα hβ hp hc hf _ ihc ihf =>
      subst hs; subst ht
      intro ho
      obtain ⟨a, b, ha, hb, ho⟩ := ho
      obtain rfl := LftVar.monadLift_eq_ofOpt_iff.mp ha
      obtain rfl := LftVar.monadLift_eq_ofOpt_iff.mp hb
      refine ⟨_, _, LftVar.monadLift_eq_ofOpt _, LftVar.monadLift_eq_ofOpt _, ?_⟩
      rcases ho with ho | ⟨hd, ho⟩
      · exact .inl ⟨fun hd => ho.1 (hd.leDead hα), .trans ho.2.1 hα,
          .trans hβ ho.2.2.1, fun hwp =>
            (SubtypeM.toCompat hD hp ((ho.2.2.2.1 hwp).wf_bwd hD hwp)).symm.trans
              (ho.2.2.2.1 hwp),
          .transRule (hc.shared_change_alpha ∅) ho.2.2.2.2.1, .transRule (hf.shared_change_alpha
              ∅) ho.2.2.2.2.2⟩
      · exact .inr ⟨hd.leDead hβ, ihf ho⟩
theorem SharedSubtype.live_reserved_current
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {α β β' : Option Lifetime} {α' : Lifetime}
    {p c f p' c' f' : Value}
    (h : SharedSubtype D Δ Γ (.resLoan α p c β f) (.resLoan (some α') p' c' β' f')) (hD :
        D.WellFormed)
    (hα : LftLive Γ α') (hβ : ¬ LftDead Γ β) :
    LftGe Γ α (some α') ∧ LftLe Γ β β' ∧ (p'.WellFormed D Δ → Compat D p p') ∧
      SharedSubtype D Δ Γ c c' ∧ SharedSubtype D Δ Γ f f' := by
  have ho := CurrentReservedRoot.backward h hD ⟨some α', β', rfl, LftVar.monadLift_eq_ofOpt _,
    .inl ⟨fun hd => hd.not_live hα, .refl rfl, .refl rfl, fun _ => .refl rfl, .refl rfl,
      .refl rfl⟩⟩
  obtain ⟨a, b, ha, hb, ho⟩ := ho
  obtain rfl := LftVar.monadLift_eq_ofOpt_iff.mp ha
  obtain rfl := LftVar.monadLift_eq_ofOpt_iff.mp hb
  rcases ho with ho | ⟨hd, ho⟩
  · exact ho.2
  · exact (hβ hd).elim

theorem SharedSubtype.resBorrow_not_live_resLoan
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {a' β' : Option LftVar} {τ τ' : Value}
    {a : Lifetime} {b : Option Lifetime} {p c f : Value}
    (h : SharedSubtype D Δ Γ (.resBorrow a' τ β' τ') (.resLoan (some a) p c b f)) (hD :
        D.WellFormed)
    (ha : LftLive Γ a) : False :=
  CurrentReservedRoot.backward h hD ⟨some a, b, rfl, LftVar.monadLift_eq_ofOpt _,
    .inl ⟨fun hd => hd.not_live ha, .refl rfl, .refl rfl, fun _ => .refl rfl, .refl rfl,
      .refl rfl⟩⟩

theorem SharedSubtype.live_reserved_mutLoan_dead
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {a : Lifetime}
    {β b : Option Lifetime} {child p c f : Value}
    (ha : LftLive Γ a)
    (h : SharedSubtype D Δ Γ (.mutLoan β child) (.resLoan (some a) p c b f)) (hD : D.WellFormed) :
    LftDead Γ β :=
  LftVar.exists_monadLift_iff.mp (CurrentReservedRoot.backward h hD ⟨some a, b, rfl,
    LftVar.monadLift_eq_ofOpt _,
    .inl ⟨fun hd => hd.not_live ha, .refl rfl, .refl rfl, fun _ => .refl rfl, .refl rfl,
      .refl rfl⟩⟩).1

theorem SharedSubtype.live_reserved_source
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {source p c f : Value}
    {α : Lifetime} {β : Option Lifetime}
    (h : SharedSubtype D Δ Γ source (.resLoan (some α) p c β f)) (hD : D.WellFormed)
    (hα : LftLive Γ α) :
    (∃ (a : Option Lifetime) (p c : Value) (b : Option Lifetime) (f : Value),
        source = .resLoan a p c b f) ∨
      (∃ (a : Option Lifetime) (c : Value), source = .mutLoan a c) ∨
      (∃ (a : Option Lifetime) (c : Value), source = .shrLoan a c) := by
  have ho := CurrentReservedRoot.backward h hD ⟨some α, β, rfl, LftVar.monadLift_eq_ofOpt _,
    .inl ⟨fun hd => hd.not_live hα, .refl rfl, .refl rfl, fun _ => .refl rfl, .refl rfl,
      .refl rfl⟩⟩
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

/-- A reserved loan with a bound loan lifetime and the empty observer is only
    below a reserved loan observed by a live lifetime through its future: a
    bound lifetime is never above a live one, so the root of the target must
    be found in `f₀`. -/
theorem SharedSubtype.live_reserved_bound_future
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {a : Lifetime} {b : BoundLft}
    {β : Option Lifetime} {p₀ c₀ f₀ p c f : Value}
    (h : SharedSubtype D Δ Γ (.resLoan (some (.bound b)) p₀ c₀ none f₀)
      (.resLoan (some a) p c β f)) (hD : D.WellFormed)
    (ha : LftLive Γ a) :
    SharedSubtype D Δ Γ f₀ (.resLoan (some a) p c β f) := by
  obtain ⟨a', -, ha', -⟩ := CurrentReservedRoot.backward h hD ⟨some a, β, rfl,
    LftVar.monadLift_eq_ofOpt _,
    .inl ⟨fun hd => hd.not_live ha, .refl rfl, .refl rfl, fun _ => .refl rfl, .refl rfl,
      .refl rfl⟩⟩
  exact absurd ha'.symm LftVar.ofOpt_ne_some_bound

end BorrowCheck.BC

end
