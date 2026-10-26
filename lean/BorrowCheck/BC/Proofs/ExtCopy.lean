module

public import BorrowCheck.BC.Proofs.ExtSubtyping
public import BorrowCheck.BC.Proofs.CopyTransport

@[expose] public section

/-!
# Extended subtyping and relaxed copyability

The counterpart, for extended subtyping in `ext(Γ)`, of `SubtypeM.copyableD`.
-/

namespace BorrowCheck.BC

/-- `strict(m)` is never a `shared-exists` mode. -/
private theorem ExtSubtypeMode.strict_ne_sharedExists (m : ExtSubtypeMode) (ρ : Option Lifetime) :
    m.strict ≠ .sharedExists ρ := by
  cases m with
  | regular => exact nofun
  | fnptr => exact nofun
  | sharedStrict => exact nofun
  | sharedExists _ => exact nofun

/-- **Relaxed copyability is preserved by going down an extended subtyping** in any
    context and in every mode other than `shared-exists(ρ^?)`: the counterpart of
    `SubtypeM.copyableD`.

    The `shared-exists(ρ^?)` modes are excluded: there,
    ExtSubtype-Shared-MutableLoan-Exists relates `&mut α` loans to `&mut β` loans with
    only `ρ^? ≤ β`, so a dead `β` says nothing about `α`. -/
theorem ExtSubtype.copyableD {D : DeclCtx} {Δ Δ' : TyVarCtx} {Γ : ExtLftCtx} {Α : LftSet}
    {m : ExtSubtypeMode} {μ τ : Value} (h : ExtSubtype D Δ Γ Α m μ τ)
    (hm : ∀ ρ, m ≠ .sharedExists ρ) :
    (∀ α : Option Lifetime, LftDead Γ.ctx α → Γ.ctx.kill α = Γ.ctx) →
    τ.CopyableD Γ.ctx Δ' → μ.CopyableD Γ.ctx Δ' := by
  have hss : ∀ ρ, ExtSubtypeMode.sharedStrict ≠ .sharedExists ρ := fun _ => nofun
  revert hm
  apply ExtSubtype.recSV
    (motive_1 := fun Γ _ m₀ μ τ _ => (∀ ρ, m₀ ≠ .sharedExists ρ) →
      (∀ α : Option Lifetime, LftDead Γ.ctx α → Γ.ctx.kill α = Γ.ctx) →
      τ.CopyableD Γ.ctx Δ' → μ.CopyableD Γ.ctx Δ')
    (motive_2 := fun _ _ _ _ _ _ => True) (t := h)
  case refl =>
    intro _ _ _ _ _ _ he₀ he₁ _ _ _ hc
    subst he₀ he₁
    exact hc
  case literalValue =>
    intro _ _ _ _ _ _ he₀ he₁ _ _ _
    subst he₀ he₁
    trivial
  case transRule =>
    intro _ _ _ _ _ _ _ _ ih₀ ih₁ hm hkill hc
    exact ih₀ hm hkill (ih₁ hm hkill hc)
  case mutBorrow =>
    intro _ _ _ _ _ _ _ _ _ _ _ he₀ he₁ _ _ _ _ _ _ _ _ hc
    subst he₀ he₁
    simp only [Value.CopyableD] at hc
  case shrBorrow =>
    intro _ _ _ _ _ _ _ _ _ he₀ he₁ hlft _ _ _ _ _ hc
    subst he₀ he₁
    simp only [Value.CopyableD] at hc ⊢
    obtain ⟨b, hb, hnd⟩ := hc
    rw [LftVar.monadLift_eq_ofOpt, LftVar.ofOpt_inj] at hb
    subst hb
    exact ⟨_, LftVar.monadLift_eq_ofOpt _, fun hdead => hnd (.leDead hdead hlft)⟩
  case mutLoan =>
    intro _ _ m₀ _ _ _ _ _ _ he₀ he₁ hlft _ _ ih _ hkill hc
    subst he₀ he₁
    obtain ⟨⟨b, hb, hd⟩, hcτ⟩ := hc
    rw [LftVar.monadLift_eq_ofOpt, LftVar.ofOpt_inj] at hb
    subst hb
    exact ⟨⟨_, LftVar.monadLift_eq_ofOpt _, .leDead hd hlft⟩,
      ih (m₀.strict_ne_sharedExists) hkill hcτ⟩
  case resBorrow =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ he₀ he₁ _ _ _ _ _ _ _ _ _ hc
    subst he₀ he₁
    simp only [Value.CopyableD] at hc
  case resBorrowActivate =>
    intro _ _ _ _ _ _ _ _ _ he₀ he₁ _ _ _ _ _ hc
    subst he₀ he₁
    simp only [Value.CopyableD] at hc
  case resBorrowRight =>
    intro _ _ _ _ _ _ _ _ _ he₀ he₁ _ _ _ hc
    subst he₀ he₁
    simp only [Value.CopyableD] at hc
  case resLoan =>
    intro _ _ m₀ _ _ _ _ _ _ _ _ _ _ _ _ he₀ he₁ _ hβ _ _ _ _ _ _ ihf _ hkill hc
    subst he₀ he₁
    obtain ⟨⟨b, hb, hd⟩, hcf⟩ := hc
    rw [LftVar.monadLift_eq_ofOpt, LftVar.ofOpt_inj] at hb
    subst hb
    exact ⟨⟨_, LftVar.monadLift_eq_ofOpt _, .leDead hd hβ⟩,
      ihf (m₀.strict_ne_sharedExists) hkill hcf⟩
  case resLoanActivate =>
    intro _ _ _ _ _ _ _ _ _ _ he₀ he₁ _ _ _ _ _ _ _ hc
    subst he₀ he₁
    exact hc
  case resLoanDeadRight =>
    intro _ _ _ _ _ _ _ _ _ _ he₀ he₁ _ _ _ _ _ _ _ _ _ hc
    subst he₀ he₁
    exact hc
  case shrLoan =>
    intro _ _ _ _ _ _ _ _ _ he₀ he₁ _ _ _ ih hm hkill hc
    subst he₀ he₁
    exact ⟨LftVar.closedIn_bind_free [] _, ih hm hkill hc.2⟩
  case shrLoanSubsumed =>
    intro _ _ _ _ _ _ _ _ _ he₀ he₁ _ _ _ _ _ ih hm hkill hc
    subst he₀ he₁
    exact ⟨LftVar.closedIn_bind_free [] _, ih hm hkill hc⟩
  case box =>
    intro _ _ _ _ _ _ _ he₀ he₁ _ _ _ _ hc
    subst he₀ he₁
    simp only [Value.CopyableD] at hc
  case bot =>
    intro _ _ _ _ _ _ _ he₀ he₁ _ _ _ _ _ hc
    subst he₀ he₁
    simp only [Value.CopyableD] at hc
  case mutLoanDeadLeft =>
    intro _ _ m₀ _ _ _ _ _ he₀ he₁ _ hdead _ ih _ hkill hc
    subst he₀ he₁
    exact ⟨⟨_, LftVar.monadLift_eq_ofOpt _, hdead⟩, ih (m₀.strict_ne_sharedExists) hkill hc⟩
  case shrLoanDeadLeft =>
    intro _ _ _ _ _ _ _ _ he₀ he₁ _ _ _ ih hm hkill hc
    subst he₀ he₁
    exact ⟨LftVar.closedIn_bind_free [] _, ih hm hkill hc⟩
  case mutLoanRight =>
    intro Γ _ m₀ _ _ α _ _ he₀ he₁ _ _ _ _ ih _ hkill hc
    subst he₀ he₁
    obtain ⟨⟨b, hb, hd⟩, hcτ⟩ := hc
    rw [LftVar.monadLift_eq_ofOpt, LftVar.ofOpt_inj] at hb
    subst hb
    have hctx : (Γ.seal.kill α).ctx = Γ.ctx := hkill _ hd
    rw [hctx] at ih
    exact ih (m₀.strict_ne_sharedExists) hkill hcτ
  case mutLoanSame =>
    intro _ _ m₀ _ _ _ _ _ he₀ he₁ _ _ ih _ hkill hc
    subst he₀ he₁
    exact ih (m₀.strict_ne_sharedExists) hkill hc.2
  case shrLoanRight =>
    intro _ _ _ _ _ _ _ _ he₀ he₁ _ _ ih hm hkill hc
    subst he₀ he₁
    exact ih hm hkill hc.2
  case tuple =>
    intro Γ _ _ _ _ _ _ Γs he₀ he₁ hlen hsplit hlenΓ _ ih hm hkill hc
    subst he₀ he₁
    refine Values.CopyableD_of_get (fun i hi => ?_)
    have hctx : Γs[i].ctx = Γ.ctx := hsplit.1 ⟨i, by omega⟩
    have ihi := ih i hi
    rw [hctx] at ihi
    exact ihi hm hkill (Values.CopyableD_get hc i (by omega))
  case adt =>
    intro _ _ _ _ _ _ _ _ _ _ _ he₀ he₁ _ _ _ _ _ _ _ _ _ _ hc
    subst he₀ he₁
    simp only [Value.CopyableD] at hc
  case cons =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ he₀ he₁ _ _ _ _ _ _ _ _ _ hc
    subst he₀ he₁
    simp only [Value.CopyableD] at hc
  case consAdt =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ he₀ he₁ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hc
    subst he₀ he₁
    simp only [Value.CopyableD] at hc
  case adtStruct =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ he₀ he₁ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hc
    subst he₀ he₁
    simp only [Value.CopyableD] at hc
  case fnPtr =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hv₀ hv₁ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      _ _
    obtain ⟨_, _, _, rfl⟩ := Value.eq_fnPtr_of_mapOptLifetimes hv₀
    trivial
  case symbolicElim =>
    intro _ _ _ _ _ _ _ he₀ he₁ _ _ _ _
    subst he₀ he₁
    trivial
  case symbolicSubtype =>
    intro _ _ _ _ _ _ _ _ he₀ he₁ _ _ _ _ _ _
    subst he₀ he₁
    trivial
  case ifThenElse =>
    intro _ _ _ _ _ _ _ _ _ _ he₀ he₁ _ _ ih₀ ih₁ hm hkill hc
    subst he₀ he₁
    exact ⟨ih₀ hm hkill hc.1, ih₁ hm hkill hc.2⟩
  case sharedShrLoanLeft =>
    intro _ _ _ _ _ _ _ _ he₀ he₁ _ _ ih hm hkill hc
    subst he₀ he₁
    exact ⟨LftVar.closedIn_bind_free [] _, ih hm hkill hc⟩
  case sharedBot =>
    intro _ _ _ _ _ _ _ he₀ he₁ _ _ _ _ hc
    subst he₀ he₁
    simp only [Value.CopyableD] at hc
  case sharedMutLoanRight =>
    intro Γ _ _ _ _ α _ _ he₀ he₁ _ _ _ ih _ hkill hc
    subst he₀ he₁
    obtain ⟨⟨b, hb, hd⟩, hcτ⟩ := hc
    rw [LftVar.monadLift_eq_ofOpt, LftVar.ofOpt_inj] at hb
    subst hb
    have hctx : (Γ.seal.kill α).ctx = Γ.ctx := hkill _ hd
    rw [hctx] at ih
    exact ih hss hkill hcτ
  case sharedResLoan =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ he₀ he₁ _ _ hβ _ _ _ _ _ ihf _ hkill hc
    subst he₀ he₁
    obtain ⟨⟨b, hb, hd⟩, hcf⟩ := hc
    rw [LftVar.monadLift_eq_ofOpt, LftVar.ofOpt_inj] at hb
    subst hb
    exact ⟨⟨_, LftVar.monadLift_eq_ofOpt _, .leDead hd hβ⟩, ihf hss hkill hcf⟩
  case sharedResLoanActivate =>
    intro _ _ _ _ _ _ _ _ _ _ he₀ he₁ _ _ _ _ _ _ _ hc
    subst he₀ he₁
    exact hc
  case mutBorrowExists =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ hmρ _ _ _ _ _ hm
    exact absurd hmρ (hm _)
  case sharedMutLoanExists =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ hmρ _ _ _ _ hm
    exact absurd hmρ (hm _)
  case sharedResLoanExists =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hmρ _ _ _ _ _ _ _ _ hm
    exact absurd hmρ (hm _)
  case sharedResBorrowExists =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hmρ _ _ _ _ _ hm
    exact absurd hmρ (hm _)
  case sharedAdtStructView =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ hmρ _ _ _ _ _ _ _ _ hm
    exact absurd hmρ (hm _)
  case sharedConsAdtView =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hmρ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hm
    exact absurd hmρ (hm _)
  case covariant =>
    intros
    trivial
  case contravariant =>
    intros
    trivial
  case invariant =>
    intros
    trivial

end BorrowCheck.BC

end
