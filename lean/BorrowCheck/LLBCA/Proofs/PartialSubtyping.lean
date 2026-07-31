import BorrowCheck.LLBCA.Reorganization
import BorrowCheck.LLBCA.SharedSubtyping
import BorrowCheck.LLBCA.Proofs.Subtyping


namespace BorrowCheck.LLBCA

open BorrowCheck.BC


theorem PartialHasType.toPartialSubtypeVT
    {Γ : LftCtx} {Ω : Env} {v : Value} {τ : BC.Value}
    (h : PartialHasType Γ Ω v τ) :
    PartialSubtypeVT Γ Ω v τ :=
  .typed (ToBC.total v) h.1 h.2

theorem Forgettable.toPartial
    {Γ : LftCtx} {Ω : Env} {track : Option Lifetime} {v : Value}
    (h : Forgettable Γ Ω track v) :
    PartialForgettable Γ Ω track v := by
  induction hd : sizeOf v using Nat.strong_induction_on
      generalizing Γ v track with
  | h n ih =>
      cases h with
      | lit hv => exact .lit hv
      | pair hv h₀ h₁ =>
          subst hv
          exact .pair rfl
            (ih _ (by simp at hd ⊢; omega)
              h₀ rfl)
            (ih _ (by simp at hd ⊢; omega)
              h₁ rfl)
      | mutLoan hv hforget => exact .mutLoan hv hforget
      | mutBorrow hv hloan hpartial hinner =>
          subst hv
          exact .mutBorrow rfl hloan hpartial.toPartialSubtypeVT
            (ih _ (by simp at hd ⊢; omega)
              hinner rfl)
      | virtualMutLoanOuter hv hforget hinner =>
          subst hv
          exact .virtualMutLoanOuter rfl hforget
            (ih _ (by simp at hd ⊢; omega) hinner rfl)
      | virtualMutLoanInner hv hforget hinner =>
          subst hv
          exact .virtualMutLoanInner rfl hforget
            (ih _ (by simp at hd ⊢; omega) hinner rfl)
      | shrLoan hv hto hforget hinner =>
          subst hv
          rw [← hto.toBC_eq] at hforget
          exact .shrLoan rfl hforget
            (ih _ (by simp at hd ⊢; omega)
              hinner rfl)
      | shrBorrow hv => exact .shrBorrow hv
      | box hv hinner =>
          subst hv
          exact .box rfl
            (ih _ (by simp at hd ⊢; omega)
              hinner rfl)
      | botNone hv => exact .botNone hv
      | botSome hv hinner =>
          subst hv
          exact .botSome rfl
            (ih _ (by simp at hd ⊢; omega)
              hinner rfl)

def PartiallyRestorable
    (Γ : LftCtx) (Ω : Env) (Λ : Finset LoanId)
    (α : Lifetime) (v : Value) (τ_s τ_f : BC.Value) : Prop :=
  PartialForgettable Γ Ω (some α) v ∧
  ∃ v_r,
    PartialSubtype Γ Ω Λ v v_r ∧
    SharedSubtypeVT (Γ.kill α) Ω v_r τ_s ∧
    PartialSubtypeVT (Γ.kill α) Ω v_r τ_f

theorem PartiallyRestorable.refl
    {Γ : LftCtx} {Ω : Env} {Λ : Finset LoanId}
    {α : Lifetime} {v : Value} {τ_s τ_f : BC.Value}
    (hforget : PartialForgettable Γ Ω (some α) v)
    (hshared : SharedSubtypeVT (Γ.kill α) Ω v τ_s)
    (hfuture : PartialSubtypeVT (Γ.kill α) Ω v τ_f) :
    PartiallyRestorable Γ Ω Λ α v τ_s τ_f :=
  ⟨hforget, v, .refl rfl, hshared, hfuture⟩


theorem PartialSubtype.mono {Γ Δ : LftCtx} {Ω : Env}
    {Λ : Finset LoanId} {v v' : Value}
    (hΓΔ : BC.Ctx.Le Γ Δ)
    (h : PartialSubtype Γ Ω Λ v v') :
    PartialSubtype Δ Ω Λ v v' := by
  induction h generalizing Δ with
  | refl he => exact .refl he
  | mutBorrow hv hv' hloan hle _ ih =>
      exact .mutBorrow hv hv' hloan (hΓΔ.lftLe hle) (ih hΓΔ)
  | shrBorrow hv hv' hle hshared =>
      exact .shrBorrow hv hv' (hΓΔ.lftLe hle)
        (hshared.mono hΓΔ)
  | mutLoan hv hv' hle heq hreg hfuture =>
      exact .mutLoan hv hv' (hΓΔ.lftLe hle)
        (heq.mono (hΓΔ.kill _))
        (hreg.mono (hΓΔ.kill _))
        (hfuture.mono (hΓΔ.kill _))
  | virtualMutLoan hv hv' hle heq hreg hshared hfuture
      _ htyped ih =>
      exact .virtualMutLoan hv hv' (hΓΔ.lftLe hle)
        (heq.mono (hΓΔ.kill _))
        (hreg.mono (hΓΔ.kill _))
        (hshared.mono (hΓΔ.kill _))
        (hfuture.mono (hΓΔ.kill _))
        (ih (hΓΔ.kill _)) (htyped.mono (hΓΔ.kill _))
  | shrLoan hv hv' hle _ ih =>
      exact .shrLoan hv hv' (hΓΔ.lftLe hle) (ih hΓΔ)
  | box hv hv' _ ih => exact .box hv hv' (ih hΓΔ)
  | pair hv hv' _ _ ih₀ ih₁ =>
      exact .pair hv hv' (ih₀ hΓΔ) (ih₁ hΓΔ)
  | bot hv hv' _ hforget hto hcompat ih =>
      exact .bot hv hv' (ih hΓΔ) (hforget.mono hΓΔ) hto hcompat
  | botBotEmpty hv hv' hcompat =>
      exact .botBotEmpty hv hv' hcompat
  | botBotSameValue hv hv' hcompat hto htarget =>
      exact .botBotSameValue hv hv' hcompat hto htarget
  | botBotValue hv hv' hcompat _ hforget hto htarget ih =>
      exact .botBotValue hv hv' hcompat (ih hΓΔ)
        (hforget.mono hΓΔ) hto htarget
  | mutLoanRight hv hv' hle hreg hshared =>
      refine .mutLoanRight hv hv' (hΓΔ.lftLe hle)
        (hreg.mono (hΓΔ.kill _))
        (hshared.mono (hΓΔ.kill _))
        ?_ ?_ ?_
      · apply_assumption
        exact hΓΔ.kill _
      · exact PartialSubtypeVT.mono (hΓΔ.kill _) (by assumption)
      · exact PartialForgettable.mono hΓΔ (by assumption)
  | shrLoanRight hv hv' hfresh _ ih =>
      exact .shrLoanRight hv hv' hfresh (ih hΓΔ)

theorem PartiallyRestorable.mono {Γ Δ : LftCtx} {Ω : Env}
    {Λ : Finset LoanId} {α : Lifetime}
    {v : Value} {τ_s τ_f : BC.Value}
    (hΓΔ : BC.Ctx.Le Γ Δ)
    (h : PartiallyRestorable Γ Ω Λ α v τ_s τ_f) :
    PartiallyRestorable Δ Ω Λ α v τ_s τ_f := by
  obtain ⟨hforget, v_r, hsub, hshared, hfuture⟩ := h
  exact ⟨hforget.mono hΓΔ, v_r, hsub.mono hΓΔ,
    hshared.mono (hΓΔ.kill α),
    hfuture.mono (hΓΔ.kill α)⟩

end BorrowCheck.LLBCA
