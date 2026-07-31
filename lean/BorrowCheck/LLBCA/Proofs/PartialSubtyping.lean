import BorrowCheck.LLBCA.Reorganization
import BorrowCheck.LLBCA.SharedSubtyping
import BorrowCheck.LLBCA.Proofs.Subtyping


namespace BorrowCheck.LLBCA

open BorrowCheck.BC

theorem HasType.toPartialSubtypeVT
    {Γ : LftCtx} {Ω : Env} {v : Value} {τ : BC.Value}
    (hlinked : v.PartialMutBorrowLinked Γ Ω)
    (h : HasType Γ Ω v τ) :
    PartialSubtypeVT Γ Ω v τ :=
  .typed (ToBC.total v) h.toBCPartial hlinked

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

private def SubtypeToPartialMotive
    (Γ : LftCtx) (Ω : Env) (Λ : Finset LoanId)
    (v v' : Value) (_ : Subtype Γ Ω Λ v v') : Prop :=
  v'.PartialMutBorrowLinked Γ Ω →
  PartialSubtype Γ Ω Λ v v'

private theorem subtypeToPartialStep
    (Γ : LftCtx) (Ω : Env) (Λ : Finset LoanId)
    (v v' : Value) (h : Subtype Γ Ω Λ v v')
    (below : @Subtype.below
      SubtypeToPartialMotive
      (fun _ _ _ _ _ => True)
      (fun _ _ _ _ _ => True)
      Γ Ω Λ v v' h) :
    SubtypeToPartialMotive Γ Ω Λ v v' h := by
  cases below with
  | refl hv =>
      intro hlinked
      exact .refl hv
  | mutBorrow hv hv' hloan hle hpromise _ _ ih =>
      intro hlinked
      subst hv
      subst hv'
      exact .mutBorrow rfl rfl hloan hle (ih (by
        intro Q ℓ β τ_p v_c hread
        exact hlinked (Read.derefMutBorrow rfl rfl hread)))
  | shrBorrow hv hv' hle hshared =>
      intro hlinked
      exact .shrBorrow hv hv' hle hshared
  | mutLoan hv hv' hle heq htarget hfuture =>
      intro hlinked
      exact .mutLoan hv hv' hle heq
        htarget.toPartial hfuture.toPartial
  | virtualMutLoan hv hv' hle heq htarget hshared hfuture
      _ htype _ ihSub _ ihType =>
      intro hlinked
      subst hv
      subst hv'
      have htyped := htype.toPartialSubtypeVT (by
        intro Q ℓ β τ_p v_c hread
        obtain ⟨π_l, α_s, α, τ_s, τ_f, hloan, hle'⟩ :=
          hlinked (Read.virtualMutLoan rfl rfl hread)
        exact ⟨π_l, α_s, α, τ_s, τ_f, hloan,
          (BC.Ctx.Le.kill_self Γ _).lftLe hle'⟩)
      exact .virtualMutLoan rfl rfl hle heq
        htarget.toPartial hshared hfuture.toPartial
        (ihSub (by
          intro Q ℓ β τ_p v_c hread
          obtain ⟨π_l, α_s, α, τ_s, τ_f, hloan, hle'⟩ :=
            hlinked (Read.virtualMutLoan rfl rfl hread)
          exact ⟨π_l, α_s, α, τ_s, τ_f, hloan,
            (BC.Ctx.Le.kill_self Γ _).lftLe hle'⟩))
        htyped
  | shrLoan hv hv' hle _ _ ih =>
      intro hlinked
      subst hv
      subst hv'
      exact .shrLoan rfl rfl hle (ih (by
        intro Q ℓ β τ_p v_c hread
        exact hlinked (Read.shrLoan rfl rfl hread)))
  | box hv hv' _ _ ih =>
      intro hlinked
      subst hv
      subst hv'
      exact .box rfl rfl (ih (by
        intro Q ℓ β τ_p v_c hread
        exact hlinked (Read.derefBox rfl rfl hread)))
  | pair hv hv' _ _ _ ih₀ _ ih₁ =>
      intro hlinked
      subst hv
      subst hv'
      exact .pair rfl rfl
        (ih₀ (by
          intro Q ℓ β τ_p v_c hread
          exact hlinked (Read.fieldFst rfl rfl hread)))
        (ih₁ (by
          intro Q ℓ β τ_p v_c hread
          exact hlinked (Read.fieldSnd rfl rfl hread)))
  | bot hv hv' _ hforget hto hpartial hcompat
      _ ihSub _ ihForget =>
      intro hlinked
      subst hv
      subst hv'
      exact .bot rfl rfl (ihSub (by
        intro Q ℓ β τ_p v_c hread
        exact hlinked (Read.bot rfl rfl hread)))
        hforget.toPartial hto hcompat
  | botBotEmpty hv hv' hcompat =>
      intro hlinked
      exact .botBotEmpty hv hv' hcompat
  | botBotSameValue hv hv' hcompat hto htarget =>
      intro hlinked
      exact .botBotSameValue hv hv' hcompat hto htarget
  | botBotValue hv hv' hcompat _ hforget hto hpartial htarget
      _ ihSub _ ihForget =>
      intro hlinked
      subst hv
      subst hv'
      exact .botBotValue rfl rfl hcompat
        (ihSub (by
          intro Q ℓ β τ_p v_c hread
          exact hlinked (Read.bot rfl rfl hread)))
        hforget.toPartial hto htarget
  | mutLoanRight hv hv' hle hreg hshared =>
      intro hlinked
      subst hv
      subst hv'
      refine .mutLoanRight rfl rfl hle hreg.toPartial hshared ?_ ?_ ?_
      · apply_assumption
        intro Q ℓ β τ_p v_c hread
        obtain ⟨π_l, α_s, α, τ_s, τ_f, hloan, hle'⟩ :=
          hlinked (Read.virtualMutLoan rfl rfl hread)
        exact ⟨π_l, α_s, α, τ_s, τ_f, hloan,
          (BC.Ctx.Le.kill_self Γ _).lftLe hle'⟩
      · apply HasType.toPartialSubtypeVT
        · intro Q ℓ β τ_p v_c hread
          obtain ⟨π_l, α_s, α, τ_s, τ_f, hloan, hle'⟩ :=
            hlinked (Read.virtualMutLoan rfl rfl hread)
          exact ⟨π_l, α_s, α, τ_s, τ_f, hloan,
            (BC.Ctx.Le.kill_self Γ _).lftLe hle'⟩
        · assumption
      · solve_by_elim [Forgettable.toPartial]
  | shrLoanRight hv hv' hfresh _ _ ih =>
      intro hlinked
      subst hv
      subst hv'
      exact .shrLoanRight rfl rfl hfresh (ih (by
        intro Q ℓ' β τ_p v_c hread
        exact hlinked (Read.shrLoan rfl rfl hread)))

theorem Subtype.toPartial
    {Γ : LftCtx} {Ω : Env} {Λ : Finset LoanId} {v v' : Value}
    (hlinked : v'.PartialMutBorrowLinked Γ Ω)
    (h : Subtype Γ Ω Λ v v') :
    PartialSubtype Γ Ω Λ v v' := by
  exact h.brecOnly subtypeToPartialStep hlinked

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
