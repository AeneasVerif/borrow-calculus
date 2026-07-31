import BorrowCheck.LLBCA.Subtyping

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)

private def PartialSubtypeVTMonoMotive
    (Γ : LftCtx) (Ω : Env) (v : Value) (τ : BC.Value)
    (_ : PartialSubtypeVT Γ Ω v τ) : Prop :=
  ∀ {Δ : LftCtx}, BC.Ctx.Le Γ Δ → PartialSubtypeVT Δ Ω v τ

private def PartialForgettableMonoMotive
    (Γ : LftCtx) (Ω : Env) (track : Option Lifetime) (v : Value)
    (_ : PartialForgettable Γ Ω track v) : Prop :=
  ∀ {Δ : LftCtx}, BC.Ctx.Le Γ Δ →
    PartialForgettable Δ Ω track v

private theorem partialSubtypeVTMonoStep
    (Γ : LftCtx) (Ω : Env) (v : Value) (τ : BC.Value)
    (h : PartialSubtypeVT Γ Ω v τ)
    (below : @PartialSubtypeVT.below
      PartialSubtypeVTMonoMotive
      PartialForgettableMonoMotive
      Γ Ω v τ h) :
    PartialSubtypeVTMonoMotive Γ Ω v τ h := by
  cases below with
  | typed hto hsub hlinked =>
      intro Δ hΓΔ
      exact .typed hto (hsub.mono hΓΔ) (by
        intro Q ℓ β τ_p v_c hread
        obtain ⟨π_l, α_s, α, τ_s, τ_f, hloan, hle⟩ :=
          hlinked hread
        exact ⟨π_l, α_s, α, τ_s, τ_f, hloan,
          hΓΔ.lftLe hle⟩)
  | lit hv hτ hty =>
      intro Δ hΓΔ
      exact .lit hv hτ hty
  | pair hv hτ _ _ _ ih₀ _ ih₁ =>
      intro Δ hΓΔ
      exact .pair hv hτ (ih₀ hΓΔ) (ih₁ hΓΔ)
  | mutBorrow hv hτ hloan hle hcompat _ _ ih =>
      intro Δ hΓΔ
      exact .mutBorrow hv hτ hloan (hΓΔ.lftLe hle)
        hcompat (ih hΓΔ)
  | shrBorrow hv hτ hloan hplace _ hle _ ih =>
      intro Δ hΓΔ
      exact .shrBorrow hv hτ hloan (hplace.mono hΓΔ)
        (ih hΓΔ) (hΓΔ.lftLe hle)
  | mutLoan hv hτ hle hinner =>
      intro Δ hΓΔ
      exact .mutLoan hv hτ (hΓΔ.lftLe hle)
        (hinner.mono (hΓΔ.kill _))
  | virtualMutLoan hv hτ hle hinner =>
      intro Δ hΓΔ
      exact .virtualMutLoan hv hτ (hΓΔ.lftLe hle)
        (hinner.mono (hΓΔ.kill _))
  | virtualMutLoanSkip hv _ _ ih =>
      intro Δ hΓΔ
      exact .virtualMutLoanSkip hv (ih hΓΔ)
  | shrLoan hv hτ hle _ _ ih =>
      intro Δ hΓΔ
      exact .shrLoan hv hτ (hΓΔ.lftLe hle) (ih hΓΔ)
  | box hv hτ _ _ ih =>
      intro Δ hΓΔ
      exact .box hv hτ (ih hΓΔ)
  | botBot hv hτ hcompat =>
      intro Δ hΓΔ
      exact .botBot hv hτ hcompat
  | botEnter hv _ _ hcompat hsub _ ihForget _ ihSubtype =>
      intro Δ hΓΔ
      exact .botEnter hv (ihForget hΓΔ) (ihSubtype hΓΔ)
        hcompat (hsub.mono hΓΔ)
  | bot hτ _ _ hcompat _ ihForget _ ihSubtype =>
      intro Δ hΓΔ
      exact .bot hτ (ihForget hΓΔ) (ihSubtype hΓΔ) hcompat
  | mutBorrowDeadRight hτ _ hdead hcompat _ ih =>
      intro Δ hΓΔ
      exact .mutBorrowDeadRight hτ (ih hΓΔ)
        (hΓΔ.lftDead hdead) hcompat
  | shrBorrowDeadRight hτ _ hdead hcompat _ ih =>
      intro Δ hΓΔ
      exact .shrBorrowDeadRight hτ (ih hΓΔ)
        (hΓΔ.lftDead hdead) hcompat
  | mutLoanDeadLeft hv hdead hinner =>
      intro Δ hΓΔ
      exact .mutLoanDeadLeft hv (hΓΔ.lftDead hdead)
        (hinner.mono hΓΔ)
  | shrLoanDeadLeft hv hdead _ _ ih =>
      intro Δ hΓΔ
      exact .shrLoanDeadLeft hv (hΓΔ.lftDead hdead) (ih hΓΔ)
  | mutLoanRight hτ _ _ _ ihSubtype _ ihForget =>
      intro Δ hΓΔ
      exact .mutLoanRight hτ
        (ihSubtype (hΓΔ.kill _)) (ihForget hΓΔ)
  | shrLoanRight hτ _ _ ih =>
      intro Δ hΓΔ
      exact .shrLoanRight hτ (ih hΓΔ)

private theorem partialForgettableMonoStep
    (Γ : LftCtx) (Ω : Env) (track : Option Lifetime) (v : Value)
    (h : PartialForgettable Γ Ω track v)
    (below : @PartialForgettable.below
      PartialSubtypeVTMonoMotive
      PartialForgettableMonoMotive
      Γ Ω track v h) :
    PartialForgettableMonoMotive Γ Ω track v h := by
  cases below with
  | lit hv =>
      intro Δ hΓΔ
      exact .lit hv
  | pair hv _ _ _ ih₀ _ ih₁ =>
      intro Δ hΓΔ
      exact .pair hv (ih₀ hΓΔ) (ih₁ hΓΔ)
  | mutLoan hv hforget =>
      intro Δ hΓΔ
      exact .mutLoan hv (hforget.mono hΓΔ)
  | mutBorrow hv hloan _ _ _ ihSubtype _ ihForget =>
      intro Δ hΓΔ
      exact .mutBorrow hv hloan
        (ihSubtype ((hΓΔ.kill _).kill _)) (ihForget hΓΔ)
  | virtualMutLoanOuter hv hforget _ _ ih =>
      intro Δ hΓΔ
      exact .virtualMutLoanOuter hv
        (hforget.mono hΓΔ) (ih hΓΔ)
  | virtualMutLoanInner hv hforget _ _ ih =>
      intro Δ hΓΔ
      exact .virtualMutLoanInner hv
        (hforget.mono hΓΔ) (ih (hΓΔ.kill _))
  | shrLoan hv hforget _ _ ih =>
      intro Δ hΓΔ
      exact .shrLoan hv (hforget.mono hΓΔ) (ih hΓΔ)
  | shrBorrow hv =>
      intro Δ hΓΔ
      exact .shrBorrow hv
  | box hv _ _ ih =>
      intro Δ hΓΔ
      exact .box hv (ih hΓΔ)
  | botNone hv =>
      intro Δ hΓΔ
      exact .botNone hv
  | botSome hv _ _ ih =>
      intro Δ hΓΔ
      exact .botSome hv (ih hΓΔ)

theorem PartialSubtypeVT.mono {Γ Δ : LftCtx} {Ω : Env}
    {v : Value} {τ : BC.Value}
    (hΓΔ : BC.Ctx.Le Γ Δ)
    (h : PartialSubtypeVT Γ Ω v τ) :
    PartialSubtypeVT Δ Ω v τ := by
  exact h.brecOn partialSubtypeVTMonoStep
    partialForgettableMonoStep hΓΔ

theorem PartialForgettable.mono
    {Γ Δ : LftCtx} {Ω : Env}
    {track : Option Lifetime} {v : Value}
    (hΓΔ : BC.Ctx.Le Γ Δ)
    (h : PartialForgettable Γ Ω track v) :
    PartialForgettable Δ Ω track v := by
  exact h.brecOn partialSubtypeVTMonoStep
    partialForgettableMonoStep hΓΔ

structure Env.PartialInto (Ω Ω' : Env) : Prop where
  mutLoan : ∀ {π : BC.Path} {ℓ : LoanId}
      {α_s α : Lifetime} {τ_s τ_f : BC.Value},
    EnvRead Ω π (.mutLoan ℓ α_s α τ_s τ_f) →
    ∃ π', EnvRead Ω' π' (.mutLoan ℓ α_s α τ_s τ_f)
  shrLoanPlace : ∀ {Δ : LftCtx} {π π' : BC.Path} {ℓ : LoanId}
      {α β : Lifetime} {v_l v' : Value}
      {P : Projs},
    EnvRead Ω π (.shrLoan ℓ α v_l) →
    PlaceEval Δ Ω π v_l P (.deref β) v' π' →
    ∃ ρ ρ',
      EnvRead Ω' ρ (.shrLoan ℓ α v_l) ∧
      PlaceEval Δ Ω' ρ v_l P (.deref β) v' ρ'

private def PartialSubtypeVTMapMotive
    (Γ : LftCtx) (Ω : Env) (v : Value) (τ : BC.Value)
    (_ : PartialSubtypeVT Γ Ω v τ) : Prop :=
  ∀ {Ω' : Env}, Env.PartialInto Ω Ω' →
    PartialSubtypeVT Γ Ω' v τ

private def PartialForgettableMapMotive
    (Γ : LftCtx) (Ω : Env) (track : Option Lifetime) (v : Value)
    (_ : PartialForgettable Γ Ω track v) : Prop :=
  ∀ {Ω' : Env}, Env.PartialInto Ω Ω' →
    PartialForgettable Γ Ω' track v

private theorem partialSubtypeVTMapStep
    (Γ : LftCtx) (Ω : Env) (v : Value) (τ : BC.Value)
    (h : PartialSubtypeVT Γ Ω v τ)
    (below : @PartialSubtypeVT.below
      PartialSubtypeVTMapMotive PartialForgettableMapMotive
      Γ Ω v τ h) :
    PartialSubtypeVTMapMotive Γ Ω v τ h := by
  cases below with
  | typed hto hsub hlinked =>
      intro Ω' hmap
      exact .typed hto hsub (by
        intro Q ℓ β τ_p v_c hread
        obtain ⟨π_l, α_s, α, τ_s, τ_f, hloan, hle⟩ :=
          hlinked hread
        obtain ⟨π_l', hloan'⟩ := hmap.mutLoan hloan
        exact ⟨π_l', α_s, α, τ_s, τ_f, hloan', hle⟩)
  | lit hv hτ hty =>
      intro Ω' hmap
      exact .lit hv hτ hty
  | pair hv hτ _ _ _ ih₀ _ ih₁ =>
      intro Ω' hmap
      exact .pair hv hτ (ih₀ hmap) (ih₁ hmap)
  | mutBorrow hv hτ hloan hle hcompat _ _ ih =>
      intro Ω' hmap
      obtain ⟨π_l', hloan'⟩ := hmap.mutLoan hloan
      exact .mutBorrow hv hτ hloan' hle hcompat (ih hmap)
  | shrBorrow hv hτ hloan hplace _ hle _ ih =>
      intro Ω' hmap
      obtain ⟨ρ, ρ', hloan', hplace'⟩ :=
        hmap.shrLoanPlace hloan hplace
      exact .shrBorrow hv hτ hloan' hplace' (ih hmap) hle
  | mutLoan hv hτ hle hinner =>
      intro Ω' hmap
      exact .mutLoan hv hτ hle hinner
  | virtualMutLoan hv hτ hle hinner =>
      intro Ω' hmap
      exact .virtualMutLoan hv hτ hle hinner
  | virtualMutLoanSkip hv _ _ ih =>
      intro Ω' hmap
      exact .virtualMutLoanSkip hv (ih hmap)
  | shrLoan hv hτ hle _ _ ih =>
      intro Ω' hmap
      exact .shrLoan hv hτ hle (ih hmap)
  | box hv hτ _ _ ih =>
      intro Ω' hmap
      exact .box hv hτ (ih hmap)
  | botBot hv hτ hcompat =>
      intro Ω' hmap
      exact .botBot hv hτ hcompat
  | botEnter hv _ _ hcompat hsub _ ihForget _ ihSubtype =>
      intro Ω' hmap
      exact .botEnter hv (ihForget hmap) (ihSubtype hmap)
        hcompat hsub
  | bot hτ _ _ hcompat _ ihForget _ ihSubtype =>
      intro Ω' hmap
      exact .bot hτ (ihForget hmap) (ihSubtype hmap) hcompat
  | mutBorrowDeadRight hτ _ hdead hcompat _ ih =>
      intro Ω' hmap
      exact .mutBorrowDeadRight hτ (ih hmap) hdead hcompat
  | shrBorrowDeadRight hτ _ hdead hcompat _ ih =>
      intro Ω' hmap
      exact .shrBorrowDeadRight hτ (ih hmap) hdead hcompat
  | mutLoanDeadLeft hv hdead hinner =>
      intro Ω' hmap
      exact .mutLoanDeadLeft hv hdead hinner
  | shrLoanDeadLeft hv hdead _ _ ih =>
      intro Ω' hmap
      exact .shrLoanDeadLeft hv hdead (ih hmap)
  | mutLoanRight hτ _ _ _ ihSubtype _ ihForget =>
      intro Ω' hmap
      exact .mutLoanRight hτ
        (ihSubtype hmap) (ihForget hmap)
  | shrLoanRight hτ _ _ ih =>
      intro Ω' hmap
      exact .shrLoanRight hτ (ih hmap)

private theorem partialForgettableMapStep
    (Γ : LftCtx) (Ω : Env) (track : Option Lifetime) (v : Value)
    (h : PartialForgettable Γ Ω track v)
    (below : @PartialForgettable.below
      PartialSubtypeVTMapMotive PartialForgettableMapMotive
      Γ Ω track v h) :
    PartialForgettableMapMotive Γ Ω track v h := by
  cases below with
  | lit hv =>
      intro Ω' hmap
      exact .lit hv
  | pair hv _ _ _ ih₀ _ ih₁ =>
      intro Ω' hmap
      exact .pair hv (ih₀ hmap) (ih₁ hmap)
  | mutLoan hv hforget =>
      intro Ω' hmap
      exact .mutLoan hv hforget
  | mutBorrow hv hloan _ _ _ ihSubtype _ ihForget =>
      intro Ω' hmap
      obtain ⟨π_l', hloan'⟩ := hmap.mutLoan hloan
      exact .mutBorrow hv hloan'
        (ihSubtype hmap) (ihForget hmap)
  | virtualMutLoanOuter hv hforget _ _ ih =>
      intro Ω' hmap
      exact .virtualMutLoanOuter hv hforget (ih hmap)
  | virtualMutLoanInner hv hforget _ _ ih =>
      intro Ω' hmap
      exact .virtualMutLoanInner hv hforget (ih hmap)
  | shrLoan hv hforget _ _ ih =>
      intro Ω' hmap
      exact .shrLoan hv hforget (ih hmap)
  | shrBorrow hv =>
      intro Ω' hmap
      exact .shrBorrow hv
  | box hv _ _ ih =>
      intro Ω' hmap
      exact .box hv (ih hmap)
  | botNone hv =>
      intro Ω' hmap
      exact .botNone hv
  | botSome hv _ _ ih =>
      intro Ω' hmap
      exact .botSome hv (ih hmap)

theorem PartialSubtypeVT.mapEnv {Γ : LftCtx} {Ω Ω' : Env}
    {v : Value} {τ : BC.Value}
    (hmap : Env.PartialInto Ω Ω')
    (h : PartialSubtypeVT Γ Ω v τ) :
    PartialSubtypeVT Γ Ω' v τ := by
  exact h.brecOn partialSubtypeVTMapStep
    partialForgettableMapStep hmap

theorem PartialForgettable.mapEnv {Γ : LftCtx} {Ω Ω' : Env}
    {track : Option Lifetime} {v : Value}
    (hmap : Env.PartialInto Ω Ω')
    (h : PartialForgettable Γ Ω track v) :
    PartialForgettable Γ Ω' track v := by
  exact h.brecOn partialSubtypeVTMapStep
    partialForgettableMapStep hmap

def BCValueFieldsLive (Γ : LftCtx) : BC.Value → Prop
  | .lit _ => True
  | .pair τ₀ τ₁ => BCValueFieldsLive Γ τ₀ ∧ BCValueFieldsLive Γ τ₁
  | .mutBorrow α _ τ_c => BC.LftLive Γ α ∧ BCValueFieldsLive Γ τ_c
  | .shrBorrow α _ => BC.LftLive Γ α
  | .mutLoan α _ => BC.LftLive Γ α
  | .shrLoan α τ => BC.LftLive Γ α ∧ BCValueFieldsLive Γ τ
  | .box τ => BCValueFieldsLive Γ τ
  | .bot _ => True

theorem lftDead_not_live_of_closed {Γ : LftCtx}
    (hclosed : ∀ α β, BC.LftLive Γ α → BC.LftLe Γ α β →
      BC.LftLive Γ β)
    {α : Lifetime} (hdead : BC.LftDead Γ α) :
    ¬ BC.LftLive Γ α := by
  induction hdead with
  | mem hnot => exact hnot
  | @leDead β α hdead hle ih =>
      intro hα
      exact ih (hclosed α β hα hle)

/-- Almost-equal shared subtyping is preserved by context weakening. -/
theorem EqSharedSubtype.mono {Γ Δ : LftCtx} {v₀ v₁ : BC.Value}
    (hΓΔ : BC.Ctx.Le Γ Δ) (h : EqSharedSubtype Γ v₀ v₁) :
    EqSharedSubtype Δ v₀ v₁ := by
  induction h with
  | refl heq => exact .refl heq
  | mutBorrow he0 he1 _ ih => exact .mutBorrow he0 he1 ih
  | mutLoan he0 he1 _ ih => exact .mutLoan he0 he1 ih
  | shrLoan he0 he1 hle _ ih => exact .shrLoan he0 he1 (hΓΔ.lftLe hle) ih
  | shrLoanRight he0 he1 _ ih => exact .shrLoanRight he0 he1 ih
  | box he0 he1 _ ih => exact .box he0 he1 ih
  | pair he0 he1 _ _ ih₁ ih₂ => exact .pair he0 he1 ih₁ ih₂
  | bot he0 he1 _ ih => exact .bot he0 he1 ih

theorem Value.PartialMutBorrowLinked.mono
    {Γ Δ : LftCtx} {Ω : Env} {v : Value}
    (hΓΔ : BC.Ctx.Le Γ Δ)
    (h : v.PartialMutBorrowLinked Γ Ω) :
    v.PartialMutBorrowLinked Δ Ω := by
  intro Q ℓ β τ_p v_c hread
  obtain ⟨π_l, α_s, α, τ_s, τ_f, hloan, hle⟩ := h hread
  exact ⟨π_l, α_s, α, τ_s, τ_f, hloan, hΓΔ.lftLe hle⟩

theorem PartialHasType.mono
    {Γ Δ : LftCtx} {Ω : Env} {v : Value} {τ : BC.Value}
    (hΓΔ : BC.Ctx.Le Γ Δ)
    (h : PartialHasType Γ Ω v τ) :
    PartialHasType Δ Ω v τ :=
    ⟨h.1.mono hΓΔ,
      Value.PartialMutBorrowLinked.mono hΓΔ h.2⟩

private def SubtypeMonoMotive
    (Γ : LftCtx) (Ω : Env) (Λ : Finset LoanId)
    (v v' : Value) (_ : Subtype Γ Ω Λ v v') : Prop :=
  ∀ {Δ : LftCtx}, BC.Ctx.Le Γ Δ → Subtype Δ Ω Λ v v'

private def ForgettableMonoMotive
    (Γ : LftCtx) (Ω : Env) (track : Option Lifetime)
    (v : Value) (_ : Forgettable Γ Ω track v) : Prop :=
  ∀ {Δ : LftCtx}, BC.Ctx.Le Γ Δ → Forgettable Δ Ω track v

private def HasTypeMonoMotive
    (Γ : LftCtx) (Ω : Env) (v : Value) (τ : BC.Value)
    (_ : HasType Γ Ω v τ) : Prop :=
  ∀ {Δ : LftCtx}, BC.Ctx.Le Γ Δ → HasType Δ Ω v τ

private theorem subtypeMonoStep
    (Γ : LftCtx) (Ω : Env) (Λ : Finset LoanId)
    (v v' : Value) (h : Subtype Γ Ω Λ v v')
    (below : @Subtype.below
      SubtypeMonoMotive ForgettableMonoMotive HasTypeMonoMotive
      Γ Ω Λ v v' h) :
    SubtypeMonoMotive Γ Ω Λ v v' h := by
  cases below with
  | refl hv =>
      intro Δ hΓΔ
      exact .refl hv
  | mutBorrow hv hv' hloan hle hc _ _ ih =>
      intro Δ hΓΔ
      exact .mutBorrow hv hv' hloan (hΓΔ.lftLe hle)
        (hc.mono hΓΔ) (ih hΓΔ)
  | shrBorrow hv hv' hle hs =>
      intro Δ hΓΔ
      exact .shrBorrow hv hv' (hΓΔ.lftLe hle) (hs.mono hΓΔ)
  | mutLoan hv hv' hle heq htarget hfuture =>
      intro Δ hΓΔ
      exact .mutLoan hv hv' (hΓΔ.lftLe hle)
        (heq.mono (hΓΔ.kill _))
        (htarget.mono (hΓΔ.kill _))
        (hfuture.mono (hΓΔ.kill _))
  | virtualMutLoan hv hv' hle heq htarget hshared hfuture
      _ _ _ ihSub _ ihTy =>
      intro Δ hΓΔ
      exact .virtualMutLoan hv hv' (hΓΔ.lftLe hle)
        (heq.mono (hΓΔ.kill _))
        (htarget.mono (hΓΔ.kill _))
        (hshared.mono (hΓΔ.kill _))
        (hfuture.mono (hΓΔ.kill _))
        (ihSub (hΓΔ.kill _)) (ihTy (hΓΔ.kill _))
  | shrLoan hv hv' hle _ _ ih =>
      intro Δ hΓΔ
      exact .shrLoan hv hv' (hΓΔ.lftLe hle) (ih hΓΔ)
  | box hv hv' _ _ ih =>
      intro Δ hΓΔ
      exact .box hv hv' (ih hΓΔ)
  | pair hv hv' _ _ _ ih₀ _ ih₁ =>
      intro Δ hΓΔ
      exact .pair hv hv' (ih₀ hΓΔ) (ih₁ hΓΔ)
  | bot hv hv' _ _ hto hp hc _ ihSub _ ihForget =>
      intro Δ hΓΔ
      exact .bot hv hv' (ihSub hΓΔ) (ihForget hΓΔ)
        hto (hp.mono hΓΔ) hc
  | botBotEmpty hv hv' hc =>
      intro Δ hΓΔ
      exact .botBotEmpty hv hv' hc
  | botBotSameValue hv hv' hc hto hcompat =>
      intro Δ hΓΔ
      exact .botBotSameValue hv hv' hc hto hcompat
  | botBotValue hv hv' hc _ _ hto hp hcompat
      _ ihSub _ ihForget =>
      intro Δ hΓΔ
      exact .botBotValue hv hv' hc (ihSub hΓΔ)
        (ihForget hΓΔ) hto (hp.mono hΓΔ) hcompat
  | mutLoanRight hv hv' hle hreg hshared =>
      intro Δ hΓΔ
      refine .mutLoanRight hv hv' (hΓΔ.lftLe hle)
        (hreg.mono (hΓΔ.kill _))
        (hshared.mono (hΓΔ.kill _))
        ?_ ?_ ?_
      · solve_by_elim [hΓΔ.kill _]
      · solve_by_elim [hΓΔ.kill _]
      · solve_by_elim [hΓΔ]
  | shrLoanRight hv hv' hfresh _ _ ih =>
      intro Δ hΓΔ
      exact .shrLoanRight hv hv' hfresh (ih hΓΔ)

private theorem forgettableMonoStep
    (Γ : LftCtx) (Ω : Env) (track : Option Lifetime)
    (v : Value) (h : Forgettable Γ Ω track v)
    (below : @Forgettable.below
      SubtypeMonoMotive ForgettableMonoMotive HasTypeMonoMotive
      Γ Ω track v h) :
    ForgettableMonoMotive Γ Ω track v h := by
  cases below with
  | lit hv =>
      intro Δ hΓΔ
      exact .lit hv
  | pair hv _ _ _ ih₀ _ ih₁ =>
      intro Δ hΓΔ
      exact .pair hv (ih₀ hΓΔ) (ih₁ hΓΔ)
  | mutLoan hv hforget =>
      intro Δ hΓΔ
      exact .mutLoan hv (hforget.mono hΓΔ)
  | mutBorrow hv hloan hpartial _ _ ihForget =>
      intro Δ hΓΔ
      exact .mutBorrow hv hloan
        (hpartial.mono ((hΓΔ.kill _).kill _))
        (ihForget hΓΔ)
  | virtualMutLoanOuter hv hforget _ _ ih =>
      intro Δ hΓΔ
      exact .virtualMutLoanOuter hv
        (hforget.mono hΓΔ) (ih hΓΔ)
  | virtualMutLoanInner hv hforget _ _ ih =>
      intro Δ hΓΔ
      exact .virtualMutLoanInner hv
        (hforget.mono hΓΔ) (ih (hΓΔ.kill _))
  | shrLoan hv hto hforget _ _ ih =>
      intro Δ hΓΔ
      exact .shrLoan hv hto (hforget.mono hΓΔ) (ih hΓΔ)
  | shrBorrow hv =>
      intro Δ hΓΔ
      exact .shrBorrow hv
  | box hv _ _ ih =>
      intro Δ hΓΔ
      exact .box hv (ih hΓΔ)
  | botNone hv =>
      intro Δ hΓΔ
      exact .botNone hv
  | botSome hv _ _ ih =>
      intro Δ hΓΔ
      exact .botSome hv (ih hΓΔ)

private theorem hasTypeMonoStep
    (Γ : LftCtx) (Ω : Env) (v : Value) (τ : BC.Value)
    (h : HasType Γ Ω v τ)
    (below : @HasType.below
      SubtypeMonoMotive ForgettableMonoMotive HasTypeMonoMotive
      Γ Ω v τ h) :
    HasTypeMonoMotive Γ Ω v τ h := by
  cases below with
  | intro _ hto _ ih =>
      intro Δ hΓΔ
      exact .intro (ih hΓΔ) hto

theorem Subtype.mono {Γ Δ : LftCtx} {Ω : Env}
    {Λ : Finset LoanId} {v v' : Value}
    (hΓΔ : BC.Ctx.Le Γ Δ) (h : Subtype Γ Ω Λ v v') :
    Subtype Δ Ω Λ v v' := by
  exact h.brecOn subtypeMonoStep
    forgettableMonoStep hasTypeMonoStep hΓΔ

theorem Forgettable.mono {Γ Δ : LftCtx} {Ω : Env}
    {track : Option Lifetime} {v : Value}
    (hΓΔ : BC.Ctx.Le Γ Δ) (h : Forgettable Γ Ω track v) :
    Forgettable Δ Ω track v := by
  exact h.brecOn subtypeMonoStep
    forgettableMonoStep hasTypeMonoStep hΓΔ

theorem HasType.mono {Γ Δ : LftCtx} {Ω : Env}
    {v : Value} {τ : BC.Value}
    (hΓΔ : BC.Ctx.Le Γ Δ) (h : HasType Γ Ω v τ) :
    HasType Δ Ω v τ := by
  exact h.brecOn subtypeMonoStep
    forgettableMonoStep hasTypeMonoStep hΓΔ

def Env.MutLoansInto (Ω Ω' : Env) : Prop :=
  (∀ {π : BC.Path} {ℓ : LoanId} {α_s α : Lifetime}
      {τ_s τ_f : BC.Value},
      EnvRead Ω π (.mutLoan ℓ α_s α τ_s τ_f) →
      ∃ π', EnvRead Ω' π' (.mutLoan ℓ α_s α τ_s τ_f)) ∧
  Ω.loanSet = Ω'.loanSet

theorem Value.PartialMutBorrowLinked.mapEnv
    {Γ : LftCtx} {Ω Ω' : Env} {v : Value}
    (hmap : Ω.MutLoansInto Ω')
    (h : v.PartialMutBorrowLinked Γ Ω) :
    v.PartialMutBorrowLinked Γ Ω' := by
  intro Q ℓ β τ_p v_c hread
  obtain ⟨π_l, α_s, α, τ_s, τ_f, hloan, hle⟩ := h hread
  obtain ⟨π_l', hloan'⟩ := hmap.1 hloan
  exact ⟨π_l', α_s, α, τ_s, τ_f, hloan', hle⟩

theorem PartialHasType.mapEnv
    {Γ : LftCtx} {Ω Ω' : Env} {v : Value} {τ : BC.Value}
    (hmap : Ω.MutLoansInto Ω')
    (h : PartialHasType Γ Ω v τ) :
    PartialHasType Γ Ω' v τ :=
    ⟨h.1, Value.PartialMutBorrowLinked.mapEnv hmap h.2⟩

private def SubtypeMapEnvMotive
    (Γ : LftCtx) (Ω : Env) (Λ : Finset LoanId)
    (v v' : Value) (_ : Subtype Γ Ω Λ v v') : Prop :=
  ∀ {Ω' : Env}, Ω.MutLoansInto Ω' → Subtype Γ Ω' Λ v v'

private def ForgettableMapEnvMotive
    (Γ : LftCtx) (Ω : Env) (track : Option Lifetime)
    (v : Value) (_ : Forgettable Γ Ω track v) : Prop :=
  ∀ {Ω' : Env}, Ω.MutLoansInto Ω' → Forgettable Γ Ω' track v

private def HasTypeMapEnvMotive
    (Γ : LftCtx) (Ω : Env) (v : Value) (τ : BC.Value)
    (_ : HasType Γ Ω v τ) : Prop :=
  ∀ {Ω' : Env}, Ω.MutLoansInto Ω' → HasType Γ Ω' v τ

private theorem subtypeMapEnvStep
    (Γ : LftCtx) (Ω : Env) (Λ : Finset LoanId)
    (v v' : Value) (h : Subtype Γ Ω Λ v v')
    (below : @Subtype.below
      SubtypeMapEnvMotive ForgettableMapEnvMotive HasTypeMapEnvMotive
      Γ Ω Λ v v' h) :
    SubtypeMapEnvMotive Γ Ω Λ v v' h := by
  cases below with
  | refl hv =>
      intro Ω' hmap
      exact .refl hv
  | mutBorrow hv hv' hloan hle hc _ _ ih =>
      intro Ω' hmap
      obtain ⟨π', hloan'⟩ := hmap.1 hloan
      exact .mutBorrow hv hv' hloan' hle hc (ih hmap)
  | shrBorrow hv hv' hle hs =>
      intro Ω' hmap
      exact .shrBorrow hv hv' hle hs
  | mutLoan hv hv' hle heq htarget hfuture =>
      intro Ω' hmap
      exact .mutLoan hv hv' hle heq htarget hfuture
  | virtualMutLoan hv hv' hle heq htarget hshared hfuture
      _ _ _ ihSub _ ihTy =>
      intro Ω' hmap
      exact .virtualMutLoan hv hv' hle heq htarget hshared hfuture
        (ihSub hmap) (ihTy hmap)
  | shrLoan hv hv' hle _ _ ih =>
      intro Ω' hmap
      exact .shrLoan hv hv' hle (ih hmap)
  | box hv hv' _ _ ih =>
      intro Ω' hmap
      exact .box hv hv' (ih hmap)
  | pair hv hv' _ _ _ ih₀ _ ih₁ =>
      intro Ω' hmap
      exact .pair hv hv' (ih₀ hmap) (ih₁ hmap)
  | bot hv hv' _ _ hto hp hc _ ihSub _ ihForget =>
      intro Ω' hmap
      exact .bot hv hv' (ihSub hmap) (ihForget hmap) hto hp hc
  | botBotEmpty hv hv' hc =>
      intro Ω' hmap
      exact .botBotEmpty hv hv' hc
  | botBotSameValue hv hv' hc hto hcompat =>
      intro Ω' hmap
      exact .botBotSameValue hv hv' hc hto hcompat
  | botBotValue hv hv' hc _ _ hto hp hcompat
      _ ihSub _ ihForget =>
      intro Ω' hmap
      exact .botBotValue hv hv' hc (ihSub hmap)
        (ihForget hmap) hto hp hcompat
  | mutLoanRight hv hv' hle hreg hshared =>
      intro Ω' hmap
      refine .mutLoanRight hv hv' hle hreg hshared ?_ ?_ ?_
      · solve_by_elim [hmap]
      · solve_by_elim [hmap]
      · solve_by_elim [hmap]
  | shrLoanRight hv hv' hfresh _ _ ih =>
      intro Ω' hmap
      exact .shrLoanRight hv hv' hfresh (ih hmap)

private theorem forgettableMapEnvStep
    (Γ : LftCtx) (Ω : Env) (track : Option Lifetime)
    (v : Value) (h : Forgettable Γ Ω track v)
    (below : @Forgettable.below
      SubtypeMapEnvMotive ForgettableMapEnvMotive HasTypeMapEnvMotive
      Γ Ω track v h) :
    ForgettableMapEnvMotive Γ Ω track v h := by
  cases below with
  | lit hv =>
      intro Ω' hmap
      exact .lit hv
  | pair hv _ _ _ ih₀ _ ih₁ =>
      intro Ω' hmap
      exact .pair hv (ih₀ hmap) (ih₁ hmap)
  | mutLoan hv hforget =>
      intro Ω' hmap
      exact .mutLoan hv hforget
  | mutBorrow hv hloan hpartial _ _ ihForget =>
      intro Ω' hmap
      obtain ⟨π', hloan'⟩ := hmap.1 hloan
      exact .mutBorrow hv hloan'
        (hpartial.mapEnv hmap) (ihForget hmap)
  | virtualMutLoanOuter hv hforget _ _ ih =>
      intro Ω' hmap
      exact .virtualMutLoanOuter hv hforget (ih hmap)
  | virtualMutLoanInner hv hforget _ _ ih =>
      intro Ω' hmap
      exact .virtualMutLoanInner hv hforget (ih hmap)
  | shrLoan hv hto hforget _ _ ih =>
      intro Ω' hmap
      exact .shrLoan hv hto hforget (ih hmap)
  | shrBorrow hv =>
      intro Ω' hmap
      exact .shrBorrow hv
  | box hv _ _ ih =>
      intro Ω' hmap
      exact .box hv (ih hmap)
  | botNone hv =>
      intro Ω' hmap
      exact .botNone hv
  | botSome hv _ _ ih =>
      intro Ω' hmap
      exact .botSome hv (ih hmap)

private theorem hasTypeMapEnvStep
    (Γ : LftCtx) (Ω : Env) (v : Value) (τ : BC.Value)
    (h : HasType Γ Ω v τ)
    (below : @HasType.below
      SubtypeMapEnvMotive ForgettableMapEnvMotive HasTypeMapEnvMotive
      Γ Ω v τ h) :
    HasTypeMapEnvMotive Γ Ω v τ h := by
  cases below with
  | intro _ hto _ ih =>
      intro Ω' hmap
      have hsub := ih hmap
      rw [hmap.2] at hsub
      exact .intro hsub hto

theorem Subtype.mapEnv {Γ : LftCtx} {Ω Ω' : Env}
    {Λ : Finset LoanId} {v v' : Value}
    (hmap : Ω.MutLoansInto Ω') (h : Subtype Γ Ω Λ v v') :
    Subtype Γ Ω' Λ v v' := by
  exact h.brecOn subtypeMapEnvStep
    forgettableMapEnvStep hasTypeMapEnvStep hmap

theorem Forgettable.mapEnv {Γ : LftCtx} {Ω Ω' : Env}
    {track : Option Lifetime} {v : Value}
    (hmap : Ω.MutLoansInto Ω') (h : Forgettable Γ Ω track v) :
    Forgettable Γ Ω' track v := by
  exact h.brecOn subtypeMapEnvStep
    forgettableMapEnvStep hasTypeMapEnvStep hmap

theorem HasType.mapEnv {Γ : LftCtx} {Ω Ω' : Env}
    {v : Value} {τ : BC.Value}
    (hmap : Ω.MutLoansInto Ω') (h : HasType Γ Ω v τ) :
    HasType Γ Ω' v τ := by
  exact h.brecOn subtypeMapEnvStep
    forgettableMapEnvStep hasTypeMapEnvStep hmap

theorem Subtype.brecOnly
    {motive :
      (Γ : LftCtx) → (Ω : Env) → (Λ : Finset LoanId) →
      (v v' : Value) → Subtype Γ Ω Λ v v' → Prop}
    {Γ : LftCtx} {Ω : Env} {Λ : Finset LoanId}
    {v v' : Value} (h : Subtype Γ Ω Λ v v')
    (step : ∀ (Γ : LftCtx) (Ω : Env) (Λ : Finset LoanId)
      (v v' : Value) (h : Subtype Γ Ω Λ v v'),
      @Subtype.below motive
        (fun _ _ _ _ _ => True)
        (fun _ _ _ _ _ => True)
        Γ Ω Λ v v' h →
      motive Γ Ω Λ v v' h) :
    motive Γ Ω Λ v v' h :=
  h.brecOn step
    (fun _ _ _ _ _ _ => True.intro)
    (fun _ _ _ _ _ _ => True.intro)

/-- Almost-equal shared subtyping preserves compatibility. -/
theorem EqSharedSubtype.toCompat {Γ : LftCtx} {v₀ v₁ : BC.Value}
    (h : EqSharedSubtype Γ v₀ v₁) : BC.Compat v₀ v₁ := by
  induction h with
  | refl heq => subst heq; exact BC.Compat.refl
  | mutBorrow he0 he1 _ ih => exact BC.Compat.mutBorrow he0 he1 ih
  | mutLoan he0 he1 _ ih =>
      exact BC.Compat.trans (BC.Compat.mutLoan he0 ih)
        (BC.Compat.symm (BC.Compat.mutLoan he1 BC.Compat.refl))
  | shrLoan he0 he1 _ _ ih =>
      exact BC.Compat.trans (BC.Compat.shrLoan he0 ih)
        (BC.Compat.symm (BC.Compat.shrLoan he1 BC.Compat.refl))
  | shrLoanRight he0 he1 _ ih =>
      subst he0; subst he1
      exact BC.Compat.symm (BC.Compat.shrLoan rfl (BC.Compat.symm ih))
  | box he0 he1 _ ih => exact BC.Compat.box he0 he1 ih
  | pair he0 he1 _ _ ih₁ ih₂ => exact BC.Compat.pair he0 he1 ih₁ ih₂
  | bot he0 he1 _ ih =>
      exact BC.Compat.trans (BC.Compat.bot he0 ih)
        (BC.Compat.symm (BC.Compat.bot he1 BC.Compat.refl))

/-- Almost-equal shared subtyping implies regular subtyping in the forward direction. -/
theorem EqSharedSubtype.toSubtype {Γ : LftCtx} {v₀ v₁ : BC.Value}
    (h : EqSharedSubtype Γ v₀ v₁) : BC.Subtype Γ v₀ v₁ := by
  induction h with
  | refl heq => exact .refl heq
  | mutBorrow he0 he1 _ ih =>
      exact .mutBorrow he0 he1 (BC.LftLe.refl rfl) (.refl rfl) ih
  | mutLoan he0 he1 _ ih =>
      exact .mutLoan he0 he1 (BC.LftLe.refl rfl)
        (ih.mono (BC.Ctx.Le.kill_self Γ _))
  | shrLoan he0 he1 hle _ ih => exact .shrLoan he0 he1 hle ih
  | shrLoanRight he0 he1 _ ih => exact .shrLoanRight he0 he1 ih
  | box he0 he1 _ ih => exact .box he0 he1 ih
  | pair he0 he1 _ _ ih₁ ih₂ => exact .pair he0 he1 ih₁ ih₂
  | bot he0 he1 hinner _ =>
      subst he0; subst he1
      exact .bot rfl rfl (.bot rfl)
        (BC.Compat.symm (BC.Compat.bot rfl hinner.toCompat))

/-- Almost-equal shared subtyping implies shared subtyping in the reverse direction. -/
theorem EqSharedSubtype.toSharedSubtypeRev {Γ : LftCtx} {v₀ v₁ : BC.Value}
    (h : EqSharedSubtype Γ v₀ v₁) : BC.SharedSubtype Γ v₁ v₀ := by
  induction h with
  | refl heq => exact .refl heq.symm
  | mutBorrow he0 he1 _ ih =>
      exact .mutBorrow he1 he0 (BC.LftLe.refl rfl) BC.Compat.refl ih
  | mutLoan he0 he1 _ ih =>
      exact .mutLoan he1 he0 (BC.LftLe.refl rfl)
        (ih.mono (BC.Ctx.Le.kill_self Γ _))
  | shrLoan he0 he1 hle _ ih => exact .shrLoan he1 he0 hle ih
  | shrLoanRight he0 he1 _ ih => exact .shrLoanLeft he1 he0 ih
  | box he0 he1 _ ih => exact .box he1 he0 ih
  | pair he0 he1 _ _ ih₁ ih₂ => exact .pair he1 he0 ih₁ ih₂
  | bot he0 he1 hinner _ =>
      subst he0; subst he1
      exact .bot rfl rfl (BC.Compat.bot rfl (BC.Compat.symm hinner.toCompat))

/-- Almost-equal shared subtyping is transitive. -/
theorem EqSharedSubtype.trans {Γ : LftCtx} {v₀ v₁ v₂ : BC.Value}
    (h₀ : EqSharedSubtype Γ v₀ v₁) (h₁ : EqSharedSubtype Γ v₁ v₂) :
    EqSharedSubtype Γ v₀ v₂ := by
  induction h₁ generalizing v₀ with
  | refl he => subst he; exact h₀
  | mutBorrow he0 he1 hcur ih =>
      subst he0; subst he1
      cases h₀ with
      | mutBorrow _ he1 hprev =>
          injection he1
          subst_vars
          exact .mutBorrow rfl rfl (ih hprev)
      | refl he => subst he; exact .mutBorrow rfl rfl hcur
      | _ => simp_all
  | mutLoan he0 he1 hinner ih =>
      subst he0; subst he1
      cases h₀ with
      | mutLoan _ he1 hprev =>
          injection he1
          subst_vars
          exact .mutLoan rfl rfl (ih hprev)
      | refl he => subst he; exact .mutLoan rfl rfl hinner
      | _ => simp_all
  | shrLoan he0 he1 hle hinner ih =>
      subst he0; subst he1
      cases h₀ with
      | shrLoan _ he1 hle' hprev =>
          injection he1
          subst_vars
          exact .shrLoan rfl rfl (BC.LftLe.trans hle' hle) (ih hprev)
      | shrLoanRight _ he1 hprev =>
          injection he1
          subst_vars
          exact .shrLoanRight rfl rfl (ih hprev)
      | refl he => subst he; exact .shrLoan rfl rfl hle hinner
      | _ => simp_all
  | shrLoanRight he0 he1 hinner ih =>
      subst he0; subst he1
      exact .shrLoanRight rfl rfl (ih h₀)
  | box he0 he1 hinner ih =>
      subst he0; subst he1
      cases h₀ with
      | box _ he1 hprev =>
          injection he1
          subst_vars
          exact .box rfl rfl (ih hprev)
      | refl he => subst he; exact .box rfl rfl hinner
      | _ => simp_all
  | pair he0 he1 hleft hright ih₁ ih₂ =>
      subst he0; subst he1
      cases h₀ with
      | pair _ he1 hleft' hright' =>
          injection he1
          subst_vars
          exact .pair rfl rfl (ih₁ hleft') (ih₂ hright')
      | refl he => subst he; exact .pair rfl rfl hleft hright
      | _ => simp_all
  | bot he0 he1 hinner ih =>
      subst he0; subst he1
      cases h₀ with
      | bot _ he1 hprev =>
          injection he1
          subst_vars
          exact .bot rfl rfl (ih hprev)
      | refl he => subst he; exact .bot rfl rfl hinner
      | _ => simp_all

/-- A regular subtype step factors through an almost-equal evolution of its
exposed shared loans, followed by both regular and shared subtyping. -/
theorem factorSharedSubtype {Γ : LftCtx} {τ τ' : BC.Value}
    (hclosed : ∀ α β, BC.LftLive Γ α → BC.LftLe Γ α β →
      BC.LftLive Γ β)
    (h : BC.Subtype Γ τ τ') :
    ∃ τ_s,
      EqSharedSubtype Γ τ τ_s ∧
      BC.Subtype Γ τ_s τ' ∧
      BC.SharedSubtype Γ τ_s τ' ∧
      (BC.Value.AllLive Γ τ → BC.Value.AllLive Γ τ' →
        BC.Value.AllLive Γ τ_s) ∧
      (BCValueFieldsLive Γ τ → BCValueFieldsLive Γ τ_s) := by
  -- TEMPORARY BLOCKER: mutable-loan subtyping may evolve its payload using facts that
  -- exist only in `Γ.kill β`. The current conclusion requires an
  -- `EqSharedSubtype Γ` factor, which cannot expose such a killed-context
  -- payload evolution. The theorem needs a killed-context-aware factor
  -- statement (or a stronger almost-equal relation).
  sorry
/-
  have key : ∀ n, ∀ {Γ : LftCtx} {τ τ' : BC.Value},
      (∀ α β, BC.LftLive Γ α → BC.LftLe Γ α β →
        BC.LftLive Γ β) →
      BC.Subtype Γ τ τ' → sizeOf τ + sizeOf τ' < n →
      ∃ τ_s,
        EqSharedSubtype Γ τ τ_s ∧
        BC.Subtype Γ τ_s τ' ∧
        BC.SharedSubtype Γ τ_s τ' ∧
        (BC.Value.AllLive Γ τ → BC.Value.AllLive Γ τ' →
          BC.Value.AllLive Γ τ_s) ∧
        (BCValueFieldsLive Γ τ → BCValueFieldsLive Γ τ_s) := by
    intro n
    induction n with
    | zero => intro _ _ hsize; omega
    | succ n ih =>
        intro Γ τ τ' hclosed h hsize
        cases h with
        | refl he =>
            subst he
            exact ⟨_, .refl rfl, .refl rfl, .refl rfl,
              fun hal _ => hal, fun hal => hal⟩
        | mutBorrow he0 he1 hle hp hinner =>
            subst he0; subst he1
            obtain ⟨τ_c, heq, hreg, hshared, hal, hfields⟩ :=
              ih hclosed hinner (by simp_all; omega)
            exact ⟨.mutBorrow _ _ τ_c, .mutBorrow rfl rfl heq,
              .mutBorrow rfl rfl hle hp hreg,
              .mutBorrow rfl rfl hle (BC.Compat.symm hp.toCompat) hshared,
              fun hal₀ hal₁ => ⟨hal₀.1, hal₀.2.1, hal hal₀.2.2 hal₁.2.2⟩,
              fun hf => ⟨hf.1, hfields hf.2⟩⟩
        | shrBorrow he0 he1 hle hshared =>
            subst he0; subst he1
            exact ⟨_, .refl rfl, .shrBorrow rfl rfl hle hshared,
              .shrBorrow rfl rfl hle hshared, fun hal _ => hal,
              fun hf => hf⟩
        | mutLoan he0 he1 hle hinner =>
            subst he0; subst he1
            obtain ⟨τ_s, heq, hreg, hshared, hal, hfields⟩ :=
              ih hclosed hinner (by simp_all; omega)
            exact ⟨.mutLoan _ τ_s, .mutLoan rfl rfl heq,
              .mutLoan rfl rfl hle hreg,
              .mutLoan rfl rfl hle
                (hshared.mono (BC.Ctx.Le.kill_self Γ _)),
              fun hal₀ hal₁ => ⟨hal₀.1, hal hal₀.2 hal₁.2⟩,
              fun hf => hf⟩
        | shrLoan he0 he1 hle hinner =>
            subst he0; subst he1
            obtain ⟨τ_s, heq, hreg, hshared, hal, hfields⟩ :=
              ih hclosed hinner (by simp_all; omega)
            exact ⟨.shrLoan _ τ_s, .shrLoan rfl rfl hle heq,
              .shrLoan rfl rfl (BC.LftLe.refl rfl) hreg,
              .shrLoan rfl rfl (BC.LftLe.refl rfl) hshared,
              fun hal₀ hal₁ => ⟨hal₁.1, hal hal₀.2 hal₁.2⟩,
              fun hf => ⟨hclosed _ _ hf.1 hle, hfields hf.2⟩⟩
        | box he0 he1 hinner =>
            subst he0; subst he1
            obtain ⟨τ_s, heq, hreg, hshared, hal, hfields⟩ :=
              ih hclosed hinner (by simp_all; omega)
            exact ⟨.box τ_s, .box rfl rfl heq, .box rfl rfl hreg,
              .box rfl rfl hshared, fun hal₀ hal₁ => hal hal₀ hal₁,
              hfields⟩
        | pair he0 he1 hinner₁ hinner₂ =>
            subst he0; subst he1
            obtain ⟨τ_s₁, heq₁, hreg₁, hshared₁, hal₁, hf₁⟩ :=
              ih hclosed hinner₁ (by simp_all; omega)
            obtain ⟨τ_s₂, heq₂, hreg₂, hshared₂, hal₂, hf₂⟩ :=
              ih hclosed hinner₂ (by simp_all; omega)
            exact ⟨.pair τ_s₁ τ_s₂, .pair rfl rfl heq₁ heq₂,
              .pair rfl rfl hreg₁ hreg₂,
              .pair rfl rfl hshared₁ hshared₂,
              fun hal₀ hal' =>
                ⟨hal₁ hal₀.1 hal'.1, hal₂ hal₀.2 hal'.2⟩,
              fun hf => ⟨hf₁ hf.1, hf₂ hf.2⟩⟩
        | bot he0 he1 hforget hcompat =>
            subst he0; subst he1
            exact ⟨_, .refl rfl, .bot rfl rfl hforget hcompat,
              .bot rfl rfl (BC.Compat.symm hcompat), fun hal _ => hal,
              fun hf => hf⟩
        | mutLoanDeadLeft he0 he1 hdead hinner =>
            subst he0; subst he1
            obtain ⟨τ_s, heq, hreg, hshared, hal, hfields⟩ :=
              ih hclosed hinner (by simp_all; omega)
            exact ⟨.mutLoan _ τ_s, .mutLoan rfl rfl heq,
              .mutLoanDeadLeft rfl rfl hdead hreg,
              .mutLoanDeadLeft rfl rfl hdead hshared,
              fun hal₀ hal₁ => ⟨hal₀.1, hal hal₀.2 hal₁⟩,
              fun hf => (lftDead_not_live_of_closed hclosed hdead
                (by simpa [BCValueFieldsLive] using hf)).elim⟩
        | shrLoanDeadLeft he0 he1 hdead hinner =>
            subst he0; subst he1
            obtain ⟨τ_s, heq, hreg, hshared, hal, hfields⟩ :=
              ih hclosed hinner (by simp_all; omega)
            exact ⟨.shrLoan _ τ_s,
              .shrLoan rfl rfl (BC.LftLe.refl rfl) heq,
              .shrLoanDeadLeft rfl rfl hdead hreg,
              .shrLoanLeft rfl rfl hshared,
              fun hal₀ hal₁ => ⟨hal₀.1, hal hal₀.2 hal₁⟩,
              fun hf => (lftDead_not_live_of_closed hclosed hdead hf.1).elim⟩
        | mutLoanRight he0 he1 hinner =>
            subst he0; subst he1
            obtain ⟨τ_s, heq, hreg, hshared, hal, hfields⟩ :=
              ih hclosed hinner (by simp_all; omega)
            exact ⟨τ_s, heq, .mutLoanRight rfl rfl hreg,
              .mutLoanRight rfl rfl
                (hshared.mono (BC.Ctx.Le.kill_self Γ _)),
              fun hal₀ hal₁ => hal hal₀ hal₁.2, hfields⟩
        | @shrLoanRight _ _ _ α τ τ' he0 he1 hinner =>
            subst he0; subst he1
            obtain ⟨τ_s, heq, hreg, hshared, hal, hfields⟩ :=
              ih hclosed hinner (by simp_all; omega)
            by_cases hlive : BC.LftLive Γ α
            · exact ⟨.shrLoan α τ_s, .shrLoanRight rfl rfl heq,
                .shrLoan rfl rfl (BC.LftLe.refl rfl) hreg,
                .shrLoan rfl rfl (BC.LftLe.refl rfl) hshared,
                fun hal₀ hal₁ => ⟨hal₁.1, hal hal₀ hal₁.2⟩,
                fun hf => ⟨hlive, hfields hf⟩⟩
            · exact ⟨τ_s, heq, .shrLoanRight rfl rfl hreg,
                .shrLoanDeadRight rfl rfl (BC.LftDead.mem hlive) hshared,
                fun hal₀ hal₁ => (hlive hal₁.1).elim, hfields⟩
        | mutBorrowDeadRight he1 hdead hforget hc =>
            subst he1
            exact ⟨τ, .refl rfl,
              .mutBorrowDeadRight rfl hdead hforget hc,
              .mutBorrowDeadRight rfl hdead hc,
              fun hal _ => hal, fun hf => hf⟩
        | shrBorrowDeadRight he1 hdead hforget hc =>
            subst he1
            exact ⟨τ, .refl rfl,
              .shrBorrowDeadRight rfl hdead hforget hc,
              .shrBorrowDeadRight rfl hdead hc,
              fun hal _ => hal, fun hf => hf⟩
  exact key (sizeOf τ + sizeOf τ' + 1) hclosed h
    (Nat.lt_succ_self _)
-/

/-- Retarget a mutable loan's stored shared observation together with an
evolution of its future type. -/
theorem retargetSharedFuture {Γ : LftCtx}
    {τ_s τ_f τ'_f : BC.Value}
    (hclosed : ∀ α β, BC.LftLive Γ α → BC.LftLe Γ α β →
      BC.LftLive Γ β)
    (hfuture : BC.Subtype Γ τ_f τ'_f)
    (hreg : BC.Subtype Γ τ_s τ_f)
    (_hshared : BC.SharedSubtype Γ τ_s τ_f) :
    ∃ τ'_s,
      EqSharedSubtype Γ τ_s τ'_s ∧
      BC.Subtype Γ τ'_s τ'_f ∧
      BC.SharedSubtype Γ τ'_s τ'_f ∧
      (BC.Value.AllLive Γ τ_s → BC.Value.AllLive Γ τ'_f →
        BC.Value.AllLive Γ τ'_s) ∧
      (BCValueFieldsLive Γ τ_s → BCValueFieldsLive Γ τ'_s) := by
  exact factorSharedSubtype hclosed (BC.Subtype.trans hreg hfuture)

/-- Value subtyping never removes a concrete loan identifier. -/
theorem Subtype.loans_subset {Γ : LftCtx} {Ω : Env}
    {Λ : Finset LoanId} {v v' : Value}
    (h : Subtype Γ Ω Λ v v') : v.loanSet ⊆ v'.loanSet := by
  apply h.brecOnly
  intro Γ Ω Λ v v' h below
  cases below with
  | refl h => subst h; exact Finset.Subset.rfl
  | mutBorrow hv hv' _ _ _ _ _ ih =>
      subst hv; subst hv'
      simpa [Value.loanSet, Value.loans] using Finset.insert_subset_insert _ ih
  | shrBorrow hv hv' _ _ =>
      subst hv; subst hv'
      simp [Value.loanSet, Value.loans]
  | mutLoan hv hv' _ _ _ _ =>
      subst hv; subst hv'
      simp [Value.loanSet, Value.loans]
  | virtualMutLoan hv hv' _ _ _ _ _ _ _ _ ih _ _ =>
      subst hv; subst hv'
      simpa [Value.loanSet, Value.loans] using ih
  | shrLoan hv hv' _ _ _ ih =>
      subst hv; subst hv'
      simpa [Value.loanSet, Value.loans] using Finset.insert_subset_insert _ ih
  | box hv hv' _ _ ih =>
      subst hv; subst hv'
      simpa [Value.loanSet, Value.loans] using ih
  | pair hv hv' _ _ _ ih₁ _ ih₂ =>
      subst hv; subst hv'
      intro ℓ hℓ
      simp only [Value.loanSet, Value.loans, List.mem_toFinset, List.mem_append] at hℓ ⊢
      rcases hℓ with hℓ | hℓ
      · exact Or.inl (List.mem_toFinset.mp (ih₁ (List.mem_toFinset.mpr hℓ)))
      · exact Or.inr (List.mem_toFinset.mp (ih₂ (List.mem_toFinset.mpr hℓ)))
  | bot hv hv' _ _ _ _ _ _ ih _ _ =>
      subst hv; subst hv'
      simpa [Value.loanSet, Value.loans] using ih
  | botBotEmpty hv hv' _ =>
      subst hv; subst hv'
      simp [Value.loanSet, Value.loans]
  | botBotSameValue hv hv' _ _ _ =>
      subst hv; subst hv'
      simp [Value.loanSet, Value.loans]
  | botBotValue hv hv' _ _ _ _ _ _ _ ih _ _ =>
      subst hv; subst hv'
      simpa [Value.loanSet, Value.loans] using ih
  | mutLoanRight hv hv' =>
      subst hv; subst hv'
      simpa [Value.loanSet, Value.loans] using
        (by assumption : _ ⊆ _)
  | shrLoanRight hv hv' _ _ _ ih =>
      subst hv; subst hv'
      simp only [Value.loanSet, Value.loans, List.toFinset_cons]
      exact Finset.Subset.trans ih (Finset.subset_insert _ _)

/-
private def SubtypeToBCPartialMotive
    (Γ : LftCtx) (_Ω : Env) (_Λ : Finset LoanId)
    (v v' : Value) (_ : Subtype Γ _Ω _Λ v v') : Prop :=
  BC.PartialSubtype Γ v.toBC v'.toBC

private def ForgettableToBCPartialMotive
    (Γ : LftCtx) (_Ω : Env) (track : Option Lifetime)
    (v : Value) (_ : Forgettable Γ _Ω track v) : Prop :=
  BC.PartialForgettable Γ track v.toBC

private def HasTypeToBCPartialMotive
    (Γ : LftCtx) (_Ω : Env) (v : Value) (τ : BC.Value)
    (_ : HasType Γ _Ω v τ) : Prop :=
  BC.PartialSubtype Γ v.toBC τ

private theorem subtypeToBCPartialStep
    (Γ : LftCtx) (Ω : Env) (Λ : Finset LoanId)
    (v v' : Value) (h : Subtype Γ Ω Λ v v')
    (below : @Subtype.below
      SubtypeToBCPartialMotive ForgettableToBCPartialMotive
      HasTypeToBCPartialMotive Γ Ω Λ v v' h) :
    SubtypeToBCPartialMotive Γ Ω Λ v v' h := by
  cases below with
  | refl he =>
      subst he
      exact .refl rfl
  | mutBorrow hv hv' hloan hle hc _ _ ih =>
      subst hv
      subst hv'
      exact .mutBorrow rfl rfl hle
        (BC.Compat.symm hc.toCompat) ih
  | shrBorrow hv hv' hle hs =>
      subst hv
      subst hv'
      exact .shrBorrow rfl rfl hle hs
  | mutLoan hv hv' hle heq htarget hfuture =>
      subst hv
      subst hv'
      exact .mutLoan rfl rfl hle hfuture.toPartial
  | virtualMutLoan hv hv' hle heq htarget hshared hfuture
      _ hty _ ih _ _ =>
      subst hv
      subst hv'
      exact .mutLoan rfl rfl hle hfuture.toPartial
  | shrLoan hv hv' hle _ _ ih =>
      subst hv
      subst hv'
      exact .shrLoan rfl rfl hle ih
  | box hv hv' _ _ ih =>
      subst hv
      subst hv'
      exact .box rfl rfl ih
  | pair hv hv' _ _ _ ih₀ _ ih₁ =>
      subst hv
      subst hv'
      exact .pair rfl rfl ih₀ ih₁
  | bot hv hv' _ hforget hto hp hc _ ih _ _ =>
      subst hv
      subst hv'
      rw [← hto.toBC_eq] at hc
      exact .bot rfl rfl
        (BC.Compat.symm (BC.Compat.trans ih.toCompat hc))
  | botBotEmpty hv hv' hc =>
      subst hv
      subst hv'
      exact .bot rfl rfl
        (BC.Compat.symm (BC.Compat.bot rfl hc))
  | botBotSameValue hv hv' hc hto hcompat =>
      subst hv
      subst hv'
      exact .bot rfl rfl
        (BC.Compat.symm (BC.Compat.bot rfl hc))
  | botBotValue hv hv' hc _ hforget hto hp hcompat
      _ ih _ _ =>
      subst hv
      subst hv'
      exact .bot rfl rfl
        (BC.Compat.symm (BC.Compat.bot rfl hc))
  | mutLoanRight hv hv' hle hreg hshared =>
      subst hv
      subst hv'
      exact .mutLoanRight rfl rfl
        (BC.PartialSubtype.trans
          (by assumption) (by assumption))
        (by assumption)
  | shrLoanRight hv hv' hfresh _ _ ih =>
      subst hv
      subst hv'
      exact .shrLoanRight rfl rfl ih

private theorem forgettableToBCPartialStep
    (Γ : LftCtx) (Ω : Env) (track : Option Lifetime)
    (v : Value) (h : Forgettable Γ Ω track v)
    (below : @Forgettable.below
      SubtypeToBCPartialMotive ForgettableToBCPartialMotive
      HasTypeToBCPartialMotive Γ Ω track v h) :
    ForgettableToBCPartialMotive Γ Ω track v h := by
  cases below with
  | lit hv =>
      subst hv
      exact .lit rfl
  | pair hv _ _ _ ih₀ _ ih₁ =>
      subst hv
      exact .pair rfl ih₀ ih₁
  | mutLoan hv hforget =>
      subst hv
      exact hforget
  | mutBorrow hv hloan hpartial _ _ ihForget =>
      subst hv
      exact .mutBorrow rfl hpartial.1 ihForget
  | virtualMutLoanOuter hv hforget _ _ ih =>
      subst hv
      exact hforget
  | virtualMutLoanInner hv hforget _ _ ih =>
      subst hv
      exact hforget
  | shrLoan hv hto hforget _ _ ih =>
      subst hv
      simpa [hto.toBC_eq] using hforget
  | shrBorrow hv =>
      subst hv
      exact .shrBorrow rfl
  | box hv _ _ ih =>
      subst hv
      exact .box rfl ih
  | botNone hv =>
      subst hv
      exact .bot rfl
  | botSome hv _ _ ih =>
      subst hv
      exact .bot rfl

private theorem hasTypeToBCPartialStep
    (Γ : LftCtx) (Ω : Env) (v : Value) (τ : BC.Value)
    (h : HasType Γ Ω v τ)
    (below : @HasType.below
      SubtypeToBCPartialMotive ForgettableToBCPartialMotive
      HasTypeToBCPartialMotive Γ Ω v τ h) :
    HasTypeToBCPartialMotive Γ Ω v τ h := by
  cases below with
  | intro _ hto _ ih =>
      change BC.PartialSubtype Γ v.toBC τ
      change BC.PartialSubtype Γ v.toBC _ at ih
      rw [hto.toBC_eq] at ih
      exact ih
-/

private def SubtypeToBCCompatibleMotive
    (_Γ : LftCtx) (_Ω : Env) (_Λ : Finset LoanId)
    (v v' : Value) (_ : Subtype _Γ _Ω _Λ v v') : Prop :=
  BC.Compat v.toBC v'.toBC

private def ForgettableToBCCompatibleMotive
    (_Γ : LftCtx) (_Ω : Env) (_track : Option Lifetime)
    (_v : Value) (_ : Forgettable _Γ _Ω _track _v) : Prop :=
  True

private def HasTypeToBCCompatibleMotive
    (_Γ : LftCtx) (_Ω : Env) (v : Value) (τ : BC.Value)
    (_ : HasType _Γ _Ω v τ) : Prop :=
  BC.Compat v.toBC τ

private theorem subtypeToBCCompatibleStep
    (Γ : LftCtx) (Ω : Env) (Λ : Finset LoanId)
    (v v' : Value) (h : Subtype Γ Ω Λ v v')
    (below : @Subtype.below
      SubtypeToBCCompatibleMotive
      ForgettableToBCCompatibleMotive
      HasTypeToBCCompatibleMotive Γ Ω Λ v v' h) :
    SubtypeToBCCompatibleMotive Γ Ω Λ v v' h := by
  cases below with
  | refl hv =>
      subst hv
      exact .refl
  | mutBorrow hv hv' _ _ _ _ _ ih =>
      subst hv
      subst hv'
      exact .mutBorrow rfl rfl ih
  | shrBorrow hv hv' _ hshared =>
      subst hv
      subst hv'
      exact .shrBorrow rfl rfl hshared.toCompat
  | mutLoan hv hv' _ _ _ hfuture =>
      subst hv
      subst hv'
      exact .mutLoan rfl
        (BC.Compat.symm
          (.mutLoan rfl (BC.Compat.symm hfuture.toCompat)))
  | virtualMutLoan hv hv' _ _ _ _ hfuture =>
      subst hv
      subst hv'
      exact .mutLoan rfl
        (BC.Compat.symm
          (.mutLoan rfl (BC.Compat.symm hfuture.toCompat)))
  | shrLoan hv hv' _ _ _ ih =>
      subst hv
      subst hv'
      exact .shrLoan rfl
        (BC.Compat.symm (.shrLoan rfl (BC.Compat.symm ih)))
  | box hv hv' _ _ ih =>
      subst hv
      subst hv'
      exact .box rfl rfl ih
  | pair hv hv' _ _ _ ih₀ _ ih₁ =>
      subst hv
      subst hv'
      exact .pair rfl rfl ih₀ ih₁
  | bot hv hv' _ _ hto _ hcompat _ ih _ _ =>
      subst hv
      subst hv'
      rw [← hto.toBC_eq] at hcompat
      exact BC.Compat.symm
        (.bot rfl (BC.Compat.symm (BC.Compat.trans ih hcompat)))
  | botBotEmpty hv hv' hcompat =>
      subst hv
      subst hv'
      exact .bot rfl
        (BC.Compat.symm (.bot rfl (BC.Compat.symm hcompat)))
  | botBotSameValue hv hv' hcompat _ _ =>
      subst hv
      subst hv'
      exact .bot rfl
        (BC.Compat.symm (.bot rfl (BC.Compat.symm hcompat)))
  | botBotValue hv hv' hcompat =>
      subst hv
      subst hv'
      exact .bot rfl
        (BC.Compat.symm (.bot rfl (BC.Compat.symm hcompat)))
  | mutLoanRight hv hv' =>
      subst hv
      subst hv'
      exact BC.Compat.symm
        (.mutLoan rfl
          (BC.Compat.symm
            (BC.Compat.trans (by assumption) (by assumption))))
  | shrLoanRight hv hv' _ _ _ ih =>
      subst hv
      subst hv'
      exact BC.Compat.symm
        (.shrLoan rfl (BC.Compat.symm ih))

private theorem forgettableToBCCompatibleStep
    (Γ : LftCtx) (Ω : Env) (track : Option Lifetime)
    (v : Value) (h : Forgettable Γ Ω track v)
    (_ : @Forgettable.below
      SubtypeToBCCompatibleMotive
      ForgettableToBCCompatibleMotive
      HasTypeToBCCompatibleMotive Γ Ω track v h) :
    ForgettableToBCCompatibleMotive Γ Ω track v h :=
  True.intro

private theorem hasTypeToBCCompatibleStep
    (Γ : LftCtx) (Ω : Env) (v : Value) (τ : BC.Value)
    (h : HasType Γ Ω v τ)
    (below : @HasType.below
      SubtypeToBCCompatibleMotive
      ForgettableToBCCompatibleMotive
      HasTypeToBCCompatibleMotive Γ Ω v τ h) :
    HasTypeToBCCompatibleMotive Γ Ω v τ h := by
  cases below with
  | intro _ hto _ ih =>
      change BC.Compat v.toBC τ
      change BC.Compat v.toBC _ at ih
      simpa only [hto.toBC_eq] using ih

/-- Explicit LLBC^α value subtyping preserves the BC memory-layout shape. -/
theorem Subtype.toBCCompatible {Γ : LftCtx} {Ω : Env}
    {Λ : Finset LoanId} {v v' : Value}
    (h : Subtype Γ Ω Λ v v') :
    BC.Compat v.toBC v'.toBC := by
  change SubtypeToBCCompatibleMotive Γ Ω Λ v v' h
  exact h.brecOn subtypeToBCCompatibleStep
    forgettableToBCCompatibleStep hasTypeToBCCompatibleStep

/-- LLBC^α typing preserves the BC memory-layout shape. -/
theorem HasType.toBCCompatible {Γ : LftCtx} {Ω : Env}
    {v : Value} {τ : BC.Value}
    (h : HasType Γ Ω v τ) :
    BC.Compat v.toBC τ := by
  cases h with
  | intro hsub hto =>
      simpa only [hto.toBC_eq] using hsub.toBCCompatible

inductive RetargetFutureTyped
    (Γ : LftCtx) (Ω : Env) (v : Value) (τ : BC.Value) : Prop where
  | hasType :
      HasType Γ Ω v τ →
      RetargetFutureTyped Γ Ω v τ
  | partialSubtypeVT :
      PartialSubtypeVT Γ Ω v τ →
      RetargetFutureTyped Γ Ω v τ

theorem RetargetFutureTyped.mono {Γ Δ : LftCtx}
    {Ω : Env} {v : Value} {τ : BC.Value}
    (hΓΔ : BC.Ctx.Le Γ Δ)
    (h : RetargetFutureTyped Γ Ω v τ) :
    RetargetFutureTyped Δ Ω v τ := by
  cases h with
  | hasType hty => exact .hasType (hty.mono hΓΔ)
  | partialSubtypeVT hty =>
      exact .partialSubtypeVT (hty.mono hΓΔ)

/-- Reducing the set of already-used loan identifiers preserves a derivation. -/
theorem Subtype.anti {Γ : LftCtx} {Ω : Env}
    {Λ Λ' : Finset LoanId} {v v' : Value}
    (h : Subtype Γ Ω Λ' v v') (hΛ : Λ ⊆ Λ') :
    Subtype Γ Ω Λ v v' := by
  revert Λ
  apply h.brecOnly
  intro Γ Ω Λ' v v' h below Λ hΛ
  cases below with
  | refl hv => exact Subtype.refl hv
  | mutBorrow hv hv' hloan hle hc _ _ ih =>
      exact Subtype.mutBorrow hv hv' hloan hle hc (ih hΛ)
  | shrBorrow hv hv' hle hs =>
      exact Subtype.shrBorrow hv hv' hle hs
  | mutLoan hv hv' hle heq htarget hfuture =>
      exact Subtype.mutLoan hv hv' hle heq htarget hfuture
  | virtualMutLoan hv hv' hle heq htarget hshared hfuture
      _ hty _ ih _ _ =>
      exact Subtype.virtualMutLoan hv hv' hle heq htarget hshared
        hfuture (ih hΛ) hty
  | shrLoan hv hv' hle _ _ ih =>
      exact Subtype.shrLoan hv hv' hle (ih hΛ)
  | box hv hv' _ _ ih =>
      exact Subtype.box hv hv' (ih hΛ)
  | pair hv hv' _ _ _ ih₁ _ ih₂ =>
      exact Subtype.pair hv hv' (ih₁ hΛ)
        (ih₂ (Finset.union_subset_union hΛ Finset.Subset.rfl))
  | bot hv hv' _ hforget hto hp hc _ ih _ _ =>
      exact Subtype.bot hv hv' (ih hΛ) hforget hto hp hc
  | botBotEmpty hv hv' hc =>
      exact Subtype.botBotEmpty hv hv' hc
  | botBotSameValue hv hv' hc hto hcompat =>
      exact Subtype.botBotSameValue hv hv' hc hto hcompat
  | botBotValue hv hv' hc _ hforget hto hp hcompat
      _ ih _ _ =>
      exact Subtype.botBotValue hv hv' hc (ih hΛ) hforget hto hp hcompat
  | mutLoanRight hv hv' hle hreg hshared =>
      exact Subtype.mutLoanRight hv hv' hle hreg hshared
        (by solve_by_elim [hΛ]) (by assumption) (by assumption)
  | shrLoanRight hv hv' hfresh _ _ ih =>
      exact Subtype.shrLoanRight hv hv' (fun hmem => hfresh (hΛ hmem))
        (ih (Finset.insert_subset_insert _ hΛ))

/-- A fresh identifier may be added to the used-loan set when it does not occur in the target. -/
theorem Subtype.insert_fresh {Γ : LftCtx} {Ω : Env}
    {Λ : Finset LoanId} {v v' : Value}
    (h : Subtype Γ Ω Λ v v') {ℓ : LoanId}
    (hfresh : ℓ ∉ v'.loanSet) :
    Subtype Γ Ω (insert ℓ Λ) v v' := by
  revert hfresh
  apply h.brecOnly
  intro Γ Ω Λ v v' h below hfresh
  cases below with
  | refl hv => exact Subtype.refl hv
  | mutBorrow hv hv' hloan hle hc _ _ ih =>
      subst hv'
      exact Subtype.mutBorrow hv rfl hloan hle hc (ih (by
        intro hmem
        exact hfresh (by
          simp only [Value.loanSet, Value.loans, List.toFinset_cons,
            Finset.mem_insert]
          exact Or.inr hmem)))
  | shrBorrow hv hv' hle hs =>
      exact Subtype.shrBorrow hv hv' hle hs
  | mutLoan hv hv' hle heq htarget hfuture =>
      exact Subtype.mutLoan hv hv' hle heq htarget hfuture
  | virtualMutLoan hv hv' hle heq htarget hshared hfuture
      _ hty _ ih _ _ =>
      subst hv'
      exact Subtype.virtualMutLoan hv rfl hle heq htarget hshared
        hfuture (ih (by simpa [Value.loanSet, Value.loans] using hfresh)) hty
  | shrLoan hv hv' hle _ _ ih =>
      subst hv'
      exact Subtype.shrLoan hv rfl hle (ih (by
        intro hmem
        exact hfresh (by
          simp only [Value.loanSet, Value.loans, List.toFinset_cons,
            Finset.mem_insert]
          exact Or.inr hmem)))
  | box hv hv' _ _ ih =>
      subst hv'
      exact Subtype.box hv rfl (ih hfresh)
  | pair hv hv' _ _ _ ih₁ _ ih₂ =>
      subst hv'
      refine Subtype.pair hv rfl (ih₁ (by
        intro hmem
        exact hfresh (by
          simp only [Value.loanSet, Value.loans, List.mem_toFinset,
            List.mem_append] at hmem ⊢
          exact Or.inl hmem))) ?_
      convert ih₂ (by
        intro hmem
        exact hfresh (by
          simp only [Value.loanSet, Value.loans, List.mem_toFinset,
            List.mem_append] at hmem ⊢
          exact Or.inr hmem)) using 1
      ext x
      simp [or_assoc]
  | bot hv hv' _ hforget hto hp hc _ ih _ _ =>
      subst hv'
      exact Subtype.bot hv rfl (ih hfresh) hforget hto hp hc
  | botBotEmpty hv hv' hc =>
      exact Subtype.botBotEmpty hv hv' hc
  | botBotSameValue hv hv' hc hto hcompat =>
      exact Subtype.botBotSameValue hv hv' hc hto hcompat
  | botBotValue hv hv' hc _ hforget hto hp hcompat
      _ ih _ _ =>
      subst hv'
      exact Subtype.botBotValue hv rfl hc (ih hfresh)
        hforget hto hp hcompat
  | mutLoanRight hv hv' hle hreg hshared =>
      subst hv'
      exact Subtype.mutLoanRight hv rfl hle hreg hshared
        (by solve_by_elim [hfresh]) (by assumption) (by assumption)
  | shrLoanRight hv hv' hk _ _ ih =>
      subst hv'
      refine Subtype.shrLoanRight hv rfl ?_ ?_
      · intro hmem
        simp only [Finset.mem_insert] at hmem
        rcases hmem with heq | hmem
        · subst heq
          exact hfresh (by simp [Value.loanSet, Value.loans])
        · exact hk hmem
      · simpa [Finset.insert_comm] using ih (by
          intro hmem
          exact hfresh (by
            simp only [Value.loanSet, Value.loans, List.toFinset_cons,
              Finset.mem_insert]
            exact Or.inr hmem))

/-- Any loan newly appearing in the target is fresh for the input loan set. -/
theorem Subtype.newLoan_fresh {Γ : LftCtx} {Ω : Env}
    {Λ : Finset LoanId} {v v' : Value}
    (h : Subtype Γ Ω Λ v v') {ℓ : LoanId}
    (htarget : ℓ ∈ v'.loanSet) (hsource : ℓ ∉ v.loanSet) : ℓ ∉ Λ := by
  revert htarget hsource
  apply h.brecOnly
  intro Γ Ω Λ v v' h below htarget hsource
  cases below with
  | refl hv => subst hv; exact absurd htarget hsource
  | mutBorrow hv hv' _ _ _ _ _ ih =>
      subst hv; subst hv'
      simp only [Value.loanSet_mutBorrow, Finset.mem_insert] at htarget hsource
      rcases htarget with rfl | htarget
      · exact absurd (Or.inl rfl) hsource
      · exact ih htarget (fun hmem => hsource (Or.inr hmem))
  | shrBorrow hv hv' _ _ =>
      subst hv; subst hv'
      exact absurd htarget hsource
  | mutLoan hv hv' _ _ _ _ =>
      subst hv; subst hv'
      exact absurd htarget hsource
  | virtualMutLoan hv hv' _ _ _ _ _ _ _ _ ih _ _ =>
      subst hv; subst hv'
      exact ih htarget hsource
  | shrLoan hv hv' _ _ _ ih =>
      subst hv; subst hv'
      simp only [Value.loanSet_shrLoan, Finset.mem_insert] at htarget hsource
      rcases htarget with rfl | htarget
      · exact absurd (Or.inl rfl) hsource
      · exact ih htarget (fun hmem => hsource (Or.inr hmem))
  | box hv hv' _ _ ih =>
      subst hv; subst hv'
      exact ih htarget hsource
  | pair hv hv' _ _ _ ih₁ _ ih₂ =>
      subst hv; subst hv'
      simp only [Value.loanSet_pair, Finset.mem_union] at htarget hsource
      rcases htarget with htarget | htarget
      · exact ih₁ htarget (fun hmem => hsource (Or.inl hmem))
      · have hfresh₂ := ih₂ htarget (fun hmem => hsource (Or.inr hmem))
        exact fun hmem => hfresh₂ (Finset.mem_union.mpr (Or.inl hmem))
  | bot hv hv' _ _ _ _ _ _ ih _ _ =>
      subst hv; subst hv'
      exact ih htarget hsource
  | botBotEmpty hv hv' _ =>
      subst hv; subst hv'
      simp [Value.loanSet, Value.loans] at htarget
  | botBotSameValue hv hv' _ _ _ =>
      subst hv; subst hv'
      exact absurd htarget hsource
  | botBotValue hv hv' _ _ _ _ _ _ _ ih _ _ =>
      subst hv; subst hv'
      exact ih htarget hsource
  | mutLoanRight hv hv' =>
      subst hv; subst hv'
      exact (by solve_by_elim [htarget, hsource])
  | shrLoanRight hv hv' hfresh _ _ ih =>
      subst hv; subst hv'
      simp only [Value.loanSet_shrLoan, Finset.mem_insert] at htarget
      rcases htarget with rfl | htarget
      · exact hfresh
      · have hrec := ih htarget hsource
        exact fun hmem => hrec (Finset.mem_insert.mpr (Or.inr hmem))

/-- A derivation may be moved to a larger used-loan set when all newly-added identifiers are
    absent from its target. -/
theorem Subtype.grow {Γ : LftCtx} {Ω : Env}
    {Λ Λ' : Finset LoanId} {v v' : Value}
    (h : Subtype Γ Ω Λ v v') (hΛ : Λ ⊆ Λ')
    (hfresh : ∀ ℓ ∈ Λ', ℓ ∉ Λ → ℓ ∉ v'.loanSet) :
    Subtype Γ Ω Λ' v v' := by
  revert Λ'
  apply h.brecOnly
  intro Γ Ω Λ v v' h below Λ' hΛ hfresh
  cases below with
  | refl hv => exact Subtype.refl hv
  | mutBorrow hv hv' hloan hle hc _ _ ih =>
      subst hv'
      exact Subtype.mutBorrow hv rfl hloan hle hc
        (ih hΛ (fun ℓ hmem hnot htarget =>
          hfresh ℓ hmem hnot (by
            simp only [Value.loanSet_mutBorrow, Finset.mem_insert]
            exact Or.inr htarget)))
  | shrBorrow hv hv' hle hs =>
      exact Subtype.shrBorrow hv hv' hle hs
  | mutLoan hv hv' hle heq htarget hfuture =>
      exact Subtype.mutLoan hv hv' hle heq htarget hfuture
  | virtualMutLoan hv hv' hle heq htarget hshared hfuture
      _ hty _ ih _ _ =>
      subst hv'
      exact Subtype.virtualMutLoan hv rfl hle heq htarget hshared hfuture
        (ih hΛ (fun ℓ hmem hnot htarget =>
          hfresh ℓ hmem hnot (by
            simpa [Value.loanSet, Value.loans] using htarget)))
        hty
  | shrLoan hv hv' hle _ _ ih =>
      subst hv'
      exact Subtype.shrLoan hv rfl hle
        (ih hΛ (fun ℓ hmem hnot htarget =>
          hfresh ℓ hmem hnot (by
            simp only [Value.loanSet_shrLoan, Finset.mem_insert]
            exact Or.inr htarget)))
  | box hv hv' _ _ ih =>
      subst hv'
      exact Subtype.box hv rfl (ih hΛ hfresh)
  | pair hv hv' _ _ _ ih₁ _ ih₂ =>
      subst hv'
      refine Subtype.pair hv rfl (ih₁ hΛ (by
        intro ℓ hmem hnot htarget
        exact hfresh ℓ hmem hnot (by
          rw [Value.loanSet_pair]
          exact Finset.mem_union.mpr (Or.inl htarget)))) ?_
      apply ih₂ (Finset.union_subset_union hΛ Finset.Subset.rfl)
      intro ℓ hmem hnot htarget
      apply hfresh ℓ
      · rcases Finset.mem_union.mp hmem with hmem | hmem
        · exact hmem
        · exact (hnot (Finset.mem_union.mpr (Or.inr hmem))).elim
      · intro hmemΛ
        exact hnot (Finset.mem_union.mpr (Or.inl hmemΛ))
      · rw [Value.loanSet_pair]
        exact Finset.mem_union.mpr (Or.inr htarget)
  | bot hv hv' _ hforget hto hp hc _ ih _ _ =>
      subst hv'
      exact Subtype.bot hv rfl (ih hΛ hfresh) hforget hto hp hc
  | botBotEmpty hv hv' hc =>
      exact Subtype.botBotEmpty hv hv' hc
  | botBotSameValue hv hv' hc hto hcompat =>
      exact Subtype.botBotSameValue hv hv' hc hto hcompat
  | botBotValue hv hv' hc _ hforget hto hp hcompat
      _ ih _ _ =>
      subst hv'
      exact Subtype.botBotValue hv rfl hc (ih hΛ hfresh)
        hforget hto hp hcompat
  | mutLoanRight hv hv' hle hreg hshared =>
      subst hv'
      exact Subtype.mutLoanRight hv rfl hle hreg hshared
        (by solve_by_elim [hΛ, hfresh]) (by assumption) (by assumption)
  | shrLoanRight hv hv' hk _ _ ih =>
      subst hv'
      refine Subtype.shrLoanRight hv rfl ?_ ?_
      · intro hmem
        exact hfresh _ hmem hk (by simp [Value.loanSet, Value.loans])
      · apply ih (Finset.insert_subset_insert _ hΛ)
        intro ℓ hmem hnot htarget
        have hmem' : ℓ ∈ Λ' := by
          rcases Finset.mem_insert.mp hmem with rfl | hmem
          · exact absurd (Finset.mem_insert.mpr (Or.inl rfl)) hnot
          · exact hmem
        have hnot' : ℓ ∉ Λ := fun h =>
          hnot (Finset.mem_insert.mpr (Or.inr h))
        exact hfresh ℓ hmem' hnot'
          (by
            rw [Value.loanSet_shrLoan]
            exact Finset.mem_insert.mpr (Or.inr htarget))

/-
private def SubtypeTransMotive
    (Γ : LftCtx) (Ω : Env) (Λ' : Finset LoanId)
    (v' v'' : Value) (_ : Subtype Γ Ω Λ' v' v'') : Prop :=
  ∀ {Λ : Finset LoanId} {v : Value},
    Subtype Γ Ω Λ v v' →
    v.loanSet ⊆ Λ →
    Λ ⊆ Λ' →
    v'.loanSet ⊆ Λ' →
    Subtype Γ Ω Λ v v''

private def ForgettableTransMotive
    (Γ : LftCtx) (Ω : Env) (track : Option Lifetime)
    (v : Value) (_ : Forgettable Γ Ω track v) : Prop :=
  True

private def HasTypeTransMotive
    (Γ : LftCtx) (Ω : Env) (v : Value) (τ : BC.Value)
    (_ : HasType Γ Ω v τ) : Prop :=
  True

private theorem subtypeTransStep
    (Γ : LftCtx) (Ω : Env) (Λ' : Finset LoanId)
    (v' v'' : Value) (h₁ : Subtype Γ Ω Λ' v' v'')
    (below : @Subtype.below Γ Ω
      (SubtypeTransMotive Γ Ω)
      (ForgettableTransMotive Γ Ω)
      (HasTypeTransMotive Γ Ω)
      Λ' v' v'' h₁) :
    SubtypeTransMotive Γ Ω Λ' v' v'' h₁ := by
  intro Λ v h₀ hv hΛ hv'
  cases below with
  | refl heq =>
      subst heq
      exact h₀
  | bot he0 he1 hrec hforget hto hp hcompat _ ih _ _ =>
      subst he0
      exact Subtype.bot rfl he1 (ih h₀ hv hΛ hv')
        hforget hto hp hcompat
  | mutLoanRight he0 he1 hle hreg hshared hrec hty _ ih _ _ =>
      subst he0
      exact Subtype.mutLoanRight rfl he1 hle hreg hshared
        (ih h₀ hv hΛ hv') hty
  | @shrLoanRight Λ1 w w' w_inner w'_inner ℓ α
      he0 he1 hfresh hrec _ ih =>
      rw [he0] at h₀ hv'
      have hℓv' : ℓ ∉ w_inner.loanSet := fun hmem => hfresh (hv' hmem)
      have h₀' : Subtype Γ Ω (insert ℓ Λ) v w_inner :=
        h₀.insert_fresh hℓv'
      have hvInsert : v.loanSet ⊆ insert ℓ Λ :=
        Finset.Subset.trans hv (Finset.subset_insert _ _)
      have hΛInsert : insert ℓ Λ ⊆ insert ℓ Λ' :=
        Finset.insert_subset_insert ℓ hΛ
      have hv'Insert : w_inner.loanSet ⊆ insert ℓ Λ' :=
        Finset.Subset.trans hv' (Finset.subset_insert _ _)
      exact Subtype.shrLoanRight rfl he1 (fun hmem => hfresh (hΛ hmem))
        (ih h₀' hvInsert hΛInsert hv'Insert)
  | @mutBorrow Λ1 w w' k α_s α_l α β τ_s τ_f π
      τ_p τ'_p w_c w'_c he0 he1 hloan hle hp hrec _ ih =>
      cases h₀ with
      | refl he =>
          subst he
          exact Subtype.mutBorrow he0 he1 hloan hle hp (hrec.anti hΛ)
      | @mutBorrow Λ0 x x' j γ_s γ_l γ δ σ_s σ_f π₀
          σ_p σ'_p x_c x'_c h00 h01 hloan₀ hle0 hp0 hcur0 =>
          injection (h01.symm.trans he0) with eℓ eα ep ec
          subst k; subst α; subst τ_p; subst w_c
          have hvCur : x_c.loanSet ⊆ Λ := by
            intro ℓ hmem
            exact hv (by rw [h00, Value.loanSet_mutBorrow]; exact Finset.mem_insert.mpr (Or.inr hmem))
          have hvMiddle : x'_c.loanSet ⊆ Λ' := by
            intro ℓ hmem
            exact hv' (by rw [h01, Value.loanSet_mutBorrow]; exact Finset.mem_insert.mpr (Or.inr hmem))
          exact Subtype.mutBorrow h00 he1 hloan₀
            (BC.LftLe.trans hle hle0)
            (BC.Subtype.trans hp hp0) (ih hcur0 hvCur hΛ hvMiddle)
      | shrBorrow _ h01 _ _ => simp [he0] at h01
      | mutLoan _ h01 _ _ _ _ => simp [he0] at h01
      | virtualMutLoan _ h01 _ _ _ _ _ _ _ => simp [he0] at h01
      | shrLoan _ h01 _ _ => simp [he0] at h01
      | box _ h01 _ => simp [he0] at h01
      | pair _ h01 _ _ => simp [he0] at h01
      | bot _ h01 _ _ _ _ _ => simp [he0] at h01
      | botBotEmpty _ h01 _ => simp [he0] at h01
      | botBotSameValue _ h01 _ _ _ => simp [he0] at h01
      | botBotValue _ h01 _ _ _ _ _ _ => simp [he0] at h01
      | mutLoanRight _ h01 _ _ _ _ _ => simp [he0] at h01
      | shrLoanRight _ h01 _ _ => simp [he0] at h01
  | @shrBorrow Λ1 w w' k P α β τ τ' he0 he1 hle hs =>
      cases h₀ with
      | refl he =>
          subst he
          exact Subtype.shrBorrow he0 he1 hle hs
      | @shrBorrow Λ0 x x' j Q γ δ σ σ' h00 h01 hle0 hs0 =>
          injection (h01.symm.trans he0) with eℓ eP eα eτ
          subst k; subst P; subst α; subst τ
          exact Subtype.shrBorrow h00 he1 (BC.LftLe.trans hle hle0)
            (BC.SharedSubtype.trans hs0 hs)
      | mutBorrow _ h01 _ _ _ => simp [he0] at h01
      | mutLoan _ h01 _ _ => simp [he0] at h01
      | virtualMutLoan _ h01 _ _ _ _ => simp [he0] at h01
      | shrLoan _ h01 _ _ => simp [he0] at h01
      | box _ h01 _ => simp [he0] at h01
      | pair _ h01 _ _ => simp [he0] at h01
      | bot _ h01 _ _ => simp [he0] at h01
      | botBotEmpty _ h01 _ => simp [he0] at h01
      | botBotSameValue _ h01 _ _ _ => simp [he0] at h01
      | botBotValue _ h01 _ _ _ => simp [he0] at h01
      | mutLoanRight _ h01 _ _ => simp [he0] at h01
      | shrLoanRight _ h01 _ _ => simp [he0] at h01
  | @mutLoan Λ1 w w' k α_s α β τ_s τ'_s τ_f τ'_f
      he0 he1 hle heq htarget hfuture =>
      cases h₀ with
      | refl he =>
          subst he
          exact Subtype.mutLoan he0 he1 hle heq htarget hfuture
      | @mutLoan Λ0 x x' j γ_s γ δ σ_s σ'_s σ_f σ'_f
          h00 h01 hle0 heq0 htarget0 hfuture0 =>
          injection (h01.symm.trans he0) with eℓ eαs eα eτs eτf
          subst k; subst α_s; subst α; subst τ_s; subst τ_f
          exact Subtype.mutLoan h00 he1 (BC.LftLe.trans hle0 hle)
            (EqSharedSubtype.trans heq0 heq)
            htarget
            (BC.Subtype.trans hfuture0 hfuture)
      | mutBorrow _ h01 _ _ _ => simp [he0] at h01
      | shrBorrow _ h01 _ _ => simp [he0] at h01
      | virtualMutLoan _ h01 _ _ _ _ => simp [he0] at h01
      | shrLoan _ h01 _ _ => simp [he0] at h01
      | box _ h01 _ => simp [he0] at h01
      | pair _ h01 _ _ => simp [he0] at h01
      | bot _ h01 _ _ => simp [he0] at h01
      | botBotEmpty _ h01 _ => simp [he0] at h01
      | botBotSameValue _ h01 _ _ _ => simp [he0] at h01
      | botBotValue _ h01 _ _ _ => simp [he0] at h01
      | mutLoanRight _ h01 _ _ => simp [he0] at h01
      | shrLoanRight _ h01 _ _ => simp [he0] at h01
  | @virtualMutLoan Λ1 w w' w_inner w'_inner α_s α β
      τ_s τ'_s τ_f τ'_f he0 he1 hle heq htarget hshared hfuture
      hrec hty _ ih _ _ =>
      cases h₀ with
      | refl he =>
          subst he
          exact Subtype.virtualMutLoan he0 he1 hle heq htarget hshared
            hfuture (hrec.anti hΛ) hty
      | @virtualMutLoan Λ0 x x' x_inner m_inner γ_s γ δ
          σ_s σ'_s σ_f σ'_f h00 h01 hle0 heq0 htarget0 hshared0
          hfuture0 hrec0 hty0 =>
          injection (h01.symm.trans he0)
          subst_vars
          have hvInner : x_inner.loanSet ⊆ Λ := by
            intro ℓ hmem
            exact hv (by simpa using hmem)
          have hvMiddle : m_inner.loanSet ⊆ Λ' := by
            intro ℓ hmem
            exact hv' (by simpa using hmem)
          exact Subtype.virtualMutLoan rfl rfl
            (BC.LftLe.trans hle0 hle)
            (EqSharedSubtype.trans heq0 heq)
            htarget hshared
            (BC.Subtype.trans hfuture0 hfuture)
            (ih hrec0 hvInner hΛ hvMiddle) hty
      | @mutLoanRight Λ0 x x' x_inner m_inner γ_s γ σ_s σ_f
          h00 h01 hle0 hreg0 hshared0 hrec0 hty0 =>
          injection (h01.symm.trans he0)
          subst_vars
          have hvInner : x_inner.loanSet ⊆ Λ := by
            intro ℓ hmem
            exact hv hmem
          have hvMiddle : m_inner.loanSet ⊆ Λ' := by
            intro ℓ hmem
            exact hv' (by simpa using hmem)
          exact Subtype.mutLoanRight rfl rfl
            (BC.LftLe.trans hle0 hle) htarget hshared
            (ih hrec0 hvInner hΛ hvMiddle) hty
      | mutBorrow _ h01 _ _ _ => simp [he0] at h01
      | shrBorrow _ h01 _ _ => simp [he0] at h01
      | mutLoan _ h01 _ _ => simp [he0] at h01
      | shrLoan _ h01 _ _ => simp [he0] at h01
      | box _ h01 _ => simp [he0] at h01
      | pair _ h01 _ _ => simp [he0] at h01
      | bot _ h01 _ _ => simp [he0] at h01
      | botBotEmpty _ h01 _ => simp [he0] at h01
      | botBotSameValue _ h01 _ _ _ => simp [he0] at h01
      | botBotValue _ h01 _ _ _ => simp [he0] at h01
      | shrLoanRight _ h01 _ _ => simp [he0] at h01
  | @shrLoan Λ1 w w' w_inner w'_inner k α β
      he0 he1 hle hrec _ ih =>
      cases h₀ with
      | refl he =>
          subst he
          exact Subtype.shrLoan he0 he1 hle (hrec.anti hΛ)
      | @shrLoan Λ0 x x' x_inner m_inner j γ δ h00 h01 hle0 hrec0 =>
          injection (h01.symm.trans he0) with eℓ eα ev
          subst k; subst α; subst w_inner
          have hvInner : x_inner.loanSet ⊆ Λ := by
            intro ℓ hmem
            exact hv (by rw [h00, Value.loanSet_shrLoan]; exact Finset.mem_insert.mpr (Or.inr hmem))
          have hvMiddle : m_inner.loanSet ⊆ Λ' := by
            intro ℓ hmem
            exact hv' (by rw [h01, Value.loanSet_shrLoan]; exact Finset.mem_insert.mpr (Or.inr hmem))
          exact Subtype.shrLoan h00 he1 (BC.LftLe.trans hle0 hle)
            (ih hrec0 hvInner hΛ hvMiddle)
      | @shrLoanRight Λ0 x x' x_inner m_inner j γ h00 h01 hfresh0 hrec0 =>
          injection (h01.symm.trans he0) with eℓ eα ev
          subst k; subst α; subst w_inner
          have hkUsed : j ∈ Λ' := by
            exact hv' (by rw [h01, Value.loanSet_shrLoan]; simp)
          have hvInner : x_inner.loanSet ⊆ insert j Λ := by
            intro ℓ hmem
            exact Finset.mem_insert.mpr (Or.inr (hv (by rw [h00]; exact hmem)))
          have hΛInsert : insert j Λ ⊆ Λ' := by
            intro ℓ hmem
            rcases Finset.mem_insert.mp hmem with rfl | hmem
            · exact hkUsed
            · exact hΛ hmem
          have hvMiddle : m_inner.loanSet ⊆ Λ' := by
            intro ℓ hmem
            exact hv' (by rw [h01, Value.loanSet_shrLoan]; exact Finset.mem_insert.mpr (Or.inr hmem))
          exact Subtype.shrLoanRight h00 he1 hfresh0
            (ih hrec0 hvInner hΛInsert hvMiddle)
      | mutBorrow _ h01 _ _ _ => simp [he0] at h01
      | shrBorrow _ h01 _ _ => simp [he0] at h01
      | mutLoan _ h01 _ _ => simp [he0] at h01
      | virtualMutLoan _ h01 _ _ _ _ => simp [he0] at h01
      | box _ h01 _ => simp [he0] at h01
      | pair _ h01 _ _ => simp [he0] at h01
      | bot _ h01 _ _ => simp [he0] at h01
      | botBotEmpty _ h01 _ => simp [he0] at h01
      | botBotSameValue _ h01 _ _ _ => simp [he0] at h01
      | botBotValue _ h01 _ _ _ => simp [he0] at h01
      | mutLoanRight _ h01 _ _ _ _ _ => simp [he0] at h01
  | @box Λ1 w w' v_inner v'_inner he0 he1 hrec _ ih =>
      cases h₀ with
      | refl he =>
          subst he
          exact Subtype.box he0 he1 (hrec.anti hΛ)
      | @box Λ0 x x' a_inner m_inner h00 h01 hrec0 =>
          injection (h01.symm.trans he0) with hinner
          subst v_inner
          have hvInner : a_inner.loanSet ⊆ Λ := by
            intro ℓ hmem
            exact hv (by rw [h00]; simpa using hmem)
          have hvMiddle : m_inner.loanSet ⊆ Λ' := by
            intro ℓ hmem
            exact hv' (by rw [h01]; simpa using hmem)
          exact Subtype.box h00 he1 (ih hrec0 hvInner hΛ hvMiddle)
      | mutBorrow _ h01 _ _ _ => simp [he0] at h01
      | shrBorrow _ h01 _ _ => simp [he0] at h01
      | mutLoan _ h01 _ _ => simp [he0] at h01
      | virtualMutLoan _ h01 _ _ _ _ => simp [he0] at h01
      | shrLoan _ h01 _ _ => simp [he0] at h01
      | pair _ h01 _ _ => simp [he0] at h01
      | bot _ h01 _ _ => simp [he0] at h01
      | botBotEmpty _ h01 _ => simp [he0] at h01
      | botBotSameValue _ h01 _ _ _ => simp [he0] at h01
      | botBotValue _ h01 _ _ _ => simp [he0] at h01
      | mutLoanRight _ h01 _ _ => simp [he0] at h01
      | shrLoanRight _ h01 _ _ => simp [he0] at h01
  | @pair Λ1 w w' v₁ v₂ v'₁ v'₂
      he0 he1 hrec1 hrec2 _ ih1 _ ih2 =>
      cases h₀ with
      | refl he =>
          subst he
          exact Subtype.pair he0 he1 (hrec1.anti hΛ)
            (hrec2.anti (Finset.union_subset_union hΛ Finset.Subset.rfl))
      | @pair Λ0 x x' a₁ a₂ m₁ m₂ h00 h01 hleft hright =>
          injection (h01.symm.trans he0) with h₁ h₂
          subst v₁; subst v₂
          have hv1 : a₁.loanSet ⊆ Λ := by
            intro ℓ hmem
            exact hv (by rw [h00, Value.loanSet_pair]; exact Finset.mem_union.mpr (Or.inl hmem))
          have hv2 : a₂.loanSet ⊆ Λ ∪ m₁.loanSet := by
            intro ℓ hmem
            exact Finset.mem_union.mpr (Or.inl
              (hv (by rw [h00, Value.loanSet_pair]; exact Finset.mem_union.mpr (Or.inr hmem))))
          have hvMiddle1 : m₁.loanSet ⊆ Λ' := by
            intro ℓ hmem
            exact hv' (by rw [h01, Value.loanSet_pair]; exact Finset.mem_union.mpr (Or.inl hmem))
          have hvMiddle2 : m₂.loanSet ⊆ Λ' ∪ v'₁.loanSet := by
            intro ℓ hmem
            exact Finset.mem_union.mpr (Or.inl
              (hv' (by rw [h01, Value.loanSet_pair]; exact Finset.mem_union.mpr (Or.inr hmem))))
          have hvMiddle2Base : m₂.loanSet ⊆ Λ' := by
            intro ℓ hmem
            exact hv' (by rw [h01, Value.loanSet_pair]; exact Finset.mem_union.mpr (Or.inr hmem))
          have hΛ2 : Λ ∪ m₁.loanSet ⊆ Λ' ∪ v'₁.loanSet := by
            intro ℓ hmem
            rcases Finset.mem_union.mp hmem with hmem | hmem
            · exact Finset.mem_union.mpr (Or.inl (hΛ hmem))
            · exact Finset.mem_union.mpr (Or.inr (hrec1.loans_subset hmem))
          have hsecondSmall :=
            ih2 (Λ := Λ ∪ m₁.loanSet) hright hv2 hΛ2 hvMiddle2
          have hset : Λ ∪ m₁.loanSet ⊆ Λ ∪ v'₁.loanSet :=
            Finset.union_subset_union Finset.Subset.rfl hrec1.loans_subset
          have hfreshGrow :
              ∀ ℓ ∈ Λ ∪ v'₁.loanSet, ℓ ∉ Λ ∪ m₁.loanSet → ℓ ∉ v'₂.loanSet := by
            intro ℓ hbig hnot htarget
            have hfinal1 : ℓ ∈ v'₁.loanSet := by
              rcases Finset.mem_union.mp hbig with hmem | hmem
              · exact (hnot (Finset.mem_union.mpr (Or.inl hmem))).elim
              · exact hmem
            have hnotMiddle1 : ℓ ∉ m₁.loanSet :=
              fun hmem => hnot (Finset.mem_union.mpr (Or.inr hmem))
            have hnotBase : ℓ ∉ Λ' :=
              hrec1.newLoan_fresh hfinal1 hnotMiddle1
            have hnotMiddle2 : ℓ ∉ m₂.loanSet :=
              fun hmem => hnotBase (hvMiddle2Base hmem)
            have hnew2 := hrec2.newLoan_fresh htarget hnotMiddle2
            exact hnew2 (Finset.mem_union.mpr (Or.inr hfinal1))
          exact Subtype.pair h00 he1
            (ih1 hleft hv1 hΛ hvMiddle1)
            (hsecondSmall.grow hset hfreshGrow)
      | mutBorrow _ h01 _ _ _ => simp [he0] at h01
      | shrBorrow _ h01 _ _ => simp [he0] at h01
      | mutLoan _ h01 _ _ => simp [he0] at h01
      | virtualMutLoan _ h01 _ _ _ _ => simp [he0] at h01
      | shrLoan _ h01 _ _ => simp [he0] at h01
      | box _ h01 _ => simp [he0] at h01
      | bot _ h01 _ _ => simp [he0] at h01
      | botBotEmpty _ h01 _ => simp [he0] at h01
      | botBotSameValue _ h01 _ _ _ => simp [he0] at h01
      | botBotValue _ h01 _ _ _ => simp [he0] at h01
      | mutLoanRight _ h01 _ _ => simp [he0] at h01
      | shrLoanRight _ h01 _ _ => simp [he0] at h01
  | botBotEmpty he0 he1 hc =>
      cases h₀ with
      | refl he =>
          subst he
          exact Subtype.botBotEmpty he0 he1 hc
      | botBotEmpty h00 h01 hc0 =>
          injection (h01.symm.trans he0) with _ hτ
          subst hτ
          exact Subtype.botBotEmpty h00 he1 (BC.Compat.trans hc0 hc)
      | mutBorrow _ h01 _ _ _ => simp [he0] at h01
      | shrBorrow _ h01 _ _ => simp [he0] at h01
      | mutLoan _ h01 _ _ => simp [he0] at h01
      | virtualMutLoan _ h01 _ _ _ _ => simp [he0] at h01
      | shrLoan _ h01 _ _ => simp [he0] at h01
      | box _ h01 _ => simp [he0] at h01
      | pair _ h01 _ _ => simp [he0] at h01
      | bot _ h01 _ _ => simp [he0] at h01
      | botBotSameValue _ h01 _ _ _ => simp [he0] at h01
      | botBotValue _ h01 _ _ _ => simp [he0] at h01
      | mutLoanRight _ h01 _ _ => simp [he0] at h01
      | shrLoanRight _ h01 _ _ => simp [he0] at h01
  | botBotSameValue he0 he1 hc hto hcompat =>
      cases h₀ with
      | refl he =>
          subst he
          exact Subtype.botBotSameValue he0 he1 hc hto hcompat
      | bot h00 h01 hrec hforget hto0 hp hcompat0 =>
          injection (h01.symm.trans he0) with hinner hτ
          injection hinner
          subst_vars
          exact Subtype.bot rfl rfl hrec hforget hto0 hp
            (by
              have heq := hto0.toBC_eq.symm.trans hto.toBC_eq
              rw [heq]
              exact hcompat)
      | botBotSameValue h00 h01 hc0 hto0 hcompat0 =>
          injection (h01.symm.trans he0) with hinner hτ
          injection hinner
          subst_vars
          exact Subtype.botBotSameValue rfl rfl
            (BC.Compat.trans hc0 hc) hto hcompat
      | botBotValue h00 h01 hc0 hrec hforget hto0 hp hcompat0 =>
          injection (h01.symm.trans he0) with hinner hτ
          injection hinner
          subst_vars
          exact Subtype.botBotValue rfl rfl
            (BC.Compat.trans hc0 hc) hrec hforget hto0 hp
            (by
              have heq := hto0.toBC_eq.symm.trans hto.toBC_eq
              rw [heq]
              exact hcompat)
      | mutBorrow _ h01 _ _ _ => simp [he0] at h01
      | shrBorrow _ h01 _ _ => simp [he0] at h01
      | mutLoan _ h01 _ _ => simp [he0] at h01
      | virtualMutLoan _ h01 _ _ _ _ => simp [he0] at h01
      | shrLoan _ h01 _ _ => simp [he0] at h01
      | box _ h01 _ => simp [he0] at h01
      | pair _ h01 _ _ => simp [he0] at h01
      | botBotEmpty _ h01 _ => simp [he0] at h01
      | mutLoanRight _ h01 _ _ => simp [he0] at h01
      | shrLoanRight _ h01 _ _ => simp [he0] at h01
  | @botBotValue Λ1 w w' w_inner z_inner τ τ_b τ_w
      he0 he1 hc hrec hforget hto hp hcompat _ ih _ _ =>
      cases h₀ with
      | refl he =>
          subst he
          exact Subtype.botBotValue he0 he1 hc (hrec.anti hΛ)
            hforget hto hp hcompat
      | @bot Λ0 x x' x_inner m_inner σ σ_w
          h00 h01 hrec0 hforget0 hto0 htarget0 =>
          injection (h01.symm.trans he0) with hm hτ
          injection hm with hinner
          subst w_inner; subst τ
          have hvInner : x_inner.loanSet ⊆ Λ := by
            intro ℓ hmem
            exact hv (by rw [h00]; exact hmem)
          have hvMiddle : m_inner.loanSet ⊆ Λ' := by
            intro ℓ hmem
            exact hv' (by rw [h01, Value.loanSet_bot_some]; exact hmem)
          exact Subtype.bot h00 he1
            (ih hrec0 hvInner hΛ hvMiddle)
            hforget hto hp hcompat
      | @botBotValue Λ0 x x' x_inner m_inner σ σ_b σ_w
          h00 h01 hc0 hrec0 hforget0 hto0 htarget0 =>
          injection (h01.symm.trans he0) with hm hτ
          injection hm with hinner
          subst w_inner; subst τ
          have hvInner : x_inner.loanSet ⊆ Λ := by
            intro ℓ hmem
            exact hv (by rw [h00, Value.loanSet_bot_some]; exact hmem)
          have hvMiddle : m_inner.loanSet ⊆ Λ' := by
            intro ℓ hmem
            exact hv' (by rw [h01, Value.loanSet_bot_some]; exact hmem)
          exact Subtype.botBotValue h00 he1 (BC.Compat.trans hc0 hc)
            (ih hrec0 hvInner hΛ hvMiddle)
            hforget hto hp hcompat
      | botBotSameValue h00 h01 hc0 hto0 hcompat0 =>
          injection (h01.symm.trans he0) with hinner hτ
          injection hinner
          subst_vars
          exact Subtype.botBotValue rfl rfl
            (BC.Compat.trans hc0 hc) (hrec.anti hΛ)
            hforget hto hp hcompat
      | mutBorrow _ h01 _ _ _ => simp [he0] at h01
      | shrBorrow _ h01 _ _ => simp [he0] at h01
      | mutLoan _ h01 _ _ => simp [he0] at h01
      | virtualMutLoan _ h01 _ _ _ _ => simp [he0] at h01
      | shrLoan _ h01 _ _ => simp [he0] at h01
      | box _ h01 _ => simp [he0] at h01
      | pair _ h01 _ _ => simp [he0] at h01
      | botBotEmpty _ h01 _ => simp [he0] at h01
      | mutLoanRight _ h01 _ _ => simp [he0] at h01
      | shrLoanRight _ h01 _ _ => simp [he0] at h01

private theorem forgettableTransStep
    (Γ : LftCtx) (Ω : Env) (track : Option Lifetime)
    (v : Value) (h : Forgettable Γ Ω track v)
    (_ : @Forgettable.below Γ Ω
      (SubtypeTransMotive Γ Ω)
      (ForgettableTransMotive Γ Ω)
      (HasTypeTransMotive Γ Ω)
      track v h) :
    ForgettableTransMotive Γ Ω track v h :=
  trivial

private theorem hasTypeTransStep
    (Γ : LftCtx) (Ω : Env) (v : Value) (τ : BC.Value)
    (h : HasType Γ Ω v τ)
    (_ : @HasType.below Γ Ω
      (SubtypeTransMotive Γ Ω)
      (ForgettableTransMotive Γ Ω)
      (HasTypeTransMotive Γ Ω)
      v τ h) :
    HasTypeTransMotive Γ Ω v τ h :=
  trivial
-/

/-- Generalized transitivity with an expanding set of already-used loan identifiers. -/
theorem Subtype.trans {Γ : LftCtx} {Ω : Env}
    {Λ Λ' : Finset LoanId} {v v' v'' : Value}
    (h₀ : Subtype Γ Ω Λ v v') (h₁ : Subtype Γ Ω Λ' v' v'')
    (hv : v.loanSet ⊆ Λ) (hΛ : Λ ⊆ Λ') (hv' : v'.loanSet ⊆ Λ') :
    Subtype Γ Ω Λ v v'' := by
  -- TEMPORARY BLOCKER: generalized transitivity must compose killed-context recursive
  -- derivations and the new local source-forgettability premise.
  sorry

end BorrowCheck.LLBCA
