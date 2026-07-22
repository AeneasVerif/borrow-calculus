import BorrowCheck.LLBCA.Path
import BorrowCheck.LLBCA.Compatibility
import BorrowCheck.BC.Proofs.Subtyping

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx LftGe LftLe LftDead)

/-- Environment-indexed shared subtyping from an LLBC^α value to a BC type. Shared borrows
    follow their matching shared loan instead of converting the borrow annotation directly. -/
inductive SharedSubtypeVT : LftCtx → Env → Value → BC.Value → Prop where
  | lit : ∀ {Γ : LftCtx} {Ω : Env} {v : Value} {τ : BC.Value}
      {lv : Literal} {τ_lit : BC.Value},
      v = .lit lv →
      τ = τ_lit →
      τ_lit = lv.toType →
      SharedSubtypeVT Γ Ω v τ
  | pair : ∀ {Γ : LftCtx} {Ω : Env} {v : Value} {τ : BC.Value}
      {v₁ v₂ : Value} {τ₁ τ₂ : BC.Value},
      v = .pair v₁ v₂ →
      τ = .pair τ₁ τ₂ →
      SharedSubtypeVT Γ Ω v₁ τ₁ →
      SharedSubtypeVT Γ Ω v₂ τ₂ →
      SharedSubtypeVT Γ Ω v τ
  | mutBorrow : ∀ {Γ : LftCtx} {Ω : Env} {v : Value} {τ : BC.Value}
      {ℓ : LoanId} {α β : Lifetime} {τ_p τ'_p τ'_c : BC.Value}
      {v_c : Value},
      v = .mutBorrow ℓ α τ_p v_c →
      τ = .mutBorrow β τ'_p τ'_c →
      LftGe Γ α β →
      BC.Compat τ_p τ'_p →
      SharedSubtypeVT Γ Ω v_c τ'_c →
      SharedSubtypeVT Γ Ω v τ
  | shrBorrow : ∀ {Γ : LftCtx} {Ω : Env} {v : Value} {τ : BC.Value}
      {ℓ : LoanId} {P : Projs} {α α' β : Lifetime}
      {τ_b τ' : BC.Value} {π π' : BC.Path} {v_l v' : Value},
      v = .shrBorrow ℓ P α τ_b →
      τ = .shrBorrow β τ' →
      EnvRead Ω π (.shrLoan ℓ α' v_l) →
      PlaceEval Ω π v_l P .immut v' π' →
      SharedSubtypeVT Γ Ω v' τ' →
      LftGe Γ α' β →
      SharedSubtypeVT Γ Ω v τ
  | mutLoan : ∀ {Γ : LftCtx} {Ω : Env} {v : Value} {τ : BC.Value}
      {ℓ : LoanId} {α β : Lifetime} {τ₀ τ' : BC.Value},
      v = .mutLoan ℓ α τ₀ →
      τ = .mutLoan β τ' →
      LftLe Γ α β →
      BC.SharedSubtype (Γ.kill β) τ₀ τ' →
      SharedSubtypeVT Γ Ω v τ
  | virtualMutLoan : ∀ {Γ : LftCtx} {Ω : Env} {v : Value} {τ : BC.Value}
      {α β : Lifetime} {v_inner : Value} {τ₀ τ' : BC.Value},
      v = .virtualMutLoan α v_inner τ₀ →
      τ = .mutLoan β τ' →
      LftLe Γ α β →
      BC.SharedSubtype (Γ.kill β) τ₀ τ' →
      SharedSubtypeVT Γ Ω v τ
  | virtualMutLoanSkip : ∀ {Γ : LftCtx} {Ω : Env} {v : Value} {τ : BC.Value}
      {α β : Lifetime} {v_inner : Value} {τ₀ τ' : BC.Value},
      v = .virtualMutLoan α v_inner τ₀ →
      τ = .mutLoan β τ' →
      LftLe Γ α β →
      SharedSubtypeVT (Γ.kill β) Ω v_inner τ' →
      SharedSubtypeVT Γ Ω v τ
  | virtualMutLoanLeft : ∀ {Γ : LftCtx} {Ω : Env} {v : Value} {τ : BC.Value}
      {α : Lifetime} {v_inner : Value} {τ₀ : BC.Value},
      v = .virtualMutLoan α v_inner τ₀ →
      LftDead Γ α →
      SharedSubtypeVT Γ Ω v_inner τ →
      SharedSubtypeVT Γ Ω v τ
  | virtualMutLoanDeadLeft : ∀ {Γ : LftCtx} {Ω : Env}
      {v : Value} {τ : BC.Value} {α : Lifetime}
      {v_inner : Value} {τ₀ : BC.Value},
      v = .virtualMutLoan α v_inner τ₀ →
      LftDead Γ α →
      BC.SharedSubtype Γ τ₀ τ →
      SharedSubtypeVT Γ Ω v τ
  | shrLoan : ∀ {Γ : LftCtx} {Ω : Env} {v : Value} {τ : BC.Value}
      {ℓ : LoanId} {α β : Lifetime} {v_inner : Value} {τ' : BC.Value},
      v = .shrLoan ℓ α v_inner →
      τ = .shrLoan β τ' →
      LftGe Γ α β →
      SharedSubtypeVT Γ Ω v_inner τ' →
      SharedSubtypeVT Γ Ω v τ
  | box : ∀ {Γ : LftCtx} {Ω : Env} {v : Value} {τ : BC.Value}
      {v_inner : Value} {τ' : BC.Value},
      v = .box v_inner →
      τ = .box τ' →
      SharedSubtypeVT Γ Ω v_inner τ' →
      SharedSubtypeVT Γ Ω v τ
  | litBot : ∀ {Γ : LftCtx} {Ω : Env} {v : Value} {τ : BC.Value}
      {lv : Literal} {τ_b : BC.Value},
      v = .lit lv →
      τ = .bot τ_b →
      BC.Compat lv.toType τ_b →
      SharedSubtypeVT Γ Ω v τ
  | boxBot : ∀ {Γ : LftCtx} {Ω : Env} {v : Value} {τ : BC.Value}
      {v_inner : Value} {τ_inner τ_b : BC.Value},
      v = .box v_inner →
      τ = .bot τ_b →
      SharedSubtypeVT Γ Ω v_inner (.bot τ_inner) →
      BC.Compat (.box τ_inner) τ_b →
      SharedSubtypeVT Γ Ω v τ
  | pairBot : ∀ {Γ : LftCtx} {Ω : Env} {v : Value} {τ : BC.Value}
      {v₁ v₂ : Value} {τ₁ τ₂ τ_b : BC.Value},
      v = .pair v₁ v₂ →
      τ = .bot τ_b →
      SharedSubtypeVT Γ Ω v₁ (.bot τ₁) →
      SharedSubtypeVT Γ Ω v₂ (.bot τ₂) →
      BC.Compat (.pair τ₁ τ₂) τ_b →
      SharedSubtypeVT Γ Ω v τ
  | mutBorrowBot : ∀ {Γ : LftCtx} {Ω : Env} {v : Value} {τ : BC.Value}
      {ℓ : LoanId} {α : Lifetime} {τ_p τ_c τ_b : BC.Value} {v_c : Value},
      v = .mutBorrow ℓ α τ_p v_c →
      τ = .bot τ_b →
      SharedSubtypeVT Γ Ω v_c τ_c →
      BC.Compat (.mutBorrow α τ_p τ_c) τ_b →
      SharedSubtypeVT Γ Ω v τ
  | shrBorrowBot : ∀ {Γ : LftCtx} {Ω : Env} {v : Value} {τ : BC.Value}
      {ℓ : LoanId} {P : Projs} {α α' : Lifetime}
      {τ_ann τ_b τ_inner : BC.Value}
      {π π' : BC.Path} {v_l v' : Value},
      v = .shrBorrow ℓ P α τ_ann →
      τ = .bot τ_b →
      EnvRead Ω π (.shrLoan ℓ α' v_l) →
      PlaceEval Ω π v_l P .immut v' π' →
      SharedSubtypeVT Γ Ω v' τ_inner →
      BC.Compat (.shrBorrow α' τ_inner) τ_b →
      SharedSubtypeVT Γ Ω v τ
  | bot : ∀ {Γ : LftCtx} {Ω : Env} {v : Value} {τ : BC.Value}
      {v_inner : Option Value} {τ₀ τ_b : BC.Value},
      v = .bot v_inner τ₀ →
      τ = .bot τ_b →
      BC.Compat τ₀ τ_b →
      SharedSubtypeVT Γ Ω v τ
  | botSkip : ∀ {Γ : LftCtx} {Ω : Env} {v : Value} {τ : BC.Value}
      {v_inner : Value} {τ₀ : BC.Value},
      v = .bot (some v_inner) τ₀ →
      SharedSubtypeVT Γ Ω v_inner τ →
      SharedSubtypeVT Γ Ω v τ
  | mutLoanDeadLeft : ∀ {Γ : LftCtx} {Ω : Env} {v : Value} {τ : BC.Value}
      {ℓ : LoanId} {α : Lifetime} {τ₀ : BC.Value},
      v = .mutLoan ℓ α τ₀ →
      LftDead Γ α →
      BC.SharedSubtype Γ τ₀ τ →
      SharedSubtypeVT Γ Ω v τ
  | shrLoanLeft : ∀ {Γ : LftCtx} {Ω : Env} {v : Value} {τ : BC.Value}
      {ℓ : LoanId} {α : Lifetime} {v_inner : Value},
      v = .shrLoan ℓ α v_inner →
      SharedSubtypeVT Γ Ω v_inner τ →
      SharedSubtypeVT Γ Ω v τ
  | mutLoanRight : ∀ {Γ : LftCtx} {Ω : Env} {v : Value} {τ : BC.Value}
      {α : Lifetime} {τ' : BC.Value},
      τ = .mutLoan α τ' →
      SharedSubtypeVT (Γ.kill α) Ω v τ' →
      SharedSubtypeVT Γ Ω v τ
  | shrLoanDeadRight : ∀ {Γ : LftCtx} {Ω : Env} {v : Value} {τ : BC.Value}
      {α : Lifetime} {τ' : BC.Value},
      τ = .shrLoan α τ' →
      LftDead Γ α →
      SharedSubtypeVT Γ Ω v τ' →
      SharedSubtypeVT Γ Ω v τ

attribute [aesop safe]
  SharedSubtypeVT.lit SharedSubtypeVT.pair SharedSubtypeVT.mutBorrow
  SharedSubtypeVT.shrBorrow SharedSubtypeVT.mutLoan
  SharedSubtypeVT.virtualMutLoan SharedSubtypeVT.virtualMutLoanSkip
  SharedSubtypeVT.virtualMutLoanLeft SharedSubtypeVT.virtualMutLoanDeadLeft
  SharedSubtypeVT.shrLoan SharedSubtypeVT.box SharedSubtypeVT.litBot
  SharedSubtypeVT.boxBot SharedSubtypeVT.pairBot SharedSubtypeVT.mutBorrowBot
  SharedSubtypeVT.shrBorrowBot SharedSubtypeVT.bot SharedSubtypeVT.botSkip
  SharedSubtypeVT.mutLoanDeadLeft SharedSubtypeVT.shrLoanLeft
  SharedSubtypeVT.mutLoanRight SharedSubtypeVT.shrLoanDeadRight

theorem SharedSubtypeVT.mono {Γ Δ : LftCtx} {Ω : Env} {v : Value}
    {τ : BC.Value}
    (hΓΔ : BC.Ctx.Le Γ Δ)
    (h : SharedSubtypeVT Γ Ω v τ) :
    SharedSubtypeVT Δ Ω v τ := by
  induction h generalizing Δ with
  | lit hv hτ hty => exact .lit hv hτ hty
  | pair hv hτ _ _ ih₁ ih₂ => exact .pair hv hτ (ih₁ hΓΔ) (ih₂ hΓΔ)
  | mutBorrow hv hτ hle hc _ ih =>
      exact .mutBorrow hv hτ (hΓΔ.lftLe hle) hc (ih hΓΔ)
  | shrBorrow hv hτ hEl hpe _ hle ih =>
      exact .shrBorrow hv hτ hEl hpe (ih hΓΔ) (hΓΔ.lftLe hle)
  | mutLoan hv hτ hle hs =>
      exact .mutLoan hv hτ (hΓΔ.lftLe hle) (hs.mono (hΓΔ.kill _))
  | virtualMutLoan hv hτ hle hs =>
      exact .virtualMutLoan hv hτ (hΓΔ.lftLe hle) (hs.mono (hΓΔ.kill _))
  | virtualMutLoanSkip hv hτ hle _ ih =>
      exact .virtualMutLoanSkip hv hτ (hΓΔ.lftLe hle) (ih (hΓΔ.kill _))
  | virtualMutLoanLeft hv hd _ ih =>
      exact .virtualMutLoanLeft hv (hΓΔ.lftDead hd) (ih hΓΔ)
  | virtualMutLoanDeadLeft hv hd hs =>
      exact .virtualMutLoanDeadLeft hv (hΓΔ.lftDead hd) (hs.mono hΓΔ)
  | shrLoan hv hτ hle _ ih => exact .shrLoan hv hτ (hΓΔ.lftLe hle) (ih hΓΔ)
  | box hv hτ _ ih => exact .box hv hτ (ih hΓΔ)
  | litBot hv hτ hc => exact .litBot hv hτ hc
  | boxBot hv hτ _ hc ih => exact .boxBot hv hτ (ih hΓΔ) hc
  | pairBot hv hτ _ _ hc ih₁ ih₂ =>
      exact .pairBot hv hτ (ih₁ hΓΔ) (ih₂ hΓΔ) hc
  | mutBorrowBot hv hτ _ hc ih => exact .mutBorrowBot hv hτ (ih hΓΔ) hc
  | shrBorrowBot hv hτ hEl hpe _ hc ih =>
      exact .shrBorrowBot hv hτ hEl hpe (ih hΓΔ) hc
  | bot hv hτ hc => exact .bot hv hτ hc
  | botSkip hv _ ih => exact .botSkip hv (ih hΓΔ)
  | mutLoanDeadLeft hv hd hs =>
      exact .mutLoanDeadLeft hv (hΓΔ.lftDead hd) (hs.mono hΓΔ)
  | shrLoanLeft hv _ ih => exact .shrLoanLeft hv (ih hΓΔ)
  | mutLoanRight hτ _ ih => exact .mutLoanRight hτ (ih (hΓΔ.kill _))
  | shrLoanDeadRight hτ hd _ ih =>
      exact .shrLoanDeadRight hτ (hΓΔ.lftDead hd) (ih hΓΔ)

/-- A direct derivation ending in bottom can change the bottom annotation to any
    compatible type. -/
theorem SharedSubtypeVT.bot_retarget {Γ : LftCtx} {Ω : Env}
    {v : Value} {τ τ' : BC.Value}
    (h : SharedSubtypeVT Γ Ω v (.bot τ))
    (hc : BC.Compat τ τ') :
    SharedSubtypeVT Γ Ω v (.bot τ') := by
  have key : ∀ {Γ : LftCtx} {Ω : Env} {v : Value}
      {t τ τ' : BC.Value},
      SharedSubtypeVT Γ Ω v t →
      t = .bot τ →
      BC.Compat τ τ' →
      SharedSubtypeVT Γ Ω v (.bot τ') := by
    intro Γ Ω v t τ τ' h ht hc
    induction h generalizing τ τ' with
    | litBot hv hτ hc₀ =>
        subst hτ
        injection ht with eτ
        subst eτ
        exact .litBot hv rfl (BC.Compat.trans hc₀ hc)
    | boxBot hv hτ hinner hc₀ _ =>
        subst hτ
        injection ht with eτ
        subst eτ
        exact .boxBot hv rfl hinner (BC.Compat.trans hc₀ hc)
    | pairBot hv hτ h₁ h₂ hc₀ _ _ =>
        subst hτ
        injection ht with eτ
        subst eτ
        exact .pairBot hv rfl h₁ h₂ (BC.Compat.trans hc₀ hc)
    | mutBorrowBot hv hτ hinner hc₀ _ =>
        subst hτ
        injection ht with eτ
        subst eτ
        exact .mutBorrowBot hv rfl hinner (BC.Compat.trans hc₀ hc)
    | shrBorrowBot hv hτ hEl hpe hinner hc₀ _ =>
        subst hτ
        injection ht with eτ
        subst eτ
        exact .shrBorrowBot hv rfl hEl hpe hinner (BC.Compat.trans hc₀ hc)
    | bot hv hτ hc₀ =>
        subst hτ
        injection ht with eτ
        subst eτ
        exact .bot hv rfl (BC.Compat.trans hc₀ hc)
    | botSkip hv hinner ih =>
        exact .botSkip hv (ih ht hc)
    | virtualMutLoanLeft hv hd hinner ih =>
        exact .virtualMutLoanLeft hv hd (ih ht hc)
    | virtualMutLoanDeadLeft hv hd hs =>
        rw [ht] at hs
        have hsrc : BC.Compat _ τ' :=
          BC.Compat.trans
            (BC.Compat.symm (BC.Compat.bot_left (BC.Compat.symm hs.toCompat)))
            hc
        exact .virtualMutLoanDeadLeft hv hd
          (hs.retarget hsrc)
    | mutLoanDeadLeft hv hd hs =>
        rw [ht] at hs
        have hsrc : BC.Compat _ τ' :=
          BC.Compat.trans
            (BC.Compat.symm (BC.Compat.bot_left (BC.Compat.symm hs.toCompat)))
            hc
        exact .mutLoanDeadLeft hv hd
          (hs.retarget hsrc)
    | shrLoanLeft hv hinner ih =>
        exact .shrLoanLeft hv (ih ht hc)
    | _ => simp_all [BC.Literal.Val.toType]
  exact key h rfl hc

set_option maxRecDepth 10000 in
theorem SharedSubtypeVT.forget_mono {Γ : LftCtx} {Ω : Env}
    {v : Value} {τ : BC.Value}
    (h : SharedSubtypeVT Γ Ω v τ)
    (hd : BC.SharedSubtype Γ τ (.bot τ)) :
    SharedSubtypeVT Γ Ω v (.bot τ) := by
  induction h with
  | lit hv hτ hty =>
      subst hv
      subst hτ
      exact .litBot rfl rfl (hty ▸ BC.Compat.refl)
  | pair hv hτ h₁ h₂ ih₁ ih₂ =>
      subst hv
      subst hτ
      cases hd with
      | pairBot he0 he1 _ hd₁ hd₂ =>
          injection he0 with e₁ e₂
          subst e₁
          subst e₂
          injection he1 with eb
          subst eb
          exact .pairBot rfl rfl (ih₁ hd₁) (ih₂ hd₂) BC.Compat.refl
      | _ => simp_all
  | mutBorrow hv hτ hle hc hcur _ =>
      subst hv
      subst hτ
      exact .mutBorrowBot rfl rfl hcur
        (BC.SharedSubtype.mutBorrow rfl rfl hle hc
          (BC.SharedSubtype.refl rfl)).toCompat
  | shrBorrow hv hτ hEl hpe hinner hle _ =>
      subst hv
      subst hτ
      exact .shrBorrowBot rfl rfl hEl hpe hinner
        (BC.SharedSubtype.shrBorrow rfl rfl hle
          (BC.SharedSubtype.refl rfl)).toCompat
  | @mutLoan Γ Ω v τ ℓ α β τ₀ τ' hv hτ hle hs =>
      subst hv
      subst hτ
      cases hd with
      | mutLoanDeadLeft he0 he1 hdead hdrop =>
          injection he0 with eβ eτ
          subst eβ
          subst eτ
          subst he1
          exact .mutLoanDeadLeft rfl (BC.LftDead.leDead hdead hle)
            (BC.SharedSubtype.trans
              (hs.mono (BC.Ctx.Le.kill_dead hdead)) hdrop)
      | _ => simp_all
  | @virtualMutLoan Γ Ω v τ α β v_inner τ₀ τ' hv hτ hle hs =>
      subst hv
      subst hτ
      cases hd with
      | mutLoanDeadLeft he0 he1 hdead hdrop =>
          injection he0 with eβ eτ
          subst eβ
          subst eτ
          subst he1
          exact .virtualMutLoanDeadLeft rfl
            (BC.LftDead.leDead hdead hle)
            (BC.SharedSubtype.trans
              (hs.mono (BC.Ctx.Le.kill_dead hdead)) hdrop)
      | _ => simp_all
  | @virtualMutLoanSkip Γ Ω v τ α β v_inner τ₀ τ'
      hv hτ hle hinner ih =>
      subst hv
      subst hτ
      cases hd with
      | mutLoanDeadLeft he0 he1 hdead hdrop =>
          injection he0 with eβ eτ
          subst eβ
          subst eτ
          subst he1
          have hdrop' : BC.SharedSubtype (Γ.kill β) τ' (.bot τ') :=
            (BC.SharedSubtype.retarget hdrop BC.Compat.refl).mono
              (BC.Ctx.Le.kill_self Γ β)
          have hinner' :=
            (ih hdrop').bot_retarget
              (BC.Compat.symm
                (BC.Compat.mutLoan (α := β) rfl BC.Compat.refl))
          exact .virtualMutLoanLeft rfl
            (BC.LftDead.leDead hdead hle)
            (hinner'.mono (BC.Ctx.Le.kill_dead hdead))
      | _ => simp_all
  | virtualMutLoanLeft hv hdead hinner ih =>
      exact .virtualMutLoanLeft hv hdead (ih hd)
  | virtualMutLoanDeadLeft hv hdead hs =>
      exact .virtualMutLoanDeadLeft hv hdead
        (BC.SharedSubtype.trans hs hd)
  | @shrLoan Γ Ω v τ ℓ α β v_inner τ' hv hτ hle hinner ih =>
      subst hv
      subst hτ
      cases hd with
      | shrLoanLeft he0 he1 hdrop =>
          injection he0 with eβ eτ
          subst eβ
          subst eτ
          subst he1
          have hdrop' : BC.SharedSubtype Γ τ' (.bot τ') :=
            BC.SharedSubtype.retarget hdrop BC.Compat.refl
          exact .shrLoanLeft rfl
            ((ih hdrop').bot_retarget
              (BC.Compat.symm
                (BC.Compat.shrLoan (α := β) rfl BC.Compat.refl)))
      | _ => simp_all
  | box hv hτ hinner ih =>
      subst hv
      subst hτ
      cases hd with
      | boxBot he0 he1 _ hdrop =>
          injection he0 with eτ
          subst eτ
          injection he1 with eb
          subst eb
          exact .boxBot rfl rfl (ih hdrop) BC.Compat.refl
      | _ => simp_all
  | litBot hv hτ hc =>
      subst hτ
      exact .litBot hv rfl
        (BC.Compat.trans hc
          (BC.Compat.symm (BC.Compat.bot rfl BC.Compat.refl)))
  | boxBot hv hτ hinner hc =>
      subst hτ
      exact .boxBot hv rfl hinner
        (BC.Compat.trans hc
          (BC.Compat.symm (BC.Compat.bot rfl BC.Compat.refl)))
  | pairBot hv hτ h₁ h₂ hc =>
      subst hτ
      exact .pairBot hv rfl h₁ h₂
        (BC.Compat.trans hc
          (BC.Compat.symm (BC.Compat.bot rfl BC.Compat.refl)))
  | mutBorrowBot hv hτ hinner hc =>
      subst hτ
      exact .mutBorrowBot hv rfl hinner
        (BC.Compat.trans hc
          (BC.Compat.symm (BC.Compat.bot rfl BC.Compat.refl)))
  | shrBorrowBot hv hτ hEl hpe hinner hc =>
      subst hτ
      exact .shrBorrowBot hv rfl hEl hpe hinner
        (BC.Compat.trans hc
          (BC.Compat.symm (BC.Compat.bot rfl BC.Compat.refl)))
  | bot hv hτ hc =>
      subst hτ
      exact .bot hv rfl
        (BC.Compat.trans hc
          (BC.Compat.symm (BC.Compat.bot rfl BC.Compat.refl)))
  | botSkip hv hinner ih =>
      exact .botSkip hv (ih hd)
  | mutLoanDeadLeft hv hdead hs =>
      exact .mutLoanDeadLeft hv hdead
        (BC.SharedSubtype.trans hs hd)
  | shrLoanLeft hv hinner ih =>
      exact .shrLoanLeft hv (ih hd)
  | @mutLoanRight Γ Ω v τ α τ' hτ hinner ih =>
      subst hτ
      cases hd with
      | mutLoanDeadLeft he0 he1 hdead hdrop =>
          injection he0 with eα eτ
          subst eα
          subst eτ
          subst he1
          have hdrop' : BC.SharedSubtype (Γ.kill α) τ' (.bot τ') :=
            (BC.SharedSubtype.retarget hdrop BC.Compat.refl).mono
              (BC.Ctx.Le.kill_self Γ α)
          exact ((ih hdrop').mono (BC.Ctx.Le.kill_dead hdead)).bot_retarget
            (BC.Compat.symm
              (BC.Compat.mutLoan (α := α) rfl BC.Compat.refl))
      | _ => simp_all
  | @shrLoanDeadRight Γ Ω v τ α τ' hτ hdead hinner ih =>
      subst hτ
      cases hd with
      | shrLoanLeft he0 he1 hdrop =>
          injection he0 with eα eτ
          subst eα
          subst eτ
          subst he1
          have hdrop' : BC.SharedSubtype Γ τ' (.bot τ') :=
            BC.SharedSubtype.retarget hdrop BC.Compat.refl
          exact (ih hdrop').bot_retarget
            (BC.Compat.symm
              (BC.Compat.shrLoan (α := α) rfl BC.Compat.refl))
      | _ => simp_all

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 10000 in
theorem SharedSubtypeVT.trans {Γ : LftCtx} {Ω : Env} {v : Value}
    {τ τ' : BC.Value}
    (h : SharedSubtypeVT Γ Ω v τ)
    (h' : BC.SharedSubtype Γ τ τ') :
    SharedSubtypeVT Γ Ω v τ' := by
  have key : ∀ n m : Nat, ∀ {Γ : LftCtx} {Ω : Env} {v : Value}
      {τ τ' : BC.Value},
      SharedSubtypeVT Γ Ω v τ →
      BC.SharedSubtype Γ τ τ' →
      sizeOf τ + sizeOf τ' < n →
      sizeOf v < m →
      SharedSubtypeVT Γ Ω v τ' := by
    intro n
    induction n with
    | zero =>
        intro m Γ Ω v τ τ' h h' hlt hvlt
        exact absurd hlt (Nat.not_lt_zero _)
    | succ n ihType =>
      intro m
      induction m with
      | zero =>
        intro Γ Ω v τ τ' h h' hlt hvlt
        exact absurd hvlt (Nat.not_lt_zero _)
      | succ m ihSource =>
        intro Γ Ω v τ τ' h h' hlt hvlt
        have ih : ∀ {Γ : LftCtx} {Ω : Env} {v : Value}
            {τ τ' : BC.Value},
            SharedSubtypeVT Γ Ω v τ →
            BC.SharedSubtype Γ τ τ' →
            sizeOf τ + sizeOf τ' < n →
            SharedSubtypeVT Γ Ω v τ' := by
          intro Γ Ω v τ τ' h h' hlt'
          exact ihType (sizeOf v + 1) h h' hlt' (Nat.lt_succ_self _)
        have ihSame : ∀ {v' : Value},
            SharedSubtypeVT Γ Ω v' τ →
            BC.SharedSubtype Γ τ τ' →
            sizeOf v' < m →
            SharedSubtypeVT Γ Ω v' τ' := by
          intro v' h₀ h₁ hv'
          exact ihSource h₀ h₁ hlt hv'
        cases h with
        | lit hv hτ hty =>
            have hbase : SharedSubtypeVT Γ Ω v τ :=
              SharedSubtypeVT.lit hv hτ hty
            cases h' with
            | refl he => subst he; exact hbase
            | litBot he0 he1 hc =>
                subst he0; subst he1
                have heq := hτ.trans hty
                exact SharedSubtypeVT.litBot hv rfl (heq ▸ hc)
            | mutLoanRight he0 he1 hr =>
                subst he0; subst he1
                exact SharedSubtypeVT.mutLoanRight rfl
                  (ih (hbase.mono (BC.Ctx.Le.kill_self Γ _)) hr
                    (by simp at hlt ⊢; omega))
            | shrLoanDeadRight he0 he1 hd hr =>
                subst he0; subst he1
                exact SharedSubtypeVT.shrLoanDeadRight rfl hd
                  (ih hbase hr (by simp at hlt ⊢; omega))
            | _ => simp_all [BC.Literal.Val.toType]
        | @pair _ _ _ _ v₁ v₂ τ₁ τ₂ hv hτ h₁ h₂ =>
            subst hv
            have hbase := SharedSubtypeVT.pair rfl hτ h₁ h₂
            subst hτ
            cases h' with
            | refl he => subst he; exact hbase
            | pair he0 he1 hs₁ hs₂ =>
                injection he0 with e₁ e₂
                subst e₁; subst e₂; subst he1
                exact SharedSubtypeVT.pair rfl rfl
                  (ih h₁ hs₁ (by simp at hlt ⊢; omega))
                  (ih h₂ hs₂ (by simp at hlt ⊢; omega))
            | @pairBot _ _ _ _ _ τ_b he0 he1 hc hs₁ hs₂ =>
                injection he0 with e₁ e₂
                subst e₁; subst e₂; subst he1
                exact SharedSubtypeVT.pairBot rfl rfl
                  (h₁.forget_mono hs₁)
                  (h₂.forget_mono hs₂) hc
            | mutLoanRight he0 he1 hr =>
                subst he0; subst he1
                exact SharedSubtypeVT.mutLoanRight rfl
                  (ih (hbase.mono (BC.Ctx.Le.kill_self Γ _)) hr
                    (by simp at hlt ⊢; omega))
            | shrLoanDeadRight he0 he1 hd hr =>
                subst he0; subst he1
                exact SharedSubtypeVT.shrLoanDeadRight rfl hd
                  (ih hbase hr (by simp at hlt ⊢; omega))
            | _ => simp_all
        | @mutBorrow _ _ _ _ ℓ α β τ_p τ'_p τ'_c v_c
            hv hτ hle hc hcur =>
            subst hv
            have hbase : SharedSubtypeVT Γ Ω
                (.mutBorrow ℓ α τ_p v_c) τ :=
              SharedSubtypeVT.mutBorrow rfl hτ hle hc hcur
            subst hτ
            cases h' with
            | refl he => subst he; exact hbase
            | mutBorrow he0 he1 hle' hc' hcur' =>
                injection he0 with eα ep ec
                subst eα; subst ep; subst ec; subst he1
                exact SharedSubtypeVT.mutBorrow rfl rfl
                  (BC.LftLe.trans hle' hle)
                  (BC.Compat.trans hc hc')
                  (ih hcur hcur' (by simp at hlt ⊢; omega))
            | mutBorrowBot he0 he1 hc' =>
                injection he0 with eα ep ec
                subst eα; subst ep; subst ec; subst he1
                exact SharedSubtypeVT.mutBorrowBot rfl rfl hcur
                  (BC.Compat.trans
                    (BC.SharedSubtype.mutBorrow rfl rfl hle hc
                      (BC.SharedSubtype.refl rfl)).toCompat hc')
            | mutLoanRight he0 he1 hr =>
                subst he0; subst he1
                exact SharedSubtypeVT.mutLoanRight rfl
                  (ih (hbase.mono (BC.Ctx.Le.kill_self Γ _)) hr
                    (by simp at hlt ⊢; omega))
            | shrLoanDeadRight he0 he1 hd hr =>
                subst he0; subst he1
                exact SharedSubtypeVT.shrLoanDeadRight rfl hd
                  (ih hbase hr (by simp at hlt ⊢; omega))
            | _ => simp_all
        | @shrBorrow _ _ _ _ ℓ P α α' β τ_b τ_mid π π' v_l v_a
            hv hτ hEl hpe hinner hle =>
            subst hv
            have hbase : SharedSubtypeVT Γ Ω
                (.shrBorrow ℓ P α τ_b) τ :=
              SharedSubtypeVT.shrBorrow rfl hτ hEl hpe hinner hle
            subst hτ
            cases h' with
            | refl he => subst he; exact hbase
            | shrBorrow he0 he1 hle' hinner' =>
                injection he0 with eα eτ
                subst eα; subst eτ; subst he1
                exact SharedSubtypeVT.shrBorrow rfl rfl hEl hpe
                  (ih hinner hinner' (by simp at hlt ⊢; omega))
                  (BC.LftLe.trans hle' hle)
            | shrBorrowBot he0 he1 hc' =>
                injection he0 with eα eτ
                subst eα; subst eτ; subst he1
                exact SharedSubtypeVT.shrBorrowBot rfl rfl hEl hpe hinner
                  (BC.Compat.trans
                    (BC.SharedSubtype.shrBorrow rfl rfl hle
                      (BC.SharedSubtype.refl rfl)).toCompat hc')
            | mutLoanRight he0 he1 hr =>
                subst he0; subst he1
                exact SharedSubtypeVT.mutLoanRight rfl
                  (ih (hbase.mono (BC.Ctx.Le.kill_self Γ _)) hr
                    (by simp at hlt ⊢; omega))
            | shrLoanDeadRight he0 he1 hd hr =>
                subst he0; subst he1
                exact SharedSubtypeVT.shrLoanDeadRight rfl hd
                  (ih hbase hr (by simp at hlt ⊢; omega))
            | _ => simp_all
        | @mutLoan _ _ _ _ ℓ α β τ₀ τ_mid hv hτ hle hs =>
            subst hv
            have hbase : SharedSubtypeVT Γ Ω (.mutLoan ℓ α τ₀) τ :=
              SharedSubtypeVT.mutLoan rfl hτ hle hs
            subst hτ
            cases h' with
            | refl he => subst he; exact hbase
            | mutLoan he0 he1 hle' hs' =>
                injection he0 with eα eτ
                subst eα; subst eτ; subst he1
                exact SharedSubtypeVT.mutLoan rfl rfl
                  (BC.LftLe.trans hle hle')
                  (BC.SharedSubtype.trans
                    (hs.mono (BC.Ctx.Le.kill_le hle')) hs')
            | mutLoanDeadLeft he0 he1 hd hs' =>
                injection he0 with eα eτ
                subst eα; subst eτ; subst he1
                exact SharedSubtypeVT.mutLoanDeadLeft rfl
                  (BC.LftDead.leDead hd hle)
                  (BC.SharedSubtype.trans
                    (hs.mono (BC.Ctx.Le.kill_dead hd)) hs')
            | mutLoanRight he0 he1 hr =>
                subst he0; subst he1
                exact SharedSubtypeVT.mutLoanRight rfl
                  (ih (hbase.mono (BC.Ctx.Le.kill_self Γ _)) hr
                    (by simp at hlt ⊢; omega))
            | shrLoanDeadRight he0 he1 hd hr =>
                subst he0; subst he1
                exact SharedSubtypeVT.shrLoanDeadRight rfl hd
                  (ih hbase hr (by simp at hlt ⊢; omega))
            | _ => simp_all
        | @virtualMutLoan _ _ _ _ α β v_inner τ₀ τ_mid
            hv hτ hle hs =>
            subst hv
            have hbase : SharedSubtypeVT Γ Ω
                (.virtualMutLoan α v_inner τ₀) τ :=
              SharedSubtypeVT.virtualMutLoan rfl hτ hle hs
            subst hτ
            cases h' with
            | refl he => subst he; exact hbase
            | mutLoan he0 he1 hle' hs' =>
                injection he0 with eα eτ
                subst eα; subst eτ; subst he1
                exact SharedSubtypeVT.virtualMutLoan rfl rfl
                  (BC.LftLe.trans hle hle')
                  (BC.SharedSubtype.trans
                    (hs.mono (BC.Ctx.Le.kill_le hle')) hs')
            | mutLoanDeadLeft he0 he1 hd hs' =>
                injection he0 with eα eτ
                subst eα; subst eτ; subst he1
                exact SharedSubtypeVT.virtualMutLoanDeadLeft rfl
                  (BC.LftDead.leDead hd hle)
                  (BC.SharedSubtype.trans
                    (hs.mono (BC.Ctx.Le.kill_dead hd)) hs')
            | mutLoanRight he0 he1 hr =>
                subst he0; subst he1
                exact SharedSubtypeVT.mutLoanRight rfl
                  (ih (hbase.mono (BC.Ctx.Le.kill_self Γ _)) hr
                    (by simp at hlt ⊢; omega))
            | shrLoanDeadRight he0 he1 hd hr =>
                subst he0; subst he1
                exact SharedSubtypeVT.shrLoanDeadRight rfl hd
                  (ih hbase hr (by simp at hlt ⊢; omega))
            | _ => simp_all
        | @virtualMutLoanSkip _ _ _ _ α β v_inner τ₀ τ_mid
            hv hτ hle₀ hinner =>
            subst hv
            have hbase : SharedSubtypeVT Γ Ω
                (.virtualMutLoan α v_inner τ₀) τ :=
              SharedSubtypeVT.virtualMutLoanSkip rfl hτ hle₀ hinner
            subst hτ
            cases h' with
            | refl he => subst he; exact hbase
            | mutLoan he0 he1 hle hs =>
                injection he0 with eα eτ
                subst eα; subst eτ; subst he1
                exact SharedSubtypeVT.virtualMutLoanSkip rfl rfl
                  (BC.LftLe.trans hle₀ hle)
                  (ih (hinner.mono (BC.Ctx.Le.kill_le hle)) hs
                    (by simp at hlt ⊢; omega))
            | mutLoanDeadLeft he0 he1 hd hs =>
                injection he0 with eα eτ
                subst eα; subst eτ; subst he1
                exact SharedSubtypeVT.virtualMutLoanLeft rfl
                  (BC.LftDead.leDead hd hle₀)
                  (ih (hinner.mono (BC.Ctx.Le.kill_dead hd)) hs
                    (by simp at hlt ⊢; omega))
            | mutLoanRight he0 he1 hr =>
                subst he0; subst he1
                exact SharedSubtypeVT.mutLoanRight rfl
                  (ih (hbase.mono (BC.Ctx.Le.kill_self Γ _)) hr
                    (by simp at hlt ⊢; omega))
            | shrLoanDeadRight he0 he1 hd hr =>
                subst he0; subst he1
                exact SharedSubtypeVT.shrLoanDeadRight rfl hd
                  (ih hbase hr (by simp at hlt ⊢; omega))
            | _ => simp_all
        | virtualMutLoanLeft hv hd hinner =>
            subst hv
            exact SharedSubtypeVT.virtualMutLoanLeft rfl hd
              (ihSame hinner h' (by simp at hvlt ⊢; omega))
        | virtualMutLoanDeadLeft hv hd hs =>
            subst hv
            exact SharedSubtypeVT.virtualMutLoanDeadLeft rfl hd
              (BC.SharedSubtype.trans hs h')
        | @shrLoan _ _ _ _ ℓ α β v_inner τ_mid hv hτ hle hinner =>
            subst hv
            have hbase : SharedSubtypeVT Γ Ω
                (.shrLoan ℓ α v_inner) τ :=
              SharedSubtypeVT.shrLoan rfl hτ hle hinner
            subst hτ
            cases h' with
            | refl he => subst he; exact hbase
            | shrLoan he0 he1 hle' hinner' =>
                injection he0 with eα eτ
                subst eα; subst eτ; subst he1
                exact SharedSubtypeVT.shrLoan rfl rfl
                  (BC.LftLe.trans hle' hle)
                  (ih hinner hinner' (by simp at hlt ⊢; omega))
            | shrLoanLeft he0 he1 hinner' =>
                injection he0 with eα eτ
                subst eα; subst eτ; subst he1
                exact SharedSubtypeVT.shrLoanLeft rfl
                  (ih hinner hinner' (by simp at hlt ⊢; omega))
            | mutLoanRight he0 he1 hr =>
                subst he0; subst he1
                exact SharedSubtypeVT.mutLoanRight rfl
                  (ih (hbase.mono (BC.Ctx.Le.kill_self Γ _)) hr
                    (by simp at hlt ⊢; omega))
            | shrLoanDeadRight he0 he1 hd hr =>
                subst he0; subst he1
                exact SharedSubtypeVT.shrLoanDeadRight rfl hd
                  (ih hbase hr (by simp at hlt ⊢; omega))
            | _ => simp_all
        | box hv hτ hinner =>
            subst hv
            have hbase := SharedSubtypeVT.box rfl hτ hinner
            subst hτ
            cases h' with
            | refl he => subst he; exact hbase
            | box he0 he1 hinner' =>
                injection he0 with eτ
                subst eτ; subst he1
                exact SharedSubtypeVT.box rfl rfl
                  (ih hinner hinner' (by simp at hlt ⊢; omega))
            | @boxBot _ _ _ _ τ_b he0 he1 hc hdrop =>
                injection he0 with eτ
                subst eτ; subst he1
                exact SharedSubtypeVT.boxBot rfl rfl
                  (hinner.forget_mono hdrop) hc
            | mutLoanRight he0 he1 hr =>
                subst he0; subst he1
                exact SharedSubtypeVT.mutLoanRight rfl
                  (ih (hbase.mono (BC.Ctx.Le.kill_self Γ _)) hr
                    (by simp at hlt ⊢; omega))
            | shrLoanDeadRight he0 he1 hd hr =>
                subst he0; subst he1
                exact SharedSubtypeVT.shrLoanDeadRight rfl hd
                  (ih hbase hr (by simp at hlt ⊢; omega))
            | _ => simp_all
        | @litBot _ _ _ _ lv τ_b hv hτ hc =>
            subst hv
            have hbase : SharedSubtypeVT Γ Ω (.lit lv) τ :=
              SharedSubtypeVT.litBot rfl hτ hc
            subst hτ
            cases h' with
            | refl he => subst he; exact hbase
            | botBot he0 he1 hc' =>
                injection he0 with eτ
                subst eτ; subst he1
                exact SharedSubtypeVT.litBot rfl rfl (BC.Compat.trans hc hc')
            | mutLoanRight he0 he1 hr =>
                subst he0; subst he1
                exact SharedSubtypeVT.mutLoanRight rfl
                  (ih (hbase.mono (BC.Ctx.Le.kill_self Γ _)) hr
                    (by simp at hlt ⊢; omega))
            | shrLoanDeadRight he0 he1 hd hr =>
                subst he0; subst he1
                exact SharedSubtypeVT.shrLoanDeadRight rfl hd
                  (ih hbase hr (by simp at hlt ⊢; omega))
            | _ => simp_all
        | boxBot hv hτ hdrop hc =>
            subst hv
            have hbase := SharedSubtypeVT.boxBot rfl hτ hdrop hc
            subst hτ
            cases h' with
            | refl he => subst he; exact hbase
            | botBot he0 he1 hc' =>
                injection he0 with eτ
                subst eτ; subst he1
                exact SharedSubtypeVT.boxBot rfl rfl hdrop
                  (BC.Compat.trans hc hc')
            | mutLoanRight he0 he1 hr =>
                subst he0; subst he1
                exact SharedSubtypeVT.mutLoanRight rfl
                  (ih (hbase.mono (BC.Ctx.Le.kill_self Γ _)) hr
                    (by simp at hlt ⊢; omega))
            | shrLoanDeadRight he0 he1 hd hr =>
                subst he0; subst he1
                exact SharedSubtypeVT.shrLoanDeadRight rfl hd
                  (ih hbase hr (by simp at hlt ⊢; omega))
            | _ => simp_all
        | pairBot hv hτ hdrop₁ hdrop₂ hc =>
            subst hv
            have hbase := SharedSubtypeVT.pairBot rfl hτ hdrop₁ hdrop₂ hc
            subst hτ
            cases h' with
            | refl he => subst he; exact hbase
            | botBot he0 he1 hc' =>
                injection he0 with eτ
                subst eτ; subst he1
                exact SharedSubtypeVT.pairBot rfl rfl hdrop₁ hdrop₂
                  (BC.Compat.trans hc hc')
            | mutLoanRight he0 he1 hr =>
                subst he0; subst he1
                exact SharedSubtypeVT.mutLoanRight rfl
                  (ih (hbase.mono (BC.Ctx.Le.kill_self Γ _)) hr
                    (by simp at hlt ⊢; omega))
            | shrLoanDeadRight he0 he1 hd hr =>
                subst he0; subst he1
                exact SharedSubtypeVT.shrLoanDeadRight rfl hd
                  (ih hbase hr (by simp at hlt ⊢; omega))
            | _ => simp_all
        | @mutBorrowBot _ _ _ _ ℓ α τ_p τ_c τ_b v_c
            hv hτ hinner hc =>
            subst hv
            have hbase : SharedSubtypeVT Γ Ω
                (.mutBorrow ℓ α τ_p v_c) τ :=
              SharedSubtypeVT.mutBorrowBot rfl hτ hinner hc
            subst hτ
            cases h' with
            | refl he => subst he; exact hbase
            | botBot he0 he1 hc' =>
                injection he0 with eτ
                subst eτ; subst he1
                exact SharedSubtypeVT.mutBorrowBot rfl rfl hinner
                  (BC.Compat.trans hc hc')
            | mutLoanRight he0 he1 hr =>
                subst he0; subst he1
                exact SharedSubtypeVT.mutLoanRight rfl
                  (ih (hbase.mono (BC.Ctx.Le.kill_self Γ _)) hr
                    (by simp at hlt ⊢; omega))
            | shrLoanDeadRight he0 he1 hd hr =>
                subst he0; subst he1
                exact SharedSubtypeVT.shrLoanDeadRight rfl hd
                  (ih hbase hr (by simp at hlt ⊢; omega))
            | _ => simp_all
        | @shrBorrowBot _ _ _ _ ℓ P α α' τ_ann τ_b τ_inner
            π π' v_l v_a hv hτ hEl hpe hinner hc =>
            subst hv
            have hbase : SharedSubtypeVT Γ Ω
                (.shrBorrow ℓ P α τ_ann) τ :=
              SharedSubtypeVT.shrBorrowBot rfl hτ hEl hpe hinner hc
            subst hτ
            cases h' with
            | refl he => subst he; exact hbase
            | botBot he0 he1 hc' =>
                injection he0 with eτ
                subst eτ; subst he1
                exact SharedSubtypeVT.shrBorrowBot rfl rfl hEl hpe hinner
                  (BC.Compat.trans hc hc')
            | mutLoanRight he0 he1 hr =>
                subst he0; subst he1
                exact SharedSubtypeVT.mutLoanRight rfl
                  (ih (hbase.mono (BC.Ctx.Le.kill_self Γ _)) hr
                    (by simp at hlt ⊢; omega))
            | shrLoanDeadRight he0 he1 hd hr =>
                subst he0; subst he1
                exact SharedSubtypeVT.shrLoanDeadRight rfl hd
                  (ih hbase hr (by simp at hlt ⊢; omega))
            | _ => simp_all
        | @bot _ _ _ _ v_inner τ₀ τ_b hv hτ hc =>
            subst hv
            have hbase : SharedSubtypeVT Γ Ω
                (.bot v_inner τ₀) τ :=
              SharedSubtypeVT.bot rfl hτ hc
            subst hτ
            cases h' with
            | refl he => subst he; exact hbase
            | botBot he0 he1 hc' =>
                injection he0 with eτ
                subst eτ; subst he1
                exact SharedSubtypeVT.bot rfl rfl (BC.Compat.trans hc hc')
            | mutLoanRight he0 he1 hr =>
                subst he0; subst he1
                exact SharedSubtypeVT.mutLoanRight rfl
                  (ih (hbase.mono (BC.Ctx.Le.kill_self Γ _)) hr
                    (by simp at hlt ⊢; omega))
            | shrLoanDeadRight he0 he1 hd hr =>
                subst he0; subst he1
                exact SharedSubtypeVT.shrLoanDeadRight rfl hd
                  (ih hbase hr (by simp at hlt ⊢; omega))
            | _ => simp_all
        | botSkip hv hinner =>
            subst hv
            exact SharedSubtypeVT.botSkip rfl
              (ihSame hinner h' (by simp at hvlt ⊢; omega))
        | mutLoanDeadLeft hv hd hs =>
            subst hv
            exact SharedSubtypeVT.mutLoanDeadLeft rfl hd
              (BC.SharedSubtype.trans hs h')
        | shrLoanLeft hv hinner =>
            subst hv
            exact SharedSubtypeVT.shrLoanLeft rfl
              (ihSame hinner h' (by simp at hvlt ⊢; omega))
        | mutLoanRight hτ hinner =>
            have hbase := SharedSubtypeVT.mutLoanRight hτ hinner
            subst hτ
            cases h' with
            | refl he => subst he; exact hbase
            | mutLoan he0 he1 hle hs =>
                injection he0 with eα eτ
                subst eα; subst eτ; subst he1
                exact SharedSubtypeVT.mutLoanRight rfl
                  (ih (hinner.mono (BC.Ctx.Le.kill_le hle)) hs
                    (by simp at hlt ⊢; omega))
            | mutLoanDeadLeft he0 he1 hd hs =>
                injection he0 with eα eτ
                subst eα; subst eτ; subst he1
                exact ih (hinner.mono (BC.Ctx.Le.kill_dead hd)) hs
                  (by simp at hlt ⊢; omega)
            | mutLoanRight he0 he1 hr =>
                subst he0; subst he1
                exact SharedSubtypeVT.mutLoanRight rfl
                  (ih (hbase.mono (BC.Ctx.Le.kill_self Γ _)) hr
                    (by simp at hlt ⊢; omega))
            | shrLoanDeadRight he0 he1 hd hr =>
                subst he0; subst he1
                exact SharedSubtypeVT.shrLoanDeadRight rfl hd
                  (ih hbase hr (by simp at hlt ⊢; omega))
            | _ => simp_all
        | shrLoanDeadRight hτ hd hinner =>
            have hbase := SharedSubtypeVT.shrLoanDeadRight hτ hd hinner
            subst hτ
            cases h' with
            | refl he => subst he; exact hbase
            | shrLoan he0 he1 hle hs =>
                injection he0 with eα eτ
                subst eα; subst eτ; subst he1
                exact SharedSubtypeVT.shrLoanDeadRight rfl
                  (BC.LftDead.leDead hd hle)
                  (ih hinner hs (by simp at hlt ⊢; omega))
            | shrLoanLeft he0 he1 hs =>
                injection he0 with eα eτ
                subst eα; subst eτ; subst he1
                exact ih hinner hs (by simp at hlt ⊢; omega)
            | mutLoanRight he0 he1 hr =>
                subst he0; subst he1
                exact SharedSubtypeVT.mutLoanRight rfl
                  (ih (hbase.mono (BC.Ctx.Le.kill_self Γ _)) hr
                    (by simp at hlt ⊢; omega))
            | shrLoanDeadRight he0 he1 hd' hr =>
                subst he0; subst he1
                exact SharedSubtypeVT.shrLoanDeadRight rfl hd'
                  (ih hbase hr (by simp at hlt ⊢; omega))
            | _ => simp_all
  exact key (sizeOf τ + sizeOf τ' + 1) (sizeOf v + 1) h h'
    (Nat.lt_succ_self _) (Nat.lt_succ_self _)

end BorrowCheck.LLBCA
