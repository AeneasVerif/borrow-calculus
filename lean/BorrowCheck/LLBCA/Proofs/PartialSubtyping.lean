import BorrowCheck.LLBCA.Reorganization
import BorrowCheck.LLBCA.SharedSubtyping
import BorrowCheck.LLBCA.Proofs.Subtyping

namespace BorrowCheck.BC

namespace Legacy

mutual

inductive PartialSubtype : LftCtx → Value → Value → Prop where
  | refl : ∀ {Γ : LftCtx} {τ τ' : Value},
      τ = τ' →
      PartialSubtype Γ τ τ'
  | mutBorrow : ∀ {Γ : LftCtx} {τ τ' : Value}
      {α β : Lifetime} {τ_p τ'_p τ_c τ'_c : Value},
      τ = .mutBorrow α τ_p τ_c →
      τ' = .mutBorrow β τ'_p τ'_c →
      LftGe Γ α β →
      Compat τ_p τ'_p →
      PartialSubtype Γ τ_c τ'_c →
      PartialSubtype Γ τ τ'
  | shrBorrow : ∀ {Γ : LftCtx} {τ τ' : Value}
      {α β : Lifetime} {σ σ' : Value},
      τ = .shrBorrow α σ →
      τ' = .shrBorrow β σ' →
      LftGe Γ α β →
      SharedSubtype Γ σ σ' →
      PartialSubtype Γ τ τ'
  | mutLoan : ∀ {Γ : LftCtx} {τ τ' : Value}
      {α β : Lifetime} {σ σ' : Value},
      τ = .mutLoan α σ →
      τ' = .mutLoan β σ' →
      LftLe Γ α β →
      PartialSubtype Γ σ σ' →
      PartialSubtype Γ τ τ'
  | shrLoan : ∀ {Γ : LftCtx} {τ τ' : Value}
      {α β : Lifetime} {σ σ' : Value},
      τ = .shrLoan α σ →
      τ' = .shrLoan β σ' →
      LftLe Γ α β →
      PartialSubtype Γ σ σ' →
      PartialSubtype Γ τ τ'
  | box : ∀ {Γ : LftCtx} {τ τ' σ σ' : Value},
      τ = .box σ →
      τ' = .box σ' →
      PartialSubtype Γ σ σ' →
      PartialSubtype Γ τ τ'
  | pair : ∀ {Γ : LftCtx} {τ τ' σ₀ σ₁ σ'₀ σ'₁ : Value},
      τ = .pair σ₀ σ₁ →
      τ' = .pair σ'₀ σ'₁ →
      PartialSubtype Γ σ₀ σ'₀ →
      PartialSubtype Γ σ₁ σ'₁ →
      PartialSubtype Γ τ τ'
  | bot : ∀ {Γ : LftCtx} {τ τ' σ σ_b : Value},
      τ = σ →
      τ' = .bot σ_b →
      Compat σ_b σ →
      PartialSubtype Γ τ τ'
  | mutBorrowDeadRight : ∀ {Γ : LftCtx} {τ τ' : Value}
      {α : Lifetime} {τ_p τ_c : Value},
      τ' = .mutBorrow α τ_p τ_c →
      LftDead Γ α →
      Compat τ (.mutBorrow α τ_p τ_c) →
      PartialSubtype Γ τ τ'
  | shrBorrowDeadRight : ∀ {Γ : LftCtx} {τ τ' : Value}
      {α : Lifetime} {σ : Value},
      τ' = .shrBorrow α σ →
      LftDead Γ α →
      Compat τ (.shrBorrow α σ) →
      PartialSubtype Γ τ τ'
  | mutLoanDeadLeft : ∀ {Γ : LftCtx} {τ τ' : Value}
      {α : Lifetime} {σ σ' : Value},
      τ = .mutLoan α σ →
      τ' = σ' →
      LftDead Γ α →
      PartialSubtype Γ σ σ' →
      PartialSubtype Γ τ τ'
  | shrLoanDeadLeft : ∀ {Γ : LftCtx} {τ τ' : Value}
      {α : Lifetime} {σ σ' : Value},
      τ = .shrLoan α σ →
      τ' = σ' →
      LftDead Γ α →
      PartialSubtype Γ σ σ' →
      PartialSubtype Γ τ τ'
  | mutLoanRight : ∀ {Γ : LftCtx} {τ τ' : Value}
      {α : Lifetime} {σ σ' : Value},
      τ = σ →
      τ' = .mutLoan α σ' →
      PartialSubtype Γ σ σ' →
      PartialSubtype Γ τ τ'
  | shrLoanRight : ∀ {Γ : LftCtx} {τ τ' : Value}
      {α : Lifetime} {σ σ' : Value},
      τ = σ →
      τ' = .shrLoan α σ' →
      PartialSubtype Γ σ σ' →
      PartialSubtype Γ τ τ'

inductive PartialForgettable : LftCtx → Option Lifetime → Value → Prop where
  | box : ∀ {Γ : LftCtx} {track : Option Lifetime} {τ σ : Value},
      τ = .box σ →
      PartialForgettable Γ track σ →
      PartialForgettable Γ track τ
  | pair : ∀ {Γ : LftCtx} {track : Option Lifetime}
      {τ σ₀ σ₁ : Value},
      τ = .pair σ₀ σ₁ →
      PartialForgettable Γ track σ₀ →
      PartialForgettable Γ track σ₁ →
      PartialForgettable Γ track τ
  | lit : ∀ {Γ : LftCtx} {track : Option Lifetime}
      {τ : Value} {l : Literal.Ty},
      τ = .lit l →
      PartialForgettable Γ track τ
  | mutBorrow : ∀ {Γ : LftCtx} {track : Option Lifetime}
      {τ : Value} {β : Lifetime} {τ_p τ_c : Value},
      τ = .mutBorrow β τ_p τ_c →
      PartialSubtype (Γ.kill β) τ_c τ_p →
      PartialForgettable Γ (some β) τ_c →
      PartialForgettable Γ track τ
  | shrBorrow : ∀ {Γ : LftCtx} {track : Option Lifetime}
      {τ : Value} {β : Lifetime} {σ : Value},
      τ = .shrBorrow β σ →
      PartialForgettable Γ track τ
  | mutLoanOuter : ∀ {Γ : LftCtx} {τ : Value}
      {β : Lifetime} {σ : Value},
      τ = .mutLoan β σ →
      PartialForgettable Γ none σ →
      LftDead Γ β →
      PartialForgettable Γ none τ
  | mutLoanInner : ∀ {Γ : LftCtx} {τ : Value}
      {α β : Lifetime} {σ : Value},
      τ = .mutLoan β σ →
      PartialForgettable Γ (some α) σ →
      PartialForgettable Γ (some α) τ
  | shrLoanOuter : ∀ {Γ : LftCtx} {τ : Value}
      {β : Lifetime} {σ : Value},
      τ = .shrLoan β σ →
      PartialForgettable Γ none σ →
      LftDead Γ β →
      PartialForgettable Γ none τ
  | shrLoanInner : ∀ {Γ : LftCtx} {τ : Value}
      {α β : Lifetime} {σ : Value},
      τ = .shrLoan β σ →
      PartialForgettable Γ (some α) σ →
      PartialForgettable Γ (some α) τ
  | bot : ∀ {Γ : LftCtx} {track : Option Lifetime}
      {τ σ : Value},
      τ = .bot σ →
      PartialForgettable Γ track τ

end

private theorem toPartialBoth : ∀ n,
    (∀ {Γ : LftCtx} {τ τ' : Value},
      Subtype Γ τ τ' →
      2 * (sizeOf τ + sizeOf τ') + 1 < n →
      PartialSubtype Γ τ τ') ∧
    (∀ {Γ : LftCtx} {track : Option Lifetime} {τ : Value},
      Forgettable Γ track τ →
      2 * sizeOf τ < n →
      PartialForgettable Γ track τ) := by
  intro n
  induction n with
  | zero =>
      exact ⟨fun _ hlt => by omega, fun _ hlt => by omega⟩
  | succ n ih =>
      constructor
      · intro Γ τ τ' h hlt
        cases h with
        | refl he => exact .refl he
        | mutBorrow he₀ he₁ hle hp hc =>
            exact .mutBorrow he₀ he₁ hle
              (BC.Compat.symm hp.toCompat)
              (ih.1 hc (by simp_all; omega))
        | shrBorrow he₀ he₁ hle hshared =>
            exact .shrBorrow he₀ he₁ hle hshared
        | mutLoan he₀ he₁ hle hinner =>
            exact .mutLoan he₀ he₁ hle
              (ih.1 hinner (by simp_all; omega))
        | shrLoan he₀ he₁ hle hinner =>
            exact .shrLoan he₀ he₁ hle
              (ih.1 hinner (by simp_all; omega))
        | box he₀ he₁ hinner =>
            exact .box he₀ he₁ (ih.1 hinner (by simp_all; omega))
        | pair he₀ he₁ h₀ h₁ =>
            exact .pair he₀ he₁
              (ih.1 h₀ (by simp_all; omega))
              (ih.1 h₁ (by simp_all; omega))
        | bot he₀ he₁ _ hcompat => exact .bot he₀ he₁ hcompat
        | mutBorrowDeadRight he₁ hdead _ hcompat =>
            exact .mutBorrowDeadRight he₁ hdead hcompat
        | shrBorrowDeadRight he₁ hdead _ hcompat =>
            exact .shrBorrowDeadRight he₁ hdead hcompat
        | mutLoanDeadLeft he₀ he₁ hdead hinner =>
            exact .mutLoanDeadLeft he₀ he₁ hdead
              (ih.1 hinner (by simp_all; omega))
        | shrLoanDeadLeft he₀ he₁ hdead hinner =>
            exact .shrLoanDeadLeft he₀ he₁ hdead
              (ih.1 hinner (by simp_all; omega))
        | mutLoanRight he₀ he₁ hinner =>
            exact .mutLoanRight he₀ he₁
              (ih.1 hinner (by simp_all; omega))
        | shrLoanRight he₀ he₁ hinner =>
            exact .shrLoanRight he₀ he₁
              (ih.1 hinner (by simp_all; omega))
      · intro Γ track τ h hlt
        cases h with
        | box he hinner =>
            exact .box he (ih.2 hinner (by simp_all; omega))
        | pair he h₀ h₁ =>
            exact .pair he
              (ih.2 h₀ (by simp_all; omega))
              (ih.2 h₁ (by simp_all; omega))
        | lit he => exact .lit he
        | mutBorrow he hsub hinner =>
            exact .mutBorrow he
              (ih.1 hsub (by simp_all; omega))
              (ih.2 hinner (by simp_all; omega))
        | shrBorrow he => exact .shrBorrow he
        | mutLoanOuter he hinner hdead =>
            exact .mutLoanOuter he
              (ih.2 hinner (by simp_all; omega)) hdead
        | mutLoanInner he hinner =>
            exact .mutLoanInner he
              (ih.2 hinner (by simp_all; omega))
        | shrLoanOuter he hinner hdead =>
            exact .shrLoanOuter he
              (ih.2 hinner (by simp_all; omega)) hdead
        | shrLoanInner he hinner =>
            exact .shrLoanInner he
              (ih.2 hinner (by simp_all; omega))
        | bot he => exact .bot he

theorem Subtype.toPartial {Γ : LftCtx} {τ τ' : Value}
    (h : Subtype Γ τ τ') : PartialSubtype Γ τ τ' :=
  (toPartialBoth (2 * (sizeOf τ + sizeOf τ') + 2)).1 h (by omega)

theorem Forgettable.toPartial {Γ : LftCtx}
    {track : Option Lifetime} {τ : Value}
    (h : Forgettable Γ track τ) :
    PartialForgettable Γ track τ :=
  (toPartialBoth (2 * sizeOf τ + 1)).2 h (by omega)

private theorem partialMonoBoth : ∀ n,
    (∀ {Γ Δ : LftCtx} {τ τ' : Value},
      Ctx.Le Γ Δ →
      PartialSubtype Γ τ τ' →
      2 * (sizeOf τ + sizeOf τ') + 1 < n →
      PartialSubtype Δ τ τ') ∧
    (∀ {Γ Δ : LftCtx} {track : Option Lifetime} {τ : Value},
      Ctx.Le Γ Δ →
      PartialForgettable Γ track τ →
      2 * sizeOf τ < n →
      PartialForgettable Δ track τ) := by
  intro n
  induction n with
  | zero =>
      exact ⟨fun _ _ hlt => by omega, fun _ _ hlt => by omega⟩
  | succ n ih =>
      constructor
      · intro Γ Δ τ τ' hΓΔ h hlt
        cases h with
        | refl he => exact .refl he
        | mutBorrow he₀ he₁ hle hcompat hcur =>
            exact .mutBorrow he₀ he₁ (hΓΔ.lftLe hle) hcompat
              (ih.1 hΓΔ hcur (by simp_all; omega))
        | shrBorrow he₀ he₁ hle hshared =>
            exact .shrBorrow he₀ he₁ (hΓΔ.lftLe hle)
              (hshared.mono hΓΔ)
        | mutLoan he₀ he₁ hle hinner =>
            exact .mutLoan he₀ he₁ (hΓΔ.lftLe hle)
              (ih.1 hΓΔ hinner (by simp_all; omega))
        | shrLoan he₀ he₁ hle hinner =>
            exact .shrLoan he₀ he₁ (hΓΔ.lftLe hle)
              (ih.1 hΓΔ hinner (by simp_all; omega))
        | box he₀ he₁ hinner =>
            exact .box he₀ he₁
              (ih.1 hΓΔ hinner (by simp_all; omega))
        | pair he₀ he₁ h₀ h₁ =>
            exact .pair he₀ he₁
              (ih.1 hΓΔ h₀ (by simp_all; omega))
              (ih.1 hΓΔ h₁ (by simp_all; omega))
        | bot he₀ he₁ hcompat => exact .bot he₀ he₁ hcompat
        | mutBorrowDeadRight he₁ hdead hcompat =>
            exact .mutBorrowDeadRight he₁
              (hΓΔ.lftDead hdead) hcompat
        | shrBorrowDeadRight he₁ hdead hcompat =>
            exact .shrBorrowDeadRight he₁
              (hΓΔ.lftDead hdead) hcompat
        | mutLoanDeadLeft he₀ he₁ hdead hinner =>
            exact .mutLoanDeadLeft he₀ he₁
              (hΓΔ.lftDead hdead)
              (ih.1 hΓΔ hinner (by simp_all; omega))
        | shrLoanDeadLeft he₀ he₁ hdead hinner =>
            exact .shrLoanDeadLeft he₀ he₁
              (hΓΔ.lftDead hdead)
              (ih.1 hΓΔ hinner (by simp_all; omega))
        | mutLoanRight he₀ he₁ hinner =>
            exact .mutLoanRight he₀ he₁
              (ih.1 hΓΔ hinner (by simp_all; omega))
        | shrLoanRight he₀ he₁ hinner =>
            exact .shrLoanRight he₀ he₁
              (ih.1 hΓΔ hinner (by simp_all; omega))
      · intro Γ Δ track τ hΓΔ h hlt
        cases h with
        | box he hinner =>
            exact .box he (ih.2 hΓΔ hinner (by simp_all; omega))
        | pair he h₀ h₁ =>
            exact .pair he
              (ih.2 hΓΔ h₀ (by simp_all; omega))
              (ih.2 hΓΔ h₁ (by simp_all; omega))
        | lit he => exact .lit he
        | mutBorrow he hsub hinner =>
            exact .mutBorrow he
              (ih.1 (hΓΔ.kill _) hsub (by simp_all; omega))
              (ih.2 hΓΔ hinner (by simp_all; omega))
        | shrBorrow he => exact .shrBorrow he
        | mutLoanOuter he hinner hdead =>
            exact .mutLoanOuter he
              (ih.2 hΓΔ hinner (by simp_all; omega))
              (hΓΔ.lftDead hdead)
        | mutLoanInner he hinner =>
            exact .mutLoanInner he
              (ih.2 hΓΔ hinner (by simp_all; omega))
        | shrLoanOuter he hinner hdead =>
            exact .shrLoanOuter he
              (ih.2 hΓΔ hinner (by simp_all; omega))
              (hΓΔ.lftDead hdead)
        | shrLoanInner he hinner =>
            exact .shrLoanInner he
              (ih.2 hΓΔ hinner (by simp_all; omega))
        | bot he => exact .bot he

theorem PartialSubtype.mono {Γ Δ : LftCtx} {τ τ' : Value}
    (hΓΔ : Ctx.Le Γ Δ) (h : PartialSubtype Γ τ τ') :
    PartialSubtype Δ τ τ' :=
  (partialMonoBoth (2 * (sizeOf τ + sizeOf τ') + 2)).1
    hΓΔ h (by omega)

theorem PartialForgettable.mono {Γ Δ : LftCtx}
    {track : Option Lifetime} {τ : Value}
    (hΓΔ : Ctx.Le Γ Δ) (h : PartialForgettable Γ track τ) :
    PartialForgettable Δ track τ :=
  (partialMonoBoth (2 * sizeOf τ + 1)).2 hΓΔ h (by omega)

end Legacy

end BorrowCheck.BC

namespace BorrowCheck.LLBCA

open BorrowCheck.BC

inductive PartialSubtypeVT :
    LftCtx → Env → Value → BC.Value → Prop where
  | typed : ∀ {Γ : LftCtx} {Ω : Env} {v : Value}
      {τ_v τ : BC.Value},
      ToBC v τ_v →
      BC.PartialSubtype Γ τ_v τ →
      v.PartialMutBorrowLinked Γ Ω →
      PartialSubtypeVT Γ Ω v τ
  | lit : ∀ {Γ : LftCtx} {Ω : Env} {v : Value}
      {τ : BC.Value} {lv : Literal} {τ_lit : BC.Value},
      v = .lit lv →
      τ = τ_lit →
      τ_lit = lv.toType →
      PartialSubtypeVT Γ Ω v τ
  | pair : ∀ {Γ : LftCtx} {Ω : Env} {v : Value}
      {τ : BC.Value} {v₀ v₁ : Value} {τ₀ τ₁ : BC.Value},
      v = .pair v₀ v₁ →
      τ = .pair τ₀ τ₁ →
      PartialSubtypeVT Γ Ω v₀ τ₀ →
      PartialSubtypeVT Γ Ω v₁ τ₁ →
      PartialSubtypeVT Γ Ω v τ
  | mutBorrow : ∀ {Γ : LftCtx} {Ω : Env}
      {v : Value} {τ : BC.Value}
      {ℓ : LoanId} {α_s α β γ : Lifetime}
      {τ_s τ_f τ_p τ'_p τ'_c : BC.Value}
      {v_c : Value} {π : BC.Path},
      v = .mutBorrow ℓ β τ_p v_c →
      τ = .mutBorrow γ τ'_p τ'_c →
      EnvRead Ω π (.mutLoan ℓ α_s α τ_s τ_f) →
      LftGe Γ β γ →
      BC.Compat τ_p τ'_p →
      PartialSubtypeVT Γ Ω v_c τ'_c →
      PartialSubtypeVT Γ Ω v τ
  | shrBorrow : ∀ {Γ : LftCtx} {Ω : Env}
      {v : Value} {τ : BC.Value}
      {ℓ : LoanId} {P : Projs} {α α' β : Lifetime}
      {τ_b τ' : BC.Value} {π π' : BC.Path} {v_l v' : Value},
      v = .shrBorrow ℓ P α τ_b →
      τ = .shrBorrow β τ' →
      EnvRead Ω π (.shrLoan ℓ α' v_l) →
      PlaceEval Γ Ω π v_l P (.deref β) v' π' →
      PartialSubtypeVT Γ Ω v' τ' →
      LftLe Γ β α' →
      PartialSubtypeVT Γ Ω v τ
  | mutLoan : ∀ {Γ : LftCtx} {Ω : Env}
      {v : Value} {τ : BC.Value}
      {ℓ : LoanId} {α_s α β : Lifetime}
      {τ_s τ_f τ' : BC.Value},
      v = .mutLoan ℓ α_s α τ_s τ_f →
      τ = .mutLoan β τ' →
      LftLe Γ α β →
      BC.PartialSubtype Γ τ_f τ' →
      PartialSubtypeVT Γ Ω v τ
  | virtualMutLoan : ∀ {Γ : LftCtx} {Ω : Env}
      {v : Value} {τ : BC.Value}
      {α_s α β : Lifetime} {v_inner : Value}
      {τ_s τ_f τ' : BC.Value},
      v = .virtualMutLoan α_s α v_inner τ_s τ_f →
      τ = .mutLoan β τ' →
      LftLe Γ α β →
      BC.PartialSubtype Γ τ_f τ' →
      PartialSubtypeVT Γ Ω v τ
  | virtualMutLoanSkip : ∀ {Γ : LftCtx} {Ω : Env}
      {v : Value} {τ : BC.Value}
      {α_s α : Lifetime} {v_inner : Value}
      {τ_s τ_f : BC.Value},
      v = .virtualMutLoan α_s α v_inner τ_s τ_f →
      PartialSubtypeVT Γ Ω v_inner τ →
      PartialSubtypeVT Γ Ω v τ
  | shrLoan : ∀ {Γ : LftCtx} {Ω : Env}
      {v : Value} {τ : BC.Value}
      {ℓ : LoanId} {α β : Lifetime}
      {v_inner : Value} {τ' : BC.Value},
      v = .shrLoan ℓ α v_inner →
      τ = .shrLoan β τ' →
      LftLe Γ α β →
      PartialSubtypeVT Γ Ω v_inner τ' →
      PartialSubtypeVT Γ Ω v τ
  | box : ∀ {Γ : LftCtx} {Ω : Env}
      {v : Value} {τ : BC.Value}
      {v_inner : Value} {τ' : BC.Value},
      v = .box v_inner →
      τ = .box τ' →
      PartialSubtypeVT Γ Ω v_inner τ' →
      PartialSubtypeVT Γ Ω v τ
  | botBot : ∀ {Γ : LftCtx} {Ω : Env}
      {v : Value} {τ : BC.Value}
      {v_inner : Option Value} {τ₀ τ_b : BC.Value},
      v = .bot v_inner τ₀ →
      τ = .bot τ_b →
      BC.Compat τ₀ τ_b →
      PartialSubtypeVT Γ Ω v τ
  | botEnter : ∀ {Γ : LftCtx} {Ω : Env}
      {v : Value} {τ : BC.Value}
      {v_inner : Value} {τ₀ : BC.Value},
      v = .bot (some v_inner) τ₀ →
      PartialSubtypeVT Γ Ω v_inner τ →
      PartialSubtypeVT Γ Ω v τ
  | bot : ∀ {Γ : LftCtx} {Ω : Env}
      {v : Value} {τ τ_v τ_b : BC.Value},
      τ = .bot τ_b →
      PartialSubtypeVT Γ Ω v τ_v →
      BC.Compat τ_v τ_b →
      PartialSubtypeVT Γ Ω v τ
  | mutBorrowDeadRight : ∀ {Γ : LftCtx} {Ω : Env}
      {v : Value} {τ τ₀ : BC.Value}
      {α : Lifetime} {τ_p τ_c : BC.Value},
      τ = .mutBorrow α τ_p τ_c →
      PartialSubtypeVT Γ Ω v τ₀ →
      LftDead Γ α →
      BC.Compat τ₀ (.mutBorrow α τ_p τ_c) →
      PartialSubtypeVT Γ Ω v τ
  | shrBorrowDeadRight : ∀ {Γ : LftCtx} {Ω : Env}
      {v : Value} {τ τ₀ : BC.Value}
      {α : Lifetime} {τ_b : BC.Value},
      τ = .shrBorrow α τ_b →
      PartialSubtypeVT Γ Ω v τ₀ →
      LftDead Γ α →
      BC.Compat τ₀ (.shrBorrow α τ_b) →
      PartialSubtypeVT Γ Ω v τ
  | mutLoanDeadLeft : ∀ {Γ : LftCtx} {Ω : Env}
      {v : Value} {τ : BC.Value}
      {ℓ : LoanId} {α_s α : Lifetime}
      {τ_s τ_f : BC.Value},
      v = .mutLoan ℓ α_s α τ_s τ_f →
      LftDead Γ α →
      BC.PartialSubtype Γ τ_f τ →
      PartialSubtypeVT Γ Ω v τ
  | shrLoanDeadLeft : ∀ {Γ : LftCtx} {Ω : Env}
      {v : Value} {τ : BC.Value}
      {ℓ : LoanId} {α : Lifetime} {v_inner : Value},
      v = .shrLoan ℓ α v_inner →
      LftDead Γ α →
      PartialSubtypeVT Γ Ω v_inner τ →
      PartialSubtypeVT Γ Ω v τ
  | mutLoanRight : ∀ {Γ : LftCtx} {Ω : Env}
      {v : Value} {τ : BC.Value}
      {α : Lifetime} {τ' : BC.Value},
      τ = .mutLoan α τ' →
      PartialSubtypeVT Γ Ω v τ' →
      PartialSubtypeVT Γ Ω v τ
  | shrLoanRight : ∀ {Γ : LftCtx} {Ω : Env}
      {v : Value} {τ : BC.Value}
      {α : Lifetime} {τ' : BC.Value},
      τ = .shrLoan α τ' →
      PartialSubtypeVT Γ Ω v τ' →
      PartialSubtypeVT Γ Ω v τ

inductive PartialForgettable :
    LftCtx → Env → Option Lifetime → Value → Prop where
  | lit : ∀ {Γ : LftCtx} {Ω : Env}
      {track : Option Lifetime} {v : Value} {lv : Literal},
      v = .lit lv →
      PartialForgettable Γ Ω track v
  | pair : ∀ {Γ : LftCtx} {Ω : Env}
      {track : Option Lifetime} {v v₀ v₁ : Value},
      v = .pair v₀ v₁ →
      PartialForgettable Γ Ω track v₀ →
      PartialForgettable Γ Ω track v₁ →
      PartialForgettable Γ Ω track v
  | mutLoan : ∀ {Γ : LftCtx} {Ω : Env}
      {track : Option Lifetime} {v : Value}
      {ℓ : LoanId} {α_s α : Lifetime} {τ_s τ_f : BC.Value},
      v = .mutLoan ℓ α_s α τ_s τ_f →
      BC.PartialForgettable Γ track (.mutLoan α τ_f) →
      PartialForgettable Γ Ω track v
  | mutBorrow : ∀ {Γ : LftCtx} {Ω : Env}
      {track : Option Lifetime} {v : Value}
      {ℓ : LoanId} {α_s α β : Lifetime}
      {τ_s τ_f τ_p : BC.Value} {v_c : Value} {π : BC.Path},
      v = .mutBorrow ℓ β τ_p v_c →
      EnvRead Ω π (.mutLoan ℓ α_s α τ_s τ_f) →
      PartialSubtypeVT ((Γ.kill β).kill α) Ω v_c τ_f →
      PartialForgettable Γ Ω (some β) v_c →
      PartialForgettable Γ Ω track v
  | virtualMutLoan : ∀ {Γ : LftCtx} {Ω : Env}
      {track : Option Lifetime} {v v_inner : Value}
      {α_s α : Lifetime} {τ_s τ_f : BC.Value},
      v = .virtualMutLoan α_s α v_inner τ_s τ_f →
      BC.PartialForgettable Γ track (.mutLoan α τ_f) →
      PartialForgettable Γ Ω track v
  | shrLoan : ∀ {Γ : LftCtx} {Ω : Env}
      {track : Option Lifetime} {v v_inner : Value}
      {ℓ : LoanId} {α : Lifetime},
      v = .shrLoan ℓ α v_inner →
      BC.PartialForgettable Γ track (.shrLoan α v_inner.toBC) →
      PartialForgettable Γ Ω track v_inner →
      PartialForgettable Γ Ω track v
  | shrBorrow : ∀ {Γ : LftCtx} {Ω : Env}
      {track : Option Lifetime} {v : Value}
      {ℓ : LoanId} {P : Projs} {α : Lifetime} {τ : BC.Value},
      v = .shrBorrow ℓ P α τ →
      PartialForgettable Γ Ω track v
  | box : ∀ {Γ : LftCtx} {Ω : Env}
      {track : Option Lifetime} {v v_inner : Value},
      v = .box v_inner →
      PartialForgettable Γ Ω track v_inner →
      PartialForgettable Γ Ω track v
  | botNone : ∀ {Γ : LftCtx} {Ω : Env}
      {track : Option Lifetime} {v : Value} {τ : BC.Value},
      v = .bot none τ →
      PartialForgettable Γ Ω track v
  | botSome : ∀ {Γ : LftCtx} {Ω : Env}
      {track : Option Lifetime} {v v_inner : Value} {τ : BC.Value},
      v = .bot (some v_inner) τ →
      PartialForgettable Γ Ω track v_inner →
      PartialForgettable Γ Ω track v

inductive PartialSubtype :
    LftCtx → Env → Finset LoanId → Value → Value → Prop where
  | refl : ∀ {Γ : LftCtx} {Ω : Env} {Λ : Finset LoanId}
      {v v' : Value},
      v = v' →
      PartialSubtype Γ Ω Λ v v'
  | mutBorrow : ∀ {Γ : LftCtx} {Ω : Env} {Λ : Finset LoanId}
      {v v' v_c v'_c : Value} {ℓ : LoanId}
      {α_s α β β' : Lifetime}
      {τ_s τ_f τ_p τ'_p : BC.Value} {π : BC.Path},
      v = .mutBorrow ℓ β τ_p v_c →
      v' = .mutBorrow ℓ β' τ'_p v'_c →
      EnvRead Ω π (.mutLoan ℓ α_s α τ_s τ_f) →
      LftGe Γ β β' →
      PartialSubtype Γ Ω Λ v_c v'_c →
      PartialSubtype Γ Ω Λ v v'
  | shrBorrow : ∀ {Γ : LftCtx} {Ω : Env} {Λ : Finset LoanId}
      {v v' : Value} {ℓ : LoanId} {P : Projs}
      {α β : Lifetime} {τ τ' : BC.Value},
      v = .shrBorrow ℓ P α τ →
      v' = .shrBorrow ℓ P β τ' →
      LftGe Γ α β →
      BC.SharedSubtype Γ τ τ' →
      PartialSubtype Γ Ω Λ v v'
  | mutLoan : ∀ {Γ : LftCtx} {Ω : Env} {Λ : Finset LoanId}
      {v v' : Value} {ℓ : LoanId} {α_s α β : Lifetime}
      {τ_s τ'_s τ_f τ'_f : BC.Value},
      v = .mutLoan ℓ α_s α τ_s τ_f →
      v' = .mutLoan ℓ α_s β τ'_s τ'_f →
      LftLe Γ α β →
      EqSharedSubtype Γ τ_s τ'_s →
      BC.PartialSubtype Γ τ'_s τ'_f →
      BC.PartialSubtype Γ τ_f τ'_f →
      PartialSubtype Γ Ω Λ v v'
  | virtualMutLoan : ∀ {Γ : LftCtx} {Ω : Env}
      {Λ : Finset LoanId} {v v' v_inner v'_inner : Value}
      {α_s α β : Lifetime} {τ_s τ'_s τ_f τ'_f : BC.Value},
      v = .virtualMutLoan α_s α v_inner τ_s τ_f →
      v' = .virtualMutLoan α_s β v'_inner τ'_s τ'_f →
      LftLe Γ α β →
      EqSharedSubtype Γ τ_s τ'_s →
      BC.PartialSubtype Γ τ'_s τ'_f →
      BC.SharedSubtype Γ τ'_s τ'_f →
      BC.PartialSubtype Γ τ_f τ'_f →
      PartialSubtype Γ Ω Λ v_inner v'_inner →
      PartialSubtypeVT Γ Ω v'_inner τ'_f →
      PartialSubtype Γ Ω Λ v v'
  | shrLoan : ∀ {Γ : LftCtx} {Ω : Env} {Λ : Finset LoanId}
      {v v' v_inner v'_inner : Value}
      {ℓ : LoanId} {α β : Lifetime},
      v = .shrLoan ℓ α v_inner →
      v' = .shrLoan ℓ β v'_inner →
      LftLe Γ α β →
      PartialSubtype Γ Ω Λ v_inner v'_inner →
      PartialSubtype Γ Ω Λ v v'
  | box : ∀ {Γ : LftCtx} {Ω : Env} {Λ : Finset LoanId}
      {v v' v_inner v'_inner : Value},
      v = .box v_inner →
      v' = .box v'_inner →
      PartialSubtype Γ Ω Λ v_inner v'_inner →
      PartialSubtype Γ Ω Λ v v'
  | pair : ∀ {Γ : LftCtx} {Ω : Env} {Λ : Finset LoanId}
      {v v' v₀ v₁ v'₀ v'₁ : Value},
      v = .pair v₀ v₁ →
      v' = .pair v'₀ v'₁ →
      PartialSubtype Γ Ω Λ v₀ v'₀ →
      PartialSubtype Γ Ω (Λ ∪ v'₀.loanSet) v₁ v'₁ →
      PartialSubtype Γ Ω Λ v v'
  | bot : ∀ {Γ : LftCtx} {Ω : Env} {Λ : Finset LoanId}
      {v v' v_inner v'_inner : Value} {τ τ' : BC.Value},
      v = v_inner →
      v' = .bot (some v'_inner) τ →
      PartialSubtype Γ Ω Λ v_inner v'_inner →
      PartialForgettable Γ Ω none v'_inner →
      ToBC v'_inner τ' →
      BC.Compat τ' τ →
      PartialSubtype Γ Ω Λ v v'
  | botBotEmpty : ∀ {Γ : LftCtx} {Ω : Env} {Λ : Finset LoanId}
      {v v' : Value} {τ τ_b : BC.Value},
      v = .bot none τ →
      v' = .bot none τ_b →
      BC.Compat τ τ_b →
      PartialSubtype Γ Ω Λ v v'
  | botBotValue : ∀ {Γ : LftCtx} {Ω : Env}
      {Λ : Finset LoanId} {v v' v_inner w_inner : Value}
      {τ τ_b τ_w : BC.Value},
      v = .bot (some v_inner) τ →
      v' = .bot (some w_inner) τ_b →
      BC.Compat τ τ_b →
      PartialSubtype Γ Ω Λ v_inner w_inner →
      PartialForgettable Γ Ω none w_inner →
      ToBC w_inner τ_w →
      BC.Compat τ_w τ_b →
      PartialSubtype Γ Ω Λ v v'
  | mutLoanRight : ∀ {Γ : LftCtx} {Ω : Env}
      {Λ : Finset LoanId} {v v' v_inner v'_inner : Value}
      {α_s α : Lifetime} {τ_s τ_f : BC.Value},
      v = v_inner →
      v' = .virtualMutLoan α_s α v'_inner τ_s τ_f →
      LftLe Γ α_s α →
      BC.PartialSubtype Γ τ_s τ_f →
      BC.SharedSubtype Γ τ_s τ_f →
      PartialSubtype Γ Ω Λ v_inner v'_inner →
      PartialSubtypeVT Γ Ω v'_inner τ_f →
      PartialSubtype Γ Ω Λ v v'
  | shrLoanRight : ∀ {Γ : LftCtx} {Ω : Env}
      {Λ : Finset LoanId} {v v' v_inner v'_inner : Value}
      {ℓ : LoanId} {α : Lifetime},
      v = v_inner →
      v' = .shrLoan ℓ α v'_inner →
      ℓ ∉ Λ →
      PartialSubtype Γ Ω (insert ℓ Λ) v_inner v'_inner →
      PartialSubtype Γ Ω Λ v v'

def PartiallyRestorable
    (Γ : LftCtx) (Ω : Env) (Λ : Finset LoanId)
    (α : Lifetime) (v : Value) (τ_s τ_f : BC.Value) : Prop :=
  ∃ v_r,
    Subtype Γ Ω Λ v v_r ∧
    SharedSubtypeVT (Γ.kill α) Ω v_r τ_s ∧
    PartialSubtypeVT (Γ.kill α) Ω v_r τ_f

theorem PartiallyRestorable.refl
    {Γ : LftCtx} {Ω : Env} {Λ : Finset LoanId}
    {α : Lifetime} {v : Value} {τ_s τ_f : BC.Value}
    (hshared : SharedSubtypeVT (Γ.kill α) Ω v τ_s)
    (hfuture : PartialSubtypeVT (Γ.kill α) Ω v τ_f) :
    PartiallyRestorable Γ Ω Λ α v τ_s τ_f :=
  ⟨v, .refl rfl, hshared, hfuture⟩

theorem PartialSubtypeVT.mono {Γ Δ : LftCtx} {Ω : Env}
    {v : Value} {τ : BC.Value}
    (hΓΔ : BC.Ctx.Le Γ Δ)
    (h : PartialSubtypeVT Γ Ω v τ) :
    PartialSubtypeVT Δ Ω v τ := by
  induction h generalizing Δ with
  | typed hto hsub hlinked =>
      exact .typed hto (hsub.mono hΓΔ) (by
        intro Q ℓ β τ_p v_c hread
        obtain ⟨π_l, α_s, α, τ_s, τ_f, hloan, hle⟩ :=
          hlinked hread
        exact ⟨π_l, α_s, α, τ_s, τ_f, hloan,
          hΓΔ.lftLe hle⟩)
  | lit hv hτ hty => exact .lit hv hτ hty
  | pair hv hτ _ _ ih₀ ih₁ =>
      exact .pair hv hτ (ih₀ hΓΔ) (ih₁ hΓΔ)
  | mutBorrow hv hτ hloan hle hcompat _ ih =>
      exact .mutBorrow hv hτ hloan (hΓΔ.lftLe hle)
        hcompat (ih hΓΔ)
  | shrBorrow hv hτ hloan hplace _ hle ih =>
      exact .shrBorrow hv hτ hloan (hplace.mono hΓΔ)
        (ih hΓΔ) (hΓΔ.lftLe hle)
  | mutLoan hv hτ hle hinner =>
      exact .mutLoan hv hτ (hΓΔ.lftLe hle)
        (hinner.mono hΓΔ)
  | virtualMutLoan hv hτ hle hinner =>
      exact .virtualMutLoan hv hτ (hΓΔ.lftLe hle)
        (hinner.mono hΓΔ)
  | virtualMutLoanSkip hv _ ih =>
      exact .virtualMutLoanSkip hv (ih hΓΔ)
  | shrLoan hv hτ hle _ ih =>
      exact .shrLoan hv hτ (hΓΔ.lftLe hle) (ih hΓΔ)
  | box hv hτ _ ih => exact .box hv hτ (ih hΓΔ)
  | botBot hv hτ hcompat => exact .botBot hv hτ hcompat
  | botEnter hv _ ih => exact .botEnter hv (ih hΓΔ)
  | bot hτ _ hcompat ih => exact .bot hτ (ih hΓΔ) hcompat
  | mutBorrowDeadRight hτ _ hdead hcompat ih =>
      exact .mutBorrowDeadRight hτ (ih hΓΔ)
        (hΓΔ.lftDead hdead) hcompat
  | shrBorrowDeadRight hτ _ hdead hcompat ih =>
      exact .shrBorrowDeadRight hτ (ih hΓΔ)
        (hΓΔ.lftDead hdead) hcompat
  | mutLoanDeadLeft hv hdead hinner =>
      exact .mutLoanDeadLeft hv (hΓΔ.lftDead hdead)
        (hinner.mono hΓΔ)
  | shrLoanDeadLeft hv hdead _ ih =>
      exact .shrLoanDeadLeft hv (hΓΔ.lftDead hdead) (ih hΓΔ)
  | mutLoanRight hτ _ ih => exact .mutLoanRight hτ (ih hΓΔ)
  | shrLoanRight hτ _ ih => exact .shrLoanRight hτ (ih hΓΔ)

theorem _root_.BorrowCheck.LLBCA.PartialForgettable.mono
    {Γ Δ : LftCtx} {Ω : Env}
    {track : Option Lifetime} {v : Value}
    (hΓΔ : BC.Ctx.Le Γ Δ)
    (h : PartialForgettable Γ Ω track v) :
    PartialForgettable Δ Ω track v := by
  induction h with
  | lit hv => exact .lit hv
  | pair hv _ _ ih₀ ih₁ => exact .pair hv ih₀ ih₁
  | mutLoan hv hforget =>
      exact .mutLoan hv (hforget.mono hΓΔ)
  | mutBorrow hv hloan hsub _ ih =>
      exact .mutBorrow hv hloan
        (hsub.mono ((hΓΔ.kill _).kill _)) ih
  | virtualMutLoan hv hforget =>
      exact .virtualMutLoan hv (hforget.mono hΓΔ)
  | shrLoan hv hforget _ ih =>
      exact .shrLoan hv (hforget.mono hΓΔ) ih
  | shrBorrow hv => exact .shrBorrow hv
  | box hv _ ih => exact .box hv ih
  | botNone hv => exact .botNone hv
  | botSome hv _ ih => exact .botSome hv ih

theorem PartialSubtype.mono {Γ Δ : LftCtx} {Ω : Env}
    {Λ : Finset LoanId} {v v' : Value}
    (hΓΔ : BC.Ctx.Le Γ Δ)
    (h : PartialSubtype Γ Ω Λ v v') :
    PartialSubtype Δ Ω Λ v v' := by
  induction h with
  | refl he => exact .refl he
  | mutBorrow hv hv' hloan hle _ ih =>
      exact .mutBorrow hv hv' hloan (hΓΔ.lftLe hle) ih
  | shrBorrow hv hv' hle hshared =>
      exact .shrBorrow hv hv' (hΓΔ.lftLe hle)
        (hshared.mono hΓΔ)
  | mutLoan hv hv' hle heq hreg hfuture =>
      exact .mutLoan hv hv' (hΓΔ.lftLe hle)
        (heq.mono hΓΔ) (hreg.mono hΓΔ) (hfuture.mono hΓΔ)
  | virtualMutLoan hv hv' hle heq hreg hshared hfuture
      _ htyped ih =>
      exact .virtualMutLoan hv hv' (hΓΔ.lftLe hle)
        (heq.mono hΓΔ) (hreg.mono hΓΔ)
        (hshared.mono hΓΔ) (hfuture.mono hΓΔ)
        ih (htyped.mono hΓΔ)
  | shrLoan hv hv' hle _ ih =>
      exact .shrLoan hv hv' (hΓΔ.lftLe hle) ih
  | box hv hv' _ ih => exact .box hv hv' ih
  | pair hv hv' _ _ ih₀ ih₁ => exact .pair hv hv' ih₀ ih₁
  | bot hv hv' _ hforget hto hcompat ih =>
      exact .bot hv hv' ih (hforget.mono hΓΔ) hto hcompat
  | botBotEmpty hv hv' hcompat =>
      exact .botBotEmpty hv hv' hcompat
  | botBotValue hv hv' hcompat _ hforget hto htarget ih =>
      exact .botBotValue hv hv' hcompat ih
        (hforget.mono hΓΔ) hto htarget
  | mutLoanRight hv hv' hle hreg hshared _ htyped ih =>
      exact .mutLoanRight hv hv' (hΓΔ.lftLe hle)
        (hreg.mono hΓΔ) (hshared.mono hΓΔ)
        ih (htyped.mono hΓΔ)
  | shrLoanRight hv hv' hfresh _ ih =>
      exact .shrLoanRight hv hv' hfresh ih

theorem PartiallyRestorable.mono {Γ Δ : LftCtx} {Ω : Env}
    {Λ : Finset LoanId} {α : Lifetime}
    {v : Value} {τ_s τ_f : BC.Value}
    (hΓΔ : BC.Ctx.Le Γ Δ)
    (h : PartiallyRestorable Γ Ω Λ α v τ_s τ_f) :
    PartiallyRestorable Δ Ω Λ α v τ_s τ_f := by
  obtain ⟨v_r, hsub, hshared, hfuture⟩ := h
  exact ⟨v_r, hsub.mono hΓΔ, hshared.mono (hΓΔ.kill α),
    hfuture.mono (hΓΔ.kill α)⟩

end BorrowCheck.LLBCA
