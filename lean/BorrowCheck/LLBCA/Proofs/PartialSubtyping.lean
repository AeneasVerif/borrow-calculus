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

/-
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
-/

theorem Subtype.toPartial {Γ : LftCtx} {τ τ' : Value}
    (h : Subtype Γ τ τ') : PartialSubtype Γ τ τ' :=
  by
    -- SEMANTIC/LEGACY: this obsolete partial relation recurses in outer `Γ`,
    -- unlike the frozen canonical mutable-loan rules.
    sorry

theorem Forgettable.toPartial {Γ : LftCtx}
    {track : Option Lifetime} {τ : Value}
    (h : Forgettable Γ track τ) :
    PartialForgettable Γ track τ :=
  by
    -- SEMANTIC/LEGACY: simultaneous with `Subtype.toPartial`.
    sorry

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
    PartialSubtype Δ τ τ' := by
  exact (partialMonoBoth
    (2 * (sizeOf τ + sizeOf τ') + 2)).1 hΓΔ h (by omega)

theorem PartialForgettable.mono {Γ Δ : LftCtx}
    {track : Option Lifetime} {τ : Value}
    (hΓΔ : Ctx.Le Γ Δ) (h : PartialForgettable Γ track τ) :
    PartialForgettable Δ track τ := by
  exact (partialMonoBoth (2 * sizeOf τ + 1)).2
    hΓΔ h (by omega)

end Legacy

end BorrowCheck.BC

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
