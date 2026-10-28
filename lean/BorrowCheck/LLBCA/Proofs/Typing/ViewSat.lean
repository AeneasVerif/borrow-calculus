/-
  BorrowCheck.LLBCA.Proofs.Typing.ViewSat — the shared views required by the simulation
  invariant up to the saturation of the hidden constraints (Lean-only).

  A shared view `v ⊑ τ` in `shared-exists(α₀)` may need hidden constraints `λ ≤ η` (`λ` below
  `α₀` and not hidden, `η` a hidden lifetime of an ADT value below `v`) that the lifetime context
  only entails after Reorg-AddHiddenConstraint steps: after ReorgEnd-MutableBorrow-Kill gives a
  value back below a live shared loan, or after `shc_close`. The simulation invariant therefore
  requires the shared views of the loans only in the extensions of the lifetime context in which
  the hidden constraints recorded below the mode hold (`SharedSubtypeVT.UpToSat`); the
  saturation of the hidden constraints yields such an extension. Proof-only.
-/
module

public import BorrowCheck.LLBCA.Subtyping
public import BorrowCheck.LLBCA.EvalRvalue
public import BorrowCheck.BC.Proofs.SubtypingBase

@[expose] public section

namespace BorrowCheck.LLBCA

/-- Lean-only: every ordering entailed by `Γ'` but not by `Γ` relates a lifetime which is not
    hidden (in `Γ`) to a hidden one. Proof-only. -/
def LftCtx.NewHiddenFacts (Γ Γ' : LftCtx) : Prop :=
  ∀ a b : Option Lifetime, BC.LftLe Γ' a b → BC.LftLe Γ a b ∨
    ((∃ x, a = some x ∧ x ∉ Γ.hidden) ∧ ∃ y, b = some y ∧ y ∈ Γ.hidden)

/-- Lean-only: the hidden constraints of `v` recorded in `shared-exists(λ)` hold in `Γ'`, for
    every lifetime `λ` not in `H` and below the lifetime of the mode `m`. Proof-only. -/
def Value.SatBelowMode (Γ' : LftCtx) (H : Finset Lifetime) (m : BC.ExtSubtypeMode)
    (v : Value) : Prop :=
  ∀ ρ, m = .sharedExists (some ρ) → ∀ «λ» : Lifetime, «λ» ∉ H →
    BC.LftLe Γ' (some «λ») (some ρ) →
    ∀ c ∈ Value.sharedHiddenConstraints Γ' (.sharedExists (some «λ»)) v,
      BC.LftLe Γ' (some c.shorter) (some c.longer)

/-- Lean-only: the shared view `v ⊑ τ` in the mode `m` holds *up to the saturation of the
    hidden constraints*: in every lifetime context `Γ'` that extends `Γ` only by orderings of a
    lifetime which is not hidden below a hidden one (`LftCtx.NewHiddenFacts`), and in which the
    hidden constraints recorded for `v` below the mode hold (`Value.SatBelowMode`, for the
    lifetimes which are not hidden). Proof-only. -/
def SharedSubtypeVT.UpToSat (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (m : BC.ExtSubtypeMode)
    (v : Value) (τ : BC.Value) : Prop :=
  BC.Value.WellFormed D Δ.toBC τ → ∀ Γ' : LftCtx, BC.Ctx.Le Γ Γ' → Γ.NewHiddenFacts Γ' →
    Value.SatBelowMode Γ' Γ.hidden m v → SharedSubtypeVT D Δ Γ' m v τ

theorem LftCtx.NewHiddenFacts.refl (Γ : LftCtx) : Γ.NewHiddenFacts Γ :=
  fun _ _ h => Or.inl h

theorem LftCtx.NewHiddenFacts.trans {Γ₁ Γ₂ Γ₃ : LftCtx} (hh : Γ₂.hidden = Γ₁.hidden)
    (h₁₂ : Γ₁.NewHiddenFacts Γ₂) (h₂₃ : Γ₂.NewHiddenFacts Γ₃) : Γ₁.NewHiddenFacts Γ₃ := by
  intro a b h
  rcases h₂₃ a b h with h₂ | hnew
  case inl => exact h₁₂ a b h₂
  case inr =>
    rw [hh] at hnew
    exact Or.inr hnew

namespace SharedSubtypeVT.UpToSat

variable {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {m : BC.ExtSubtypeMode} {v : Value}
  {τ : BC.Value}

/-- The view in `Γ` itself, when the hidden constraints recorded below the mode hold there
    (for instance, at a saturated context). -/
theorem here (h : SharedSubtypeVT.UpToSat D Δ Γ m v τ) (hw : BC.Value.WellFormed D Δ.toBC τ)
    (hsat : Value.SatBelowMode Γ Γ.hidden m v) : SharedSubtypeVT D Δ Γ m v τ :=
  h hw Γ (BC.Ctx.Le.refl _) (LftCtx.NewHiddenFacts.refl Γ) hsat

/-- The views up to saturation are kept by an extension of the context by orderings of a
    lifetime not hidden below a hidden one (Reorg-AddHiddenConstraint, `shc_close`). -/
theorem ext {Γ₁ : LftCtx} (h : SharedSubtypeVT.UpToSat D Δ Γ m v τ)
    (hle : BC.Ctx.Le Γ Γ₁) (hnew : Γ.NewHiddenFacts Γ₁) (hh : Γ₁.hidden = Γ.hidden) :
    SharedSubtypeVT.UpToSat D Δ Γ₁ m v τ := by
  intro hw Γ' hle' hnew' hsat
  rw [hh] at hsat
  exact h hw Γ' (hle.trans hle') (hnew.trans hh hnew') hsat

end SharedSubtypeVT.UpToSat

end BorrowCheck.LLBCA

end
