module

public import BorrowCheck.LLBCA.Reorganization

/-!
# `frozen_kill_steps`, v1 body (FKS v2, step R0)

A proof-layer copy of the current body of `Env.FrozenKillSteps` (`reports/bc3-spec-fks-v2.md`
§2). Every proof use reads `Env.FrozenKillStepsV1` (renamed by `fksv2/rename.sh`), so that the
flip (`flipkit/bodiesF.diff`) replaced the definition-layer body by the v2 one without touching
the proofs; the v2 body implies it (`Env.FrozenKillStepsV2.v1`). This file is excluded from the
rename. Proof-only.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

/-- The v1 body of `frozen_kill_steps` (`Env.FrozenKillSteps` before FKS v2). -/
def Env.FrozenKillStepsV1 (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω : Env) : Prop :=
  ∀ (π_b : Path) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime) (τ_p_0 τ_p : BC.Value)
    (w : Value),
    EnvRead Ω π_b (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) ∧ ¬ Ω.VisiblePath π_b ∧
    (α₀ ∈ Ω.hidden.toFinset \ Env.prot Γ Ω ∨
      (Ω.OutsideCurFrame π_b ∧ α₀ ∉ Γ.frozen ∪ Ω.hidden.toFinset)) ∧
    (α = none ∨ ¬ Ω.InsideFoldedHidingChain π_b α₀) →
    (α = none ∨ Ω.InsideFoldedNotHiding π_b α₀ → HasType D Δ (Env.hctx Γ Ω) ∅ w τ_p) ∧
    (α ≠ none → HasType D Δ ((Env.hctx Γ Ω).kill (some α₀)) ∅ w τ_p)

end BorrowCheck.LLBCA

end
