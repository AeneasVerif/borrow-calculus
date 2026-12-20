module

public import BorrowCheck.LLBCA.Reorganization
public import BorrowCheck.LLBCA.Anchors
public import BorrowCheck.LLBCA.Subtyping

/-!
# `frozen_kill_steps` and its internal working form

* `Env.FrozenKillSteps` is `frozen_kill_steps` of the reference (`doc/Proofs/llbca.typ`,
  § Self-referential values, *Frozen kill-steps*). Under option (a) (`reports/bc3-hcs-design-v17.md`
  R27.23 §1.1) it has no header premise, and every borrow inside a folded value hiding its initial
  lifetime or a lifetime of its anchor chain is exempt, dead ones included: its first conjunct is
  the internal V1 body below, plus the live form at revealable paths (FKS v2).
* `Env.FrozenKillStepsV1` is the internal working form of its first conjunct
  (`reports/bc3-spec-fks-v2.md` §2), without the revealable-path clause. Proof-only.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

/-- `frozen_kill_steps(𝒟, Δ, Γ, Ω)`: a mutable borrow at a path that is not visible, whose
    initial lifetime is hidden and not protected (`Env.prot`), or lies outside the current frame
    and is neither frozen nor hidden, keeps its kill-step; a dead one keeps it with its initial
    lifetime live, and so do a live one that becomes visible when a folded value not hiding its
    initial lifetime is unfolded and a live one with a hidden initial lifetime at a revealable
    path; one inside a folded value hiding its initial lifetime or a lifetime of its anchor chain
    (`Env.chain`) is exempt. A live one outside the current frame whose initial lifetime is not
    hidden and whose current lifetime or initial lifetime is not frozen keeps its kill-step at its
    current lifetime (`doc/Proofs/llbca.typ`, § Self-referential values, *Frozen kill-steps*). -/
@[typst "pfrozenkillsteps" [true, true, true, true] false]
def Env.FrozenKillSteps (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω : Env) : Prop :=
  (∀ (π_b : Path) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty)
      (w : Value),
    EnvRead Ω π_b (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) ∧ ¬ Ω.VisiblePath π_b ∧
    (α₀ ∈ Ω.hidden.toFinset \ Env.prot Γ Ω ∨
      (Ω.OutsideCurFrame π_b ∧ α₀ ∉ Γ.frozen ∪ Ω.hidden.toFinset)) ∧
    ¬ Ω.InsideFoldedHidingChain π_b α₀ →
    (α = none ∨ Ω.InsideFoldedNotHiding π_b α₀ ∨
        (α₀ ∈ Ω.hidden.toFinset ∧ Ω.RevealablePath π_b) →
      HasType D Δ (Env.hctx Γ Ω) ∅ w τ_p) ∧
    (α ≠ none → HasType D Δ ((Env.hctx Γ Ω).killOpt (some α₀)) ∅ w τ_p)) ∧
  (∀ (π_b : Path) (ℓ : LoanId) (α₀ α : Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value),
    EnvRead Ω π_b (.mutBorrow ℓ α₀ (some α) τ_p_0 τ_p w) ∧ ¬ Ω.VisiblePath π_b ∧
    Ω.OutsideCurFrame π_b ∧ α₀ ∉ Ω.hidden.toFinset ∧ α ∉ Ω.hidden.toFinset ∧
    (α ∉ Γ.frozen ∨ α₀ ∉ Γ.frozen) →
    HasType D Δ ((Env.hctx Γ Ω).killOpt (some α)) ∅ w τ_p)

/-- The internal working form of the first conjunct of `frozen_kill_steps` (FKS v1 body): no
    header premise, every borrow inside a folded value hiding its initial lifetime or a lifetime of
    its anchor chain exempt (dead ones included). -/
def Env.FrozenKillStepsV1 (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω : Env) : Prop :=
  ∀ (π_b : Path) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty)
    (w : Value),
    EnvRead Ω π_b (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) ∧ ¬ Ω.VisiblePath π_b ∧
    (α₀ ∈ Ω.hidden.toFinset \ Env.prot Γ Ω ∨
      (Ω.OutsideCurFrame π_b ∧ α₀ ∉ Γ.frozen ∪ Ω.hidden.toFinset)) ∧
    ¬ Ω.InsideFoldedHidingChain π_b α₀ →
    (α = none ∨ Ω.InsideFoldedNotHiding π_b α₀ → HasType D Δ (Env.hctx Γ Ω) ∅ w τ_p) ∧
    (α ≠ none → HasType D Δ ((Env.hctx Γ Ω).killOpt (some α₀)) ∅ w τ_p)

end BorrowCheck.LLBCA

end
