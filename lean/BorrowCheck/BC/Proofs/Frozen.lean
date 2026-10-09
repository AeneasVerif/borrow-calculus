module

public import BorrowCheck.BC.Lifetime
public import BorrowCheck.BC.Env

@[expose] public section

/-!
# Frozen lifetimes and frozen BC types

The remaining predicates have **no counterpart in `doc/BC/*.typ`** (BC audit F19):
they are mechanization aids used exclusively to state and prove the LLBCα
simulation lemmas, so — per
`.github/skills/mechanizing-in-lean/SKILL.md`, "Separate definitions from proofs"
— they live under `Proofs/` rather than in the BC definition layer.
-/

namespace BorrowCheck.BC

/-- Every semantically inspected lifetime is frozen; constructor layout
    arguments are not inspected. -/
def Value.AllFrozen (Γ : LftCtx) : Value → Prop
  | .lit _ => True
  | .var _ => True
  | .tuple τs => ∀ τ ∈ τs, τ.AllFrozen Γ
  | .mutBorrow α τ_p τ_c =>
      LftFrozenOpt Γ α ∧ τ_p.AllFrozen Γ ∧ τ_c.AllFrozen Γ
  | .shrBorrow α τ => LftFrozenOpt Γ α ∧ τ.AllFrozen Γ
  | .mutLoan α τ => LftFrozenOpt Γ α ∧ τ.AllFrozen Γ
  | .shrLoan α τ => LftFrozenOpt Γ α ∧ τ.AllFrozen Γ
  | .resLoan α τ_p τ_c β τ_f =>
      LftFrozenOpt Γ α ∧ LftFrozenOpt Γ β ∧
        τ_p.AllFrozen Γ ∧ τ_c.AllFrozen Γ ∧ τ_f.AllFrozen Γ
  | .resBorrow α τ_p β τ_f =>
      LftFrozenOpt Γ α ∧ LftFrozenOpt Γ β ∧ τ_p.AllFrozen Γ ∧ τ_f.AllFrozen Γ
  | .box τ => τ.AllFrozen Γ
  | .adt _ αs τs =>
      (∀ α ∈ αs, LftFrozenOpt Γ α) ∧ (∀ τ ∈ τs, τ.AllFrozen Γ)
  | .cons _ _ _ υs => ∀ υ ∈ υs, υ.AllFrozen Γ
  | .bot _ => True
  | .fnPtr τs τ => (∀ τ' ∈ τs, τ'.AllFrozen Γ) ∧ τ.AllFrozen Γ
  | .symbolic _ _ => True
  | .ifThenElse _ τ₀ τ₁ => τ₀.AllFrozen Γ ∧ τ₁.AllFrozen Γ

end BorrowCheck.BC

end
