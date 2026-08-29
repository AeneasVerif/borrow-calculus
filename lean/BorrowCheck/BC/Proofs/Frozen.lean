module

public import BorrowCheck.BC.Lifetime
public import BorrowCheck.BC.Env

@[expose] public section

/-!
# Frozen lifetimes and frozen BC types

These three predicates have **no counterpart in `doc/BC/*.typ`** (BC audit F19):
they are mechanization aids used exclusively to state and prove the LLBCα
simulation lemmas, so — per
`.github/skills/mechanizing-in-lean/SKILL.md`, "Separate definitions from proofs"
— they live under `Proofs/` rather than in the BC definition layer.
-/

namespace BorrowCheck.BC

def LftFrozenOpt (Γ : LftCtx) : Option Lifetime → Prop
  | none => False
  | some α => α ∈ Γ.frozen

def Value.AllFrozen (Γ : LftCtx) : Value → Prop
  | .lit _ => True
  | .var _ => True
  | .tuple τs => ∀ τ ∈ τs, τ.AllFrozen Γ
  | .mutBorrow α τ_p τ_c =>
      LftFrozenOpt Γ α ∧ τ_p.AllFrozen Γ ∧ τ_c.AllFrozen Γ
  | .shrBorrow α τ => LftFrozenOpt Γ α ∧ τ.AllFrozen Γ
  | .mutLoan α τ => LftFrozenOpt Γ α ∧ τ.AllFrozen Γ
  | .shrLoan α τ => LftFrozenOpt Γ α ∧ τ.AllFrozen Γ
  | .box τ => τ.AllFrozen Γ
  | .adt _ αs τs =>
      (∀ α ∈ αs, LftFrozenOpt Γ α) ∧ (∀ τ ∈ τs, τ.AllFrozen Γ)
  | .cons _ _ αs τs υs =>
      (∀ α ∈ αs, LftFrozenOpt Γ α) ∧ (∀ τ ∈ τs, τ.AllFrozen Γ) ∧
        (∀ υ ∈ υs, υ.AllFrozen Γ)
  | .bot _ => True

def LftCtx.frozenOnly (Γ : LftCtx) : LftCtx :=
  { live := Γ.frozen
    frozen := Γ.frozen
    constraints := { c |
      c.shorter ∈ Γ.frozen ∧
      c.longer ∈ Γ.frozen ∧
      LftLe Γ (some c.shorter) (some c.longer) } }

end BorrowCheck.BC

end
