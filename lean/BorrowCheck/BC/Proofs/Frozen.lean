module

public import BorrowCheck.BC.Lifetime
public import BorrowCheck.BC.Env
public import BorrowCheck.BC.Proofs.RelocatedDefs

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

/-- A lifetime of a type is frozen, or bound by an enclosing function-pointer
    binder: `Ty.AllFrozen` recurses structurally into the bodies of function
    pointers, whose bound lifetimes are instantiated with frozen lifetimes when
    the pointer is called (as `LLBCA.LftFrozenOrBound`). -/
def LftFrozenOptOrBound (Γ : LftCtx) : Option LftVar → Prop
  | some (.bound _) => True
  | α => LftFrozenOpt Γ (LftVar.toFree? α)

@[simp] theorem LftFrozenOptOrBound_ofOpt {Γ : LftCtx} {a : Option Lifetime} :
    LftFrozenOptOrBound Γ (LftVar.ofOpt a) ↔ LftFrozenOpt Γ a := by
  cases a with
  | none => rfl
  | some α => rfl

/-- Every semantically inspected lifetime is frozen; constructor layout
    arguments are not inspected. -/
def Ty.AllFrozen (Γ : LftCtx) : Ty → Prop
  | .lit _ => True
  | .var _ => True
  | .tuple τs => ∀ τ ∈ τs, τ.AllFrozen Γ
  | .mutBorrow α τ_p τ_c =>
      LftFrozenOptOrBound Γ α ∧ τ_p.AllFrozen Γ ∧ τ_c.AllFrozen Γ
  | .shrBorrow α τ => LftFrozenOptOrBound Γ α ∧ τ.AllFrozen Γ
  | .mutLoan α τ => LftFrozenOptOrBound Γ α ∧ τ.AllFrozen Γ
  | .shrLoan α τ => LftFrozenOptOrBound Γ α ∧ τ.AllFrozen Γ
  | .resLoan α τ_p τ_c β τ_f =>
      LftFrozenOptOrBound Γ α ∧ LftFrozenOptOrBound Γ β ∧
        τ_p.AllFrozen Γ ∧ τ_c.AllFrozen Γ ∧ τ_f.AllFrozen Γ
  | .resBorrow α τ_p β τ_f =>
      LftFrozenOptOrBound Γ α ∧ LftFrozenOptOrBound Γ β ∧ τ_p.AllFrozen Γ ∧ τ_f.AllFrozen Γ
  | .box τ => τ.AllFrozen Γ
  | .adt _ αs τs =>
      (∀ α ∈ αs, LftFrozenOptOrBound Γ α) ∧ (∀ τ ∈ τs, τ.AllFrozen Γ)
  | .cons _ _ _ υs => ∀ υ ∈ υs, υ.AllFrozen Γ
  | .bot _ => True
  | .fnPtr _ C τs τ =>
      (∀ α ∈ LftVarConstraint.lifetimes C, α ∈ Γ.frozen) ∧
        (∀ τ' ∈ τs, τ'.AllFrozen Γ) ∧ τ.AllFrozen Γ
  | .symbolic _ _ => True
  | .ifThenElse _ τ₀ τ₁ => τ₀.AllFrozen Γ ∧ τ₁.AllFrozen Γ
  | .variants _ _ V => ∀ υs, some υs ∈ V → ∀ υ ∈ υs, υ.AllFrozen Γ

end BorrowCheck.BC

end
