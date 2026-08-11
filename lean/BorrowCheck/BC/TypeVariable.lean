import BorrowCheck.BC.Env

namespace BorrowCheck.BC

inductive TyVarCapability where
  | copy
  | move
  /-- `a : Forget_inside`: the type variable is forgettable at the indirection level
      `inside`. `Forget_false` is stronger than `Forget_true`: a variable that is
      forgettable anywhere is in particular forgettable behind an indirection. -/
  | forget (inside : Bool)
  deriving DecidableEq, Inhabited

structure TyVarConstraint where
  name : String
  capability : TyVarCapability
  deriving DecidableEq, Inhabited

structure TyVarCtx where
  names : Set String
  constraints : Set TyVarConstraint

def TyVarCtx.empty : TyVarCtx := ⟨∅, ∅⟩

@[typst "jtycopy" [true, true]]
def TyVarCopy (Δ : TyVarCtx) (name : String) : Prop :=
  ⟨name, .copy⟩ ∈ Δ.constraints

@[typst "jtymove" [true, true]]
def TyVarMove (Δ : TyVarCtx) (name : String) : Prop :=
  ⟨name, .move⟩ ∈ Δ.constraints

@[typst "jtyforget" [true, true, true]]
def TyVarForget (Δ : TyVarCtx) (name : String) (inside : Bool) : Prop :=
  ⟨name, .forget inside⟩ ∈ Δ.constraints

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

end BorrowCheck.BC
