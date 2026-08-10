import BorrowCheck.BC.Env

namespace BorrowCheck.BC

inductive TyVarCapability where
  | copy
  | move
  | forget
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

@[typst "jtyforget" [true, true]]
def TyVarForget (Δ : TyVarCtx) (name : String) : Prop :=
  ⟨name, .forget⟩ ∈ Δ.constraints

def Value.hasNoVariable : Value → Prop
  | .lit _ => True
  | .var _ => False
  | .tuple τs => ∀ τ ∈ τs, τ.hasNoVariable
  | .mutBorrow _ τ_p τ_c => τ_p.hasNoVariable ∧ τ_c.hasNoVariable
  | .shrBorrow _ τ => τ.hasNoVariable
  | .mutLoan _ τ => τ.hasNoVariable
  | .shrLoan _ τ => τ.hasNoVariable
  | .box τ => τ.hasNoVariable
  | .bot τ => τ.hasNoVariable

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
  | .bot _ => True

end BorrowCheck.BC
