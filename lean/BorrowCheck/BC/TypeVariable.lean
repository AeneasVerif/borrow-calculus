module

public import BorrowCheck.BC.Env

@[expose] public section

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

attribute [typst "tycapcopy"] TyVarCapability.copy
attribute [typst "tycapmove"] TyVarCapability.move
attribute [typst "tycapforget" [true] false] TyVarCapability.forget
attribute [typst "tyvarconstraint" [true, true] false] TyVarConstraint.mk

structure TyVarCtx where
  names : Set String
  constraints : Set TyVarConstraint

def TyVarCtx.empty : TyVarCtx := ⟨∅, ∅⟩

@[rules "Type-variable constraint rules", "TyVar",
  typst "jtycopy" [true, true], docRule "Copy"]
def TyVarCopy (Δ : TyVarCtx) (name : String) : Prop :=
  ⟨name, .copy⟩ ∈ Δ.constraints

@[rules_ext TyVarCopy "TyVar" 1, typst "jtymove" [true, true], docRule "Move"]
def TyVarMove (Δ : TyVarCtx) (name : String) : Prop :=
  ⟨name, .move⟩ ∈ Δ.constraints

@[rules_ext TyVarCopy "TyVar" 2, typst "jtyforget" [true, true, true],
  docRule "Forget"]
def TyVarForget (Δ : TyVarCtx) (name : String) (inside : Bool) : Prop :=
  ⟨name, .forget inside⟩ ∈ Δ.constraints

end BorrowCheck.BC

end
