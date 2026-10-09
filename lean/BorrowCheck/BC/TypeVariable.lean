module

public import BorrowCheck.BC.Env

@[expose] public section

namespace BorrowCheck.BC

inductive TyVarCapability where
  | copy
  | move
  /-- `a : Forget`: the type variable is forgettable outside an indirection. -/
  | forget
  /-- `a : Callable`: the type variable is callable (`doc/BC/09-callable.typ`). -/
  | callable
  deriving DecidableEq, Inhabited

structure TyVarConstraint where
  name : String
  capability : TyVarCapability
  deriving DecidableEq, Inhabited

attribute [typst "tycapcopy"] TyVarCapability.copy
attribute [typst "tycapmove"] TyVarCapability.move
attribute [typst "tycapforget"] TyVarCapability.forget
attribute [typst "tycapcallable"] TyVarCapability.callable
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

@[rules_ext TyVarCopy "TyVar" 2, typst "jtyforget" [true, true],
  docRule "Forget"]
def TyVarForget (Δ : TyVarCtx) (name : String) : Prop :=
  ⟨name, .forget⟩ ∈ Δ.constraints

@[rules_ext TyVarCopy "TyVar" 3, typst "jtycallable" [true, true],
  docRule "Callable"]
def TyVarCallable (Δ : TyVarCtx) (name : String) : Prop :=
  ⟨name, .callable⟩ ∈ Δ.constraints

end BorrowCheck.BC

end
