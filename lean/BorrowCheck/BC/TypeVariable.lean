module

public import BorrowCheck.BC.Lifetime

@[expose] public section

namespace BorrowCheck.BC

inductive TyVarCapability where
  | copy
  | move
  /-- `a : Forget`: the type variable is forgettable outside an indirection. -/
  | forget
  deriving DecidableEq, Inhabited

structure TyVarConstraint where
  name : String
  capability : TyVarCapability
  deriving DecidableEq, Inhabited

attribute [typst "tycapcopy"] TyVarCapability.copy
attribute [typst "tycapmove"] TyVarCapability.move
attribute [typst "tycapforget"] TyVarCapability.forget
attribute [typst "tyvarconstraint" [true, true] false] TyVarConstraint.mk

structure TyVarCtx where
  names : Set String
  constraints : Set TyVarConstraint

/-- `∅`: the empty type-variable context (no variables and no constraints). -/
@[typst "sym.emptyset"]
def TyVarCtx.empty : TyVarCtx := ⟨∅, ∅⟩

/-- TyVar-Copy: `Δ ⊢ a : Copy`. -/
@[rules "Type-variable constraint rules", "TyVar",
  typst "jtycopy" [true, true], docRule "Copy"]
def TyVarCopy (Δ : TyVarCtx) (a : String) : Prop :=
  ⟨a, .copy⟩ ∈ Δ.constraints

/-- TyVar-Move: `Δ ⊢ a : Move`. -/
@[rules_ext TyVarCopy "TyVar" 1, typst "jtymove" [true, true], docRule "Move"]
def TyVarMove (Δ : TyVarCtx) (a : String) : Prop :=
  ⟨a, .move⟩ ∈ Δ.constraints

/-- TyVar-Forget: `Δ ⊢ a : Forget`. -/
@[rules_ext TyVarCopy "TyVar" 2, typst "jtyforget" [true, true],
  docRule "Forget"]
def TyVarForget (Δ : TyVarCtx) (a : String) : Prop :=
  ⟨a, .forget⟩ ∈ Δ.constraints

end BorrowCheck.BC

end
