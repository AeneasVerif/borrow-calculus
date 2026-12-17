module

public import BorrowCheck.BL.Spec.FromBC
public import BorrowCheck.BC.FunDeclWellFormed
public import BorrowCheck.BC.Proofs.SubstDeclSyntax
public import BorrowCheck.BC.Proofs.SubstId
public import BorrowCheck.BC.Proofs.Substitution
public import BorrowCheck.BC.Proofs.StatementRank

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.concreteInstances false

/-! The instance of a function at ground type arguments: a function without type parameters whose extra
    lifetime parameters are the lifetimes of the arguments, renamed apart. The substitutions of a call
    factor through it. -/

namespace BorrowCheck.BC

/-! ### Composition of substitutions -/

/-! ### Substitutions of lifetimes only -/

end BorrowCheck.BC

namespace BorrowCheck.BL

open BorrowCheck.BC FromBC

variable [Adts]

/-! ### The parameters of an instance -/

/-! ### The bridge: a call at ground type arguments is a call of the instance -/

/-- The lifetimes of the constraints of a function are among its parameters. -/
abbrev LftOk (f_d : FunDecl) : Prop :=
  ∀ c ∈ f_d.lifetimeConstraints, c.shorter ∈ f_d.lifetimes ∧ c.longer ∈ f_d.lifetimes

end BorrowCheck.BL
