module

public import BorrowCheck.LLBCA.TypeVariable

@[expose] public section

namespace BorrowCheck.BC

def Ty.hasNoVariable : Ty → Prop
  | .lit _ => True
  | .var _ => False
  | .tuple τs => ∀ τ ∈ τs, τ.hasNoVariable
  | .mutBorrow _ τ_p τ_c => τ_p.hasNoVariable ∧ τ_c.hasNoVariable
  | .shrBorrow _ τ => τ.hasNoVariable
  | .mutLoan _ τ => τ.hasNoVariable
  | .shrLoan _ τ => τ.hasNoVariable
  | .resLoan _ τ_p τ_c _ τ_f =>
      τ_p.hasNoVariable ∧ τ_c.hasNoVariable ∧ τ_f.hasNoVariable
  | .resBorrow _ τ_p _ τ_f => τ_p.hasNoVariable ∧ τ_f.hasNoVariable
  | .box τ => τ.hasNoVariable
  | .adt _ _ τs => ∀ τ ∈ τs, τ.hasNoVariable
  | .cons _ _ τs υs =>
      (∀ τ ∈ τs, τ.hasNoVariable) ∧ (∀ υ ∈ υs, υ.hasNoVariable)
  | .bot τ => τ.hasNoVariable
  | .fnPtr _ _ τs τ => (∀ τ' ∈ τs, τ'.hasNoVariable) ∧ τ.hasNoVariable
  | .symbolic _ _ => True
  | .ifThenElse _ τ₀ τ₁ => τ₀.hasNoVariable ∧ τ₁.hasNoVariable
  | .variants _ τs V =>
      (∀ τ ∈ τs, τ.hasNoVariable) ∧ ∀ υs, some υs ∈ V → ∀ υ ∈ υs, υ.hasNoVariable

end BorrowCheck.BC

end
