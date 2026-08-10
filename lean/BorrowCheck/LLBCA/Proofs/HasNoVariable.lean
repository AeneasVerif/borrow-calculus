import BorrowCheck.LLBCA.TypeVariable

namespace BorrowCheck.BC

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

end BorrowCheck.BC
