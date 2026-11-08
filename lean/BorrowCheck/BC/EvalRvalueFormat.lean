import Lean
import BorrowCheck.BC.EvalRvalue
import BorrowCheck.BC.EvalPlace
import BorrowCheck.BC.EvalOperand

namespace BorrowCheck.BC.EvalRvalueFormat

/-- `[]` would clash with Lean's indexing parser, so these scoped notations use `⟦ ⟧`. -/
scoped notation:50 Γ:arg " ⊢ " v:arg "⟦" ps "⟧" " ⇒[" k:arg "]" " (" v' ", " ps' ")" =>
  _root_.BorrowCheck.BC.Ty.PlaceProj Γ v ps k v' ps'

scoped notation:50 Γ:arg "; " Ω:arg " ⊢ₚ " p " ⇒[" k:arg "]" " (" v ", " π ")" =>
  _root_.BorrowCheck.BC.Env.PlaceProj Γ Ω p k v π

scoped notation:50 "⊢ " v:arg "⟦" ps "⟧" " = " result =>
  _root_.BorrowCheck.BC.Ty.Read v ps result

scoped notation:50 "⊢ₑ " Ω:arg "⟦" π "⟧" " = " v =>
  _root_.BorrowCheck.BC.Env.Read Ω π v

scoped notation:50 "⊢ " v:arg "⟦" ps " ← " newTy "⟧" " = " result =>
  _root_.BorrowCheck.BC.Ty.Write v ps newTy result

scoped notation:50 "⊢ₑ " Ω:arg "⟦" π " ← " v "⟧" " = " Ω' =>
  _root_.BorrowCheck.BC.Env.Write Ω π v Ω'

scoped notation:50 Γ:arg "; " Ω:arg " ⊢ " op " ⇓⟨" τ ", " Ω' "⟩" =>
  _root_.BorrowCheck.BC.EvalOp Γ Ω op τ Ω'

scoped notation:50 Γ:arg "; " Ω:arg " ⊢ " rv " ⇓⟨" τ ", " Ω' "⟩" =>
  _root_.BorrowCheck.BC.EvalRv Γ Ω rv τ Ω'

end BorrowCheck.BC.EvalRvalueFormat
