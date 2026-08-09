import Lean
import BorrowCheck.LLBC.Path

namespace BorrowCheck.LLBC.AccessFormat

open BorrowCheck.BC (Capa PathElem PathElems Path)

/-- `[]` would clash with Lean's indexing parser, so these scoped notations use `⟦ ⟧`. -/
scoped notation:50 "⊢ " v:arg "⟦" ps "⟧" " ⇒[" k:arg "]" " (" v' ", " ps' ")" =>
  _root_.BorrowCheck.LLBC.Access v ps k v' ps'

scoped notation:50 Ω:arg " ⊢ " p " ⇒[" k:arg "]" " (" v ", " π ")" =>
  _root_.BorrowCheck.LLBC.EnvAccess Ω p k v π

scoped notation:50 "⊢ " v:arg "⟦" ps "⟧" " = " result =>
  _root_.BorrowCheck.LLBC.Read v ps result

scoped notation:50 "⊢ " Ω:arg "⟦" π "⟧" " = " v =>
  _root_.BorrowCheck.LLBC.EnvRead Ω π v

scoped notation:50 "⊢ " v:arg "⟦" ps " ← " newTy "⟧" " = " result =>
  _root_.BorrowCheck.LLBC.Write v ps newTy result

scoped notation:50 "⊢ " Ω:arg "⟦" π " ← " v "⟧" " = " Ω' =>
  _root_.BorrowCheck.LLBC.EnvWrite Ω π v Ω'

end BorrowCheck.LLBC.AccessFormat
