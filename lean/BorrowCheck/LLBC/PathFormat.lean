import Lean
import BorrowCheck.LLBC.Path

namespace BorrowCheck.LLBC.AccessFormat

/-- `[]` would clash with Lean's indexing parser, so these scoped notations use `⟦ ⟧`. -/
scoped notation:50 Ω:arg ", " π:arg " ⊢ " v:arg "⟦" ps "⟧" " ⇒[" k:arg "]"
    " (" v' ", " π' ")" =>
  _root_.BorrowCheck.LLBC.PlaceEval Ω π v ps k v' π'

scoped notation:50 Ω:arg " ⊢ " p " ⇒[" k:arg "]" " (" v ", " π ")" =>
  _root_.BorrowCheck.LLBC.Place Ω p k v π

scoped notation:50 "⊢ " v:arg "⟦" ps "⟧" " = " result =>
  _root_.BorrowCheck.LLBC.Read v ps result

scoped notation:50 "⊢ " Ω:arg "⟦" π "⟧" " = " v =>
  _root_.BorrowCheck.LLBC.EnvRead Ω π v

scoped notation:50 "⊢ " v:arg "⟦" ps " ← " newTy "⟧" " = " result =>
  _root_.BorrowCheck.LLBC.Write v ps newTy result

scoped notation:50 "⊢ " Ω:arg "⟦" π " ← " v "⟧" " = " Ω' =>
  _root_.BorrowCheck.LLBC.EnvWrite Ω π v Ω'

end BorrowCheck.LLBC.AccessFormat
