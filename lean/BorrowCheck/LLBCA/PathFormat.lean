import Lean
import BorrowCheck.LLBCA.Path

/-!
Notation and convenience constructor lemmas for LLBC^α path `Read`/`Write`.

The env-parameterized place-evaluation judgement (`PlaceEval`/`Place`) is not given notation
here: its shape (threading an environment and a prefix path, with cross-environment jumps for
shared borrows) does not fit the local `⟦ ⟧` value-projection notation used for `Read`/`Write`.
-/

namespace BorrowCheck.LLBCA.PathFormat

open BorrowCheck.BC (PathElem PathElems Path)

/-- `[]` would clash with Lean's indexing parser, so these scoped notations use `⟦ ⟧`. -/
scoped notation:50 "⊢ " v:arg "⟦" ps "⟧" " = " result =>
  _root_.BorrowCheck.LLBCA.Read v ps result

scoped notation:50 "⊢ " Ω:arg "⟦" π "⟧" " = " v =>
  _root_.BorrowCheck.LLBCA.EnvRead Ω π v

scoped notation:50 "⊢ " v:arg "⟦" ps " ← " newTy "⟧" " = " result =>
  _root_.BorrowCheck.LLBCA.Write v ps newTy result

scoped notation:50 "⊢ " Ω:arg "⟦" π " ← " v "⟧" " = " Ω' =>
  _root_.BorrowCheck.LLBCA.EnvWrite Ω π v Ω'

end BorrowCheck.LLBCA.PathFormat
