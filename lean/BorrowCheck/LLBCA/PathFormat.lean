import Lean
import BorrowCheck.LLBCA.Path

/-!
Notation and convenience constructor lemmas for LLBC^α path `Read`/`Write`.

The env-parameterized place-evaluation judgement (`PlaceEval`/`Place`) is not given notation
here: its shape (threading an environment and a prefix path, with cross-environment jumps for
shared borrows) does not fit the local `⟦ ⟧` value-projection notation used for `Read`/`Write`.
-/

namespace BorrowCheck.LLBCA

/-- Rendering of the LLBC^α-only projections (`bot`, `var`, `cycle`, `ifThenElse`) lives here rather than
    with BC's formatter, because BC's path category has no such elements. -/
def PathElem.fmt : PathElem → String
  | .deref => "*"
  | .loan => "↓"
  | .bot => "↓₍bot₎"
  | .var => "↓₍var₎"
  | .cycle => "*₍cycle₎"
  | .field i => s!".{i}"
  | .ifThenElse => "↓₍if₎"

def Path.fmt (p : Path) : String :=
  match p.projs with
  | .field i :: rest =>
      toString p.pos ++ " " ++ String.join (s!".{i}" :: rest.map PathElem.fmt)
  | _ => toString p.pos ++ String.join (p.projs.map PathElem.fmt)

instance : Repr Path where
  reprPrec p _ := p.fmt

instance : ToString Path where
  toString := Path.fmt

instance (n : Nat) : OfNat Path n where
  ofNat := ⟨n, []⟩

end BorrowCheck.LLBCA

namespace BorrowCheck.LLBCA.PathFormat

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
