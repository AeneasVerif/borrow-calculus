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

open scoped BorrowCheck.LLBCA.PathFormat

variable {Ω : Env} {i : Nat} {π : Path}
variable {v v' v₀ v₁ v₁' v₂ v₂' v_cur v'_cur v_inner out' v_new : Value}
variable {P P' Q : PathElems} {l : LoanId} {α₀ : Lifetime}
variable {α : Option Lifetime} {τ_p : BC.Value}

namespace Read

theorem baseThm (v : Value) :
    ⊢ v⟦[]⟧ = v :=
  _root_.BorrowCheck.LLBCA.Read.base rfl rfl

theorem derefBoxThm
    (h : ⊢ v₀⟦Q⟧ = v') :
    ⊢ (.box v₀)⟦.deref :: Q⟧ = v' :=
  _root_.BorrowCheck.LLBCA.Read.derefBox rfl rfl h

theorem derefMutBorrowThm
    (h : ⊢ v_cur⟦Q⟧ = v') :
    ⊢ (.mutBorrow l α₀ α τ_p v_cur)⟦.deref :: Q⟧ = v' :=
  _root_.BorrowCheck.LLBCA.Read.derefMutBorrow rfl rfl h

theorem deadMutLoanThm
    (h : ⊢ v_inner⟦Q⟧ = v') :
    ⊢ (.deadMutLoan α v_inner)⟦.loan :: Q⟧ = v' :=
  _root_.BorrowCheck.LLBCA.Read.deadMutLoan rfl rfl h

theorem shrLoanThm
    (h : ⊢ v_inner⟦Q⟧ = v') :
    ⊢ (.shrLoan l α v_inner)⟦.loan :: Q⟧ = v' :=
  _root_.BorrowCheck.LLBCA.Read.shrLoan rfl rfl h

theorem fieldFstThm
    (h : ⊢ v₁⟦Q⟧ = v') :
    ⊢ (.pair v₁ v₂)⟦.fst :: Q⟧ = v' :=
  _root_.BorrowCheck.LLBCA.Read.fieldFst rfl rfl h

theorem fieldSndThm
    (h : ⊢ v₂⟦Q⟧ = v') :
    ⊢ (.pair v₁ v₂)⟦.snd :: Q⟧ = v' :=
  _root_.BorrowCheck.LLBCA.Read.fieldSnd rfl rfl h

end Read

namespace EnvRead

theorem baseThm
    (hLookup : Ω.lookup i = some v₀)
    (hRead : ⊢ v₀⟦P⟧ = v) :
    ⊢ Ω⟦⟨i, P⟩⟧ = v :=
  _root_.BorrowCheck.LLBCA.EnvRead.base hLookup hRead

end EnvRead

namespace Write

theorem baseThm (v v_new : Value) :
    ⊢ v⟦[] ← v_new⟧ = v_new :=
  _root_.BorrowCheck.LLBCA.Write.base rfl rfl

theorem derefBoxThm
    (h : ⊢ v₀⟦Q ← v_new⟧ = out') :
    ⊢ (.box v₀)⟦.deref :: Q ← v_new⟧ = .box out' :=
  _root_.BorrowCheck.LLBCA.Write.derefBox rfl rfl rfl h

theorem derefMutBorrowThm
    (h : ⊢ v_cur⟦Q ← v_new⟧ = v'_cur) :
    ⊢ (.mutBorrow l α₀ α τ_p v_cur)⟦.deref :: Q ← v_new⟧ =
        .mutBorrow l α₀ α τ_p v'_cur :=
  _root_.BorrowCheck.LLBCA.Write.derefMutBorrow rfl rfl rfl h

theorem deadMutLoanThm
    (h : ⊢ v_inner⟦Q ← v_new⟧ = out') :
    ⊢ (.deadMutLoan α v_inner)⟦.loan :: Q ← v_new⟧ = .deadMutLoan α out' :=
  _root_.BorrowCheck.LLBCA.Write.deadMutLoan rfl rfl rfl h

theorem shrLoanThm
    (h : ⊢ v_inner⟦Q ← v_new⟧ = out') :
    ⊢ (.shrLoan l α v_inner)⟦.loan :: Q ← v_new⟧ = .shrLoan l α out' :=
  _root_.BorrowCheck.LLBCA.Write.shrLoan rfl rfl rfl h

theorem fieldFstThm
    (h : ⊢ v₁⟦Q ← v_new⟧ = v₁') :
    ⊢ (.pair v₁ v₂)⟦.fst :: Q ← v_new⟧ = .pair v₁' v₂ :=
  _root_.BorrowCheck.LLBCA.Write.fieldFst rfl rfl rfl h

theorem fieldSndThm
    (h : ⊢ v₂⟦Q ← v_new⟧ = v₂') :
    ⊢ (.pair v₁ v₂)⟦.snd :: Q ← v_new⟧ = .pair v₁ v₂' :=
  _root_.BorrowCheck.LLBCA.Write.fieldSnd rfl rfl rfl h

end Write

namespace EnvWrite

theorem baseThm
    (hLookup : Ω.lookup i = some v)
    (hWrite : ⊢ v⟦P ← v_new⟧ = v') :
    ⊢ Ω⟦⟨i, P⟩ ← v_new⟧ = Ω.update i v' :=
  _root_.BorrowCheck.LLBCA.EnvWrite.base hLookup hWrite rfl

end EnvWrite

end BorrowCheck.LLBCA.PathFormat
