import Lean
import BorrowCheck.LLBCA.Path

namespace BorrowCheck.LLBCA.AccessFormat

open BorrowCheck.BC (Capa PathElem PathElems Path)

/-- `[]` would clash with Lean's indexing parser, so these scoped notations use `⟦ ⟧`. -/
scoped notation:50 "⊢ " v:arg "⟦" ps "⟧" " ⇒[" k:arg "]" " (" v' ", " ps' ")" =>
  _root_.BorrowCheck.LLBCA.Access v ps k v' ps'

scoped notation:50 Ω:arg " ⊢ " p " ⇒[" k:arg "]" " (" v ", " π ")" =>
  _root_.BorrowCheck.LLBCA.EnvAccess Ω p k v π

scoped notation:50 "⊢ " v:arg "⟦" ps "⟧" " = " result =>
  _root_.BorrowCheck.LLBCA.Read v ps result

scoped notation:50 "⊢ " Ω:arg "⟦" π "⟧" " = " v =>
  _root_.BorrowCheck.LLBCA.EnvRead Ω π v

scoped notation:50 "⊢ " v:arg "⟦" ps " ← " newTy "⟧" " = " result =>
  _root_.BorrowCheck.LLBCA.Write v ps newTy result

scoped notation:50 "⊢ " Ω:arg "⟦" π " ← " v "⟧" " = " Ω' =>
  _root_.BorrowCheck.LLBCA.EnvWrite Ω π v Ω'

open scoped BorrowCheck.LLBCA.AccessFormat

variable {Ω Ω' : Env} {i : Nat} {π : Path}
variable {v v' v₀ v_a v'_a v₁ v₁' v₂ v₂' v_cur v'_cur v_inner result out' v_new v_promise : Value}
variable {P P' Q Q' : PathElems} {k : Capa} {l : LoanId} {α : Lifetime} {τ_p τ_shr : BC.Value}

namespace Access

theorem baseThm (v : Value) (k : Capa) :
    ⊢ v⟦[]⟧ ⇒[k] (v, []) :=
  _root_.BorrowCheck.LLBCA.Access.base rfl rfl rfl

theorem derefBoxThm
    (h : ⊢ v₀⟦Q⟧ ⇒[k] (v', Q')) :
    ⊢ (.box v₀)⟦.deref :: Q⟧ ⇒[k] (v', .deref :: Q') :=
  _root_.BorrowCheck.LLBCA.Access.derefBox rfl rfl rfl h

theorem derefMutBorrowThm
    (h : ⊢ v_cur⟦Q⟧ ⇒[k] (v', Q')) :
    ⊢ (.mutBorrow l α τ_p v_cur)⟦.deref :: Q⟧ ⇒[k] (v', .deref :: Q') :=
  _root_.BorrowCheck.LLBCA.Access.derefMutBorrow rfl rfl rfl h

theorem derefShrBorrowThm
    (h : ⊢ v_cur⟦Q⟧ ⇒[.immut] (v', Q')) :
    ⊢ (.shrBorrow l α v_promise v_cur)⟦.deref :: Q⟧ ⇒[.immut] (v', .deref :: Q') :=
  _root_.BorrowCheck.LLBCA.Access.derefShrBorrow rfl rfl rfl h

theorem shrLoanThm
    (hQ : Q ≠ [])
    (h : ⊢ v_inner⟦Q⟧ ⇒[.immut] (v', Q')) :
    ⊢ (.shrLoan l α v_inner τ_shr)⟦Q⟧ ⇒[.immut] (v', .loan :: Q') :=
  _root_.BorrowCheck.LLBCA.Access.shrLoan rfl hQ rfl rfl h

theorem fieldFstThm
    (h : ⊢ v₁⟦Q⟧ ⇒[k] (v', Q')) :
    ⊢ (.pair v₁ v₂)⟦.fst :: Q⟧ ⇒[k] (v', .fst :: Q') :=
  _root_.BorrowCheck.LLBCA.Access.fieldFst rfl rfl rfl h

theorem fieldSndThm
    (h : ⊢ v₂⟦Q⟧ ⇒[k] (v', Q')) :
    ⊢ (.pair v₁ v₂)⟦.snd :: Q⟧ ⇒[k] (v', .snd :: Q') :=
  _root_.BorrowCheck.LLBCA.Access.fieldSnd rfl rfl rfl h

end Access

namespace EnvAccess

theorem baseThm
    (hLookup : Ω.lookup i = some v₀)
    (hAccess : ⊢ v₀⟦P⟧ ⇒[k] (v, P')) :
    Ω ⊢ ⟨i, P⟩ ⇒[k] (v, ⟨i, P'⟩) :=
  _root_.BorrowCheck.LLBCA.EnvAccess.base hLookup hAccess rfl

end EnvAccess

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
    ⊢ (.mutBorrow l α τ_p v_cur)⟦.deref :: Q⟧ = v' :=
  _root_.BorrowCheck.LLBCA.Read.derefMutBorrow rfl rfl h

theorem derefShrBorrowThm
    (h : ⊢ v_cur⟦Q⟧ = v') :
    ⊢ (.shrBorrow l α v_promise v_cur)⟦.deref :: Q⟧ = v' :=
  _root_.BorrowCheck.LLBCA.Read.derefShrBorrow rfl rfl h

theorem shrLoanThm
    (h : ⊢ v_inner⟦Q⟧ = v') :
    ⊢ (.shrLoan l α v_inner τ_shr)⟦.loan :: Q⟧ = v' :=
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
    ⊢ (.mutBorrow l α τ_p v_cur)⟦.deref :: Q ← v_new⟧ = .mutBorrow l α τ_p v'_cur :=
  _root_.BorrowCheck.LLBCA.Write.derefMutBorrow rfl rfl rfl h

theorem derefShrBorrowThm
    (h : ⊢ v_cur⟦Q ← v_new⟧ = v'_cur) :
    ⊢ (.shrBorrow l α v_promise v_cur)⟦.deref :: Q ← v_new⟧ = .shrBorrow l α v_promise v'_cur :=
  _root_.BorrowCheck.LLBCA.Write.derefShrBorrow rfl rfl rfl h

theorem shrLoanThm
    (h : ⊢ v_inner⟦Q ← v_new⟧ = out') :
    ⊢ (.shrLoan l α v_inner τ_shr)⟦.loan :: Q ← v_new⟧ = .shrLoan l α out' τ_shr :=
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

end BorrowCheck.LLBCA.AccessFormat
