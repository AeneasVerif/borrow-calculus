import Lean
import BorrowCheck.LLBC.Access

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

open scoped BorrowCheck.LLBC.AccessFormat

variable {Ω Ω' : Env} {x : String} {π : Path}
variable {v v' v₀ v_a v'_a v₁ v₁' v₂ v₂' result out' v_new : Value}
variable {P P' Q Q' : PathElems} {k : Capa} {l : LoanId}

namespace Access

theorem baseThm (v : Value) (k : Capa) :
    ⊢ v⟦[]⟧ ⇒[k] (v, []) :=
  _root_.BorrowCheck.LLBC.Access.base rfl rfl rfl

theorem derefBoxThm
    (h : ⊢ v₀⟦Q⟧ ⇒[k] (v', Q')) :
    ⊢ (.box v₀)⟦.deref :: Q⟧ ⇒[k] (v', .deref :: Q') :=
  _root_.BorrowCheck.LLBC.Access.derefBox rfl rfl rfl h

theorem derefMutBorrowThm
    (h : ⊢ v_a⟦Q⟧ ⇒[k] (v', Q')) :
    ⊢ (.mutBorrow l v_a)⟦.deref :: Q⟧ ⇒[k] (v', .deref :: Q') :=
  _root_.BorrowCheck.LLBC.Access.derefMutBorrow rfl rfl rfl h

theorem fieldFstThm
    (h : ⊢ v₁⟦Q⟧ ⇒[k] (v', Q')) :
    ⊢ (.pair v₁ v₂)⟦.fst :: Q⟧ ⇒[k] (v', .fst :: Q') :=
  _root_.BorrowCheck.LLBC.Access.fieldFst rfl rfl rfl h

theorem fieldSndThm
    (h : ⊢ v₂⟦Q⟧ ⇒[k] (v', Q')) :
    ⊢ (.pair v₁ v₂)⟦.snd :: Q⟧ ⇒[k] (v', .snd :: Q') :=
  _root_.BorrowCheck.LLBC.Access.fieldSnd rfl rfl rfl h

end Access

namespace EnvAccess

theorem baseThm
    (hLookup : Ω.lookup x = some v₀)
    (hAccess : ⊢ v₀⟦P⟧ ⇒[k] (v, P')) :
    Ω ⊢ ⟨x, P⟩ ⇒[k] (v, ⟨x, P'⟩) :=
  _root_.BorrowCheck.LLBC.EnvAccess.base hLookup rfl rfl hAccess

end EnvAccess

namespace Read

theorem baseThm (v : Value) :
    ⊢ v⟦[]⟧ = v :=
  _root_.BorrowCheck.LLBC.Read.base rfl rfl

theorem derefBoxThm
    (h : ⊢ v₀⟦Q⟧ = v') :
    ⊢ (.box v₀)⟦.deref :: Q⟧ = v' :=
  _root_.BorrowCheck.LLBC.Read.derefBox rfl rfl h

theorem derefMutBorrowThm
    (h : ⊢ v_a⟦Q⟧ = v') :
    ⊢ (.mutBorrow l v_a)⟦.deref :: Q⟧ = v' :=
  _root_.BorrowCheck.LLBC.Read.derefMutBorrow rfl rfl h

theorem fieldFstThm
    (h : ⊢ v₁⟦Q⟧ = v') :
    ⊢ (.pair v₁ v₂)⟦.fst :: Q⟧ = v' :=
  _root_.BorrowCheck.LLBC.Read.fieldFst rfl rfl h

theorem fieldSndThm
    (h : ⊢ v₂⟦Q⟧ = v') :
    ⊢ (.pair v₁ v₂)⟦.snd :: Q⟧ = v' :=
  _root_.BorrowCheck.LLBC.Read.fieldSnd rfl rfl h

end Read

namespace EnvRead

theorem baseThm
    (hLookup : Ω.lookup x = some v₀)
    (hRead : ⊢ v₀⟦P⟧ = v) :
    ⊢ Ω⟦⟨x, P⟩⟧ = v :=
  _root_.BorrowCheck.LLBC.EnvRead.base hLookup rfl hRead

end EnvRead

namespace Write

theorem baseThm (v v_new : Value) :
    ⊢ v⟦[] ← v_new⟧ = v_new :=
  _root_.BorrowCheck.LLBC.Write.base rfl rfl

theorem derefBoxThm
    (h : ⊢ v₀⟦Q ← v_new⟧ = out') :
    ⊢ (.box v₀)⟦.deref :: Q ← v_new⟧ = .box out' :=
  _root_.BorrowCheck.LLBC.Write.derefBox rfl rfl rfl h

theorem derefMutBorrowThm
    (h : ⊢ v_a⟦Q ← v_new⟧ = v'_a) :
    ⊢ (.mutBorrow l v_a)⟦.deref :: Q ← v_new⟧ = .mutBorrow l v'_a :=
  _root_.BorrowCheck.LLBC.Write.derefMutBorrow rfl rfl rfl h

theorem fieldFstThm
    (h : ⊢ v₁⟦Q ← v_new⟧ = v₁') :
    ⊢ (.pair v₁ v₂)⟦.fst :: Q ← v_new⟧ = .pair v₁' v₂ :=
  _root_.BorrowCheck.LLBC.Write.fieldFst rfl rfl rfl h

theorem fieldSndThm
    (h : ⊢ v₂⟦Q ← v_new⟧ = v₂') :
    ⊢ (.pair v₁ v₂)⟦.snd :: Q ← v_new⟧ = .pair v₁ v₂' :=
  _root_.BorrowCheck.LLBC.Write.fieldSnd rfl rfl rfl h

end Write

namespace EnvWrite

theorem baseThm
    (hLookup : Ω.lookup x = some v)
    (hWrite : ⊢ v⟦P ← v_new⟧ = v') :
    ⊢ Ω⟦⟨x, P⟩ ← v_new⟧ = Ω.update x v' :=
  _root_.BorrowCheck.LLBC.EnvWrite.base hLookup rfl rfl hWrite

end EnvWrite

end BorrowCheck.LLBC.AccessFormat
