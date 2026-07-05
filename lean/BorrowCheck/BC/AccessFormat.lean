import Lean
import BorrowCheck.BC.Access

namespace BorrowCheck.BC.AccessFormat

/-- `[]` would clash with Lean's indexing parser, so these scoped notations use `⟦ ⟧`. -/
scoped notation:50 "⊢ " v:arg "⟦" ps "⟧" " ⇒[" k:arg "]" " (" v' ", " ps' ")" =>
  _root_.BorrowCheck.BC.Access v ps k v' ps'

scoped notation:50 Ω:arg " ⊢ " p " ⇒[" k:arg "]" " (" v ", " π ")" =>
  _root_.BorrowCheck.BC.EnvAccess Ω p k v π

scoped notation:50 "⊢ " v:arg "⟦" ps "⟧" " = " result =>
  _root_.BorrowCheck.BC.Read v ps result

scoped notation:50 "⊢ₑ " Ω:arg "⟦" π "⟧" " = " v =>
  _root_.BorrowCheck.BC.EnvRead Ω π v

scoped notation:50 "⊢ " v:arg "⟦" ps " ← " newTy "⟧" " = " result =>
  _root_.BorrowCheck.BC.Write v ps newTy result

scoped notation:50 "⊢ₑ " Ω:arg "⟦" π " ← " v "⟧" " = " Ω' =>
  _root_.BorrowCheck.BC.EnvWrite Ω π v Ω'

open scoped BorrowCheck.BC.AccessFormat

variable {Ω Ω' : Env} {x : String} {π : Path}
variable {v v' result t t' out' cur cur' τ τ' t₁ t₂ newTy promise promise' : Value}
variable {P P' : PathElems} {k : Capa} {α : Lifetime}

namespace Access

theorem baseThm (v : Value) (k : Capa) :
    ⊢ v⟦[]⟧ ⇒[k] (v, []) :=
    by grind [Access]

theorem derefBoxThm
    (h : ⊢ t⟦P⟧ ⇒[k] (v', P')) :
    ⊢ (.box t)⟦.deref :: P⟧ ⇒[k] (v', .deref :: P') :=
    by grind [Access]

theorem derefMutBorrowThm
    (h : ⊢ cur⟦P⟧ ⇒[k] (v', P')) :
    ⊢ (.mutBorrow α promise cur)⟦.deref :: P⟧ ⇒[k] (v', .deref :: P') :=
    by grind [Access]

theorem derefShrBorrowThm
    (h : ⊢ cur⟦P⟧ ⇒[.immut] (v', P')) :
    ⊢ (.shrBorrow α promise cur)⟦.deref :: P⟧ ⇒[.immut] (v', .deref :: P') :=
    by grind [Access]

theorem shrLoanThm
    (hP : P ≠ [])
    (h : ⊢ τ⟦P⟧ ⇒[.immut] (v', P')) :
    ⊢ (.shrLoan α τ)⟦P⟧ ⇒[.immut] (v', .loan :: P') :=
    by grind [Access]

theorem fieldFstThm
    (h : ⊢ t₁⟦P⟧ ⇒[k] (v', P')) :
    ⊢ (.pair t₁ t₂)⟦.fst :: P⟧ ⇒[k] (v', .fst :: P') :=
    by grind [Access]

theorem fieldSndThm
    (h : ⊢ t₂⟦P⟧ ⇒[k] (v', P')) :
    ⊢ (.pair t₁ t₂)⟦.snd :: P⟧ ⇒[k] (v', .snd :: P') :=
    by grind [Access]

end Access

namespace EnvAccess

theorem baseThm
    (hLookup : Ω.lookup x = some t)
    (hAccess : ⊢ t⟦P⟧ ⇒[k] (v, P')) :
    Ω ⊢ ⟨x, P⟩ ⇒[k] (v, ⟨x, P'⟩) :=
  _root_.BorrowCheck.BC.EnvAccess.base hLookup rfl rfl hAccess

end EnvAccess

namespace Read

theorem baseThm (v : Value) :
    ⊢ v⟦[]⟧ = v :=
  _root_.BorrowCheck.BC.Read.base rfl rfl

theorem derefBoxThm
    (h : ⊢ t⟦P⟧ = result) :
    ⊢ (.box t)⟦.deref :: P⟧ = result :=
  _root_.BorrowCheck.BC.Read.derefBox rfl rfl h

theorem derefMutBorrowThm
    (h : ⊢ cur⟦P⟧ = result) :
    ⊢ (.mutBorrow α promise cur)⟦.deref :: P⟧ = result :=
  _root_.BorrowCheck.BC.Read.derefMutBorrow rfl rfl h

theorem derefShrBorrowThm
    (h : ⊢ cur⟦P⟧ = result) :
    ⊢ (.shrBorrow α promise cur)⟦.deref :: P⟧ = result :=
  _root_.BorrowCheck.BC.Read.derefShrBorrow rfl rfl h

theorem mutLoanThm
    (h : ⊢ t⟦P⟧ = result) :
    ⊢ (.mutLoan α t)⟦.loan :: P⟧ = result :=
  _root_.BorrowCheck.BC.Read.mutLoan rfl rfl h

theorem shrLoanThm
    (h : ⊢ t⟦P⟧ = result) :
    ⊢ (.shrLoan α t)⟦.loan :: P⟧ = result :=
  _root_.BorrowCheck.BC.Read.shrLoan rfl rfl h

theorem fieldFstThm
    (h : ⊢ t₁⟦P⟧ = result) :
    ⊢ (.pair t₁ t₂)⟦.fst :: P⟧ = result :=
  _root_.BorrowCheck.BC.Read.fieldFst rfl rfl h

theorem fieldSndThm
    (h : ⊢ t₂⟦P⟧ = result) :
    ⊢ (.pair t₁ t₂)⟦.snd :: P⟧ = result :=
  _root_.BorrowCheck.BC.Read.fieldSnd rfl rfl h

end Read

namespace EnvRead

theorem baseThm
    (hLookup : Ω.lookup x = some t)
    (hRead : ⊢ t⟦P⟧ = v) :
    ⊢ₑ Ω⟦Path.mk x P⟧ = v :=
  _root_.BorrowCheck.BC.EnvRead.base hLookup rfl hRead

end EnvRead

namespace Write

theorem baseThm (v newTy : Value) :
    ⊢ v⟦[] ← newTy⟧ = newTy :=
  _root_.BorrowCheck.BC.Write.base rfl rfl

theorem derefBoxThm
    (h : ⊢ t⟦P ← newTy⟧ = out') :
    ⊢ (.box t)⟦.deref :: P ← newTy⟧ = .box out' :=
  _root_.BorrowCheck.BC.Write.derefBox rfl rfl rfl h

theorem derefMutBorrowThm
    (h : ⊢ cur⟦P ← newTy⟧ = cur') :
    ⊢ (.mutBorrow α promise cur)⟦.deref :: P ← newTy⟧ = .mutBorrow α promise cur' :=
  _root_.BorrowCheck.BC.Write.derefMutBorrow rfl rfl rfl h

theorem derefShrBorrowThm
    (h : ⊢ cur⟦P ← newTy⟧ = cur') :
    ⊢ (.shrBorrow α promise cur)⟦.deref :: P ← newTy⟧ = .shrBorrow α promise cur' :=
  _root_.BorrowCheck.BC.Write.derefShrBorrow rfl rfl rfl h

theorem mutLoanThm
    (h : ⊢ t⟦P ← newTy⟧ = out') :
    ⊢ (.mutLoan α t)⟦.loan :: P ← newTy⟧ = .mutLoan α out' :=
  _root_.BorrowCheck.BC.Write.mutLoan rfl rfl rfl h

theorem shrLoanThm
    (h : ⊢ t⟦P ← newTy⟧ = out') :
    ⊢ (.shrLoan α t)⟦.loan :: P ← newTy⟧ = .shrLoan α out' :=
  _root_.BorrowCheck.BC.Write.shrLoan rfl rfl rfl h

theorem fieldFstThm
    (h : ⊢ t₁⟦P ← newTy⟧ = t₁') :
    ⊢ (.pair t₁ t₂)⟦.fst :: P ← newTy⟧ = .pair t₁' t₂ :=
  _root_.BorrowCheck.BC.Write.fieldFst rfl rfl rfl h

theorem fieldSndThm
    (h : ⊢ t₂⟦P ← newTy⟧ = t₂') :
    ⊢ (.pair t₁ t₂)⟦.snd :: P ← newTy⟧ = .pair t₁ t₂' :=
  _root_.BorrowCheck.BC.Write.fieldSnd rfl rfl rfl h

end Write

namespace EnvWrite

theorem baseThm
    (hLookup : Ω.lookup x = some t)
    (hWrite : ⊢ t⟦P ← newTy⟧ = t') :
    ⊢ₑ Ω⟦Path.mk x P ← newTy⟧ = Ω.update x t' :=
  _root_.BorrowCheck.BC.EnvWrite.base hLookup rfl rfl hWrite

end EnvWrite

end BorrowCheck.BC.AccessFormat
