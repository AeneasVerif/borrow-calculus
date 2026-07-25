import Lean
import BorrowCheck.BC.EvalRvalue

namespace BorrowCheck.BC.EvalRvalueFormat

/-- `[]` would clash with Lean's indexing parser, so these scoped notations use `⟦ ⟧`. -/
scoped notation:50 Γ:arg " ⊢ " v:arg "⟦" ps "⟧" " ⇒[" k:arg "]" " (" v' ", " ps' ")" =>
  _root_.BorrowCheck.BC.Access Γ v ps k v' ps'

scoped notation:50 Γ:arg "; " Ω:arg " ⊢ₚ " p " ⇒[" k:arg "]" " (" v ", " π ")" =>
  _root_.BorrowCheck.BC.EnvAccess Γ Ω p k v π

scoped notation:50 "⊢ " v:arg "⟦" ps "⟧" " = " result =>
  _root_.BorrowCheck.BC.Read v ps result

scoped notation:50 "⊢ₑ " Ω:arg "⟦" π "⟧" " = " v =>
  _root_.BorrowCheck.BC.EnvRead Ω π v

scoped notation:50 "⊢ " v:arg "⟦" ps " ← " newTy "⟧" " = " result =>
  _root_.BorrowCheck.BC.Write v ps newTy result

scoped notation:50 "⊢ₑ " Ω:arg "⟦" π " ← " v "⟧" " = " Ω' =>
  _root_.BorrowCheck.BC.EnvWrite Ω π v Ω'

scoped notation:50 Γ:arg "; " Ω:arg " ⊢ " op " ⇓⟨" τ ", " Ω' "⟩" =>
  _root_.BorrowCheck.BC.EvalOp Γ Ω op τ Ω'

scoped notation:50 Γ:arg "; " Ω:arg " ⊢ " rv " ⇓⟨" τ ", " Ω' "⟩" =>
  _root_.BorrowCheck.BC.EvalRv Γ Ω rv τ Ω'

open scoped BorrowCheck.BC.EvalRvalueFormat

variable {Ω Ω' Ω₁ : Env} {p : Place} {π : Path} {i : Nat}
variable {v v' result t t' out' cur cur' τ τ' τ₁ τ₂ τ_inner t₁ t₂ newTy promise promise' : Value}
variable {P : List Proj} {P' Q : PathElems} {k : Capa} {α β : Lifetime}
variable {Γ : LftCtx}
variable {o o₁ o₂ op₁ op₂ : Operand} {rv : Rvalue}

-- ═══════════════════════════════════════════════════════════════════════════
-- Access pretty theorems
-- ═══════════════════════════════════════════════════════════════════════════

namespace Access

theorem baseThm (v : Value) (k : Capa) :
    Γ ⊢ v⟦[]⟧ ⇒[k] (v, []) :=
  _root_.BorrowCheck.BC.Access.base rfl rfl rfl

theorem derefBoxThm
    (h : Γ ⊢ t⟦P⟧ ⇒[k] (v', P')) :
    Γ ⊢ (.box t)⟦Proj.deref :: P⟧ ⇒[k] (v', PathElem.deref :: P') :=
  _root_.BorrowCheck.BC.Access.derefBox rfl rfl rfl h

theorem derefMutBorrowThm
    (hk : k = .mut ∨ k = .immut ∨ k = .noShrDeref ∨
      ∃ β, k = .deref β ∧ LftLe Γ β α)
    (h : Γ ⊢ cur⟦P⟧ ⇒[k] (v', P')) :
    Γ ⊢ (.mutBorrow α promise cur)⟦Proj.deref :: P⟧ ⇒[k]
      (v', PathElem.deref :: P') :=
  _root_.BorrowCheck.BC.Access.derefMutBorrow rfl rfl rfl hk h

theorem derefSharedBorrowThm
    (hk : k = .immut ∨ ∃ β, k = .deref β ∧ LftLe Γ β α)
    (h : Γ ⊢ τ⟦P⟧ ⇒[k] (v', P')) :
    Γ ⊢ (.shrBorrow α τ)⟦Proj.deref :: P⟧ ⇒[k]
      (v', PathElem.deref :: P') :=
  _root_.BorrowCheck.BC.Access.derefSharedBorrow rfl rfl rfl hk h

theorem enterSharedLoanThm
    (hk : k ≠ .mut)
    (h : Γ ⊢ τ⟦P⟧ ⇒[k] (v', P')) :
    Γ ⊢ (.shrLoan α τ)⟦P⟧ ⇒[k] (v', PathElem.loan :: P') :=
  _root_.BorrowCheck.BC.Access.enterSharedLoan rfl hk rfl rfl h

theorem fieldFstThm
    (h : Γ ⊢ t₁⟦P⟧ ⇒[k] (v', P')) :
    Γ ⊢ (.pair t₁ t₂)⟦Proj.fst :: P⟧ ⇒[k] (v', PathElem.fst :: P') :=
  _root_.BorrowCheck.BC.Access.fieldFst rfl rfl rfl h

theorem fieldSndThm
    (h : Γ ⊢ t₂⟦P⟧ ⇒[k] (v', P')) :
    Γ ⊢ (.pair t₁ t₂)⟦Proj.snd :: P⟧ ⇒[k] (v', PathElem.snd :: P') :=
  _root_.BorrowCheck.BC.Access.fieldSnd rfl rfl rfl h

end Access

namespace EnvAccess

theorem baseThm
    (hFind : Ω.findVarPos p.var = some i)
    (hLookup : Ω.lookup i = some t)
    (hAccess : Γ ⊢ t⟦p.elems⟧ ⇒[k] (v, P')) :
    Γ; Ω ⊢ₚ p ⇒[k] (v, ⟨i, P'⟩) :=
  _root_.BorrowCheck.BC.EnvAccess.base hFind hLookup hAccess rfl

end EnvAccess

-- ═══════════════════════════════════════════════════════════════════════════
-- Read pretty theorems
-- ═══════════════════════════════════════════════════════════════════════════

namespace Read

theorem baseThm (v : Value) :
    ⊢ v⟦[]⟧ = v :=
  _root_.BorrowCheck.BC.Read.base rfl rfl

theorem derefBoxThm
    (h : ⊢ t⟦Q⟧ = result) :
    ⊢ (.box t)⟦.deref :: Q⟧ = result :=
  _root_.BorrowCheck.BC.Read.derefBox rfl rfl h

theorem derefMutBorrowThm
    (h : ⊢ cur⟦Q⟧ = result) :
    ⊢ (.mutBorrow α promise cur)⟦.deref :: Q⟧ = result :=
  _root_.BorrowCheck.BC.Read.derefMutBorrow rfl rfl h

theorem derefShrBorrowThm
    (h : ⊢ τ⟦Q⟧ = result) :
    ⊢ (.shrBorrow α τ)⟦.deref :: Q⟧ = result :=
  _root_.BorrowCheck.BC.Read.derefShrBorrow rfl rfl h

theorem mutLoanThm
    (h : ⊢ t⟦Q⟧ = result) :
    ⊢ (.mutLoan α t)⟦.loan :: Q⟧ = result :=
  _root_.BorrowCheck.BC.Read.mutLoan rfl rfl h

theorem shrLoanThm
    (h : ⊢ t⟦Q⟧ = result) :
    ⊢ (.shrLoan α t)⟦.loan :: Q⟧ = result :=
  _root_.BorrowCheck.BC.Read.shrLoan rfl rfl h

theorem fieldFstThm
    (h : ⊢ t₁⟦Q⟧ = result) :
    ⊢ (.pair t₁ t₂)⟦.fst :: Q⟧ = result :=
  _root_.BorrowCheck.BC.Read.fieldFst rfl rfl h

theorem fieldSndThm
    (h : ⊢ t₂⟦Q⟧ = result) :
    ⊢ (.pair t₁ t₂)⟦.snd :: Q⟧ = result :=
  _root_.BorrowCheck.BC.Read.fieldSnd rfl rfl h

end Read

namespace EnvRead

theorem baseThm
    (hLookup : Ω.lookup i = some t)
    (hRead : ⊢ t⟦Q⟧ = v) :
    ⊢ₑ Ω⟦Path.mk i Q⟧ = v :=
  _root_.BorrowCheck.BC.EnvRead.base hLookup hRead

end EnvRead

-- ═══════════════════════════════════════════════════════════════════════════
-- Write pretty theorems
-- ═══════════════════════════════════════════════════════════════════════════

namespace Write

theorem baseThm (v newTy : Value) :
    ⊢ v⟦[] ← newTy⟧ = newTy :=
  _root_.BorrowCheck.BC.Write.base rfl rfl

theorem derefBoxThm
    (h : ⊢ t⟦Q ← newTy⟧ = out') :
    ⊢ (.box t)⟦.deref :: Q ← newTy⟧ = .box out' :=
  _root_.BorrowCheck.BC.Write.derefBox rfl rfl rfl h

theorem derefMutBorrowThm
    (h : ⊢ cur⟦Q ← newTy⟧ = cur') :
    ⊢ (.mutBorrow α promise cur)⟦.deref :: Q ← newTy⟧ = .mutBorrow α promise cur' :=
  _root_.BorrowCheck.BC.Write.derefMutBorrow rfl rfl rfl h

theorem derefShrBorrowThm
    (h : ⊢ τ⟦Q ← newTy⟧ = τ') :
    ⊢ (.shrBorrow α τ)⟦.deref :: Q ← newTy⟧ = .shrBorrow α τ' :=
  _root_.BorrowCheck.BC.Write.derefShrBorrow rfl rfl rfl h

theorem mutLoanThm
    (h : ⊢ t⟦Q ← newTy⟧ = out') :
    ⊢ (.mutLoan α t)⟦.loan :: Q ← newTy⟧ = .mutLoan α out' :=
  _root_.BorrowCheck.BC.Write.mutLoan rfl rfl rfl h

theorem shrLoanThm
    (h : ⊢ t⟦Q ← newTy⟧ = out') :
    ⊢ (.shrLoan α t)⟦.loan :: Q ← newTy⟧ = .shrLoan α out' :=
  _root_.BorrowCheck.BC.Write.shrLoan rfl rfl rfl h

theorem fieldFstThm
    (h : ⊢ t₁⟦Q ← newTy⟧ = t₁') :
    ⊢ (.pair t₁ t₂)⟦.fst :: Q ← newTy⟧ = .pair t₁' t₂ :=
  _root_.BorrowCheck.BC.Write.fieldFst rfl rfl rfl h

theorem fieldSndThm
    (h : ⊢ t₂⟦Q ← newTy⟧ = t₂') :
    ⊢ (.pair t₁ t₂)⟦.snd :: Q ← newTy⟧ = .pair t₁ t₂' :=
  _root_.BorrowCheck.BC.Write.fieldSnd rfl rfl rfl h

end Write

namespace EnvWrite

theorem baseThm
    (hLookup : Ω.lookup i = some t)
    (hWrite : ⊢ t⟦Q ← newTy⟧ = t') :
    ⊢ₑ Ω⟦Path.mk i Q ← newTy⟧ = Ω.update i t' :=
  _root_.BorrowCheck.BC.EnvWrite.base hLookup hWrite rfl

end EnvWrite

-- ═══════════════════════════════════════════════════════════════════════════
-- EvalOp pretty theorems
-- ═══════════════════════════════════════════════════════════════════════════

namespace EvalOp

theorem moveThm
    (hAccess : Γ; Ω ⊢ₚ p ⇒[.mut] (τ, π))
    (hMoveable : τ.isMoveable = true)
    (hWrite : ⊢ₑ Ω⟦π ← .bot τ⟧ = Ω') :
    Γ; Ω ⊢ (.move p) ⇓⟨τ, Ω'⟩ :=
  _root_.BorrowCheck.BC.EvalOp.move rfl hAccess hMoveable hWrite

theorem copyThm
    (hAccess : Γ; Ω ⊢ₚ p ⇒[.immut] (τ, π))
    (hCopy : Copy τ τ') :
    Γ; Ω ⊢ (.copy p) ⇓⟨τ', Ω⟩ :=
  _root_.BorrowCheck.BC.EvalOp.copy rfl hAccess hCopy rfl

theorem litThm (Γ : LftCtx) (Ω : Env) (lv : Literal.Val) :
    Γ; Ω ⊢ (.lit lv) ⇓⟨lv.toType, Ω⟩ :=
  _root_.BorrowCheck.BC.EvalOp.lit rfl rfl rfl

theorem pairThm
    (h₁ : Γ; Ω ⊢ op₁ ⇓⟨τ₁, Ω₁⟩)
    (h₂ : Γ; Ω₁ ⊢ op₂ ⇓⟨τ₂, Ω'⟩) :
    Γ; Ω ⊢ (.pair op₁ op₂) ⇓⟨.pair τ₁ τ₂, Ω'⟩ :=
  _root_.BorrowCheck.BC.EvalOp.pair rfl rfl h₁ h₂

end EvalOp

-- ═══════════════════════════════════════════════════════════════════════════
-- EvalRv pretty theorems
-- ═══════════════════════════════════════════════════════════════════════════

namespace EvalRv

theorem opThm
    (h : Γ; Ω ⊢ o ⇓⟨τ, Ω'⟩) :
    Γ; Ω ⊢ (.op o) ⇓⟨τ, Ω'⟩ :=
  _root_.BorrowCheck.BC.EvalRv.op rfl h

theorem mutBorrowThm
    (hAccess : Γ; Ω ⊢ₚ p ⇒[.mut] (τ_inner, π))
    (hCompat : Compat τ τ_inner)
    (hWfτ : Value.AllLive Γ τ)
    (hLiveβ : β ∈ Γ.live)
    (hLe : LftGe Γ α β)
    (hWrite : ⊢ₑ Ω⟦π ← .mutLoan α τ⟧ = Ω') :
    Γ; Ω ⊢ (.mutBorrow p) ⇓⟨.mutBorrow β τ τ_inner, Ω'⟩ :=
  _root_.BorrowCheck.BC.EvalRv.mutBorrow rfl hAccess hCompat hWfτ hLiveβ hLe hWrite rfl

theorem shrBorrowFreshThm
    (hAccess : Γ; Ω ⊢ₚ p ⇒[.noShrDeref] (τ, π))
    (hLiveβ : β ∈ Γ.live)
    (hLe : LftGe Γ α β)
    (hSub0 : Subtype Γ τ τ_l)
    (hSub : SharedSubtype Γ τ_l τ_inner)
    (hLiveL : Value.AllLive Γ τ_l)
    (hLiveInner : Value.AllLive Γ τ_inner)
    (hWrite : ⊢ₑ Ω⟦π ← .shrLoan α τ_l⟧ = Ω') :
    Γ; Ω ⊢ (.shrBorrow p) ⇓⟨.shrBorrow β τ_inner, Ω'⟩ :=
  _root_.BorrowCheck.BC.EvalRv.shrBorrowFresh rfl hAccess hLiveβ hLe hSub0 hSub
    hLiveL hLiveInner hWrite rfl

theorem shrBorrowBorrowThm
    (hAccess : Γ; Ω ⊢ₚ p ⇒[.immut] (.shrBorrow α τ_l, π))
    (hProj : Γ ⊢ τ_l⟦P⟧ ⇒[(.deref β)] (τ, P'))
    (hLiveβ : β ∈ Γ.live)
    (hLe : LftGe Γ α β)
    (hSub : SharedSubtype Γ τ τ_inner)
    (hLiveInner : Value.AllLive Γ τ_inner) :
    Γ; Ω ⊢ (.shrBorrow (p ++ P)) ⇓⟨.shrBorrow β τ_inner, Ω⟩ :=
  _root_.BorrowCheck.BC.EvalRv.shrBorrowBorrow rfl hAccess hLiveβ hLe hProj hSub
    hLiveInner rfl rfl

theorem shrBorrowLoanThm
    (hAccess : Γ; Ω ⊢ₚ p ⇒[.immut] (.shrLoan α τ_l, π))
    (hProj : Γ ⊢ τ_l⟦P⟧ ⇒[(.deref β)] (τ, P'))
    (hLiveβ : β ∈ Γ.live)
    (hLe : LftGe Γ α β)
    (hSub : SharedSubtype Γ τ τ_inner)
    (hLiveInner : Value.AllLive Γ τ_inner) :
    Γ; Ω ⊢ (.shrBorrow (p ++ P)) ⇓⟨.shrBorrow β τ_inner, Ω⟩ :=
  _root_.BorrowCheck.BC.EvalRv.shrBorrowLoan rfl hAccess hLiveβ hLe hProj hSub
    hLiveInner rfl rfl

theorem boolNegThm
    (h : Γ; Ω ⊢ o ⇓⟨.lit .bool, Ω'⟩) :
    Γ; Ω ⊢ (.unOp .neg o) ⇓⟨.lit .bool, Ω'⟩ :=
  _root_.BorrowCheck.BC.EvalRv.boolNeg rfl h rfl

theorem u32AddThm
    (h₁ : Γ; Ω ⊢ o₁ ⇓⟨.lit .u32, Ω₁⟩)
    (h₂ : Γ; Ω₁ ⊢ o₂ ⇓⟨.lit .u32, Ω'⟩) :
    Γ; Ω ⊢ (.binOp .add o₁ o₂) ⇓⟨.lit .u32, Ω'⟩ :=
  _root_.BorrowCheck.BC.EvalRv.u32Add rfl h₁ h₂ rfl

theorem newThm
    (h : Γ; Ω ⊢ o ⇓⟨τ_inner, Ω'⟩) :
    Γ; Ω ⊢ (.new o) ⇓⟨.box τ_inner, Ω'⟩ :=
  _root_.BorrowCheck.BC.EvalRv.new rfl h rfl

end EvalRv

end BorrowCheck.BC.EvalRvalueFormat
