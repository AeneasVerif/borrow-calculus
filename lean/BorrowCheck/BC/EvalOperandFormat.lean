import Lean
import BorrowCheck.BC.EvalOperand
import BorrowCheck.BC.AccessFormat

namespace BorrowCheck.BC.EvalOperandFormat

scoped notation:50 Γ:arg "; " Ω:arg " ⊢ " op " ⇓⟨" τ ", " Γ' ", " Ω' "⟩" =>
  _root_.BorrowCheck.BC.EvalOp Γ Ω op τ Γ' Ω'

scoped notation:50 Γ:arg "; " Ω:arg " ⊢ " rv " ⇓⟨" τ ", " Γ' ", " Ω' "⟩" =>
  _root_.BorrowCheck.BC.EvalRv Γ Ω rv τ Γ' Ω'

open scoped BorrowCheck.BC.AccessFormat BorrowCheck.BC.EvalOperandFormat

variable {Γ Γ₁ Γ' : LftCtx} {Ω Ω' Ω₁ : Env}
variable {p : Place} {π π_loan : Path} {α : Lifetime}
variable {τ τ₁ τ₂ τ_inner τ_loan : Value}
variable {o o₁ o₂ op₁ op₂ : Operand} {rv : Rvalue}
variable {P : PathElems}

namespace EvalOp

theorem moveThm
    (hAccess : Ω ⊢ p.toPath ⇒[.mut] (τ, π))
    (hMoveable : τ.isMoveable = true)
    (hWrite : ⊢ₑ Ω⟦π ← .bot τ⟧ = Ω') :
    Γ; Ω ⊢ (.move p) ⇓⟨τ, Γ, Ω'⟩ :=
  _root_.BorrowCheck.BC.EvalOp.move rfl hAccess hMoveable hWrite rfl

theorem copyThm
    (hAccess : Ω ⊢ p.toPath ⇒[.immut] (τ, π))
    (hCopyable : τ.isCopyable = true) :
    Γ; Ω ⊢ (.copy p) ⇓⟨τ, Γ, Ω⟩ :=
  _root_.BorrowCheck.BC.EvalOp.copy rfl hAccess hCopyable rfl rfl

theorem litThm (Γ : LftCtx) (Ω : Env) (lv : LitVal) :
    Γ; Ω ⊢ (.lit lv) ⇓⟨lv.toType, Γ, Ω⟩ :=
  _root_.BorrowCheck.BC.EvalOp.lit rfl rfl rfl rfl

theorem pairThm
    (h₁ : Γ; Ω ⊢ op₁ ⇓⟨τ₁, Γ₁, Ω₁⟩)
    (h₂ : Γ₁; Ω₁ ⊢ op₂ ⇓⟨τ₂, Γ', Ω'⟩) :
    Γ; Ω ⊢ (.pair op₁ op₂) ⇓⟨.pair τ₁ τ₂, Γ', Ω'⟩ :=
  _root_.BorrowCheck.BC.EvalOp.pair rfl rfl h₁ h₂

end EvalOp

namespace EvalRv

theorem opThm
    (h : Γ; Ω ⊢ o ⇓⟨τ, Γ', Ω'⟩) :
    Γ; Ω ⊢ (.op o) ⇓⟨τ, Γ', Ω'⟩ :=
  _root_.BorrowCheck.BC.EvalRv.op rfl h

theorem mutBorrowThm
    (hAccess : Ω ⊢ p.toPath ⇒[.mut] (τ_inner, π))
    (hFresh : α ∉ Γ.live ∧ α ∉ Γ.dead)
    (hWrite : ⊢ₑ Ω⟦π ← .mutLoan α τ_inner⟧ = Ω') :
    Γ; Ω ⊢ (.mutBorrow p) ⇓⟨.mutBorrow α τ_inner τ_inner, { Γ with live := Γ.live ∪ {α} }, Ω'⟩ :=
  _root_.BorrowCheck.BC.EvalRv.mutBorrow rfl hAccess hFresh hWrite rfl rfl

theorem shrBorrowFreshThm
    (hAccess : Ω ⊢ p.toPath ⇒[.immut] (τ_inner, π))
    (hFresh : α ∉ Γ.live ∧ α ∉ Γ.dead)
    (hWrite : ⊢ₑ Ω⟦π ← .shrLoan α τ_inner⟧ = Ω') :
    Γ; Ω ⊢ (.shrBorrow p) ⇓⟨.shrBorrow α τ_inner τ_inner, { Γ with live := Γ.live ∪ {α} }, Ω'⟩ :=
  _root_.BorrowCheck.BC.EvalRv.shrBorrowFresh rfl hAccess hFresh hWrite rfl rfl

theorem shrBorrowLoanedThm
    (hAccess : Ω ⊢ p.toPath ⇒[.immut] (.shrLoan α τ_inner, π)) :
    Γ; Ω ⊢ (.shrBorrow p) ⇓⟨.shrBorrow α τ_inner τ_inner, Γ, Ω⟩ :=
  _root_.BorrowCheck.BC.EvalRv.shrBorrowLoaned rfl hAccess rfl rfl rfl

theorem shrBorrowLoanedProjThm
    (hAccess : Ω ⊢ p.toPath ⇒[.immut] (τ_inner, π))
    (hSplit : π.splitAtLastLoan? = some (π_loan, P))
    (hReadLoan : ⊢ₑ Ω⟦π_loan⟧ = .shrLoan α τ_loan)
    (hReadCur : ⊢ τ_loan⟦P⟧ = τ_inner) :
    Γ; Ω ⊢ (.shrBorrow p) ⇓⟨.shrBorrow α τ_inner τ_inner, Γ, Ω⟩ :=
  _root_.BorrowCheck.BC.EvalRv.shrBorrowLoanedProj rfl hAccess hSplit hReadLoan hReadCur rfl rfl rfl

theorem boolNegThm
    (h : Γ; Ω ⊢ o ⇓⟨.lit .bool, Γ', Ω'⟩) :
    Γ; Ω ⊢ (.unOp .neg o) ⇓⟨.lit .bool, Γ', Ω'⟩ :=
  _root_.BorrowCheck.BC.EvalRv.boolNeg rfl h rfl

theorem u32AddThm
    (h₁ : Γ; Ω ⊢ o₁ ⇓⟨.lit .u32, Γ₁, Ω₁⟩)
    (h₂ : Γ₁; Ω₁ ⊢ o₂ ⇓⟨.lit .u32, Γ', Ω'⟩) :
    Γ; Ω ⊢ (.binOp .add o₁ o₂) ⇓⟨.lit .u32, Γ', Ω'⟩ :=
  _root_.BorrowCheck.BC.EvalRv.u32Add rfl h₁ h₂ rfl

theorem newThm
    (h : Γ; Ω ⊢ o ⇓⟨τ_inner, Γ', Ω'⟩) :
    Γ; Ω ⊢ (.new o) ⇓⟨.box τ_inner, Γ', Ω'⟩ :=
  _root_.BorrowCheck.BC.EvalRv.new rfl h rfl

end EvalRv

end BorrowCheck.BC.EvalOperandFormat
