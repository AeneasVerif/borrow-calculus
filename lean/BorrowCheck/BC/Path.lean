import BorrowCheck.BC.Env
import BorrowCheck.DocGen.Attr

namespace BorrowCheck.BC

inductive Capa where
  | mut : Capa
  | read : Capa
  | shared : Option Lifetime → Capa
  deriving DecidableEq, Inhabited

inductive PathElem where
  | deref : PathElem
  | loan : PathElem
  | fst : PathElem
  | snd : PathElem
  deriving DecidableEq, Inhabited

abbrev PathElems := List PathElem

structure Path where
  pos : Nat
  projs : PathElems
  deriving DecidableEq, Inhabited

@[rules "Path read rules", "Read"]
inductive Read : Value → PathElems → Value → Prop where
  | base : ∀ {τ τ' : Value} {projs : PathElems},
      projs = [] →
      τ' = τ →
      Read τ projs τ'
  | derefBox : ∀ {v τ' τ : Value} {projs Pi : PathElems},
      v = .box τ →
      projs = .deref :: Pi →
      Read τ Pi τ' →
      Read v projs τ'
  | derefMutBorrow : ∀ {v τ' : Value} {α : Lifetime} {τ_p τ_cur : Value} {projs Pi : PathElems},
      v = .mutBorrow α τ_p τ_cur →
      projs = .deref :: Pi →
      Read τ_cur Pi τ' →
      Read v projs τ'
  | derefShrBorrow : ∀ {v τ' τ : Value} {α : Lifetime} {projs Pi : PathElems},
      v = .shrBorrow α τ →
      projs = .deref :: Pi →
      Read τ Pi τ' →
      Read v projs τ'
  | mutLoan : ∀ {v τ' τ : Value} {α : Lifetime} {projs Pi : PathElems},
      v = .mutLoan α τ →
      projs = .loan :: Pi →
      Read τ Pi τ' →
      Read v projs τ'
  | shrLoan : ∀ {v τ' τ : Value} {α : Lifetime} {projs Pi : PathElems},
      v = .shrLoan α τ →
      projs = .loan :: Pi →
      Read τ Pi τ' →
      Read v projs τ'
  | fieldFst : ∀ {v τ' τ₁ τ₂ : Value} {projs Pi : PathElems},
      v = .pair τ₁ τ₂ →
      projs = .fst :: Pi →
      Read τ₁ Pi τ' →
      Read v projs τ'
  | fieldSnd : ∀ {v τ' τ₁ τ₂ : Value} {projs Pi : PathElems},
      v = .pair τ₁ τ₂ →
      projs = .snd :: Pi →
      Read τ₂ Pi τ' →
      Read v projs τ'

@[rules_ext Read "Read"]
inductive EnvRead (Ω : Env) (path : Path) (τ' : Value) : Prop where
  | base : ∀ {τ : Value},
      Ω.lookup path.pos = some τ →
      Read τ path.projs τ' →
      EnvRead Ω path τ'

@[rules "Path write rules", "Write"]
inductive Write : Value → PathElems → Value → Value → Prop where
  | base : ∀ {τ τ_n out : Value} {projs : PathElems},
      projs = [] →
      out = τ_n →
      Write τ projs τ_n out
  | derefBox : ∀ {v τ_n out τ τ' : Value} {projs Pi : PathElems},
      v = .box τ →
      projs = .deref :: Pi →
      out = .box τ' →
      Write τ Pi τ_n τ' →
      Write v projs τ_n out
  | derefMutBorrow : ∀ {v τ_n out : Value} {α : Lifetime} {τ_p τ_cur τ_cur' : Value} {projs Pi : PathElems},
      v = .mutBorrow α τ_p τ_cur →
      projs = .deref :: Pi →
      out = .mutBorrow α τ_p τ_cur' →
      Write τ_cur Pi τ_n τ_cur' →
      Write v projs τ_n out
  | derefShrBorrow : ∀ {v τ_n out τ τ' : Value} {α : Lifetime} {projs Pi : PathElems},
      v = .shrBorrow α τ →
      projs = .deref :: Pi →
      out = .shrBorrow α τ' →
      Write τ Pi τ_n τ' →
      Write v projs τ_n out
  | mutLoan : ∀ {v τ_n out τ τ' : Value} {α : Lifetime} {projs Pi : PathElems},
      v = .mutLoan α τ →
      projs = .loan :: Pi →
      out = .mutLoan α τ' →
      Write τ Pi τ_n τ' →
      Write v projs τ_n out
  | shrLoan : ∀ {v τ_n out τ τ' : Value} {α : Lifetime} {projs Pi : PathElems},
      v = .shrLoan α τ →
      projs = .loan :: Pi →
      out = .shrLoan α τ' →
      Write τ Pi τ_n τ' →
      Write v projs τ_n out
  | fieldFst : ∀ {v τ_n out τ₁ τ₂ τ₁' : Value} {projs Pi : PathElems},
      v = .pair τ₁ τ₂ →
      projs = .fst :: Pi →
      out = .pair τ₁' τ₂ →
      Write τ₁ Pi τ_n τ₁' →
      Write v projs τ_n out
  | fieldSnd : ∀ {v τ_n out τ₁ τ₂ τ₂' : Value} {projs Pi : PathElems},
      v = .pair τ₁ τ₂ →
      projs = .snd :: Pi →
      out = .pair τ₁ τ₂' →
      Write τ₂ Pi τ_n τ₂' →
      Write v projs τ_n out

@[rules_ext Write "Write"]
inductive EnvWrite (Ω : Env) (path : Path) (τ_n : Value) (Ω' : Env) : Prop where
  | base : ∀ {τ τ' : Value},
      Ω.lookup path.pos = some τ →
      Write τ path.projs τ_n τ' →
      Ω' = Ω.update path.pos τ' →
      EnvWrite Ω path τ_n Ω'

/-! ### Path prefixes and disjointness

We reuse Mathlib's list prefix definition `π <+: π'` (`List.IsPrefix`) to define that
the prefix relation between two `PathElems`. -/

/-- Two value paths are disjoint iff neither is a prefix of the other. -/
def PathElems.Disjoint (π π' : PathElems) : Prop :=
  ¬ (π <+: π') ∧ ¬ (π' <+: π)

/-- `p ≺ p'`: environment-path prefix. -/
def Path.IsPrefix (p p' : Path) : Prop :=
  p.pos = p'.pos ∧ p.projs <+: p'.projs

/-- Two environment paths are disjoint iff neither is a prefix of the other. -/
def Path.Disjoint (p p' : Path) : Prop :=
  ¬ p.IsPrefix p' ∧ ¬ p'.IsPrefix p

end BorrowCheck.BC
