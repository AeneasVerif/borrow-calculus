module

public import BorrowCheck.BC.Env
public import BorrowCheck.DocGen.Attr

@[expose] public section

namespace BorrowCheck.BC

inductive Capa where
  | mut : Capa
  | immut : Capa
  | noShrDeref : Capa
  | deref : Lifetime → Capa
  deriving DecidableEq, Inhabited

/-- BC path projections `Π`. LLBC^α has its own, larger category (`LLBCA.PathElem`); the two
    are related by the injection `ι` (`BC.PathElem.toLLBCA`), never by an erasure. -/
inductive PathElem where
  | deref : PathElem
  | loan : PathElem
  | field : Nat → PathElem
  deriving DecidableEq, Inhabited

abbrev PathElems := List PathElem

/-- An environment path: a binding *position* together with a list of projections.

    The reference writes a variable where this field stores a position, matching
    the by-position addressing of `Env.lookup` / `Env.update`. -/
structure Path where
  pos : Nat
  projs : PathElems
  deriving DecidableEq, Inhabited

/-- Extend a path with further projections: `π ++ pe = ⟨π.pos, π.projs ++ pe⟩`. Lets the
    place-projection rules write `π ++ [∗]` (as in the reference) instead of unfolding the
    path structure. -/
instance : HAppend Path PathElems Path where
  hAppend π pe := ⟨π.pos, π.projs ++ pe⟩

@[rules "Path read rules", "Read", typst "jreadty" [false, true, true]]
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
  | derefMutBorrow : ∀ {v τ' : Value} {α : Option Lifetime}
      {τ_p τ_c : Value} {projs Pi : PathElems},
      v = .mutBorrow α τ_p τ_c →
      projs = .deref :: Pi →
      Read τ_c Pi τ' →
      Read v projs τ'
  | mutLoan : ∀ {v τ' τ : Value} {α : Option Lifetime}
      {projs Pi : PathElems},
      v = .mutLoan α τ →
      projs = .loan :: Pi →
      Read τ Pi τ' →
      Read v projs τ'
  | derefShrBorrow : ∀ {v τ' τ : Value} {α : Option Lifetime}
      {projs Pi : PathElems},
      v = .shrBorrow α τ →
      projs = .deref :: Pi →
      Read τ Pi τ' →
      Read v projs τ'
  | shrLoan : ∀ {v τ' τ : Value} {α : Option Lifetime}
      {projs Pi : PathElems},
      v = .shrLoan α τ →
      projs = .loan :: Pi →
      Read τ Pi τ' →
      Read v projs τ'
  | resLoan : ∀ {v τ' τ_p τ_c τ_f : Value} {α β : Option Lifetime}
      {projs Pi : PathElems},
      v = .resLoan α τ_p τ_c β τ_f →
      projs = .loan :: Pi →
      Read τ_c Pi τ' →
      Read v projs τ'
  | fieldTuple : ∀ {v τ τ' : Value} {τs : List Value}
      {i : Nat} {projs Pi : PathElems},
      v = .tuple τs →
      τs[i]? = some τ →
      projs = .field i :: Pi →
      Read τ Pi τ' →
      Read v projs τ'
  | fieldCons : ∀ {v τ' υ_f : Value} {T : String} {n : Nat}
      {τs υs : List Value}
      {f : Nat} {projs Pi : PathElems},
      v = .cons T n τs υs →
      υs[f]? = some υ_f →
      projs = .field f :: Pi →
      Read υ_f Pi τ' →
      Read v projs τ'

@[rules_ext Read "Read", typst "jenvread" [true, true, true]]
inductive EnvRead (Ω : Env) (π : Path) (τ' : Value) : Prop where
  | base : ∀ {τ : Value},
      Ω.lookup π.pos = some τ →
      Read τ π.projs τ' →
      EnvRead Ω π τ'

@[rules "Path write rules", "Write", typst "jwritety" [false, true, true, true]]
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
  | derefMutBorrow : ∀ {v τ_n out : Value} {α : Option Lifetime}
      {τ_p τ_c τ'_c : Value} {projs Pi : PathElems},
      v = .mutBorrow α τ_p τ_c →
      projs = .deref :: Pi →
      out = .mutBorrow α τ_p τ'_c →
      Write τ_c Pi τ_n τ'_c →
      Write v projs τ_n out
  | mutLoan : ∀ {v τ_n out τ τ' : Value}
      {α : Option Lifetime} {projs Pi : PathElems},
      v = .mutLoan α τ →
      projs = .loan :: Pi →
      out = .mutLoan α τ' →
      Write τ Pi τ_n τ' →
      Write v projs τ_n out
  | derefShrBorrow : ∀ {v τ_n out τ τ' : Value}
      {α : Option Lifetime} {projs Pi : PathElems},
      v = .shrBorrow α τ →
      projs = .deref :: Pi →
      out = .shrBorrow α τ' →
      Write τ Pi τ_n τ' →
      Write v projs τ_n out
  | shrLoan : ∀ {v τ_n out τ τ' : Value}
      {α : Option Lifetime} {projs Pi : PathElems},
      v = .shrLoan α τ →
      projs = .loan :: Pi →
      out = .shrLoan α τ' →
      Write τ Pi τ_n τ' →
      Write v projs τ_n out
  | resLoan : ∀ {v τ_n out τ_p τ_c τ'_c τ_f : Value}
      {α β : Option Lifetime} {projs Pi : PathElems},
      v = .resLoan α τ_p τ_c β τ_f →
      projs = .loan :: Pi →
      out = .resLoan α τ_p τ'_c β τ_f →
      Write τ_c Pi τ_n τ'_c →
      Write v projs τ_n out
  | fieldTuple : ∀ {v τ_n out τ τ' : Value} {τs : List Value}
      {i : Nat} {projs Pi : PathElems},
      v = .tuple τs →
      τs[i]? = some τ →
      projs = .field i :: Pi →
      out = .tuple (τs.set i τ') →
      Write τ Pi τ_n τ' →
      Write v projs τ_n out
  | fieldCons : ∀ {v τ_n out υ_f υ' : Value} {T : String} {n : Nat}
      {τs υs : List Value}
      {f : Nat} {projs Pi : PathElems},
      v = .cons T n τs υs →
      υs[f]? = some υ_f →
      projs = .field f :: Pi →
      out = .cons T n τs (υs.set f υ') →
      Write υ_f Pi τ_n υ' →
      Write v projs τ_n out

@[rules_ext Write "Write", typst "jenvwrite" [true, true, true, true]]
inductive EnvWrite (Ω : Env) (π : Path) (τ_n : Value) (Ω' : Env) : Prop where
  | base : ∀ {τ τ' : Value},
      Ω.lookup π.pos = some τ →
      Write τ π.projs τ_n τ' →
      Ω' = Ω.update π.pos τ' →
      EnvWrite Ω π τ_n Ω'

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
@[typst "pdisjoint" [true, true] false]
def Path.Disjoint (p p' : Path) : Prop :=
  ¬ p.IsPrefix p' ∧ ¬ p'.IsPrefix p

/-! ### DocGen annotations -/
attribute [typst "kmut"] Capa.mut
attribute [typst "kimmut"] Capa.immut
attribute [typst "knoshrderef"] Capa.noShrDeref
attribute [typst "kderef"] Capa.deref
attribute [typst "pderef"] PathElem.deref
attribute [typst "ploan"] PathElem.loan
attribute [typst "pfield" [true] false] PathElem.field
attribute [typst "tpath"] Path.mk
attribute [docRule "Empty"] Read.base
attribute [docRule "DerefBox"] Read.derefBox
attribute [docRule "MutableBorrow"] Read.derefMutBorrow
attribute [docRule "MutableLoan"] Read.mutLoan
attribute [docRule "SharedBorrow"] Read.derefShrBorrow
attribute [docRule "SharedLoan"] Read.shrLoan
attribute [docRule "ReservedLoan"] Read.resLoan
attribute [docRule "FieldTuple"] Read.fieldTuple
attribute [docRule "FieldCons"] Read.fieldCons
attribute [docRule "Base"] EnvRead.base
attribute [docRule "Empty"] Write.base
attribute [docRule "DerefBox"] Write.derefBox
attribute [docRule "MutableBorrow"] Write.derefMutBorrow
attribute [docRule "MutableLoan"] Write.mutLoan
attribute [docRule "SharedBorrow"] Write.derefShrBorrow
attribute [docRule "SharedLoan"] Write.shrLoan
attribute [docRule "ReservedLoan"] Write.resLoan
attribute [docRule "FieldTuple"] Write.fieldTuple
attribute [docRule "FieldCons"] Write.fieldCons
attribute [docRule "Base"] EnvWrite.base

end BorrowCheck.BC

end
