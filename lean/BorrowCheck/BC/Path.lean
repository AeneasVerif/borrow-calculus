/-
  BorrowCheck.BC.Path — Environment paths, read and write

  See `doc/BC/08-path.typ`.
-/
module

public import BorrowCheck.BC.Env
public import BorrowCheck.DocGen.Attr

@[expose] public section

namespace BorrowCheck.BC

/-- BC path projections `Π`. LLBC^α has its own, larger category (`LLBCA.PathElem`); the two
    are related by the injection `ι` (`BC.PathElem.toLLBCA`), never by an erasure. -/
inductive PathElem where
  | deref : PathElem
  | field : Nat → PathElem
  | loan : PathElem
  deriving DecidableEq, Inhabited

abbrev PathElems := List PathElem

/-- An environment path `π = (i, Π)`: a binding *position* together with a list of
    projections.

    The reference writes a variable where this field stores a position, matching
    the by-position addressing of `Env.lookup` / `Env.update`. -/
structure Path where
  pos : Nat
  projs : PathElems
  deriving DecidableEq, Inhabited

/-- `τ ⟦Π⟧ = τ'`: reading the type `τ'` at the path projections `Π` in the type
    `τ`. -/
@[rules "Path read rules", "Read", typst "jreadty" [false, true, true]]
inductive Read : Value → PathElems → Value → Prop where
  /-- Read-Empty -/
  | base : ∀ {τ : Value} {projs : PathElems},
      projs = [] →
      Read τ projs τ
  /-- Read-DerefBox -/
  | derefBox : ∀ {v τ τ' : Value} {projs Pi : PathElems},
      v = .box τ →
      projs = .deref :: Pi →
      Read τ Pi τ' →
      Read v projs τ'
  /-- Read-MutableBorrow -/
  | derefMutBorrow : ∀ {v τ' : Value} {α : Option Lifetime}
      {τ_p τ_c : Value} {projs Pi : PathElems},
      v = .mutBorrow α τ_p τ_c →
      projs = .deref :: Pi →
      Read τ_c Pi τ' →
      Read v projs τ'
  /-- Read-SharedBorrow -/
  | derefShrBorrow : ∀ {v τ τ' : Value} {α : Option Lifetime}
      {projs Pi : PathElems},
      v = .shrBorrow α τ →
      projs = .deref :: Pi →
      Read τ Pi τ' →
      Read v projs τ'
  /-- Read-MutableLoan -/
  | mutLoan : ∀ {v τ τ' : Value} {α : Option Lifetime}
      {projs Pi : PathElems},
      v = .mutLoan α τ →
      projs = .loan :: Pi →
      Read τ Pi τ' →
      Read v projs τ'
  /-- Read-SharedLoan -/
  | shrLoan : ∀ {v τ τ' : Value} {α : Option Lifetime}
      {projs Pi : PathElems},
      v = .shrLoan α τ →
      projs = .loan :: Pi →
      Read τ Pi τ' →
      Read v projs τ'
  /-- Read-ReservedLoan -/
  | resLoan : ∀ {v τ τ_p τ_c τ_f : Value} {α β : Option Lifetime}
      {projs Pi : PathElems},
      v = .resLoan α τ_p τ_c β τ_f →
      projs = .loan :: Pi →
      Read τ_c Pi τ →
      Read v projs τ
  /-- Read-FieldTuple -/
  | fieldTuple : ∀ {v τ' : Value} {τs : List Value}
      {f : Nat} {projs Pi : PathElems},
      v = .tuple τs →
      projs = .field f :: Pi →
      (hf : f < τs.length) →
      Read τs[f] Pi τ' →
      Read v projs τ'
  /-- Read-FieldCons -/
  | fieldCons : ∀ {v τ' : Value} {T : String} {n : Nat}
      {τs υs : List Value}
      {f : Nat} {projs Pi : PathElems},
      v = .cons T n τs υs →
      projs = .field f :: Pi →
      (hf : f < υs.length) →
      Read υs[f] Pi τ' →
      Read v projs τ'

/-- `Ω ⊢ π = τ'`: reading the type `τ'` at the path `π` in the environment `Ω`. -/
@[rules_ext Read "Read", typst "jread" [true, true, true]]
inductive EnvRead (Ω : Env) (π : Path) (τ' : Value) : Prop where
  /-- Read-Base -/
  | base : ∀ {i : Nat} {Pi : PathElems} {τ : Value},
      π = ⟨i, Pi⟩ →
      Ω.lookup i = some τ →
      Read τ Pi τ' →
      EnvRead Ω π τ'

/-- `τ ⟦Π⟧ ← τ_new = τ'`: writing the type `τ_new` at the path projections `Π` in
    the type `τ`, producing the type `τ'`. -/
@[rules "Path write rules", "Write", typst "jwritety" [false, true, true, true]]
inductive Write : Value → PathElems → Value → Value → Prop where
  /-- Write-Empty -/
  | base : ∀ {τ τ_new : Value} {projs : PathElems},
      projs = [] →
      Write τ projs τ_new τ_new
  /-- Write-DerefBox -/
  | derefBox : ∀ {v τ_new out τ τ' : Value} {projs Pi : PathElems},
      v = .box τ →
      projs = .deref :: Pi →
      out = .box τ' →
      Write τ Pi τ_new τ' →
      Write v projs τ_new out
  /-- Write-MutableBorrow -/
  | derefMutBorrow : ∀ {v τ_new out : Value} {α : Option Lifetime}
      {τ_p τ_c τ'_c : Value} {projs Pi : PathElems},
      v = .mutBorrow α τ_p τ_c →
      projs = .deref :: Pi →
      out = .mutBorrow α τ_p τ'_c →
      Write τ_c Pi τ_new τ'_c →
      Write v projs τ_new out
  /-- Write-SharedBorrow -/
  | derefShrBorrow : ∀ {v τ_new out τ τ' : Value}
      {α : Option Lifetime} {projs Pi : PathElems},
      v = .shrBorrow α τ →
      projs = .deref :: Pi →
      out = .shrBorrow α τ' →
      Write τ Pi τ_new τ' →
      Write v projs τ_new out
  /-- Write-MutableLoan -/
  | mutLoan : ∀ {v τ_new out τ τ' : Value}
      {α : Option Lifetime} {projs Pi : PathElems},
      v = .mutLoan α τ →
      projs = .loan :: Pi →
      out = .mutLoan α τ' →
      Write τ Pi τ_new τ' →
      Write v projs τ_new out
  /-- Write-SharedLoan -/
  | shrLoan : ∀ {v τ_new out τ τ' : Value}
      {α : Option Lifetime} {projs Pi : PathElems},
      v = .shrLoan α τ →
      projs = .loan :: Pi →
      out = .shrLoan α τ' →
      Write τ Pi τ_new τ' →
      Write v projs τ_new out
  /-- Write-ReservedLoan -/
  | resLoan : ∀ {v τ_new out τ_p τ_c τ'_c τ_f : Value}
      {α β : Option Lifetime} {projs Pi : PathElems},
      v = .resLoan α τ_p τ_c β τ_f →
      projs = .loan :: Pi →
      out = .resLoan α τ_p τ'_c β τ_f →
      Write τ_c Pi τ_new τ'_c →
      Write v projs τ_new out
  /-- Write-FieldTuple -/
  | fieldTuple : ∀ {v τ_new out τ' : Value} {τs : List Value}
      {f : Nat} {projs Pi : PathElems},
      v = .tuple τs →
      projs = .field f :: Pi →
      out = .tuple (τs.set f τ') →
      (hf : f < τs.length) →
      Write τs[f] Pi τ_new τ' →
      Write v projs τ_new out
  /-- Write-FieldCons -/
  | fieldCons : ∀ {v τ_new out υ' : Value} {T : String} {n : Nat}
      {τs υs : List Value}
      {f : Nat} {projs Pi : PathElems},
      v = .cons T n τs υs →
      projs = .field f :: Pi →
      out = .cons T n τs (υs.set f υ') →
      (hf : f < υs.length) →
      Write υs[f] Pi τ_new υ' →
      Write v projs τ_new out

/-- `Ω ⊢ π ← τ_new = Ω'`: writing the type `τ_new` at the path `π` in the
    environment `Ω`, producing the environment `Ω'`. -/
@[rules_ext Write "Write", typst "jwrite" [true, true, true, true]]
inductive EnvWrite (Ω : Env) (π : Path) (τ_new : Value) (Ω' : Env) : Prop where
  /-- Write-Base -/
  | base : ∀ {i : Nat} {Pi : PathElems} {τ τ' : Value},
      π = ⟨i, Pi⟩ →
      Ω' = Ω.update i τ' →
      Ω.lookup i = some τ →
      Write τ Pi τ_new τ' →
      EnvWrite Ω π τ_new Ω'

/-! ### DocGen annotations -/
attribute [typst "pderef"] PathElem.deref
attribute [typst "pfield" [true] false] PathElem.field
attribute [typst "ploan"] PathElem.loan
attribute [typst "tpath"] Path.mk
attribute [docRule "Empty"] Read.base
attribute [docRule "DerefBox"] Read.derefBox
attribute [docRule "MutableBorrow"] Read.derefMutBorrow
attribute [docRule "SharedBorrow"] Read.derefShrBorrow
attribute [docRule "MutableLoan"] Read.mutLoan
attribute [docRule "SharedLoan"] Read.shrLoan
attribute [docRule "ReservedLoan"] Read.resLoan
attribute [docRule "FieldTuple"] Read.fieldTuple
attribute [docRule "FieldCons"] Read.fieldCons
attribute [docRule "Base"] EnvRead.base
attribute [docRule "Empty"] Write.base
attribute [docRule "DerefBox"] Write.derefBox
attribute [docRule "MutableBorrow"] Write.derefMutBorrow
attribute [docRule "SharedBorrow"] Write.derefShrBorrow
attribute [docRule "MutableLoan"] Write.mutLoan
attribute [docRule "SharedLoan"] Write.shrLoan
attribute [docRule "ReservedLoan"] Write.resLoan
attribute [docRule "FieldTuple"] Write.fieldTuple
attribute [docRule "FieldCons"] Write.fieldCons
attribute [docRule "Base"] EnvWrite.base

end BorrowCheck.BC

end
