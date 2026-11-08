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
inductive Ty.Read : Ty → PathElems → Ty → Prop where
  /-- Read-Empty -/
  | empty : ∀ {τ : Ty} {projs : PathElems},
      projs = [] →
      Ty.Read τ projs τ
  /-- Read-DerefBox -/
  | derefBox : ∀ {v τ τ' : Ty} {projs Pi : PathElems},
      v = .box τ →
      projs = .deref :: Pi →
      Ty.Read τ Pi τ' →
      Ty.Read v projs τ'
  /-- Read-MutableBorrow -/
  | mutBorrow : ∀ {v τ' : Ty} {α : Option Lifetime}
      {τ_p τ_c : Ty} {projs Pi : PathElems},
      v = .mutBorrow α τ_p τ_c →
      projs = .deref :: Pi →
      Ty.Read τ_c Pi τ' →
      Ty.Read v projs τ'
  /-- Read-SharedBorrow -/
  | shrBorrow : ∀ {v τ τ' : Ty} {α : Option Lifetime}
      {projs Pi : PathElems},
      v = .shrBorrow α τ →
      projs = .deref :: Pi →
      Ty.Read τ Pi τ' →
      Ty.Read v projs τ'
  /-- Read-MutableLoan -/
  | mutLoan : ∀ {v τ τ' : Ty} {α : Option Lifetime}
      {projs Pi : PathElems},
      v = .mutLoan α τ →
      projs = .loan :: Pi →
      Ty.Read τ Pi τ' →
      Ty.Read v projs τ'
  /-- Read-SharedLoan -/
  | shrLoan : ∀ {v τ τ' : Ty} {α : Option Lifetime}
      {projs Pi : PathElems},
      v = .shrLoan α τ →
      projs = .loan :: Pi →
      Ty.Read τ Pi τ' →
      Ty.Read v projs τ'
  /-- Read-ReservedLoan -/
  | resLoan : ∀ {v τ τ_p τ_c τ_f : Ty} {α β : Option Lifetime}
      {projs Pi : PathElems},
      v = .resLoan α τ_p τ_c β τ_f →
      projs = .loan :: Pi →
      Ty.Read τ_c Pi τ →
      Ty.Read v projs τ
  /-- Read-FieldTuple -/
  | fieldTuple : ∀ {v τ' : Ty} {τs : List Ty}
      {f : Nat} {projs Pi : PathElems},
      v = .tuple τs →
      projs = .field f :: Pi →
      (hf : f < τs.length) →
      Ty.Read τs[f] Pi τ' →
      Ty.Read v projs τ'
  /-- Read-FieldCons -/
  | fieldCons : ∀ {v τ' : Ty} {T : String} {n : Nat}
      {τs υs : List Ty}
      {f : Nat} {projs Pi : PathElems},
      v = .cons T n τs υs →
      projs = .field f :: Pi →
      (hf : f < υs.length) →
      Ty.Read υs[f] Pi τ' →
      Ty.Read v projs τ'

/-- `Ω ⊢ π = τ'`: reading the type `τ'` at the path `π` in the environment `Ω`. -/
@[rules_ext Ty.Read "Read", typst "jread" [true, true, true]]
inductive Env.Read (Ω : Env) (π : Path) (τ' : Ty) : Prop where
  /-- Read-Base -/
  | base : ∀ {i : Nat} {Pi : PathElems} {τ : Ty},
      π = ⟨i, Pi⟩ →
      Ω.lookup i = some τ →
      Ty.Read τ Pi τ' →
      Env.Read Ω π τ'

/-- `τ ⟦Π⟧ ← τ_new = τ'`: writing the type `τ_new` at the path projections `Π` in
    the type `τ`, producing the type `τ'`. -/
@[rules "Path write rules", "Write", typst "jwritety" [false, true, true, true]]
inductive Ty.Write : Ty → PathElems → Ty → Ty → Prop where
  /-- Write-Empty -/
  | empty : ∀ {τ τ_new : Ty} {projs : PathElems},
      projs = [] →
      Ty.Write τ projs τ_new τ_new
  /-- Write-DerefBox -/
  | derefBox : ∀ {v τ_new out τ τ' : Ty} {projs Pi : PathElems},
      v = .box τ →
      projs = .deref :: Pi →
      out = .box τ' →
      Ty.Write τ Pi τ_new τ' →
      Ty.Write v projs τ_new out
  /-- Write-MutableBorrow -/
  | mutBorrow : ∀ {v τ_new out : Ty} {α : Option Lifetime}
      {τ_p τ_c τ'_c : Ty} {projs Pi : PathElems},
      v = .mutBorrow α τ_p τ_c →
      projs = .deref :: Pi →
      out = .mutBorrow α τ_p τ'_c →
      Ty.Write τ_c Pi τ_new τ'_c →
      Ty.Write v projs τ_new out
  /-- Write-SharedBorrow -/
  | shrBorrow : ∀ {v τ_new out τ τ' : Ty}
      {α : Option Lifetime} {projs Pi : PathElems},
      v = .shrBorrow α τ →
      projs = .deref :: Pi →
      out = .shrBorrow α τ' →
      Ty.Write τ Pi τ_new τ' →
      Ty.Write v projs τ_new out
  /-- Write-MutableLoan -/
  | mutLoan : ∀ {v τ_new out τ τ' : Ty}
      {α : Option Lifetime} {projs Pi : PathElems},
      v = .mutLoan α τ →
      projs = .loan :: Pi →
      out = .mutLoan α τ' →
      Ty.Write τ Pi τ_new τ' →
      Ty.Write v projs τ_new out
  /-- Write-SharedLoan -/
  | shrLoan : ∀ {v τ_new out τ τ' : Ty}
      {α : Option Lifetime} {projs Pi : PathElems},
      v = .shrLoan α τ →
      projs = .loan :: Pi →
      out = .shrLoan α τ' →
      Ty.Write τ Pi τ_new τ' →
      Ty.Write v projs τ_new out
  /-- Write-ReservedLoan -/
  | resLoan : ∀ {v τ_new out τ_p τ_c τ'_c τ_f : Ty}
      {α β : Option Lifetime} {projs Pi : PathElems},
      v = .resLoan α τ_p τ_c β τ_f →
      projs = .loan :: Pi →
      out = .resLoan α τ_p τ'_c β τ_f →
      Ty.Write τ_c Pi τ_new τ'_c →
      Ty.Write v projs τ_new out
  /-- Write-FieldTuple -/
  | fieldTuple : ∀ {v τ_new out τ' : Ty} {τs : List Ty}
      {f : Nat} {projs Pi : PathElems},
      v = .tuple τs →
      projs = .field f :: Pi →
      out = .tuple (τs.set f τ') →
      (hf : f < τs.length) →
      Ty.Write τs[f] Pi τ_new τ' →
      Ty.Write v projs τ_new out
  /-- Write-FieldCons -/
  | fieldCons : ∀ {v τ_new out υ' : Ty} {T : String} {n : Nat}
      {τs υs : List Ty}
      {f : Nat} {projs Pi : PathElems},
      v = .cons T n τs υs →
      projs = .field f :: Pi →
      out = .cons T n τs (υs.set f υ') →
      (hf : f < υs.length) →
      Ty.Write υs[f] Pi τ_new υ' →
      Ty.Write v projs τ_new out

/-- `Ω ⊢ π ← τ_new = Ω'`: writing the type `τ_new` at the path `π` in the
    environment `Ω`, producing the environment `Ω'`. -/
@[rules_ext Ty.Write "Write", typst "jwrite" [true, true, true, true]]
inductive Env.Write (Ω : Env) (π : Path) (τ_new : Ty) (Ω' : Env) : Prop where
  /-- Write-Base -/
  | base : ∀ {i : Nat} {Pi : PathElems} {τ τ' : Ty},
      π = ⟨i, Pi⟩ →
      Ω' = Ω.update i τ' →
      Ω.lookup i = some τ →
      Ty.Write τ Pi τ_new τ' →
      Env.Write Ω π τ_new Ω'

/-! ### DocGen annotations -/
attribute [typst "pderef"] PathElem.deref
attribute [typst "pfield" [true] false] PathElem.field
attribute [typst "ploan"] PathElem.loan
attribute [typst "tpath"] Path.mk
attribute [docRule "Empty"] Ty.Read.empty
attribute [docRule "DerefBox"] Ty.Read.derefBox
attribute [docRule "MutableBorrow"] Ty.Read.mutBorrow
attribute [docRule "SharedBorrow"] Ty.Read.shrBorrow
attribute [docRule "MutableLoan"] Ty.Read.mutLoan
attribute [docRule "SharedLoan"] Ty.Read.shrLoan
attribute [docRule "ReservedLoan"] Ty.Read.resLoan
attribute [docRule "FieldTuple"] Ty.Read.fieldTuple
attribute [docRule "FieldCons"] Ty.Read.fieldCons
attribute [docRule "Base"] Env.Read.base
attribute [docRule "Empty"] Ty.Write.empty
attribute [docRule "DerefBox"] Ty.Write.derefBox
attribute [docRule "MutableBorrow"] Ty.Write.mutBorrow
attribute [docRule "SharedBorrow"] Ty.Write.shrBorrow
attribute [docRule "MutableLoan"] Ty.Write.mutLoan
attribute [docRule "SharedLoan"] Ty.Write.shrLoan
attribute [docRule "ReservedLoan"] Ty.Write.resLoan
attribute [docRule "FieldTuple"] Ty.Write.fieldTuple
attribute [docRule "FieldCons"] Ty.Write.fieldCons
attribute [docRule "Base"] Env.Write.base

end BorrowCheck.BC

end
