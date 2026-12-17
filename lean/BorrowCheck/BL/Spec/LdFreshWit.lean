module

public import BorrowCheck.BL.Spec.LdFreshTy

@[expose] public section

/-! The witness side of the walk at `Rv-SharedBorrow-Fresh` (`lodger-r12.md` §6.5 DECORATE, §7.2): the witness nodes a
    reader's head passes (pins, lenders, dead owners) are the walk's own rows; under a type's tuple the order hands
    the components, and a `WalkO` of the component lifts to one of the witness. -/

set_option linter.unusedSectionVars false

namespace BorrowCheck.BL

variable {W : Type*} {A : Type} {K B : Type*} [Worlds W A] [Leaf K B] [LeafLe W K]

open Worlds (dead)

/-- The witness nodes the walk crosses with no registry step of the type: pins, lenders, dead owners or keys. -/
inductive PeelW (w : W) : Share A K B → Share A K B → Prop
  | refl {σ : Share A K B} : PeelW w σ σ
  | pin {y : Nat} {σ c : Share A K B} : PeelW w σ c → PeelW w (.pin y σ) c
  | «show» {s : A} {σ c : Share A K B} : PeelW w σ c → PeelW w (.life .show s σ) c
  | wrap {C P κ c : Share A K B} {e : A} : dead w e = true → PeelW w κ c → PeelW w (.life (.edit C P) e κ) c

end BorrowCheck.BL
