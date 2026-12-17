module

public import BorrowCheck.BL.Sem.LdWalkLoc
public import BorrowCheck.BL.Spec.LdFreshWalk

@[expose] public section

/-! L4, located: the custody walk on the codes (`ResCore.Walk`, the input and output of `walk_res_rdI`) against the
    type side of BC's place (`TyCLP`, `TyCL` with BC's projection path): EVERY walk whose base lender is `b` over a
    bare, non-edit content is a `WalkO`, hence lands below the written type (`walk_lands`). -/

set_option linter.unusedSectionVars false
set_option linter.concreteInstances false

namespace BorrowCheck.BL

open ResCore
open Worlds (dead)

variable {W : Type*} [Worlds W CAtom] {Loc K B : Type} [LocGeom Loc] [Leaf K B] [LeafLe W K]

variable {X : Rel W CAtom K B} {b : CAtom} {w : W} {kt : Share CAtom K B} {D : Atom → Prop}

/-- BC's projections as the walk's steps. -/
def wpath : List BC.Proj → List WStep
  | [] => []
  | .deref :: P => .deref :: wpath P
  | .tupleField i :: P => .fld i :: wpath P
  | .consField _ n f :: P => .cfld n f :: wpath P

end BorrowCheck.BL
