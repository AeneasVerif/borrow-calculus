module

public import BorrowCheck.BL.Sem.LdWalkResLoc
public import BorrowCheck.BL.Sem.DnfSeatULoc
public import BorrowCheck.BL.Sem.DnfSeatUALoc

@[expose] public noncomputable section

/-! L4, located: `same` at two logs composed at their union. -/

set_option linter.unusedSectionVars false

namespace BorrowCheck.BL.RawI

open Iris Iris.BI Timed IslandsI
open ResCore

section Pure

variable {Loc K B : Type} [LocGeom Loc] [Leaf K B]

theorem same_loc {L : Slot → (Share CAtom K B × Loc) → Prop} {D : Atom → Prop} {c c' : Share CAtom K B × Loc}
    (h : ResCore.same L D c c') : c.2 = c'.2 := by
  obtain ⟨R, R', h₁, h₂, r⟩ := h
  exact h₁.1.symm.trans (r.1.trans h₂.1)

end Pure

end BorrowCheck.BL.RawI
