module

public import BorrowCheck.BL.Sem.ResCoreLoc

@[expose] public section

/-! L4, located: the lodger's custody walk (`lodger-r12.md` §7.2) on the witness's code along BC's projection path.
    It produces the schedule of model steps and the checked-in codes; every check-in's premise `same` holds by
    moves (GS): a lender inserted or absorbed is `req`, a pulled dead claim is one `unfS` step. -/

set_option linter.unusedSectionVars false

namespace BorrowCheck.BL.ResCore

variable {Loc K B : Type} [LocGeom Loc] [Leaf K B]

/-- BC's projections (Field-Tuple, Field-Cons, Deref-Box / Deref-MutableBorrow); Enter steps act on the type only. -/
inductive WStep where
  | fld (i : Nat)
  | cfld (n i : Nat)
  | deref

section Laws

variable {f : Bool} {L : Slot → (Share CAtom K B × Loc) → Prop} {D : Atom → Prop}

theorem ResF.tuple_set {σs : List (Share CAtom K B)} {ℓ : Loc} {i : Nat} {R : Share CAtom K B}
    (h : i < σs.length) (hR : ResF f L D (σs[i], LocGeom.field ℓ i) R) :
    ResF f L D (.tuple σs, ℓ) (.tuple (σs.set i R)) := by
  refine .tuple (by simp) fun j hj hj' => ?_
  simp only [List.getElem_set]
  split
  · subst_vars; exact hR
  · exact .keep

theorem ResF.con_set {b : B} {n : Nat} {σs : List (Share CAtom K B)} {ℓ : Loc} {i : Nat} {R : Share CAtom K B}
    (h : i < σs.length) (hR : ResF f L D (σs[i], LocGeom.cfield ℓ n i) R) :
    ResF f L D (.variant b [(n, σs)], ℓ) (.variant b [(n, σs.set i R)]) := by
  refine .con (by simp) fun j hj hj' => ?_
  simp only [List.getElem_set]
  split
  · subst_vars; exact hR
  · exact .keep

end Laws

end BorrowCheck.BL.ResCore
