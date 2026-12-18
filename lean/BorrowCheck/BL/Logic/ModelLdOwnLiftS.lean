module

public import BorrowCheck.BL.Logic.ModelLdOwnLift

@[expose] public noncomputable section

/-! I-14 `pull` / `done` and I-16 `fz_lvl` on `RegLR` with the seats (`regXSeat`): the hypotheses `hX` discharged. -/

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace BorrowCheck.BL.Islands2

open Iris Iris.BI Iris.Std Graded Seat SeatCodes
open Islands (IWorld)
open Islands.IWorld (dead)

namespace Lodger

variable {W C X : Type} [IWorld W] [Codes W C] [DecidableEq C] [SeatCodes C X] [DecidableEq X]
  [∀ x c, Decidable (SeatCodes.cellAt (C := C) x c)] [Laws W C] [Liens W C]
  {GF : BundledGFunctors} [RegG GF W C] [RegXExtra GF W C] [RegLG GF C] [LienLaws W C]

local instance regXSeatOwn : RegX GF W C := regXSeat

variable (interp : C → W → LPropI GF C)

theorem fz_lvl_lawLRS {w : W} {n : Nat} {t : Slot} {d : Finset Atom} {c : C} {f : Finset (End C)} :
    (embed (FzRN (GF := GF) n t d c f) : LPropI GF C) ⊢
      updLR interp w (embed iprop(FzRN (GF := GF) n t d c f ∗ ∃ lp : ℚ × C, LvlM (GF := GF) (W := W) t lp.1 lp.2)) :=
  fz_lvl_lawLR interp fun _ _ _ _ ⟨_, hi⟩ => lvl_of_getLP hi

end Lodger

end BorrowCheck.BL.Islands2
