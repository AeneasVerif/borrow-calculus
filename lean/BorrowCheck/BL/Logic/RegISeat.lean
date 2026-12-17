module

public import BorrowCheck.BL.Logic.RegI2
public import BorrowCheck.BL.Logic.RegI3

@[expose] public section

/-! `take`, `pull`, `cut`, `done` with an obligation on the extra invariant that sees the footprint of the content taken out
    (the seats read (s2) of it). -/

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace BorrowCheck.BL.Islands2

open Iris Iris.BI Iris.Std Graded
open Islands (IWorld)
open Islands.IWorld (dead)
open Codes (le ler settles settlesOn fits)

variable {W C : Type} [IWorld W] [Codes W C] [DecidableEq C] {GF : BundledGFunctors} [RegG GF W C] [RegX GF W C]
  {interp : C → W → LPropI GF C} [Laws W C]

/-- A graded content with a resource beside it at the same footprint. -/
def withG (P : LPropI GF C) (G' : Finset (End C) → IProp GF) : LPropI GF C := fun f => iprop(P f ∗ G' f)

end BorrowCheck.BL.Islands2
