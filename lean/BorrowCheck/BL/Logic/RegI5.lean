module

public import BorrowCheck.BL.Logic.RegI4

@[expose] public section

/-! The registry, continued: the registry counted by its islands not gone (`St.live`), which bounds iterated
    openings. -/

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace BorrowCheck.BL.Islands2

open Iris Iris.BI Iris.Std Graded
open Islands (IWorld)
open Islands.IWorld (dead)
open Codes (le ler settles settlesOn fits)

variable {W C : Type} [IWorld W] [Codes W C] [DecidableEq C] {GF : BundledGFunctors} [RegG GF W C] [RegX GF W C]

variable (interp : C → W → LPropI GF C)

variable {interp}

/-- A dead end that opens an island: a claim (pulled) or a show key (done). -/
def DeadEnd (t : Slot) (q : C) : LPropI GF C := iprop(tok (End.claim t q) emp ∨ tok (End.show t q) emp)

end BorrowCheck.BL.Islands2
