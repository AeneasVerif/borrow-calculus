module

public import BorrowCheck.BL.Logic.RegI

@[expose] public section

/-! The registry, continued: `cut` (key and claim together) and the end of an edit key under an inert
    certificate (`retag` to inert, then `drop`). -/

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace BorrowCheck.BL.Islands2

open Iris Iris.BI Iris.Std Graded
open Islands (IWorld)
open Islands.IWorld (dead)
open Codes (le ler settles settlesOn fits)

variable {W C : Type} [IWorld W] [Codes W C] [DecidableEq C] {GF : BundledGFunctors} [RegG GF W C] [RegX GF W C]
  {interp : C → W → LPropI GF C} [Laws W C]

theorem contents_congr {w : W} {st st' : St W C} (hk : st'.tab.map (·.1) = st.tab.map (·.1))
    (h : ∀ t, cont interp w (st'.get t) = cont interp w (st.get t)) :
    contents interp w st' = contents interp w st := by
  unfold contents; rw [hk]; exact star_congr fun t _ => h t

end BorrowCheck.BL.Islands2
