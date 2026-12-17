module

public import BorrowCheck.BL.Logic.RegI4
public import BorrowCheck.BL.Logic.IslandsHop
public import BorrowCheck.BL.Logic.ModelLdBaseExact

@[expose] public section

/-! L3: the reader's head normalisation in the registry, generic in the extra invariant. One premise: the reader's
    head-successor relation between islands (`HeadSucc`) is well founded (`RegXHead`); read steps do not change it
    (`headSucc_take`). -/

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace BorrowCheck.BL.Islands2

open Iris Iris.BI Iris.Std Graded
open Islands (IWorld)
open Islands.IWorld (dead)
open Codes (le ler)

variable {W C : Type} [IWorld W] [Codes W C] [DecidableEq C] {GF : BundledGFunctors} [RegG GF W C] [RegX GF W C]

section Succ
variable [HeadCodes W C]

/-- `t` is the island of a dead claim or of a show key at the reader head of the content of `s`. -/
def HeadSucc (st : St W C) (t s : Slot) : Prop :=
  ∃ i c f e, st.get s = some i ∧ (i.stage = .stored c f ∨ i.stage = .reading c f) ∧ e ∈ f ∧
    HeadCodes.atHead st.w c e ∧ ((∃ p, e = .claim t p ∧ dead st.w t.atom) ∨ ∃ d, e = .show t d)

end Succ

variable (interp : C → W → LPropI GF C)

end BorrowCheck.BL.Islands2
