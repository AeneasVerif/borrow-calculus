module

public import BorrowCheck.BL.Sem.IslandsReal

@[expose] public noncomputable section

/-! TPC, round two: the head of a real code and the laws the chase of `Logic/ModelHopHead.lean` (`HeadCodes`) asks,
    proved for the codes of `Sem/IslandsReal`. -/

namespace BorrowCheck.BL.IslandsReal

open Islands (IWorld)
open Islands2 (Codes)

variable {K B : Type} [Leaf K B] [LeafLe World K]

set_option linter.unusedSectionVars false

/-- The ends at the reader's head of a code at `w`: through addresses and dead-owner edits, a loan's claim or a
    lender's show key. -/
inductive AtHead (w : World) : Code K B → Islands2.End (Code K B) → Prop
  | pin {x σ e} : AtHead w σ e → AtHead w (.pin x σ) e
  | owner {C P a σ e} : IWorld.dead w a.atom → AtHead w σ e → AtHead w (.life (.edit C P) a σ) e
  | claim {a T} : AtHead w (.life .none a T) (.claim a T)
  | «show» {a σ} : AtHead w (.life .show a σ) (.show a σ)

end BorrowCheck.BL.IslandsReal
