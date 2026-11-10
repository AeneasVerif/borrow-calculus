import BorrowCheck.Examples.Sec01_11_MovesCopiesSharedBorrows.Ex15_MoveBottom.Crate
import BorrowCheck.BC.Tactics.WellFormed

namespace BorrowCheck.Examples.Sec01_11_MovesCopiesSharedBorrows.Ex15_MoveBottom

open BorrowCheck.BC.Tactics

theorem wellFormed' : decls.WellFormed := by bc_wf

theorem borrowChecks' : decls.BorrowChecks := by
  bc_borrow_checks using wellFormed'
  -- x = (0, 1); y = move x.0: x holds (⊥(u32), u32)
  bc_step
  bc_step
  -- z = move x: a value containing ⊥ can be moved
  bc_step
  bc_run

end BorrowCheck.Examples.Sec01_11_MovesCopiesSharedBorrows.Ex15_MoveBottom
