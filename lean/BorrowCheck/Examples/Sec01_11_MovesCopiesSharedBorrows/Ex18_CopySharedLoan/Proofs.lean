import BorrowCheck.Examples.Sec01_11_MovesCopiesSharedBorrows.Ex18_CopySharedLoan.Crate
import BorrowCheck.BC.Tactics.WellFormed

namespace BorrowCheck.Examples.Sec01_11_MovesCopiesSharedBorrows.Ex18_CopySharedLoan

open BorrowCheck.BC.Tactics

theorem wellFormed' : decls.WellFormed := by bc_wf

theorem borrowChecks' : decls.BorrowChecks := by
  bc_borrow_checks using wellFormed'
  -- x = 0
  bc_step
  -- p = &x: fresh shared borrow, with loan and borrow lifetime 'a
  bc_fresh 'a
  bc_step with 'a 'a
  -- y = copy x: the shared loan is ignored by the copy
  bc_step
  -- b = *p == y: p is still usable; assert_abort!(b)
  bc_step
  bc_step
  bc_step
  -- @out = ()
  bc_step
  -- end 'a before returning (x recovers its value)
  bc_end 'a
  bc_clean
  bc_run

end BorrowCheck.Examples.Sec01_11_MovesCopiesSharedBorrows.Ex18_CopySharedLoan
