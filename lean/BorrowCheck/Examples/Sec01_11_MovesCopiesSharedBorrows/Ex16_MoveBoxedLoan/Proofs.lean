import BorrowCheck.Examples.Sec01_11_MovesCopiesSharedBorrows.Ex16_MoveBoxedLoan.Crate
import BorrowCheck.BC.Tactics.WellFormed

namespace BorrowCheck.Examples.Sec01_11_MovesCopiesSharedBorrows.Ex16_MoveBoxedLoan

open BorrowCheck.BC.Tactics

theorem wellFormed' : decls.WellFormed := by bc_wf

theorem borrowChecks' : decls.BorrowChecks := by
  bc_borrow_checks using wellFormed'
  -- x = Box::new(0)
  bc_step
  -- p = &mut *x, with loan and borrow lifetime 'a: x holds a box of a loan
  bc_fresh 'a
  bc_step with 'a 'a
  -- y = move x: the loan is behind a box, so x can be moved
  bc_step
  -- *p = 1
  bc_step
  -- end 'a: the box in y recovers its value
  bc_end 'a
  bc_clean
  bc_run

end BorrowCheck.Examples.Sec01_11_MovesCopiesSharedBorrows.Ex16_MoveBoxedLoan
