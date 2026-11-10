import BorrowCheck.Examples.Sec01_06_Reorganization.Ex08_BorrowOverMutLoan.Crate
import BorrowCheck.BC.Tactics.WellFormed

namespace BorrowCheck.Examples.Sec01_06_Reorganization.Ex08_BorrowOverMutLoan

open BorrowCheck.BC.Tactics

theorem wellFormed' : decls.WellFormed := by bc_wf

theorem borrowChecks' : decls.BorrowChecks := by
  bc_borrow_checks using wellFormed'
  -- x = (0, 1)
  bc_step
  -- p1 = &mut x.0, with loan and borrow lifetime 'a: x holds (⌊'a mut u32⌋, u32)
  bc_fresh 'a
  bc_step with 'a 'a
  -- p2 = &x: fresh shared borrow, with loan and borrow lifetime 'b; x is shared
  -- although its first field is mutably loaned
  bc_fresh 'b
  bc_step with 'b 'b
  -- *p1 = 2
  bc_step
  -- end 'a: p1 becomes ⊥, and the first field of x is accessible again, also
  -- through p2
  bc_end 'a
  bc_clean
  -- b = x.0 == 2; assert_abort!(b); b = (*p2).0 == 2; assert_abort!(b)
  -- (the true branches are empty)
  bc_step
  bc_step
  bc_step
  bc_step
  bc_step
  bc_step
  -- end 'b before returning (x recovers its value)
  bc_end 'b
  bc_clean
  bc_run

end BorrowCheck.Examples.Sec01_06_Reorganization.Ex08_BorrowOverMutLoan
