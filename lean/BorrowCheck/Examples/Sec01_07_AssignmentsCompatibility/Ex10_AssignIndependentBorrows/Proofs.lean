import BorrowCheck.Examples.Sec01_07_AssignmentsCompatibility.Ex10_AssignIndependentBorrows.Crate
import BorrowCheck.BC.Tactics.WellFormed

namespace BorrowCheck.Examples.Sec01_07_AssignmentsCompatibility.Ex10_AssignIndependentBorrows

open BorrowCheck.BC.Tactics

theorem wellFormed' : decls.WellFormed := by bc_wf

theorem borrowChecks' : decls.BorrowChecks := by
  bc_borrow_checks using wellFormed'
  -- x = 0; y = 1
  bc_step
  bc_step
  -- p = &mut x, with loan and borrow lifetime 'a
  bc_fresh 'a
  bc_step with 'a 'a
  -- p = &mut y, with loan and borrow lifetime 'b: the old borrow &'a mut u32 is
  -- forgotten, and is compatible with the new one without any constraint
  bc_fresh 'b
  bc_step with 'b 'b
  -- end 'a alone to read x: the borrow of y is independent
  bc_end 'a
  bc_clean
  -- b = x == 0; assert_abort!(b)
  bc_step
  bc_step
  bc_step
  -- *p = 2: p is still usable
  bc_step
  -- end 'b to read y; b = y == 2; assert_abort!(b)
  bc_end 'b
  bc_clean
  bc_step
  bc_step
  bc_step
  bc_run

end BorrowCheck.Examples.Sec01_07_AssignmentsCompatibility.Ex10_AssignIndependentBorrows
