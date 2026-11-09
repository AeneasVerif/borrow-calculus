import BorrowCheck.Examples.Sec01_10_AssignmentsForgettable.Ex13_ForgettableReborrow.Crate
import BorrowCheck.BC.Tactics.WellFormed

namespace BorrowCheck.Examples.Sec01_10_AssignmentsForgettable.Ex13_ForgettableReborrow

open BorrowCheck.BC.Tactics

theorem wellFormed' : decls.WellFormed := by bc_wf

theorem borrowChecks' : decls.BorrowChecks := by
  bc_borrow_checks using wellFormed'
  -- x = 0
  bc_step
  -- p0 = &mut x, with loan and borrow lifetime 'a
  bc_fresh 'a
  bc_step with 'a 'a
  -- p1 = &mut *p0, with loan and borrow lifetime 'b: p0 now holds a loan of 'b
  bc_fresh 'b
  bc_step with 'b 'b
  -- y = 0
  bc_step
  -- p0 = &mut y: overwriting &'a mut (u32 | ⌊'b mut u32⌋) requires the loan of
  -- 'b to be dead when 'a ends, that is the constraint 'b ≤ 'a
  bc_constraint 'b 'a
  bc_fresh 'c
  bc_step with 'c 'c
  -- *p1 = 1
  bc_step
  -- end 'b then 'a (x recovers its value), then 'c before returning
  bc_end 'b
  bc_clean
  bc_end 'a
  bc_clean
  bc_end 'c
  bc_clean
  bc_run

end BorrowCheck.Examples.Sec01_10_AssignmentsForgettable.Ex13_ForgettableReborrow
