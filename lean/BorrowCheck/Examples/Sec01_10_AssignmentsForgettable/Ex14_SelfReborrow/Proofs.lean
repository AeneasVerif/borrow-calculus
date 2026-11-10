import BorrowCheck.Examples.Sec01_10_AssignmentsForgettable.Ex14_SelfReborrow.Crate
import BorrowCheck.BC.Tactics.WellFormed

namespace BorrowCheck.Examples.Sec01_10_AssignmentsForgettable.Ex14_SelfReborrow

open BorrowCheck.BC.Tactics

theorem wellFormed' : decls.WellFormed := by bc_wf

theorem borrowChecks' : decls.BorrowChecks := by
  bc_borrow_checks using wellFormed'
  -- x = 0
  bc_step
  -- p = &mut x, with loan and borrow lifetime 'a
  bc_fresh 'a
  bc_step with 'a 'a
  -- p = &mut *p, with 'b ≤ 'a: the overwritten value &'a mut (u32 | ⌊'b mut u32⌋)
  -- is forgettable thanks to the constraint
  bc_fresh 'b
  bc_constraint 'b 'a
  bc_step with 'b 'b
  -- *p = 1
  bc_step
  -- end 'b then 'a: x recovers its value
  bc_end 'b
  bc_clean
  bc_end 'a
  bc_clean
  bc_run

end BorrowCheck.Examples.Sec01_10_AssignmentsForgettable.Ex14_SelfReborrow
