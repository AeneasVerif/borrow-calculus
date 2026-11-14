import BorrowCheck.Examples.Sec01_03_MutableReborrows.Ex01_MutReborrow.Crate
import BorrowCheck.BC.Tactics.WellFormed

namespace BorrowCheck.Examples.Sec01_03_MutableReborrows.Ex01_MutReborrow

open BorrowCheck.BC.Tactics

theorem wellFormed' : decls.WellFormed := by bc_wf

theorem borrowChecks' : decls.BorrowChecks := by
  bc_borrow_checks using wellFormed'
  -- x = 0
  bc_step
  -- p1 = &mut x, with loan and borrow lifetime 'a
  bc_fresh 'a
  bc_step with 'a 'a
  -- p2 = &mut *p1, with 'b ≤ 'a
  bc_fresh 'b
  bc_constraint 'b 'a
  bc_step with 'b 'b
  -- *p2 = 1
  bc_step
  -- end 'b (p1 recovers its content), then 'a (x recovers its value)
  bc_end 'b
  bc_clean
  bc_end 'a
  bc_clean
  bc_run

end BorrowCheck.Examples.Sec01_03_MutableReborrows.Ex01_MutReborrow
