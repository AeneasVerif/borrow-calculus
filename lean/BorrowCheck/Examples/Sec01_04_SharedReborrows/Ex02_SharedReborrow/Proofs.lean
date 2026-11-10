import BorrowCheck.Examples.Sec01_04_SharedReborrows.Ex02_SharedReborrow.Crate
import BorrowCheck.BC.Tactics.WellFormed

namespace BorrowCheck.Examples.Sec01_04_SharedReborrows.Ex02_SharedReborrow

open BorrowCheck.BC.Tactics

theorem wellFormed' : decls.WellFormed := by bc_wf

theorem borrowChecks' : decls.BorrowChecks := by
  bc_borrow_checks using wellFormed'
  -- x = 0
  bc_step
  -- p1 = &x: fresh shared borrow; loan and borrow lifetime 'a
  bc_fresh 'a
  bc_step with 'a 'a
  -- p2 = &*p1: reborrow through the shared borrow of lifetime 'a, for 'b ≤ 'a
  bc_fresh 'b
  bc_constraint 'b 'a
  bc_step with 'a 'b
  -- @out = ()
  bc_step
  -- end 'b then 'a: the borrows become ⊥ and x recovers its value
  bc_end 'b
  bc_clean
  bc_end 'a
  bc_clean
  bc_run

end BorrowCheck.Examples.Sec01_04_SharedReborrows.Ex02_SharedReborrow
