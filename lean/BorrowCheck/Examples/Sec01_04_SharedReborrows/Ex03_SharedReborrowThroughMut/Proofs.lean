import BorrowCheck.Examples.Sec01_04_SharedReborrows.Ex03_SharedReborrowThroughMut.Crate
import BorrowCheck.BC.Tactics.WellFormed

namespace BorrowCheck.Examples.Sec01_04_SharedReborrows.Ex03_SharedReborrowThroughMut

open BorrowCheck.BC.Tactics

theorem wellFormed' : decls.WellFormed := by bc_wf

theorem borrowChecks' : decls.BorrowChecks := by
  bc_borrow_checks using wellFormed'
  -- x = 0
  bc_step
  -- p = &mut x, with loan and borrow lifetime 'a
  bc_fresh 'a
  bc_step with 'a 'a
  -- pp1 = &p: fresh shared borrow of p, with loan and borrow lifetime 'b
  bc_fresh 'b
  bc_step with 'b 'b
  -- pp2 = &**pp1: reborrow through the shared borrow of lifetime 'b and the
  -- mutable borrow of lifetime 'a, for 'c ≤ 'a and 'c ≤ 'b
  bc_fresh 'c
  bc_constraint 'c 'a
  bc_constraint 'c 'b
  bc_step with 'b 'c
  -- @out = ()
  bc_step
  -- end 'c, then 'b (p recovers its value), then 'a (x recovers its value)
  bc_end 'c
  bc_clean
  bc_end 'b
  bc_clean
  bc_end 'a
  bc_clean
  bc_run

end BorrowCheck.Examples.Sec01_04_SharedReborrows.Ex03_SharedReborrowThroughMut
