import BorrowCheck.Examples.Sec01_14_MoveUnderBorrow.Ex21_MoveUnderBorrow.Crate
import BorrowCheck.BC.Tactics.WellFormed

namespace BorrowCheck.Examples.Sec01_14_MoveUnderBorrow.Ex21_MoveUnderBorrow

open BorrowCheck.BC.Tactics

theorem wellFormed' : decls.WellFormed := by bc_wf

theorem borrowChecks' : decls.BorrowChecks := by
  bc_borrow_checks using wellFormed'
  -- x = 0
  bc_step
  -- p = &mut x, with loan and borrow lifetime 'a
  bc_fresh 'a
  bc_step with 'a 'a
  -- y = move *p: p now holds &'a mut (u32 | ⊥(u32))
  bc_step
  -- *p = 1: p holds a u32 again
  bc_step
  -- @out = ()
  bc_step
  -- end 'a before returning (x recovers its value)
  bc_end 'a
  bc_clean
  bc_run

end BorrowCheck.Examples.Sec01_14_MoveUnderBorrow.Ex21_MoveUnderBorrow
