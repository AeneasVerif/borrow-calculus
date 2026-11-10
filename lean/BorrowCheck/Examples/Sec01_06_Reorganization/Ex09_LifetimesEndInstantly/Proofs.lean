import BorrowCheck.Examples.Sec01_06_Reorganization.Ex09_LifetimesEndInstantly.Crate
import BorrowCheck.BC.Tactics.WellFormed

namespace BorrowCheck.Examples.Sec01_06_Reorganization.Ex09_LifetimesEndInstantly

open BorrowCheck.BC.Tactics

theorem wellFormed' : decls.WellFormed := by bc_wf

theorem borrowChecks' : decls.BorrowChecks := by
  bc_borrow_checks using wellFormed'
  -- *x = copy y: x holds &'a mut (&'a u32 | &'b u32)
  bc_step
  -- @out = ()
  bc_step
  -- return: x is forgettable, as its current value &'b u32 is a subtype of its
  -- promised value &'a u32 under the assumption that 'a is dead (a dead
  -- lifetime is shorter than any lifetime)
  bc_run

end BorrowCheck.Examples.Sec01_06_Reorganization.Ex09_LifetimesEndInstantly
