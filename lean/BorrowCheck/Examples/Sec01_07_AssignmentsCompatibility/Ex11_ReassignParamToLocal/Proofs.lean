import BorrowCheck.Examples.Sec01_07_AssignmentsCompatibility.Ex11_ReassignParamToLocal.Crate
import BorrowCheck.BC.Tactics.WellFormed

namespace BorrowCheck.Examples.Sec01_07_AssignmentsCompatibility.Ex11_ReassignParamToLocal

open BorrowCheck.BC.Tactics

theorem wellFormed' : decls.WellFormed := by bc_wf

theorem borrowChecks' : decls.BorrowChecks := by
  bc_borrow_checks using wellFormed'
  -- p = &mut x, with loan and borrow lifetime 'b: the old borrow &'a mut T is
  -- forgotten, and is compatible with the new one without any constraint
  bc_fresh 'b
  bc_step with 'b 'b
  -- @out = ()
  bc_step
  -- 'b is not a lifetime of the signature: we can end it, and drop x
  bc_end 'b
  bc_clean
  bc_run

end BorrowCheck.Examples.Sec01_07_AssignmentsCompatibility.Ex11_ReassignParamToLocal
