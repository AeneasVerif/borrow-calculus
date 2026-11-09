import BorrowCheck.Tests.Nll.ProjectionReturn.Crate
import BorrowCheck.BC.Tactics.WellFormed

namespace BorrowCheck.Tests.Nll.ProjectionReturn

open BorrowCheck.BC.Tactics

-- the automatic proof grows with the size of the crate
set_option maxHeartbeats 4000000 in
theorem wellFormed' : decls.WellFormed := by bc_wf

set_option maxHeartbeats 4000000 in
theorem borrowChecks_foo' :
    ∀ hwf : Fn.foo.WellFormed decls, Fn.foo.BorrowChecks decls hwf := by
  bc_function
  bc_run

set_option maxHeartbeats 4000000 in
theorem borrowChecks_main' :
    ∀ hwf : Fn.main.WellFormed decls, Fn.main.BorrowChecks decls hwf := by
  bc_function
  bc_run

theorem borrowChecks' : decls.BorrowChecks := by
  bc_borrow_checks using wellFormed', borrowChecks_foo', borrowChecks_main'

end BorrowCheck.Tests.Nll.ProjectionReturn
