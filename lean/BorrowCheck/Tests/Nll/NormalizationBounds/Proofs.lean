import BorrowCheck.Tests.Nll.NormalizationBounds.Crate
import BorrowCheck.BC.Tactics.WellFormed

namespace BorrowCheck.Tests.Nll.NormalizationBounds

open BorrowCheck.BC.Tactics

-- the automatic proof grows with the size of the crate
set_option maxHeartbeats 4000000 in
theorem wellFormed' : decls.WellFormed := by bc_wf

set_option maxHeartbeats 4000000 in
theorem borrowChecks_visit_seq' :
    ∀ hwf : Fn.visit_seq.WellFormed decls, Fn.visit_seq.BorrowChecks decls hwf := by
  bc_function
  bc_run

set_option maxHeartbeats 4000000 in
theorem borrowChecks_main' :
    ∀ hwf : Fn.main.WellFormed decls, Fn.main.BorrowChecks decls hwf := by
  bc_function
  bc_run

theorem borrowChecks' : decls.BorrowChecks := by
  bc_borrow_checks using wellFormed', borrowChecks_visit_seq', borrowChecks_main'

end BorrowCheck.Tests.Nll.NormalizationBounds
