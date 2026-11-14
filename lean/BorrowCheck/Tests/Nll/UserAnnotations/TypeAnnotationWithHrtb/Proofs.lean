import BorrowCheck.Tests.Nll.UserAnnotations.TypeAnnotationWithHrtb.Crate
import BorrowCheck.BC.Tactics.WellFormed

namespace BorrowCheck.Tests.Nll.UserAnnotations.TypeAnnotationWithHrtb

open BorrowCheck.BC.Tactics

-- the proofs grow with the size of the crate
set_option maxHeartbeats 4000000 in
theorem wellFormed' : decls.WellFormed := by
  bc_wf

set_option maxHeartbeats 4000000 in
theorem borrowChecks_main' :
    ∀ hwf : Fn.main.WellFormed decls, Fn.main.BorrowChecks decls hwf := by
  bc_function
  bc_run

theorem borrowChecks' : decls.BorrowChecks := by
  bc_borrow_checks using wellFormed', borrowChecks_main'

end BorrowCheck.Tests.Nll.UserAnnotations.TypeAnnotationWithHrtb
