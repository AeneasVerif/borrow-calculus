import BorrowCheck.Tests.Nll.UserAnnotations.TypeAnnotationWithHrtb.Proofs
import BorrowCheck.BL.Typing.FragTac.Tactic

namespace BorrowCheck.Tests.Nll.UserAnnotations.TypeAnnotationWithHrtb


open BorrowCheck.BC.Tactics.Frag

-- the proofs grow with the size of the crate
set_option maxHeartbeats 4000000 in
set_option maxHeartbeats 4000000 in
theorem frag_borrowChecks_main' :
    ∀ hwf : Fn.main.WellFormed decls, Fn.main.BorrowChecksF decls hwf := by
  bcf_function
  bcf_run

end BorrowCheck.Tests.Nll.UserAnnotations.TypeAnnotationWithHrtb
