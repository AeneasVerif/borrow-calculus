import BorrowCheck.Tests.Nll.NormalizationBounds.Proofs
import BorrowCheck.BL.Typing.FragTac.Tactic

namespace BorrowCheck.Tests.Nll.NormalizationBounds


open BorrowCheck.BC.Tactics.Frag

-- the automatic proof grows with the size of the crate
set_option maxHeartbeats 4000000 in
set_option maxHeartbeats 4000000 in
theorem frag_borrowChecks_visit_seq' :
    ∀ hwf : Fn.visit_seq.WellFormed decls, Fn.visit_seq.BorrowChecksF decls hwf := by
  bcf_function
  bcf_run

set_option maxHeartbeats 4000000 in
theorem frag_borrowChecks_main' :
    ∀ hwf : Fn.main.WellFormed decls, Fn.main.BorrowChecksF decls hwf := by
  bcf_function
  bcf_run

end BorrowCheck.Tests.Nll.NormalizationBounds
