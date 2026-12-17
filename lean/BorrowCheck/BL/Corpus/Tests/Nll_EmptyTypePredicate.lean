import BorrowCheck.Tests.Nll.EmptyTypePredicate.Proofs
import BorrowCheck.BL.Typing.FragTac.Tactic

namespace BorrowCheck.Tests.Nll.EmptyTypePredicate


open BorrowCheck.BC.Tactics.Frag

-- the proofs grow with the size of the crate
set_option maxHeartbeats 4000000 in
set_option maxHeartbeats 4000000 in
theorem frag_borrowChecks_f' (ext : Externals) :
    ∀ hwf : Fn.f.WellFormed (decls ext), Fn.f.BorrowChecksF (decls ext) hwf := by
  bcf_function
  bcf_run

set_option maxHeartbeats 4000000 in
theorem frag_borrowChecks_main' (ext : Externals) :
    ∀ hwf : Fn.main.WellFormed (decls ext), Fn.main.BorrowChecksF (decls ext) hwf := by
  bcf_function
  bcf_run

end BorrowCheck.Tests.Nll.EmptyTypePredicate
