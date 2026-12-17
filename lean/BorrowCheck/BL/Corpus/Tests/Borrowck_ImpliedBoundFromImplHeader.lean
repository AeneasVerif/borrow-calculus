import BorrowCheck.Tests.Borrowck.ImpliedBoundFromImplHeader.Proofs
import BorrowCheck.BL.Typing.FragTac.Tactic

namespace BorrowCheck.Tests.Borrowck.ImpliedBoundFromImplHeader


open BorrowCheck.BC.Tactics.Frag

-- the proofs grow with the size of the crate
set_option maxHeartbeats 4000000 in
set_option maxHeartbeats 4000000 in
theorem frag_borrowChecks_outlives' (ext : Externals) :
    ∀ hwf : Fn.outlives.WellFormed (decls ext), Fn.outlives.BorrowChecksF (decls ext) hwf := by
  bcf_function
  bcf_run

set_option maxHeartbeats 4000000 in
theorem frag_borrowChecks_main' (ext : Externals) :
    ∀ hwf : Fn.main.WellFormed (decls ext), Fn.main.BorrowChecksF (decls ext) hwf := by
  bcf_function
  bcf_run

set_option maxHeartbeats 4000000 in
theorem frag_borrowChecks_test' (ext : Externals) :
    ∀ hwf : Fn.test.WellFormed (decls ext), Fn.test.BorrowChecksF (decls ext) hwf := by
  bcf_function
  -- _0 = ()
  bcf_step
  -- _r0 = outlives::<'static, '_0, T>(): '_0 live, '_0 ≤ 'static
  bcf_fresh '_0
  bcf_constraint '_0 'static
  bcf_step
  bcf_end '_0
  bcf_run

end BorrowCheck.Tests.Borrowck.ImpliedBoundFromImplHeader
