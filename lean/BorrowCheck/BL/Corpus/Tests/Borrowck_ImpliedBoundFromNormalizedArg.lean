import BorrowCheck.Tests.Borrowck.ImpliedBoundFromNormalizedArg.Proofs
import BorrowCheck.BL.Typing.FragTac.Tactic

namespace BorrowCheck.Tests.Borrowck.ImpliedBoundFromNormalizedArg


open BorrowCheck.BC.Tactics.Frag

-- the proofs grow with the size of the crate
set_option maxHeartbeats 4000000 in
set_option maxHeartbeats 4000000 in
theorem frag_borrowChecks_outlives' (ext : Externals) :
    ∀ hwf : Fn.outlives.WellFormed (decls ext), Fn.outlives.BorrowChecksF (decls ext) hwf := by
  bcf_function
  bcf_run

set_option maxHeartbeats 4000000 in
theorem frag_borrowChecks_test' (ext : Externals) :
    ∀ hwf : Fn.test.WellFormed (decls ext), Fn.test.BorrowChecksF (decls ext) hwf := by
  bcf_function
  -- _0 = ()
  bcf_step
  -- _r0 = outlives::<'static, '_2, T>(): '_2 fresh, with '_2 ≤ 'static
  bcf_fresh '_2
  bcf_constraint '_2 'static
  bcf_step
  -- match _r0
  bcf_step
  · -- Ok: _2 = move _r0.0; end '_2
    bcf_step
    bcf_end '_2
    bcf_clean
    bcf_run
  · -- Panic: end '_2
    bcf_end '_2
    bcf_clean
    bcf_run

set_option maxHeartbeats 4000000 in
theorem frag_borrowChecks_main' (ext : Externals) :
    ∀ hwf : Fn.main.WellFormed (decls ext), Fn.main.BorrowChecksF (decls ext) hwf := by
  bcf_function
  bcf_run

end BorrowCheck.Tests.Borrowck.ImpliedBoundFromNormalizedArg
