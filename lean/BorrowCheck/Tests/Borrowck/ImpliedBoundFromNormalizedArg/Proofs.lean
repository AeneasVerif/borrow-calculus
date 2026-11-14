import BorrowCheck.Tests.Borrowck.ImpliedBoundFromNormalizedArg.Crate
import BorrowCheck.BC.Tactics.WellFormed

namespace BorrowCheck.Tests.Borrowck.ImpliedBoundFromNormalizedArg

open BorrowCheck.BC.Tactics

-- the proofs grow with the size of the crate
set_option maxHeartbeats 4000000 in
theorem wellFormed' (ext : Externals) (h : ext.WellFormed) : (decls ext).WellFormed := by
  bc_wf h

set_option maxHeartbeats 4000000 in
theorem borrowChecks_outlives' (ext : Externals) :
    ∀ hwf : Fn.outlives.WellFormed (decls ext), Fn.outlives.BorrowChecks (decls ext) hwf := by
  bc_function
  bc_run

set_option maxHeartbeats 4000000 in
theorem borrowChecks_test' (ext : Externals) :
    ∀ hwf : Fn.test.WellFormed (decls ext), Fn.test.BorrowChecks (decls ext) hwf := by
  bc_function
  -- _0 = ()
  bc_step
  -- _r0 = outlives::<'static, '_2, T>(): '_2 fresh, with '_2 ≤ 'static
  bc_fresh '_2
  bc_constraint '_2 'static
  bc_step
  -- match _r0
  bc_step
  · -- Ok: _2 = move _r0.0; end '_2
    bc_step
    bc_end '_2
    bc_clean
    bc_run
  · -- Panic: end '_2
    bc_end '_2
    bc_clean
    bc_run

set_option maxHeartbeats 4000000 in
theorem borrowChecks_main' (ext : Externals) :
    ∀ hwf : Fn.main.WellFormed (decls ext), Fn.main.BorrowChecks (decls ext) hwf := by
  bc_function
  bc_run

theorem borrowChecks' (ext : Externals) (h_wf : ext.WellFormed) (h : ext.BorrowChecks) :
    (decls ext).BorrowChecks := by
  bc_borrow_checks h using wellFormed' ext h_wf, borrowChecks_outlives' ext, borrowChecks_test' ext, borrowChecks_main' ext

end BorrowCheck.Tests.Borrowck.ImpliedBoundFromNormalizedArg
