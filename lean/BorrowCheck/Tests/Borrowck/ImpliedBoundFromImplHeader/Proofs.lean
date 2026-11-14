import BorrowCheck.Tests.Borrowck.ImpliedBoundFromImplHeader.Crate
import BorrowCheck.BC.Tactics.WellFormed

namespace BorrowCheck.Tests.Borrowck.ImpliedBoundFromImplHeader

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
theorem borrowChecks_main' (ext : Externals) :
    ∀ hwf : Fn.main.WellFormed (decls ext), Fn.main.BorrowChecks (decls ext) hwf := by
  bc_function
  bc_run

set_option maxHeartbeats 4000000 in
theorem borrowChecks_test' (ext : Externals) :
    ∀ hwf : Fn.test.WellFormed (decls ext), Fn.test.BorrowChecks (decls ext) hwf := by
  bc_function
  -- _0 = ()
  bc_step
  -- _r0 = outlives::<'static, '_0, T>(): '_0 live, '_0 ≤ 'static
  bc_fresh '_0
  bc_constraint '_0 'static
  bc_step
  bc_end '_0
  bc_run

theorem borrowChecks' (ext : Externals) (h_wf : ext.WellFormed) (h : ext.BorrowChecks) :
    (decls ext).BorrowChecks := by
  bc_borrow_checks h using wellFormed' ext h_wf, borrowChecks_outlives' ext, borrowChecks_main' ext, borrowChecks_test' ext

end BorrowCheck.Tests.Borrowck.ImpliedBoundFromImplHeader
