import BorrowCheck.Tests.Nll.AssignWhileToImmutable.Crate
import BorrowCheck.BC.Tactics.WellFormed

namespace BorrowCheck.Tests.Nll.AssignWhileToImmutable

open BorrowCheck.BC.Tactics

-- the proofs grow with the size of the crate
set_option maxHeartbeats 4000000 in
theorem wellFormed' (ext : Externals) (h : ext.WellFormed) : (decls ext).WellFormed := by
  bc_wf h

set_option maxHeartbeats 4000000 in
theorem borrowChecks_main' (ext : Externals) :
    ∀ hwf : Fn.main.WellFormed (decls ext), Fn.main.BorrowChecks (decls ext) hwf := by
  bc_function
  bc_step                       -- _0 = ()
  bc_step                       -- _1 = false
  bc_step                       -- _c0 = move _1
  -- if _c0, joined in the current state
  bc_join { }
  · bc_step                     -- then: nothing to do
  · bc_step                     -- else: nothing to do
  · bc_run                      -- storage_dead(_1); _0 = (); @out = Ok(move _0)

theorem borrowChecks' (ext : Externals) (h_wf : ext.WellFormed) (h : ext.BorrowChecks) :
    (decls ext).BorrowChecks := by
  bc_borrow_checks h using wellFormed' ext h_wf, borrowChecks_main' ext

end BorrowCheck.Tests.Nll.AssignWhileToImmutable
