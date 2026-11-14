import BorrowCheck.Tests.Borrowck.Issue10876.Crate
import BorrowCheck.BC.Tactics.WellFormed

namespace BorrowCheck.Tests.Borrowck.Issue10876

open BorrowCheck.BC.Tactics

-- the proofs grow with the size of the crate
set_option maxHeartbeats 4000000 in
theorem wellFormed' (ext : Externals) (h : ext.WellFormed) : (decls ext).WellFormed := by
  bc_wf h

set_option maxHeartbeats 4000000 in
theorem borrowChecks_test' (ext : Externals) :
    ∀ hwf : Fn.test.WellFormed (decls ext), Fn.test.BorrowChecks (decls ext) hwf := by
  bc_function
  bc_step                       -- _0 = ()
  bc_fresh '_2
  bc_step with '_2 '_2          -- p = &mut *x
  -- loop, with the current state as invariant: p ↦ &'_2 mut Nat, and x holds
  -- the loan of '_2
  bc_loop with '_2 { }
  bc_step                       -- match *p
  · -- S
    bc_fresh '_4
    bc_step with '_4 '_4        -- n = &mut (*p).0
    bc_fresh '_6
    bc_step with '_6 '_6        -- _5 = &mut *n
    bc_fresh '_5
    bc_step with '_5 '_5        -- _4 = &mut **_5
    -- overwriting p forgets its loan of '_4: '_4 ≤ '_2
    bc_constraint '_4 '_2
    bc_step                     -- p = move _4
    -- storage_dead _4 (moved out), _5 (its loan of '_5 dead when '_6 ends),
    -- n (its loan of '_6 dead when '_4 ends)
    bc_constraint '_5 '_6
    bc_constraint '_6 '_4
    bc_storage_dead
    bc_storage_dead
    bc_storage_dead
    -- back to the invariant: '_4, '_5, '_6 are fused with '_2
    bc_constraint '_2 '_5
    bc_collapse '_5 '_2
    bc_collapse '_6 '_2
    bc_collapse '_4 '_2
    bc_step                     -- continue
  · bc_step                     -- Z: break
    bc_step                     -- _0 = ()
    bc_storage_dead             -- storage_dead p
    bc_end '_2                  -- x recovers its value
    bc_clean
    bc_run                      -- storage_dead x; @out = Ok(move _0); return

set_option maxHeartbeats 4000000 in
theorem borrowChecks_main' (ext : Externals) :
    ∀ hwf : Fn.main.WellFormed (decls ext), Fn.main.BorrowChecks (decls ext) hwf := by
  bc_function
  bc_run

theorem borrowChecks' (ext : Externals) (h_wf : ext.WellFormed) (h : ext.BorrowChecks) :
    (decls ext).BorrowChecks := by
  bc_borrow_checks h using wellFormed' ext h_wf, borrowChecks_test' ext, borrowChecks_main' ext

end BorrowCheck.Tests.Borrowck.Issue10876
