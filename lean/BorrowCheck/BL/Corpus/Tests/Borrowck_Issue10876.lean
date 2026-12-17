import BorrowCheck.Tests.Borrowck.Issue10876.Proofs
import BorrowCheck.BL.Typing.FragTac.Tactic

namespace BorrowCheck.Tests.Borrowck.Issue10876


open BorrowCheck.BC.Tactics.Frag

-- the proofs grow with the size of the crate
set_option maxHeartbeats 4000000 in
set_option maxHeartbeats 4000000 in
theorem frag_borrowChecks_test' (ext : Externals) :
    ∀ hwf : Fn.test.WellFormed (decls ext), Fn.test.BorrowChecksF (decls ext) hwf := by
  bcf_function
  bcf_step                       -- _0 = ()
  bcf_fresh '_2
  bcf_step with '_2 '_2          -- p = &mut *x
  -- loop, with the current state as invariant: p ↦ &'_2 mut Nat, and x holds
  -- the loan of '_2
  bcf_loop with '_2 { }
  bcf_step                       -- match *p
  · -- S
    bcf_fresh '_4
    bcf_step with '_4 '_4        -- n = &mut (*p).0
    bcf_fresh '_6
    bcf_step with '_6 '_6        -- _5 = &mut *n
    bcf_fresh '_5
    bcf_step with '_5 '_5        -- _4 = &mut **_5
    -- overwriting p forgets its loan of '_4: '_4 ≤ '_2
    bcf_constraint '_4 '_2
    bcf_step                     -- p = move _4
    -- storage_dead _4 (moved out), _5 (its loan of '_5 dead when '_6 ends),
    -- n (its loan of '_6 dead when '_4 ends)
    bcf_constraint '_5 '_6
    bcf_constraint '_6 '_4
    bcf_storage_dead
    bcf_storage_dead
    bcf_storage_dead
    -- back to the invariant: '_4, '_5, '_6 are fused with '_2
    bcf_constraint '_2 '_5
    bcf_collapse '_5 '_2
    bcf_collapse '_6 '_2
    bcf_collapse '_4 '_2
    bcf_step                     -- continue
  · bcf_step                     -- Z: break
    bcf_step                     -- _0 = ()
    bcf_storage_dead             -- storage_dead p
    bcf_end '_2                  -- x recovers its value
    bcf_clean
    bcf_run                      -- storage_dead x; @out = Ok(move _0); return

set_option maxHeartbeats 4000000 in
theorem frag_borrowChecks_main' (ext : Externals) :
    ∀ hwf : Fn.main.WellFormed (decls ext), Fn.main.BorrowChecksF (decls ext) hwf := by
  bcf_function
  bcf_run

end BorrowCheck.Tests.Borrowck.Issue10876
