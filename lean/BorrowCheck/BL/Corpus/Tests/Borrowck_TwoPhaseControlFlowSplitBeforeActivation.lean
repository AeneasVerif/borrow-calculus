import BorrowCheck.Tests.Borrowck.TwoPhaseControlFlowSplitBeforeActivation.Proofs
import BorrowCheck.BL.Typing.FragTac.Tactic

namespace BorrowCheck.Tests.Borrowck.TwoPhaseControlFlowSplitBeforeActivation


open BorrowCheck.BC.Tactics.Frag

-- the proofs grow with the size of the crate
set_option maxHeartbeats 4000000 in
set_option maxHeartbeats 4000000 in
theorem frag_borrowChecks_main' (ext : Externals) :
    ∀ hwf : Fn.main.WellFormed (decls ext), Fn.main.BorrowChecksF (decls ext) hwf := by
  bcf_function
  -- _0 = (); a = 0; b = 0
  bcf_step
  bcf_step
  bcf_step
  -- _r0 = maybe::<'static>(); match _r0
  bcf_step
  bcf_step
  · -- Ok: _4 = move _r0.0; _c1 = move _4
    bcf_step
    bcf_step
    bcf_step
    -- if _c1, joined: p ↦ &'_5 mut i32 borrows a at '_5 or b at '_2 ('_5 ≤ '_2)
    bcf_join with '_2 '_5 where '_5 <= '_2
      { a : mut_loan '_5 i32, b : mut_loan '_2 i32, p : &'_5 mut i32, _u3 : ⊥(()),
        _x2 : ⊥(&'_x2 mut &'_2 mut i32) }
    · -- p = &mut a, with lifetime '_5 (the lifetime argument of the call)
      bcf_fresh '_5
      bcf_step with '_5 '_5
      bcf_step                   -- end of the branch: rejoin
    · -- _5 = &mut b ('_2), p = &mut *_5 ('_5 ≤ '_2)
      bcf_fresh '_2
      bcf_step with '_2 '_2
      bcf_fresh '_5
      bcf_step with '_5 '_5
      bcf_constraint '_5 '_2
      -- storage_dead _5 (its loan of '_5 is dead when '_2 ends)
      bcf_storage_dead
      bcf_step                   -- end of the branch: rejoin
    · -- storage_dead _4; _7 = move p; _r5 = use_::<'static, &'_5 mut i32>(move _7);
      -- match _r5
      bcf_storage_dead
      bcf_step
      bcf_step
      bcf_step
      · -- Ok: _6 = move _r5.0; end '_5 and '_2
        bcf_step
        bcf_step
        bcf_end '_5 '_2
        bcf_clean
        -- storage_dead _7, _6 ('_3 live again); _0 = (); storage_dead p
        -- ('_1 live again), b, a; @out = Ok(move _0)
        bcf_run
      · -- Panic: end '_5 and '_2
        bcf_end '_5 '_2
        bcf_clean
        bcf_run
  · -- Panic
    bcf_run

set_option maxHeartbeats 4000000 in
theorem frag_borrowChecks_maybe' (ext : Externals) :
    ∀ hwf : Fn.maybe.WellFormed (decls ext), Fn.maybe.BorrowChecksF (decls ext) hwf := by
  bcf_function
  bcf_run

set_option maxHeartbeats 4000000 in
theorem frag_borrowChecks_use_' (ext : Externals) :
    ∀ hwf : Fn.use_.WellFormed (decls ext), Fn.use_.BorrowChecksF (decls ext) hwf := by
  bcf_function
  -- _0 = (); _0 = ()
  bcf_step
  bcf_step
  -- _d0 = &mut _1 ('_d0), promising ⊥(T) as drop_glue requires
  bcf_drop_glue
  -- _r1 = drop_glue::<'static, '_d0, T>(move _d0); match _r1
  bcf_step
  · -- Ok: end '_d0 (_1 becomes ⊥); storage_dead _1; @out = Ok(move _0); return
    bcf_run
  · -- Panic: end '_d0; storage_dead _1; @out = Panic; return
    bcf_run

end BorrowCheck.Tests.Borrowck.TwoPhaseControlFlowSplitBeforeActivation
