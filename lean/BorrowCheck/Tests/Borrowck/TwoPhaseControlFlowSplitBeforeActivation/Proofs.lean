import BorrowCheck.Tests.Borrowck.TwoPhaseControlFlowSplitBeforeActivation.Crate
import BorrowCheck.BC.Tactics.WellFormed

namespace BorrowCheck.Tests.Borrowck.TwoPhaseControlFlowSplitBeforeActivation

open BorrowCheck.BC.Tactics

-- the proofs grow with the size of the crate
set_option maxHeartbeats 4000000 in
theorem wellFormed' (ext : Externals) (h : ext.WellFormed) : (decls ext).WellFormed := by
  bc_wf h

set_option maxHeartbeats 4000000 in
theorem borrowChecks_main' (ext : Externals) :
    ∀ hwf : Fn.main.WellFormed (decls ext), Fn.main.BorrowChecks (decls ext) hwf := by
  bc_function
  -- _0 = (); a = 0; b = 0
  bc_step
  bc_step
  bc_step
  -- _r0 = maybe::<'static>(); match _r0
  bc_step
  bc_step
  · -- Ok: _4 = move _r0.0; _c1 = move _4; if _c1: the branches are checked
    -- separately (no join), each up to the return
    bc_step
    bc_step
    bc_step
    bc_step
    · -- p = &mut a, with lifetime '_5 (the lifetime argument of the call)
      bc_fresh '_5
      bc_step with '_5 '_5
      bc_step
      -- storage_dead _4; _7 = move p; _r5 = use_::<'static, &'_5 mut i32>(move _7);
      -- match _r5
      bc_storage_dead
      bc_step
      bc_step
      bc_step
      · -- Ok: _6 = move _r5.0; end '_5
        bc_step
        bc_step
        bc_end '_5
        bc_clean
        -- storage_dead _7, _6 ('_3 live again), p ('_1 live again), b, a;
        -- @out = Ok(move _0)
        bc_run
      · -- Panic: end '_5
        bc_end '_5
        bc_clean
        bc_run
    · -- _5 = &mut b ('_2), p = &mut *_5 ('_5 ≤ '_2)
      bc_fresh '_2
      bc_step with '_2 '_2
      bc_fresh '_5
      bc_step with '_5 '_5
      bc_constraint '_5 '_2
      -- storage_dead _5 (its loan of '_5 is dead when '_2 ends)
      bc_storage_dead
      bc_step
      -- storage_dead _4; _7 = move p; _r5 = use_::<'static, &'_5 mut i32>(move _7);
      -- match _r5
      bc_storage_dead
      bc_step
      bc_step
      bc_step
      · -- Ok: _6 = move _r5.0; end '_5 and '_2
        bc_step
        bc_step
        bc_end '_5 '_2
        bc_clean
        -- storage_dead _7, _6 ('_3 live again), p ('_1 live again), b, a;
        -- @out = Ok(move _0)
        bc_run
      · -- Panic: end '_5 and '_2
        bc_end '_5 '_2
        bc_clean
        bc_run
  · -- Panic
    bc_run

set_option maxHeartbeats 4000000 in
theorem borrowChecks_maybe' (ext : Externals) :
    ∀ hwf : Fn.maybe.WellFormed (decls ext), Fn.maybe.BorrowChecks (decls ext) hwf := by
  bc_function
  bc_run

set_option maxHeartbeats 4000000 in
theorem borrowChecks_use_' (ext : Externals) :
    ∀ hwf : Fn.use_.WellFormed (decls ext), Fn.use_.BorrowChecks (decls ext) hwf := by
  bc_function
  -- _0 = (); _0 = ()
  bc_step
  bc_step
  -- _d0 = &mut _1 ('_d0), promising ⊥(T) as drop_glue requires
  bc_drop_glue
  -- _r1 = drop_glue::<'static, '_d0, T>(move _d0); match _r1
  bc_step
  · -- Ok: end '_d0 (_1 becomes ⊥); storage_dead _1; @out = Ok(move _0); return
    bc_run
  · -- Panic: end '_d0; storage_dead _1; @out = Panic; return
    bc_run

theorem borrowChecks' (ext : Externals) (h : ext.BorrowChecks) : (decls ext).BorrowChecks := by
  bc_borrow_checks h using borrowChecks_main' ext, borrowChecks_maybe' ext, borrowChecks_use_' ext

end BorrowCheck.Tests.Borrowck.TwoPhaseControlFlowSplitBeforeActivation
