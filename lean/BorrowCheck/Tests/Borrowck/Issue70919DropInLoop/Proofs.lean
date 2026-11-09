import BorrowCheck.Tests.Borrowck.Issue70919DropInLoop.Crate
import BorrowCheck.BC.Tactics.WellFormed

namespace BorrowCheck.Tests.Borrowck.Issue70919DropInLoop

open BorrowCheck.BC.Tactics

-- names of Rust items joined with `__`
set_option linter.style.nameCheck false

-- the proofs grow with the size of the crate
set_option maxHeartbeats 4000000 in
theorem wellFormed' (ext : Externals) (h : ext.WellFormed) : (decls ext).WellFormed := by
  bc_wf h

set_option maxHeartbeats 4000000 in
theorem borrowChecks_drop_in_loop' (ext : Externals) :
    ∀ hwf : Fn.drop_in_loop.WellFormed (decls ext), Fn.drop_in_loop.BorrowChecks (decls ext) hwf := by
  bc_function
  -- _0 = (); base = true
  bc_step
  bc_step
  -- _4 = &mut base, with loan and borrow lifetime '_4
  bc_fresh '_4
  bc_step with '_4 '_4
  -- _3 = &two_phase *_4: activation lifetime 'r, borrow lifetime '_11 ≤ '_4
  -- (the lifetime of the type argument of the call to `drop` below)
  bc_fresh 'r
  bc_fresh '_11
  bc_constraint 'r '_11
  bc_constraint '_11 '_4
  bc_step with 'r '_11
  -- end 'r: activate the reserved borrow
  bc_end 'r
  bc_clean
  -- wrapper = WrapperWithDrop::<'_9>(move _3); end '_9
  bc_fresh '_9
  bc_step
  bc_end '_9
  bc_clean
  -- storage_dead _3 (moved out; its type makes '_3 live again: ended at once),
  -- _4 (its loan of '_11 is dead when '_4 ends)
  bc_storage_dead
  bc_end '_3
  bc_storage_dead
  bc_loop with '_4 '_11 where '_11 <= '_4 { wrapper : WrapperWithDrop<'_11> }
  -- _6 = move wrapper
  bc_step
  -- _r3 = core__mem__drop::<'static, WrapperWithDrop<'_11>>(move _6)
  bc_step
  -- match _r3
  bc_step
  · -- Ok: _5 = move _r3.0; end '_11 and '_4: base recovers its value
    bc_step
    bc_end '_11 '_4
    bc_clean
    -- end of the branch
    bc_step
    -- storage_dead _6 (its type makes '_5 live again: ended at once), _5
    bc_storage_dead
    bc_end '_5
    bc_storage_dead
    -- base = false
    bc_step
    -- _9 = &mut base, with loan and borrow lifetime '_4
    bc_fresh '_4
    bc_step with '_4 '_4
    -- _8 = &two_phase *_9: activation lifetime 'r, borrow lifetime '_11 ≤ '_4
    bc_fresh 'r
    bc_fresh '_11
    bc_constraint 'r '_11
    bc_constraint '_11 '_4
    bc_step with 'r '_11
    -- end 'r: activate the reserved borrow
    bc_end 'r
    bc_clean
    -- _7 = WrapperWithDrop::<'_18>(move _8); end '_18
    bc_fresh '_18
    bc_step
    bc_end '_18
    bc_clean
    -- storage_dead _8 (moved out; '_7 live again: ended at once)
    bc_storage_dead
    bc_end '_7
    -- wrapper = move _7
    bc_step
    -- storage_dead _7 (moved out; '_6 live again: ended at once)
    bc_storage_dead
    bc_end '_6
    -- storage_dead _9 (its loan of '_11 is dead when '_4 ends; '_8 live
    -- again: ended at once)
    bc_storage_dead
    bc_end '_8
    -- continue
    bc_step
  · -- Panic: end '_11 and '_4
    bc_end '_11 '_4
    bc_clean
    -- storage_dead wrapper (its type makes '_1 live again), base;
    -- @out = Panic
    bc_run

set_option maxHeartbeats 4000000 in
theorem borrowChecks_main' (ext : Externals) :
    ∀ hwf : Fn.main.WellFormed (decls ext), Fn.main.BorrowChecks (decls ext) hwf := by
  bc_function
  bc_run

set_option maxHeartbeats 4000000 in
theorem borrowChecks_impl_Drop_for_WrapperWithDrop__drop' (ext : Externals) :
    ∀ hwf : Fn.impl_Drop_for_WrapperWithDrop__drop.WellFormed (decls ext), Fn.impl_Drop_for_WrapperWithDrop__drop.BorrowChecks (decls ext) hwf := by
  bc_function
  bc_run

theorem borrowChecks' (ext : Externals) (h_wf : ext.WellFormed) (h : ext.BorrowChecks) :
    (decls ext).BorrowChecks := by
  bc_borrow_checks h using wellFormed' ext h_wf, borrowChecks_drop_in_loop' ext, borrowChecks_main' ext, borrowChecks_impl_Drop_for_WrapperWithDrop__drop' ext

end BorrowCheck.Tests.Borrowck.Issue70919DropInLoop
