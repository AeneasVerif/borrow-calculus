import BorrowCheck.Tests.Borrowck.Issue70919DropInLoop.Proofs
import BorrowCheck.BL.Typing.FragTac.Tactic

namespace BorrowCheck.Tests.Borrowck.Issue70919DropInLoop


open BorrowCheck.BC.Tactics.Frag

-- names of Rust items joined with `__`
set_option linter.style.nameCheck false

-- the proofs grow with the size of the crate
set_option maxHeartbeats 4000000 in
set_option maxHeartbeats 4000000 in
theorem frag_borrowChecks_drop_in_loop' (ext : Externals) :
    ∀ hwf : Fn.drop_in_loop.WellFormed (decls ext), Fn.drop_in_loop.BorrowChecksF (decls ext) hwf := by
  bcf_function
  -- _0 = (); base = true
  bcf_step
  bcf_step
  -- _4 = &mut base, with loan and borrow lifetime '_4
  bcf_fresh '_4
  bcf_step with '_4 '_4
  -- _3 = &two_phase *_4: activation lifetime 'r, borrow lifetime '_11 ≤ '_4
  -- (the lifetime of the type argument of the call to `drop` below)
  bcf_fresh 'r
  bcf_fresh '_11
  bcf_constraint 'r '_11
  bcf_constraint '_11 '_4
  bcf_step with 'r '_11
  -- end 'r: activate the reserved borrow
  bcf_end 'r
  bcf_clean
  -- wrapper = WrapperWithDrop::<'_9>(move _3); end '_9
  bcf_fresh '_9
  bcf_step
  bcf_end '_9
  bcf_clean
  -- storage_dead _3 (moved out; its type makes '_3 live again: ended at once),
  -- _4 (its loan of '_11 is dead when '_4 ends)
  bcf_storage_dead
  bcf_end '_3
  bcf_storage_dead
  bcf_loop with '_4 '_11 where '_11 <= '_4 { wrapper : WrapperWithDrop<'_11> }
  -- _6 = move wrapper
  bcf_step
  -- _r3 = core__mem__drop::<'static, WrapperWithDrop<'_11>>(move _6)
  bcf_step
  -- match _r3
  bcf_step
  · -- Ok: _5 = move _r3.0; end '_11 and '_4: base recovers its value
    bcf_step
    bcf_end '_11 '_4
    bcf_clean
    -- end of the branch
    bcf_step
    -- storage_dead _6 (its type makes '_5 live again: ended at once), _5
    bcf_storage_dead
    bcf_end '_5
    bcf_storage_dead
    -- base = false
    bcf_step
    -- _9 = &mut base, with loan and borrow lifetime '_4
    bcf_fresh '_4
    bcf_step with '_4 '_4
    -- _8 = &two_phase *_9: activation lifetime 'r, borrow lifetime '_11 ≤ '_4
    bcf_fresh 'r
    bcf_fresh '_11
    bcf_constraint 'r '_11
    bcf_constraint '_11 '_4
    bcf_step with 'r '_11
    -- end 'r: activate the reserved borrow
    bcf_end 'r
    bcf_clean
    -- _7 = WrapperWithDrop::<'_18>(move _8); end '_18
    bcf_fresh '_18
    bcf_step
    bcf_end '_18
    bcf_clean
    -- storage_dead _8 (moved out; '_7 live again: ended at once)
    bcf_storage_dead
    bcf_end '_7
    -- wrapper = move _7
    bcf_step
    -- storage_dead _7 (moved out; '_6 live again: ended at once)
    bcf_storage_dead
    bcf_end '_6
    -- storage_dead _9 (its loan of '_11 is dead when '_4 ends; '_8 live
    -- again: ended at once)
    bcf_storage_dead
    bcf_end '_8
    -- continue
    bcf_step
  · -- Panic: end '_11 and '_4
    bcf_end '_11 '_4
    bcf_clean
    -- storage_dead wrapper (its type makes '_1 live again), base;
    -- @out = Panic
    bcf_run

set_option maxHeartbeats 4000000 in
theorem frag_borrowChecks_main' (ext : Externals) :
    ∀ hwf : Fn.main.WellFormed (decls ext), Fn.main.BorrowChecksF (decls ext) hwf := by
  bcf_function
  bcf_run

set_option maxHeartbeats 4000000 in
theorem frag_borrowChecks_impl_Drop_for_WrapperWithDrop__drop' (ext : Externals) :
    ∀ hwf : Fn.impl_Drop_for_WrapperWithDrop__drop.WellFormed (decls ext), Fn.impl_Drop_for_WrapperWithDrop__drop.BorrowChecksF (decls ext) hwf := by
  bcf_function
  bcf_run

end BorrowCheck.Tests.Borrowck.Issue70919DropInLoop
