import BorrowCheck.Tests.Nll.Polonius.CallKillsLoans.Crate
import BorrowCheck.BC.Tactics.WellFormed

namespace BorrowCheck.Tests.Nll.Polonius.CallKillsLoans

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
  bc_step                       -- _2 = Thing
  bc_fresh 'd
  bc_step with 'd 'd            -- temp = &mut _2
  -- loop invariant: temp : &'d mut Thing, _2 : ⌊'d mut Thing⌋, with 'd ≤ 'static
  -- (the argument of the call is collapsed into 'd at the end of the body)
  bc_constraint 'd 'static
  bc_loop with 'd where 'd <= 'static { }
  -- _4 = &two_phase *temp: activation lifetime 'a, borrow lifetime '_6
  bc_fresh 'a
  bc_fresh '_6
  bc_constraint 'a '_6
  bc_step with 'a '_6
  bc_end 'a                     -- activate the reserved borrow
  bc_clean
  bc_constraint '_6 'static
  bc_step                       -- _r0 = next::<'static, '_6>(move _4)
  bc_step                       -- match _r0
  · bc_step                     -- Ok: v = move _r0.0
    bc_step
    bc_storage_dead             -- storage_dead(_4)
    bc_end '_3                  -- the lifetime of the type of _4
    bc_fresh 'c
    bc_step with 'c 'c          -- _5 = &mut *v
    -- temp = move _5: overwriting temp requires its loan of '_6 to be dead
    -- when 'd ends: '_6 ≤ 'd
    bc_constraint '_6 'd
    bc_step
    bc_storage_dead             -- storage_dead(_5)
    bc_end '_4                  -- the lifetime of the type of _5
    -- storage_dead(v) while temp reborrows *v: 'c ≤ '_6
    bc_constraint 'c '_6
    bc_storage_dead
    bc_end '_2                  -- the lifetime of the type of v
    -- back to the invariant: 'c ≤ '_6 ≤ 'd ≤ 'c, fuse 'c and '_6 with 'd
    bc_constraint 'd 'c
    bc_collapse 'c 'd
    bc_collapse '_6 'd
    bc_step                     -- continue
  · bc_end '_6 'd               -- Panic
    bc_clean
    bc_run                      -- storage_dead(_2), storage_dead(temp); @out = Panic

set_option maxHeartbeats 4000000 in
theorem borrowChecks_next' (ext : Externals) :
    ∀ hwf : Fn.next.WellFormed (decls ext), Fn.next.BorrowChecks (decls ext) hwf := by
  bc_function
  bc_run

theorem borrowChecks' (ext : Externals) (h_wf : ext.WellFormed) (h : ext.BorrowChecks) :
    (decls ext).BorrowChecks := by
  bc_borrow_checks h using wellFormed' ext h_wf, borrowChecks_main' ext, borrowChecks_next' ext

end BorrowCheck.Tests.Nll.Polonius.CallKillsLoans
