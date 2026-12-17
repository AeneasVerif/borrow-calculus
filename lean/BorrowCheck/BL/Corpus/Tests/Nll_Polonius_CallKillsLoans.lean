import BorrowCheck.Tests.Nll.Polonius.CallKillsLoans.Proofs
import BorrowCheck.BL.Typing.FragTac.Tactic

namespace BorrowCheck.Tests.Nll.Polonius.CallKillsLoans


open BorrowCheck.BC.Tactics.Frag

-- the proofs grow with the size of the crate
set_option maxHeartbeats 4000000 in
set_option maxHeartbeats 4000000 in
theorem frag_borrowChecks_main' (ext : Externals) :
    ∀ hwf : Fn.main.WellFormed (decls ext), Fn.main.BorrowChecksF (decls ext) hwf := by
  bcf_function
  bcf_step                       -- _0 = ()
  bcf_step                       -- _2 = Thing
  bcf_fresh 'd
  bcf_step with 'd 'd            -- temp = &mut _2
  -- loop invariant: temp : &'d mut Thing, _2 : ⌊'d mut Thing⌋, with 'd ≤ 'static
  -- (the argument of the call is collapsed into 'd at the end of the body)
  bcf_constraint 'd 'static
  bcf_loop with 'd where 'd <= 'static { }
  -- _4 = &two_phase *temp: activation lifetime 'a, borrow lifetime '_6
  bcf_fresh 'a
  bcf_fresh '_6
  bcf_constraint 'a '_6
  bcf_step with 'a '_6
  bcf_end 'a                     -- activate the reserved borrow
  bcf_clean
  bcf_constraint '_6 'static
  bcf_step                       -- _r0 = next::<'static, '_6>(move _4)
  bcf_step                       -- match _r0
  · bcf_step                     -- Ok: v = move _r0.0
    bcf_step
    bcf_storage_dead             -- storage_dead(_4)
    bcf_end '_3                  -- the lifetime of the type of _4
    bcf_fresh 'c
    bcf_step with 'c 'c          -- _5 = &mut *v
    -- temp = move _5: overwriting temp requires its loan of '_6 to be dead
    -- when 'd ends: '_6 ≤ 'd
    bcf_constraint '_6 'd
    bcf_step
    bcf_storage_dead             -- storage_dead(_5)
    bcf_end '_4                  -- the lifetime of the type of _5
    -- storage_dead(v) while temp reborrows *v: 'c ≤ '_6
    bcf_constraint 'c '_6
    bcf_storage_dead
    bcf_end '_2                  -- the lifetime of the type of v
    -- back to the invariant: 'c ≤ '_6 ≤ 'd ≤ 'c, fuse 'c and '_6 with 'd
    bcf_constraint 'd 'c
    bcf_collapse 'c 'd
    bcf_collapse '_6 'd
    bcf_step                     -- continue
  · bcf_end '_6 'd               -- Panic
    bcf_clean
    bcf_run                      -- storage_dead(_2), storage_dead(temp); @out = Panic

set_option maxHeartbeats 4000000 in
theorem frag_borrowChecks_next' (ext : Externals) :
    ∀ hwf : Fn.next.WellFormed (decls ext), Fn.next.BorrowChecksF (decls ext) hwf := by
  bcf_function
  bcf_run

end BorrowCheck.Tests.Nll.Polonius.CallKillsLoans
