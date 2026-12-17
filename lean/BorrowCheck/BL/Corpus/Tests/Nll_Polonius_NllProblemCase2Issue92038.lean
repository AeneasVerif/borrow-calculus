import BorrowCheck.Tests.Nll.Polonius.NllProblemCase2Issue92038.Proofs
import BorrowCheck.BL.Typing.FragTac.Tactic

namespace BorrowCheck.Tests.Nll.Polonius.NllProblemCase2Issue92038


open BorrowCheck.BC.Tactics.Frag

-- the proofs grow with the size of the crate
set_option maxHeartbeats 4000000 in
set_option maxHeartbeats 4000000 in
theorem frag_borrowChecks_reborrow' (ext : Externals) :
    ∀ hwf : Fn.reborrow.WellFormed (decls ext), Fn.reborrow.BorrowChecksF (decls ext) hwf := by
  bcf_function
  -- b = &mut *a, with lifetime 'b: a holds &'_s0 mut ⌊'b mut u8⌋
  bcf_fresh 'b
  bcf_step with 'b 'b
  bcf_step                       -- _5 = true
  bcf_step                       -- _c0 = move _5
  -- if _c0, joined: 'b has ended or been fused with '_s0, b is forgotten and
  -- _4 reborrows *a at '_s0
  bcf_join { a : &'_s0 mut (u8 | mut_loan '_s0 u8), b : ⊥(&'_s0 mut u8), _4 : &'_s0 mut u8,
    _x1 : ⊥(&'_x1 mut &'_6 mut u8), _u2 : ⊥(()) }
  · -- then: b is returned (reborrowed): 'b is equal to '_s0 and fused with it
    -- (Reorg-CollapseLifetimes)
    bcf_constraint 'b '_s0
    bcf_constraint '_s0 'b
    bcf_collapse 'b '_s0
    -- _6 = &mut *b, _4 = &mut *_6, storage_dead(_6)
    bcf_step with '_s0 '_s0
    bcf_step with '_s0 '_s0
    bcf_storage_dead
    bcf_step                     -- end of the branch: rejoin
  · -- else: end 'b (b is dead in this branch: the conditional control flow
    -- rejected by NLL), then _4 = &mut *a
    bcf_end 'b
    bcf_clean
    bcf_step with '_s0 '_s0
    bcf_step                     -- end of the branch: rejoin
  · -- after the if, from the join; every reborrow below has the lifetime
    -- '_s0, so that the loans in the dying references are dead when they are
    -- forgotten
    -- _2 = &mut *_4, storage_dead(_5), storage_dead(b)
    bcf_step with '_s0 '_s0
    bcf_storage_dead
    bcf_storage_dead
    -- _0 = &mut *_2, storage_dead(_4), storage_dead(_2), storage_dead(a),
    -- @out = Ok(move _0)
    bcf_step with '_s0 '_s0
    bcf_run

end BorrowCheck.Tests.Nll.Polonius.NllProblemCase2Issue92038
