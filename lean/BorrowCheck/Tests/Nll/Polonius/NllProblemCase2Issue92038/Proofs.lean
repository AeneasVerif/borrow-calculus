import BorrowCheck.Tests.Nll.Polonius.NllProblemCase2Issue92038.Crate
import BorrowCheck.BC.Tactics.WellFormed

namespace BorrowCheck.Tests.Nll.Polonius.NllProblemCase2Issue92038

open BorrowCheck.BC.Tactics

-- the proofs grow with the size of the crate
set_option maxHeartbeats 4000000 in
theorem wellFormed' (ext : Externals) (h : ext.WellFormed) : (decls ext).WellFormed := by
  bc_wf h

set_option maxHeartbeats 4000000 in
theorem borrowChecks_reborrow' (ext : Externals) :
    ∀ hwf : Fn.reborrow.WellFormed (decls ext), Fn.reborrow.BorrowChecks (decls ext) hwf := by
  bc_function
  -- b = &mut *a, with lifetime 'b: a holds &'_s0 mut ⌊'b mut u8⌋
  bc_fresh 'b
  bc_step with 'b 'b
  bc_step                       -- _5 = true
  bc_step                       -- _c0 = move _5
  -- if _c0, joined: 'b has ended or been fused with '_s0, b is forgotten and
  -- _4 reborrows *a at '_s0
  bc_join { a : &'_s0 mut (u8 | mut_loan '_s0 u8), b : ⊥(&'_s0 mut u8), _4 : &'_s0 mut u8,
    _x1 : ⊥(&'_x1 mut &'_6 mut u8), _u2 : ⊥(()) }
  · -- then: b is returned (reborrowed): 'b is equal to '_s0 and fused with it
    -- (Reorg-CollapseLifetimes)
    bc_constraint 'b '_s0
    bc_constraint '_s0 'b
    bc_collapse 'b '_s0
    -- _6 = &mut *b, _4 = &mut *_6, storage_dead(_6)
    bc_step with '_s0 '_s0
    bc_step with '_s0 '_s0
    bc_storage_dead
    bc_step                     -- end of the branch: rejoin
  · -- else: end 'b (b is dead in this branch: the conditional control flow
    -- rejected by NLL), then _4 = &mut *a
    bc_end 'b
    bc_clean
    bc_step with '_s0 '_s0
    bc_step                     -- end of the branch: rejoin
  · -- after the if, from the join; every reborrow below has the lifetime
    -- '_s0, so that the loans in the dying references are dead when they are
    -- forgotten
    -- _2 = &mut *_4, storage_dead(_5), storage_dead(b)
    bc_step with '_s0 '_s0
    bc_storage_dead
    bc_storage_dead
    -- _0 = &mut *_2, storage_dead(_4), storage_dead(_2), storage_dead(a),
    -- @out = Ok(move _0)
    bc_step with '_s0 '_s0
    bc_run

theorem borrowChecks' (ext : Externals) (h_wf : ext.WellFormed) (h : ext.BorrowChecks) :
    (decls ext).BorrowChecks := by
  bc_borrow_checks h using wellFormed' ext h_wf, borrowChecks_reborrow' ext

end BorrowCheck.Tests.Nll.Polonius.NllProblemCase2Issue92038
