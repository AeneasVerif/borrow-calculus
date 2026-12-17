import BorrowCheck.Tests.Borrowck.BorrowckUniqViaRef.Proofs
import BorrowCheck.BL.Typing.FragTac.Tactic

namespace BorrowCheck.Tests.Borrowck.BorrowckUniqViaRef


open BorrowCheck.BC.Tactics.Frag

-- the proofs grow with the size of the crate
set_option maxHeartbeats 4000000 in
set_option maxHeartbeats 4000000 in
theorem frag_borrowChecks_borrow' (ext : Externals) :
    ∀ hwf : Fn.borrow.WellFormed (decls ext), Fn.borrow.BorrowChecksF (decls ext) hwf := by
  bcf_function
  bcf_run

set_option maxHeartbeats 4000000 in
theorem frag_borrowChecks_box_mut' (ext : Externals) :
    ∀ hwf : Fn.box_mut.WellFormed (decls ext), Fn.box_mut.BorrowChecksF (decls ext) hwf := by
  bcf_function
  bcf_step                       -- _0 = ()
  bcf_fresh '_4
  bcf_step with '_4 '_4          -- _4 = &**v
  bcf_fresh '_6
  bcf_constraint '_6 '_4
  bcf_step with '_4 '_6          -- _3 = &*_4
  bcf_constraint '_6 'static
  bcf_step                       -- _r0 = borrow::<'static, '_6>(move _3)
  bcf_step                       -- match _r0
  · bcf_step                     -- Ok: _2 = move _r0.0
    bcf_step                     -- leave the branch
    bcf_storage_dead             -- storage_dead(_3) (makes '_3 live)
    bcf_storage_dead             -- storage_dead(_4)
    bcf_storage_dead             -- storage_dead(_2)
    -- the borrows end; _0 = (); storage_dead(v); @out = Ok(move _0); return
    bcf_end '_3 '_4 '_6
    bcf_clean
    bcf_run
  · -- Panic: the borrows end; storage_dead(v); @out = Panic; return
    bcf_end '_4 '_6
    bcf_clean
    bcf_run

set_option maxHeartbeats 4000000 in
theorem frag_borrowChecks_box_mut_rec' (ext : Externals) :
    ∀ hwf : Fn.box_mut_rec.WellFormed (decls ext), Fn.box_mut_rec.BorrowChecksF (decls ext) hwf := by
  bcf_function
  bcf_step                       -- _0 = ()
  bcf_unfold v                   -- *v : Rec
  bcf_fresh '_4
  bcf_step with '_4 '_4          -- _4 = &*(*v).0
  bcf_fresh '_6
  bcf_constraint '_6 '_4
  bcf_step with '_4 '_6          -- _3 = &*_4
  bcf_constraint '_6 'static
  bcf_step                       -- _r0 = borrow::<'static, '_6>(move _3)
  bcf_step                       -- match _r0
  · bcf_step                     -- Ok: _2 = move _r0.0
    bcf_step                     -- leave the branch
    bcf_storage_dead             -- storage_dead(_3) (makes '_3 live)
    bcf_storage_dead             -- storage_dead(_4)
    bcf_storage_dead             -- storage_dead(_2)
    -- the borrows end; _0 = (); storage_dead(v); @out = Ok(move _0); return
    bcf_end '_3 '_4 '_6
    bcf_clean
    bcf_run
  · -- Panic: the borrows end; storage_dead(v); @out = Panic; return
    bcf_end '_4 '_6
    bcf_clean
    bcf_run

set_option maxHeartbeats 4000000 in
theorem frag_borrowChecks_box_mut_recs' (ext : Externals) :
    ∀ hwf : Fn.box_mut_recs.WellFormed (decls ext), Fn.box_mut_recs.BorrowChecksF (decls ext) hwf := by
  bcf_function
  bcf_step                       -- _0 = ()
  bcf_unfold v                   -- *v : Outer
  bcf_unfold v                   -- (*v).0 : Inner
  bcf_unfold v                   -- (*v).0.0 : Innermost
  bcf_fresh '_4
  bcf_step with '_4 '_4          -- _4 = &*(*v).0.0.0
  bcf_fresh '_6
  bcf_constraint '_6 '_4
  bcf_step with '_4 '_6          -- _3 = &*_4
  bcf_constraint '_6 'static
  bcf_step                       -- _r0 = borrow::<'static, '_6>(move _3)
  bcf_step                       -- match _r0
  · bcf_step                     -- Ok: _2 = move _r0.0
    bcf_step                     -- leave the branch
    bcf_storage_dead             -- storage_dead(_3) (makes '_3 live)
    bcf_storage_dead             -- storage_dead(_4)
    bcf_storage_dead             -- storage_dead(_2)
    -- the borrows end; _0 = (); storage_dead(v); @out = Ok(move _0); return
    bcf_end '_3 '_4 '_6
    bcf_clean
    bcf_run
  · -- Panic: the borrows end; storage_dead(v); @out = Panic; return
    bcf_end '_4 '_6
    bcf_clean
    bcf_run

set_option maxHeartbeats 4000000 in
theorem frag_borrowChecks_box_imm' (ext : Externals) :
    ∀ hwf : Fn.box_imm.WellFormed (decls ext), Fn.box_imm.BorrowChecksF (decls ext) hwf := by
  bcf_function
  bcf_step                       -- _0 = ()
  bcf_fresh '_4
  bcf_constraint '_4 '_s0
  bcf_step with '_s0 '_4         -- _4 = &**v (loan lifetime '_s0 of v)
  bcf_fresh '_6
  bcf_constraint '_6 '_4
  bcf_step with '_4 '_6          -- _3 = &*_4
  bcf_constraint '_6 'static
  bcf_step                       -- _r0 = borrow::<'static, '_6>(move _3)
  bcf_step                       -- match _r0
  · bcf_step                     -- Ok: _2 = move _r0.0
    bcf_step                     -- leave the branch
    bcf_storage_dead             -- storage_dead(_3) (makes '_3 live)
    bcf_storage_dead             -- storage_dead(_4)
    bcf_storage_dead             -- storage_dead(_2)
    -- the borrows end; _0 = (); storage_dead(v); @out = Ok(move _0); return
    bcf_end '_3 '_4 '_6
    bcf_clean
    bcf_run
  · -- Panic: the borrows end; storage_dead(v); @out = Panic; return
    bcf_end '_4 '_6
    bcf_clean
    bcf_run

set_option maxHeartbeats 4000000 in
theorem frag_borrowChecks_box_imm_rec' (ext : Externals) :
    ∀ hwf : Fn.box_imm_rec.WellFormed (decls ext), Fn.box_imm_rec.BorrowChecksF (decls ext) hwf := by
  bcf_function
  bcf_step                       -- _0 = ()
  bcf_unfold v                   -- *v : Rec
  bcf_fresh '_4
  bcf_constraint '_4 '_s0
  bcf_step with '_s0 '_4         -- _4 = &*(*v).0 (loan lifetime '_s0 of v)
  bcf_fresh '_6
  bcf_constraint '_6 '_4
  bcf_step with '_4 '_6          -- _3 = &*_4
  bcf_constraint '_6 'static
  bcf_step                       -- _r0 = borrow::<'static, '_6>(move _3)
  bcf_step                       -- match _r0
  · bcf_step                     -- Ok: _2 = move _r0.0
    bcf_step                     -- leave the branch
    bcf_storage_dead             -- storage_dead(_3) (makes '_3 live)
    bcf_storage_dead             -- storage_dead(_4)
    bcf_storage_dead             -- storage_dead(_2)
    -- the borrows end; _0 = (); storage_dead(v); @out = Ok(move _0); return
    bcf_end '_3 '_4 '_6
    bcf_clean
    bcf_run
  · -- Panic: the borrows end; storage_dead(v); @out = Panic; return
    bcf_end '_4 '_6
    bcf_clean
    bcf_run

set_option maxHeartbeats 4000000 in
theorem frag_borrowChecks_box_imm_recs' (ext : Externals) :
    ∀ hwf : Fn.box_imm_recs.WellFormed (decls ext), Fn.box_imm_recs.BorrowChecksF (decls ext) hwf := by
  bcf_function
  bcf_step                       -- _0 = ()
  bcf_unfold v                   -- *v : Outer
  bcf_unfold v                   -- (*v).0 : Inner
  bcf_unfold v                   -- (*v).0.0 : Innermost
  bcf_fresh '_4
  bcf_constraint '_4 '_s0
  bcf_step with '_s0 '_4         -- _4 = &*(*v).0.0.0 (loan lifetime '_s0 of v)
  bcf_fresh '_6
  bcf_constraint '_6 '_4
  bcf_step with '_4 '_6          -- _3 = &*_4
  bcf_constraint '_6 'static
  bcf_step                       -- _r0 = borrow::<'static, '_6>(move _3)
  bcf_step                       -- match _r0
  · bcf_step                     -- Ok: _2 = move _r0.0
    bcf_step                     -- leave the branch
    bcf_storage_dead             -- storage_dead(_3) (makes '_3 live)
    bcf_storage_dead             -- storage_dead(_4)
    bcf_storage_dead             -- storage_dead(_2)
    -- the borrows end; _0 = (); storage_dead(v); @out = Ok(move _0); return
    bcf_end '_3 '_4 '_6
    bcf_clean
    bcf_run
  · -- Panic: the borrows end; storage_dead(v); @out = Panic; return
    bcf_end '_4 '_6
    bcf_clean
    bcf_run

set_option maxHeartbeats 4000000 in
theorem frag_borrowChecks_main' (ext : Externals) :
    ∀ hwf : Fn.main.WellFormed (decls ext), Fn.main.BorrowChecksF (decls ext) hwf := by
  bcf_function
  bcf_run

end BorrowCheck.Tests.Borrowck.BorrowckUniqViaRef
