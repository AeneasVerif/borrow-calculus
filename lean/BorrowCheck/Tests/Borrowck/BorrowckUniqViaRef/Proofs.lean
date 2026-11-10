import BorrowCheck.Tests.Borrowck.BorrowckUniqViaRef.Crate
import BorrowCheck.BC.Tactics.WellFormed

namespace BorrowCheck.Tests.Borrowck.BorrowckUniqViaRef

open BorrowCheck.BC.Tactics

-- the proofs grow with the size of the crate
set_option maxHeartbeats 4000000 in
theorem wellFormed' (ext : Externals) (h : ext.WellFormed) : (decls ext).WellFormed := by
  bc_wf h

set_option maxHeartbeats 4000000 in
theorem borrowChecks_borrow' (ext : Externals) :
    ∀ hwf : Fn.borrow.WellFormed (decls ext), Fn.borrow.BorrowChecks (decls ext) hwf := by
  bc_function
  bc_run

set_option maxHeartbeats 4000000 in
theorem borrowChecks_box_mut' (ext : Externals) :
    ∀ hwf : Fn.box_mut.WellFormed (decls ext), Fn.box_mut.BorrowChecks (decls ext) hwf := by
  bc_function
  bc_step                       -- _0 = ()
  bc_fresh '_4
  bc_step with '_4 '_4          -- _4 = &**v
  bc_fresh '_6
  bc_constraint '_6 '_4
  bc_step with '_4 '_6          -- _3 = &*_4
  bc_constraint '_6 'static
  bc_step                       -- _r0 = borrow::<'static, '_6>(move _3)
  bc_step                       -- match _r0
  · bc_step                     -- Ok: _2 = move _r0.0
    bc_step                     -- leave the branch
    bc_storage_dead             -- storage_dead(_3) (makes '_3 live)
    bc_storage_dead             -- storage_dead(_4)
    bc_storage_dead             -- storage_dead(_2)
    -- the borrows end; _0 = (); storage_dead(v); @out = Ok(move _0); return
    bc_end '_3 '_4 '_6
    bc_clean
    bc_run
  · -- Panic: the borrows end; storage_dead(v); @out = Panic; return
    bc_end '_4 '_6
    bc_clean
    bc_run

set_option maxHeartbeats 4000000 in
theorem borrowChecks_box_mut_rec' (ext : Externals) :
    ∀ hwf : Fn.box_mut_rec.WellFormed (decls ext), Fn.box_mut_rec.BorrowChecks (decls ext) hwf := by
  bc_function
  bc_step                       -- _0 = ()
  bc_unfold v                   -- *v : Rec
  bc_fresh '_4
  bc_step with '_4 '_4          -- _4 = &*(*v).0
  bc_fresh '_6
  bc_constraint '_6 '_4
  bc_step with '_4 '_6          -- _3 = &*_4
  bc_constraint '_6 'static
  bc_step                       -- _r0 = borrow::<'static, '_6>(move _3)
  bc_step                       -- match _r0
  · bc_step                     -- Ok: _2 = move _r0.0
    bc_step                     -- leave the branch
    bc_storage_dead             -- storage_dead(_3) (makes '_3 live)
    bc_storage_dead             -- storage_dead(_4)
    bc_storage_dead             -- storage_dead(_2)
    -- the borrows end; _0 = (); storage_dead(v); @out = Ok(move _0); return
    bc_end '_3 '_4 '_6
    bc_clean
    bc_run
  · -- Panic: the borrows end; storage_dead(v); @out = Panic; return
    bc_end '_4 '_6
    bc_clean
    bc_run

set_option maxHeartbeats 4000000 in
theorem borrowChecks_box_mut_recs' (ext : Externals) :
    ∀ hwf : Fn.box_mut_recs.WellFormed (decls ext), Fn.box_mut_recs.BorrowChecks (decls ext) hwf := by
  bc_function
  bc_step                       -- _0 = ()
  bc_unfold v                   -- *v : Outer
  bc_unfold v                   -- (*v).0 : Inner
  bc_unfold v                   -- (*v).0.0 : Innermost
  bc_fresh '_4
  bc_step with '_4 '_4          -- _4 = &*(*v).0.0.0
  bc_fresh '_6
  bc_constraint '_6 '_4
  bc_step with '_4 '_6          -- _3 = &*_4
  bc_constraint '_6 'static
  bc_step                       -- _r0 = borrow::<'static, '_6>(move _3)
  bc_step                       -- match _r0
  · bc_step                     -- Ok: _2 = move _r0.0
    bc_step                     -- leave the branch
    bc_storage_dead             -- storage_dead(_3) (makes '_3 live)
    bc_storage_dead             -- storage_dead(_4)
    bc_storage_dead             -- storage_dead(_2)
    -- the borrows end; _0 = (); storage_dead(v); @out = Ok(move _0); return
    bc_end '_3 '_4 '_6
    bc_clean
    bc_run
  · -- Panic: the borrows end; storage_dead(v); @out = Panic; return
    bc_end '_4 '_6
    bc_clean
    bc_run

set_option maxHeartbeats 4000000 in
theorem borrowChecks_box_imm' (ext : Externals) :
    ∀ hwf : Fn.box_imm.WellFormed (decls ext), Fn.box_imm.BorrowChecks (decls ext) hwf := by
  bc_function
  bc_step                       -- _0 = ()
  bc_fresh '_4
  bc_constraint '_4 '_s0
  bc_step with '_s0 '_4         -- _4 = &**v (loan lifetime '_s0 of v)
  bc_fresh '_6
  bc_constraint '_6 '_4
  bc_step with '_4 '_6          -- _3 = &*_4
  bc_constraint '_6 'static
  bc_step                       -- _r0 = borrow::<'static, '_6>(move _3)
  bc_step                       -- match _r0
  · bc_step                     -- Ok: _2 = move _r0.0
    bc_step                     -- leave the branch
    bc_storage_dead             -- storage_dead(_3) (makes '_3 live)
    bc_storage_dead             -- storage_dead(_4)
    bc_storage_dead             -- storage_dead(_2)
    -- the borrows end; _0 = (); storage_dead(v); @out = Ok(move _0); return
    bc_end '_3 '_4 '_6
    bc_clean
    bc_run
  · -- Panic: the borrows end; storage_dead(v); @out = Panic; return
    bc_end '_4 '_6
    bc_clean
    bc_run

set_option maxHeartbeats 4000000 in
theorem borrowChecks_box_imm_rec' (ext : Externals) :
    ∀ hwf : Fn.box_imm_rec.WellFormed (decls ext), Fn.box_imm_rec.BorrowChecks (decls ext) hwf := by
  bc_function
  bc_step                       -- _0 = ()
  bc_unfold v                   -- *v : Rec
  bc_fresh '_4
  bc_constraint '_4 '_s0
  bc_step with '_s0 '_4         -- _4 = &*(*v).0 (loan lifetime '_s0 of v)
  bc_fresh '_6
  bc_constraint '_6 '_4
  bc_step with '_4 '_6          -- _3 = &*_4
  bc_constraint '_6 'static
  bc_step                       -- _r0 = borrow::<'static, '_6>(move _3)
  bc_step                       -- match _r0
  · bc_step                     -- Ok: _2 = move _r0.0
    bc_step                     -- leave the branch
    bc_storage_dead             -- storage_dead(_3) (makes '_3 live)
    bc_storage_dead             -- storage_dead(_4)
    bc_storage_dead             -- storage_dead(_2)
    -- the borrows end; _0 = (); storage_dead(v); @out = Ok(move _0); return
    bc_end '_3 '_4 '_6
    bc_clean
    bc_run
  · -- Panic: the borrows end; storage_dead(v); @out = Panic; return
    bc_end '_4 '_6
    bc_clean
    bc_run

set_option maxHeartbeats 4000000 in
theorem borrowChecks_box_imm_recs' (ext : Externals) :
    ∀ hwf : Fn.box_imm_recs.WellFormed (decls ext), Fn.box_imm_recs.BorrowChecks (decls ext) hwf := by
  bc_function
  bc_step                       -- _0 = ()
  bc_unfold v                   -- *v : Outer
  bc_unfold v                   -- (*v).0 : Inner
  bc_unfold v                   -- (*v).0.0 : Innermost
  bc_fresh '_4
  bc_constraint '_4 '_s0
  bc_step with '_s0 '_4         -- _4 = &*(*v).0.0.0 (loan lifetime '_s0 of v)
  bc_fresh '_6
  bc_constraint '_6 '_4
  bc_step with '_4 '_6          -- _3 = &*_4
  bc_constraint '_6 'static
  bc_step                       -- _r0 = borrow::<'static, '_6>(move _3)
  bc_step                       -- match _r0
  · bc_step                     -- Ok: _2 = move _r0.0
    bc_step                     -- leave the branch
    bc_storage_dead             -- storage_dead(_3) (makes '_3 live)
    bc_storage_dead             -- storage_dead(_4)
    bc_storage_dead             -- storage_dead(_2)
    -- the borrows end; _0 = (); storage_dead(v); @out = Ok(move _0); return
    bc_end '_3 '_4 '_6
    bc_clean
    bc_run
  · -- Panic: the borrows end; storage_dead(v); @out = Panic; return
    bc_end '_4 '_6
    bc_clean
    bc_run

set_option maxHeartbeats 4000000 in
theorem borrowChecks_main' (ext : Externals) :
    ∀ hwf : Fn.main.WellFormed (decls ext), Fn.main.BorrowChecks (decls ext) hwf := by
  bc_function
  bc_run

theorem borrowChecks' (ext : Externals) (h_wf : ext.WellFormed) (h : ext.BorrowChecks) :
    (decls ext).BorrowChecks := by
  bc_borrow_checks h using wellFormed' ext h_wf, borrowChecks_borrow' ext, borrowChecks_box_mut' ext, borrowChecks_box_mut_rec' ext, borrowChecks_box_mut_recs' ext, borrowChecks_box_imm' ext, borrowChecks_box_imm_rec' ext, borrowChecks_box_imm_recs' ext, borrowChecks_main' ext

end BorrowCheck.Tests.Borrowck.BorrowckUniqViaRef
