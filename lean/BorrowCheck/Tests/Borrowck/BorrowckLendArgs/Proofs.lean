import BorrowCheck.Tests.Borrowck.BorrowckLendArgs.Crate
import BorrowCheck.BC.Tactics.WellFormed

namespace BorrowCheck.Tests.Borrowck.BorrowckLendArgs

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
theorem borrowChecks_borrow_from_arg_imm_ref' (ext : Externals) :
    ∀ hwf : Fn.borrow_from_arg_imm_ref.WellFormed (decls ext), Fn.borrow_from_arg_imm_ref.BorrowChecks (decls ext) hwf := by
  bc_function
  bc_step                       -- _0 = ()
  bc_fresh '_2
  bc_step with '_2 '_2          -- _4 = &*v
  bc_fresh '_4
  bc_constraint '_4 '_2
  bc_step with '_2 '_4          -- _3 = &*_4
  bc_constraint '_4 'static
  bc_step                       -- _r0 = borrow::<'static, '_4>(move _3)
  bc_step                       -- match _r0
  · bc_step                     -- Ok: _2 = move _r0.0
    bc_end '_2 '_4
    bc_clean
    bc_step                     -- end of the branch
    -- storage_dead _3 ('_1 live again), _4 ('_2 live again), _2; _0 = ()
    bc_run
    -- the drop of v: _d9 = &mut v ('_d9), promising ⊥(Box<isize>)
    bc_drop_glue                -- _r10 = drop_glue::<'static, '_d9, Box<isize>>(move _d9)
    bc_step                     -- match _r10
    · -- Ok
      -- storage_dead v; @out = Ok(move _0)
      bc_run
    · -- Panic
      -- storage_dead v; @out = Panic
      bc_run
  · bc_end '_2 '_4              -- Panic
    bc_clean
    -- the drop of v: _d1 = &mut v ('_d1), promising ⊥(Box<isize>)
    bc_drop_glue                -- _r2 = drop_glue::<'static, '_d1, Box<isize>>(move _d1)
    bc_step                     -- match _r2
    · -- Ok
      bc_run                    -- storage_dead v; @out = Panic; return
    · -- Panic
      bc_run                    -- storage_dead v; abort

set_option maxHeartbeats 4000000 in
theorem borrowChecks_borrow_from_arg_mut_ref' (ext : Externals) :
    ∀ hwf : Fn.borrow_from_arg_mut_ref.WellFormed (decls ext), Fn.borrow_from_arg_mut_ref.BorrowChecks (decls ext) hwf := by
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
    bc_end '_4 '_6
    bc_clean
    -- storage_dead _3 ('_3 live again), _4 ('_4 live again), _2; _0 = ();
    -- storage_dead v; @out = Ok(move _0)
    bc_run
  · bc_end '_4 '_6              -- Panic
    bc_clean
    bc_run                      -- storage_dead v; @out = Panic; return

set_option maxHeartbeats 4000000 in
theorem borrowChecks_borrow_from_arg_copy' (ext : Externals) :
    ∀ hwf : Fn.borrow_from_arg_copy.WellFormed (decls ext), Fn.borrow_from_arg_copy.BorrowChecks (decls ext) hwf := by
  bc_function
  bc_step                       -- _0 = ()
  bc_fresh '_2
  bc_step with '_2 '_2          -- _4 = &*v
  bc_fresh '_4
  bc_constraint '_4 '_2
  bc_step with '_2 '_4          -- _3 = &*_4
  bc_constraint '_4 'static
  bc_step                       -- _r0 = borrow::<'static, '_4>(move _3)
  bc_step                       -- match _r0
  · bc_step                     -- Ok: _2 = move _r0.0
    bc_end '_2 '_4
    bc_clean
    bc_step                     -- end of the branch
    -- storage_dead _3 ('_1 live again), _4 ('_2 live again), _2; _0 = ()
    bc_run
    -- the drop of v: _d9 = &mut v ('_d9), promising ⊥(Box<isize>)
    bc_drop_glue                -- _r10 = drop_glue::<'static, '_d9, Box<isize>>(move _d9)
    bc_step                     -- match _r10
    · -- Ok
      -- storage_dead v; @out = Ok(move _0)
      bc_run
    · -- Panic
      -- storage_dead v; @out = Panic
      bc_run
  · bc_end '_2 '_4              -- Panic
    bc_clean
    -- the drop of v: _d1 = &mut v ('_d1), promising ⊥(Box<isize>)
    bc_drop_glue                -- _r2 = drop_glue::<'static, '_d1, Box<isize>>(move _d1)
    bc_step                     -- match _r2
    · -- Ok
      bc_run                    -- storage_dead v; @out = Panic; return
    · -- Panic
      bc_run                    -- storage_dead v; abort

set_option maxHeartbeats 4000000 in
theorem borrowChecks_main' (ext : Externals) :
    ∀ hwf : Fn.main.WellFormed (decls ext), Fn.main.BorrowChecks (decls ext) hwf := by
  bc_function
  bc_run

theorem borrowChecks' (ext : Externals) (h_wf : ext.WellFormed) (h : ext.BorrowChecks) :
    (decls ext).BorrowChecks := by
  bc_borrow_checks h using wellFormed' ext h_wf, borrowChecks_borrow' ext, borrowChecks_borrow_from_arg_imm_ref' ext, borrowChecks_borrow_from_arg_mut_ref' ext, borrowChecks_borrow_from_arg_copy' ext, borrowChecks_main' ext

end BorrowCheck.Tests.Borrowck.BorrowckLendArgs
