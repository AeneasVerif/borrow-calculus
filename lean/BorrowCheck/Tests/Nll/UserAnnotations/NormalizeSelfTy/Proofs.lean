import BorrowCheck.Tests.Nll.UserAnnotations.NormalizeSelfTy.Crate
import BorrowCheck.BC.Tactics.WellFormed

namespace BorrowCheck.Tests.Nll.UserAnnotations.NormalizeSelfTy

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
  bc_step                       -- _g0 = main__PromotedConst::<'static>()
  bc_step                       -- _4 = copy _g0
  -- _3 = &*_4 ('_6, the lifetime of the type argument &'_6 u32 of the call),
  -- a reborrow of the 'static promoted constant (loan lifetime 'static)
  bc_fresh '_6
  bc_constraint '_6 'static
  bc_step with 'static '_6
  bc_step with '_6 '_6          -- _2 = &*_3
  bc_step                       -- _r1 = m::<'static, &'_6 u32>(move _2)
  bc_end '_6
  bc_clean
  bc_step                       -- match _r1
  · -- Ok: _1 = move _r1.0; storage_dead _2, _3, _1, _4 (which make '_1, '_2,
    -- '_3 live again); @out = Ok(move _0)
    bc_run
  · -- Panic: storage_dead _4 (which makes '_3 live again); @out = Panic
    bc_run

set_option maxHeartbeats 4000000 in
theorem borrowChecks_m' (ext : Externals) :
    ∀ hwf : Fn.m.WellFormed (decls ext), Fn.m.BorrowChecks (decls ext) hwf := by
  bc_function
  bc_step                       -- _0 = ()
  bc_step                       -- _0 = ()
  -- the drop of _1: _d0 = &mut _1 ('_d0), promising ⊥(A)
  bc_drop_glue                  -- _r1 = drop_glue::<'static, '_d0, A>(move _d0)
  bc_step                       -- match _r1
  · bc_run                      -- Ok: storage_dead _1; @out = Ok(move _0); return
  · bc_run                      -- Panic: storage_dead _1; @out = Panic; return

theorem borrowChecks' (ext : Externals) (h_wf : ext.WellFormed) (h : ext.BorrowChecks) :
    (decls ext).BorrowChecks := by
  bc_borrow_checks h using wellFormed' ext h_wf, borrowChecks_main' ext, borrowChecks_m' ext

end BorrowCheck.Tests.Nll.UserAnnotations.NormalizeSelfTy
