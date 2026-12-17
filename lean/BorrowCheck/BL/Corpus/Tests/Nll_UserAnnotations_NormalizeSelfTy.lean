import BorrowCheck.Tests.Nll.UserAnnotations.NormalizeSelfTy.Proofs
import BorrowCheck.BL.Typing.FragTac.Tactic

namespace BorrowCheck.Tests.Nll.UserAnnotations.NormalizeSelfTy


open BorrowCheck.BC.Tactics.Frag

-- the proofs grow with the size of the crate
set_option maxHeartbeats 4000000 in
set_option maxHeartbeats 4000000 in
theorem frag_borrowChecks_main' (ext : Externals) :
    ∀ hwf : Fn.main.WellFormed (decls ext), Fn.main.BorrowChecksF (decls ext) hwf := by
  bcf_function
  bcf_step                       -- _0 = ()
  bcf_step                       -- _g0 = main__PromotedConst::<'static>()
  bcf_step                       -- _4 = copy _g0
  -- _3 = &*_4 ('_6, the lifetime of the type argument &'_6 u32 of the call),
  -- a reborrow of the 'static promoted constant (loan lifetime 'static)
  bcf_fresh '_6
  bcf_constraint '_6 'static
  bcf_step with 'static '_6
  bcf_step with '_6 '_6          -- _2 = &*_3
  bcf_step                       -- _r1 = m::<'static, &'_6 u32>(move _2)
  bcf_end '_6
  bcf_clean
  bcf_step                       -- match _r1
  · -- Ok: _1 = move _r1.0; storage_dead _2, _3, _1, _4 (which make '_1, '_2,
    -- '_3 live again); @out = Ok(move _0)
    bcf_run
  · -- Panic: storage_dead _4 (which makes '_3 live again); @out = Panic
    bcf_run

set_option maxHeartbeats 4000000 in
theorem frag_borrowChecks_m' (ext : Externals) :
    ∀ hwf : Fn.m.WellFormed (decls ext), Fn.m.BorrowChecksF (decls ext) hwf := by
  bcf_function
  bcf_step                       -- _0 = ()
  bcf_step                       -- _0 = ()
  -- the drop of _1: _d0 = &mut _1 ('_d0), promising ⊥(A)
  bcf_drop_glue                  -- _r1 = drop_glue::<'static, '_d0, A>(move _d0)
  bcf_step                       -- match _r1
  · bcf_run                      -- Ok: storage_dead _1; @out = Ok(move _0); return
  · bcf_run                      -- Panic: storage_dead _1; @out = Panic; return

end BorrowCheck.Tests.Nll.UserAnnotations.NormalizeSelfTy
