import BorrowCheck.Tests.Nll.MaybeInitializedDropUninitialized.Crate
import BorrowCheck.BC.Tactics.WellFormed

namespace BorrowCheck.Tests.Nll.MaybeInitializedDropUninitialized

open BorrowCheck.BC.Tactics

-- names of Rust items joined with `__`
set_option linter.style.nameCheck false

-- the proofs grow with the size of the crate
set_option maxHeartbeats 4000000 in
theorem wellFormed' (ext : Externals) (h : ext.WellFormed) : (decls ext).WellFormed := by
  bc_wf h

set_option maxHeartbeats 4000000 in
theorem borrowChecks_main' (ext : Externals) :
    ∀ hwf : Fn.main.WellFormed (decls ext), Fn.main.BorrowChecks (decls ext) hwf := by
  bc_function
  bc_step                       -- _0 = ()
  bc_step                       -- x = 0
  bc_fresh '_4
  bc_step with '_4 '_4          -- _4 = &mut x
  bc_fresh '_3
  bc_constraint '_3 '_4
  bc_step with '_3 '_3          -- _3 = &mut *_4
  bc_fresh '_6
  bc_step                       -- wrap = Wrap::<'_6>(move _3)
  bc_storage_dead               -- storage_dead(_3)
  bc_storage_dead               -- storage_dead(_4)
  bc_step                       -- _6 = move wrap
  bc_fresh '_8
  bc_constraint '_8 '_3
  bc_constraint '_8 'static
  bc_step                       -- _r3 = core__mem__drop::<'static, Wrap<'_8>>(move _6)
  bc_step                       -- match _r3
  · bc_step                     -- Ok: _5 = move _r3.0
    bc_end '_3 '_4 '_6 '_8
    bc_clean
    bc_run                      -- storage_dead(_6, _5); x = 1; storage_dead(wrap, x)
  · bc_end '_3 '_4 '_6 '_8      -- Panic
    bc_clean
    bc_run

set_option maxHeartbeats 4000000 in
theorem borrowChecks_impl_Drop_for_Wrap__drop' (ext : Externals) :
    ∀ hwf : Fn.impl_Drop_for_Wrap__drop.WellFormed (decls ext), Fn.impl_Drop_for_Wrap__drop.BorrowChecks (decls ext) hwf := by
  bc_function
  -- unfold *self : Wrap<'p>, to access (*self).0
  bc_step                       -- _0 = ()
  bc_unfold self
  bc_step                       -- _2 = checked_add_i32(copy *(*self).0, 1i32)
  bc_fresh '_7
  bc_step with '_7 '_7          -- _3 = &mut *(*self).0
  bc_step                       -- _c0 = move _2.1
  bc_step                       -- if _c0
  · bc_end '_7                  -- overflow: panic
    bc_clean
    bc_run                      -- storage_dead(_4, _3, _2, self); @out = Panic
  · bc_end '_7                  -- the reborrow _3 is dead
    bc_clean
    bc_fresh '_8
    bc_step with '_8 '_8        -- _4 = &mut *(*self).0
    bc_step                     -- *_4 = move _2.0
    bc_end '_8
    bc_clean
    bc_run                      -- storage_dead(_4, _3, _2, self); @out = Ok(move _0)

theorem borrowChecks' (ext : Externals) (h_wf : ext.WellFormed) (h : ext.BorrowChecks) :
    (decls ext).BorrowChecks := by
  bc_borrow_checks h using wellFormed' ext h_wf, borrowChecks_main' ext, borrowChecks_impl_Drop_for_Wrap__drop' ext

end BorrowCheck.Tests.Nll.MaybeInitializedDropUninitialized
