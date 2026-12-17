import BorrowCheck.Tests.Nll.MaybeInitializedDropUninitialized.Proofs
import BorrowCheck.BL.Typing.FragTac.Tactic

namespace BorrowCheck.Tests.Nll.MaybeInitializedDropUninitialized


open BorrowCheck.BC.Tactics.Frag
open BorrowCheck.BC.Tactics (killSetB killSet_eq_killSetB)

-- names of Rust items joined with `__`
set_option linter.style.nameCheck false

-- the proofs grow with the size of the crate
set_option maxHeartbeats 4000000 in
set_option maxHeartbeats 4000000 in
theorem frag_borrowChecks_main' (ext : Externals) :
    ∀ hwf : Fn.main.WellFormed (decls ext), Fn.main.BorrowChecksF (decls ext) hwf := by
  bcf_function
  bcf_step                       -- _0 = ()
  bcf_step                       -- x = 0
  bcf_fresh '_4
  bcf_step with '_4 '_4          -- _4 = &mut x
  bcf_fresh '_3
  bcf_constraint '_3 '_4
  bcf_step with '_3 '_3          -- _3 = &mut *_4
  bcf_fresh '_6
  bcf_step                       -- wrap = Wrap::<'_6>(move _3)
  bcf_storage_dead               -- storage_dead(_3)
  bcf_storage_dead               -- storage_dead(_4)
  bcf_step                       -- _6 = move wrap
  bcf_fresh '_8
  bcf_constraint '_8 '_3
  bcf_constraint '_8 'static
  bcf_step                       -- _r3 = core__mem__drop::<'static, Wrap<'_8>>(move _6)
  bcf_step                       -- match _r3
  · bcf_step                     -- Ok: _5 = move _r3.0
    bcf_end '_3 '_4 '_6 '_8
    bcf_clean
    bcf_run                      -- storage_dead(_6, _5); x = 1; storage_dead(wrap, x)
  · bcf_end '_3 '_4 '_6 '_8      -- Panic
    bcf_clean
    bcf_run

set_option maxHeartbeats 4000000 in
theorem frag_borrowChecks_impl_Drop_for_Wrap__drop' (ext : Externals) :
    ∀ hwf : Fn.impl_Drop_for_Wrap__drop.WellFormed (decls ext), Fn.impl_Drop_for_Wrap__drop.BorrowChecksF (decls ext) hwf := by
  bcf_function
  -- unfold *self : Wrap<'p>, to access (*self).0
  bcf_step                       -- _0 = ()
  bcf_unfold self
  bcf_step                       -- _2 = checked_add_i32(copy *(*self).0, 1i32)
  bcf_fresh '_7
  bcf_step with '_7 '_7          -- _3 = &mut *(*self).0
  bcf_step                       -- _c0 = move _2.1
  bcf_step                       -- if _c0
  · bcf_end '_7                  -- overflow: panic
    bcf_clean
    bcf_run                      -- storage_dead(_4, _3, _2, self); @out = Panic
  · bcf_end '_7                  -- the reborrow _3 is dead
    bcf_clean
    bcf_fresh '_8
    bcf_step with '_8 '_8        -- _4 = &mut *(*self).0
    bcf_step                     -- *_4 = move _2.0
    bcf_end '_8
    bcf_clean
    bcf_run                      -- storage_dead(_4, _3, _2, self); @out = Ok(move _0)

end BorrowCheck.Tests.Nll.MaybeInitializedDropUninitialized
