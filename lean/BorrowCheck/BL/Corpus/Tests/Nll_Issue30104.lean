import BorrowCheck.Tests.Nll.Issue30104.Proofs
import BorrowCheck.BL.Typing.FragTac.Tactic

namespace BorrowCheck.Tests.Nll.Issue30104


open BorrowCheck.BC.Tactics.Frag
open BorrowCheck.BC.Tactics (killSetB killSet_eq_killSetB)

-- the proofs grow with the size of the crate
set_option maxHeartbeats 4000000 in
set_option maxHeartbeats 4000000 in
theorem frag_borrowChecks_box_two_field' (ext : Externals) :
    ∀ hwf : Fn.box_two_field.WellFormed (decls ext), Fn.box_two_field.BorrowChecksF (decls ext) hwf := by
  bcf_function
  bcf_step                       -- _0 = ()
  bcf_fresh '_3
  bcf_step with '_3 '_3          -- _a_2 = &mut (**v).0
  bcf_fresh '_4
  bcf_step with '_4 '_4          -- _b_3 = &mut (**v).1: a disjoint field
  bcf_end '_3 '_4
  bcf_clean
  bcf_run                        -- storage_dead(_b_3, _a_2, v); @out = Ok(move _0)

set_option maxHeartbeats 4000000 in
theorem frag_borrowChecks_box_destructure' (ext : Externals) :
    ∀ hwf : Fn.box_destructure.WellFormed (decls ext), Fn.box_destructure.BorrowChecksF (decls ext) hwf := by
  bcf_function
  bcf_step                       -- _0 = ()
  bcf_fresh '_3
  bcf_step with '_3 '_3          -- _head_2 = &mut (**v).0
  bcf_fresh '_4
  bcf_step with '_4 '_4          -- _tail_3 = &mut (**v).1: a disjoint field
  bcf_end '_3 '_4
  bcf_clean
  bcf_run                        -- storage_dead(_tail_3, _head_2, v); @out = Ok(move _0)

set_option maxHeartbeats 4000000 in
theorem frag_borrowChecks_smart_two_field' (ext : Externals) :
    ∀ hwf : Fn.smart_two_field.WellFormed (decls ext), Fn.smart_two_field.BorrowChecksF (decls ext) hwf := by
  bcf_function
  bcf_step                       -- _0 = ()
  bcf_unfold v                   -- *v : Wrap<(i32, i32)> into its constructor
  bcf_fresh '_3
  bcf_step with '_3 '_3          -- _a_2 = &mut (*v).0
  bcf_end '_3                    -- _a_2 is dead
  bcf_clean
  bcf_fresh '_9
  bcf_step with '_9 '_9          -- _5 = &mut *v ('_9, the lifetime of the call)
  bcf_constraint '_9 'static
  bcf_step                       -- _r0 = deref_mut::<'static, '_9, (i32, i32)>(move _5)
  bcf_step                       -- match _r0
  · bcf_step                     -- Ok: _4 = move _r0.0
    bcf_step                     -- end of the branch
    bcf_storage_dead             -- storage_dead(_5)
    bcf_end '_7                  -- the lifetime of the type of _5
    bcf_fresh '_5
    bcf_step with '_5 '_5        -- _b_3 = &mut (*_4).1
    bcf_end '_5 '_9
    bcf_clean
    bcf_run                      -- storage_dead(_4, _b_3, _a_2, v); @out = Ok(move _0)
  · bcf_end '_9                  -- Panic
    bcf_clean
    bcf_run

set_option maxHeartbeats 4000000 in
theorem frag_borrowChecks_smart_destructure' (ext : Externals) :
    ∀ hwf : Fn.smart_destructure.WellFormed (decls ext), Fn.smart_destructure.BorrowChecksF (decls ext) hwf := by
  bcf_function
  bcf_step                       -- _0 = ()
  bcf_fresh '_9
  bcf_step with '_9 '_9          -- _5 = &mut *v ('_9, the lifetime of the call)
  bcf_constraint '_9 'static
  bcf_step                       -- _r0 = deref_mut::<'static, '_9, (i32, i32)>(move _5)
  bcf_step                       -- match _r0
  · bcf_step                     -- Ok: _4 = move _r0.0
    bcf_step                     -- end of the branch
    bcf_storage_dead             -- storage_dead(_5)
    bcf_end '_7                  -- the lifetime of the type of _5
    bcf_fresh '_3
    bcf_step with '_3 '_3        -- _head_2 = &mut (*_4).0
    bcf_fresh '_4
    bcf_step with '_4 '_4        -- _tail_3 = &mut (*_4).1
    bcf_end '_3 '_4 '_9
    bcf_clean
    bcf_run                      -- storage_dead(_tail_3, _head_2, _4, v); @out = Ok(move _0)
  · bcf_end '_9                  -- Panic
    bcf_clean
    bcf_run

set_option maxHeartbeats 4000000 in
theorem frag_borrowChecks_main' (ext : Externals) :
    ∀ hwf : Fn.main.WellFormed (decls ext), Fn.main.BorrowChecksF (decls ext) hwf := by
  bcf_function
  bcf_run

set_option maxHeartbeats 4000000 in
theorem frag_borrowChecks_deref' (ext : Externals) :
    ∀ hwf : Fn.deref.WellFormed (decls ext), Fn.deref.BorrowChecksF (decls ext) hwf := by
  bcf_function
  bcf_unfold self                -- *self : Wrap<T> into its constructor
  bcf_step with '_s0 '_s0        -- _2 = &(*self).0
  bcf_step with '_s0 '_s0        -- _0 = &*_2
  bcf_run                        -- storage_dead(_2, self); @out = Ok(move _0)

set_option maxHeartbeats 4000000 in
theorem frag_borrowChecks_deref_mut' (ext : Externals) :
    ∀ hwf : Fn.deref_mut.WellFormed (decls ext), Fn.deref_mut.BorrowChecksF (decls ext) hwf := by
  bcf_function
  -- reborrows directly at the signature lifetime '_s0
  bcf_unfold self                -- *self : Wrap<T> into its constructor
  bcf_step with '_s0 '_s0        -- _3 = &mut (*self).0
  bcf_step with '_s0 '_s0        -- _2 = &mut *_3
  bcf_step with '_s0 '_s0        -- _0 = &mut *_2
  bcf_run                        -- storage_dead(_3, _2, self); @out = Ok(move _0)

end BorrowCheck.Tests.Nll.Issue30104
