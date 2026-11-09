import BorrowCheck.Tests.Nll.Issue30104.Crate
import BorrowCheck.BC.Tactics.WellFormed

namespace BorrowCheck.Tests.Nll.Issue30104

open BorrowCheck.BC.Tactics

-- the proofs grow with the size of the crate
set_option maxHeartbeats 4000000 in
theorem wellFormed' (ext : Externals) (h : ext.WellFormed) : (decls ext).WellFormed := by
  bc_wf h

set_option maxHeartbeats 4000000 in
theorem borrowChecks_box_two_field' (ext : Externals) :
    ∀ hwf : Fn.box_two_field.WellFormed (decls ext), Fn.box_two_field.BorrowChecks (decls ext) hwf := by
  bc_function
  bc_step                       -- _0 = ()
  bc_fresh '_3
  bc_step with '_3 '_3          -- _a_2 = &mut (**v).0
  bc_fresh '_4
  bc_step with '_4 '_4          -- _b_3 = &mut (**v).1: a disjoint field
  bc_end '_3 '_4
  bc_clean
  bc_run                        -- storage_dead(_b_3, _a_2, v); @out = Ok(move _0)

set_option maxHeartbeats 4000000 in
theorem borrowChecks_box_destructure' (ext : Externals) :
    ∀ hwf : Fn.box_destructure.WellFormed (decls ext), Fn.box_destructure.BorrowChecks (decls ext) hwf := by
  bc_function
  bc_step                       -- _0 = ()
  bc_fresh '_3
  bc_step with '_3 '_3          -- _head_2 = &mut (**v).0
  bc_fresh '_4
  bc_step with '_4 '_4          -- _tail_3 = &mut (**v).1: a disjoint field
  bc_end '_3 '_4
  bc_clean
  bc_run                        -- storage_dead(_tail_3, _head_2, v); @out = Ok(move _0)

set_option maxHeartbeats 4000000 in
theorem borrowChecks_smart_two_field' (ext : Externals) :
    ∀ hwf : Fn.smart_two_field.WellFormed (decls ext), Fn.smart_two_field.BorrowChecks (decls ext) hwf := by
  bc_function
  bc_step                       -- _0 = ()
  bc_unfold v                   -- *v : Wrap<(i32, i32)> into its constructor
  bc_fresh '_3
  bc_step with '_3 '_3          -- _a_2 = &mut (*v).0
  bc_end '_3                    -- _a_2 is dead
  bc_clean
  bc_fresh '_9
  bc_step with '_9 '_9          -- _5 = &mut *v ('_9, the lifetime of the call)
  bc_constraint '_9 'static
  bc_step                       -- _r0 = deref_mut::<'static, '_9, (i32, i32)>(move _5)
  bc_step                       -- match _r0
  · bc_step                     -- Ok: _4 = move _r0.0
    bc_step                     -- end of the branch
    bc_storage_dead             -- storage_dead(_5)
    bc_end '_7                  -- the lifetime of the type of _5
    bc_fresh '_5
    bc_step with '_5 '_5        -- _b_3 = &mut (*_4).1
    bc_end '_5 '_9
    bc_clean
    bc_run                      -- storage_dead(_4, _b_3, _a_2, v); @out = Ok(move _0)
  · bc_end '_9                  -- Panic
    bc_clean
    bc_run

set_option maxHeartbeats 4000000 in
theorem borrowChecks_smart_destructure' (ext : Externals) :
    ∀ hwf : Fn.smart_destructure.WellFormed (decls ext), Fn.smart_destructure.BorrowChecks (decls ext) hwf := by
  bc_function
  bc_step                       -- _0 = ()
  bc_fresh '_9
  bc_step with '_9 '_9          -- _5 = &mut *v ('_9, the lifetime of the call)
  bc_constraint '_9 'static
  bc_step                       -- _r0 = deref_mut::<'static, '_9, (i32, i32)>(move _5)
  bc_step                       -- match _r0
  · bc_step                     -- Ok: _4 = move _r0.0
    bc_step                     -- end of the branch
    bc_storage_dead             -- storage_dead(_5)
    bc_end '_7                  -- the lifetime of the type of _5
    bc_fresh '_3
    bc_step with '_3 '_3        -- _head_2 = &mut (*_4).0
    bc_fresh '_4
    bc_step with '_4 '_4        -- _tail_3 = &mut (*_4).1
    bc_end '_3 '_4 '_9
    bc_clean
    bc_run                      -- storage_dead(_tail_3, _head_2, _4, v); @out = Ok(move _0)
  · bc_end '_9                  -- Panic
    bc_clean
    bc_run

set_option maxHeartbeats 4000000 in
theorem borrowChecks_main' (ext : Externals) :
    ∀ hwf : Fn.main.WellFormed (decls ext), Fn.main.BorrowChecks (decls ext) hwf := by
  bc_function
  bc_run

set_option maxHeartbeats 4000000 in
theorem borrowChecks_deref' (ext : Externals) :
    ∀ hwf : Fn.deref.WellFormed (decls ext), Fn.deref.BorrowChecks (decls ext) hwf := by
  bc_function
  bc_unfold self                -- *self : Wrap<T> into its constructor
  bc_step with '_s0 '_s0        -- _2 = &(*self).0
  bc_step with '_s0 '_s0        -- _0 = &*_2
  bc_run                        -- storage_dead(_2, self); @out = Ok(move _0)

set_option maxHeartbeats 4000000 in
theorem borrowChecks_deref_mut' (ext : Externals) :
    ∀ hwf : Fn.deref_mut.WellFormed (decls ext), Fn.deref_mut.BorrowChecks (decls ext) hwf := by
  bc_function
  -- reborrows directly at the signature lifetime '_s0
  bc_unfold self                -- *self : Wrap<T> into its constructor
  bc_step with '_s0 '_s0        -- _3 = &mut (*self).0
  bc_step with '_s0 '_s0        -- _2 = &mut *_3
  bc_step with '_s0 '_s0        -- _0 = &mut *_2
  bc_run                        -- storage_dead(_3, _2, self); @out = Ok(move _0)

theorem borrowChecks' (ext : Externals) (h_wf : ext.WellFormed) (h : ext.BorrowChecks) :
    (decls ext).BorrowChecks := by
  bc_borrow_checks h using wellFormed' ext h_wf, borrowChecks_box_two_field' ext, borrowChecks_box_destructure' ext, borrowChecks_smart_two_field' ext, borrowChecks_smart_destructure' ext, borrowChecks_main' ext, borrowChecks_deref' ext, borrowChecks_deref_mut' ext

end BorrowCheck.Tests.Nll.Issue30104
