import BorrowCheck.Tests.Borrowck.TwoPhaseBinOps.Crate
import BorrowCheck.BC.Tactics.WellFormed

namespace BorrowCheck.Tests.Borrowck.TwoPhaseBinOps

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
  bc_step                       -- a = A(10)
  -- a add= a.0: _3 = &two_phase a, activation lifetime 'a0, borrow
  -- lifetime '_11 (the lifetime argument of the call)
  bc_fresh 'a0
  bc_fresh '_11
  bc_constraint 'a0 '_11
  bc_step with 'a0 '_11
  bc_step                       -- _4 = copy a.0 (a read through the reserved loan)
  bc_end 'a0                    -- activate the reserved borrow
  bc_clean
  bc_constraint '_11 'static
  bc_step                       -- _r0 = add_assign::<'static, '_11>(move _3, move _4)
  bc_step                       -- match _r0
  pick_goal 2
  · bc_end '_11                 -- Panic
    bc_clean
    bc_run
  bc_step                       -- Ok: _2 = move _r0.0
  bc_step
  bc_end '_11                   -- a recovers its value
  bc_clean
  bc_storage_dead               -- storage_dead(_4)
  bc_storage_dead               -- storage_dead(_3)
  bc_storage_dead               -- storage_dead(_2)
  bc_end '_1                    -- the lifetime of the type of _3
  -- a sub= a.0: _6 = &two_phase a, activation lifetime 'a1, borrow
  -- lifetime '_13 (the lifetime argument of the call)
  bc_fresh 'a1
  bc_fresh '_13
  bc_constraint 'a1 '_13
  bc_step with 'a1 '_13
  bc_step                       -- _7 = copy a.0 (a read through the reserved loan)
  bc_end 'a1                    -- activate the reserved borrow
  bc_clean
  bc_constraint '_13 'static
  bc_step                       -- _r4 = sub_assign::<'static, '_13>(move _6, move _7)
  bc_step                       -- match _r4
  pick_goal 2
  · bc_end '_13                 -- Panic
    bc_clean
    bc_run
  bc_step                       -- Ok: _5 = move _r4.0
  bc_step
  bc_end '_13                   -- a recovers its value
  bc_clean
  bc_storage_dead               -- storage_dead(_7)
  bc_storage_dead               -- storage_dead(_6)
  bc_storage_dead               -- storage_dead(_5)
  bc_end '_2                    -- the lifetime of the type of _6
  -- a mul= a.0: _9 = &two_phase a, activation lifetime 'a2, borrow
  -- lifetime '_15 (the lifetime argument of the call)
  bc_fresh 'a2
  bc_fresh '_15
  bc_constraint 'a2 '_15
  bc_step with 'a2 '_15
  bc_step                       -- _10 = copy a.0 (a read through the reserved loan)
  bc_end 'a2                    -- activate the reserved borrow
  bc_clean
  bc_constraint '_15 'static
  bc_step                       -- _r8 = mul_assign::<'static, '_15>(move _9, move _10)
  bc_step                       -- match _r8
  pick_goal 2
  · bc_end '_15                 -- Panic
    bc_clean
    bc_run
  bc_step                       -- Ok: _8 = move _r8.0
  bc_step
  bc_end '_15                   -- a recovers its value
  bc_clean
  bc_storage_dead               -- storage_dead(_10)
  bc_storage_dead               -- storage_dead(_9)
  bc_storage_dead               -- storage_dead(_8)
  bc_end '_3                    -- the lifetime of the type of _9
  -- a div= a.0: _12 = &two_phase a, activation lifetime 'a3, borrow
  -- lifetime '_17 (the lifetime argument of the call)
  bc_fresh 'a3
  bc_fresh '_17
  bc_constraint 'a3 '_17
  bc_step with 'a3 '_17
  bc_step                       -- _13 = copy a.0 (a read through the reserved loan)
  bc_end 'a3                    -- activate the reserved borrow
  bc_clean
  bc_constraint '_17 'static
  bc_step                       -- _r12 = div_assign::<'static, '_17>(move _12, move _13)
  bc_step                       -- match _r12
  pick_goal 2
  · bc_end '_17                 -- Panic
    bc_clean
    bc_run
  bc_step                       -- Ok: _11 = move _r12.0
  bc_step
  bc_end '_17                   -- a recovers its value
  bc_clean
  bc_storage_dead               -- storage_dead(_13)
  bc_storage_dead               -- storage_dead(_12)
  bc_storage_dead               -- storage_dead(_11)
  bc_end '_4                    -- the lifetime of the type of _12
  -- a bitand= a.0: _15 = &two_phase a, activation lifetime 'a4, borrow
  -- lifetime '_19 (the lifetime argument of the call)
  bc_fresh 'a4
  bc_fresh '_19
  bc_constraint 'a4 '_19
  bc_step with 'a4 '_19
  bc_step                       -- _16 = copy a.0 (a read through the reserved loan)
  bc_end 'a4                    -- activate the reserved borrow
  bc_clean
  bc_constraint '_19 'static
  bc_step                       -- _r16 = bitand_assign::<'static, '_19>(move _15, move _16)
  bc_step                       -- match _r16
  pick_goal 2
  · bc_end '_19                 -- Panic
    bc_clean
    bc_run
  bc_step                       -- Ok: _14 = move _r16.0
  bc_step
  bc_end '_19                   -- a recovers its value
  bc_clean
  bc_storage_dead               -- storage_dead(_16)
  bc_storage_dead               -- storage_dead(_15)
  bc_storage_dead               -- storage_dead(_14)
  bc_end '_5                    -- the lifetime of the type of _15
  -- a bitor= a.0: _18 = &two_phase a, activation lifetime 'a5, borrow
  -- lifetime '_21 (the lifetime argument of the call)
  bc_fresh 'a5
  bc_fresh '_21
  bc_constraint 'a5 '_21
  bc_step with 'a5 '_21
  bc_step                       -- _19 = copy a.0 (a read through the reserved loan)
  bc_end 'a5                    -- activate the reserved borrow
  bc_clean
  bc_constraint '_21 'static
  bc_step                       -- _r20 = bitor_assign::<'static, '_21>(move _18, move _19)
  bc_step                       -- match _r20
  pick_goal 2
  · bc_end '_21                 -- Panic
    bc_clean
    bc_run
  bc_step                       -- Ok: _17 = move _r20.0
  bc_step
  bc_end '_21                   -- a recovers its value
  bc_clean
  bc_storage_dead               -- storage_dead(_19)
  bc_storage_dead               -- storage_dead(_18)
  bc_storage_dead               -- storage_dead(_17)
  bc_end '_6                    -- the lifetime of the type of _18
  -- a bitxor= a.0: _21 = &two_phase a, activation lifetime 'a6, borrow
  -- lifetime '_23 (the lifetime argument of the call)
  bc_fresh 'a6
  bc_fresh '_23
  bc_constraint 'a6 '_23
  bc_step with 'a6 '_23
  bc_step                       -- _22 = copy a.0 (a read through the reserved loan)
  bc_end 'a6                    -- activate the reserved borrow
  bc_clean
  bc_constraint '_23 'static
  bc_step                       -- _r24 = bitxor_assign::<'static, '_23>(move _21, move _22)
  bc_step                       -- match _r24
  pick_goal 2
  · bc_end '_23                 -- Panic
    bc_clean
    bc_run
  bc_step                       -- Ok: _20 = move _r24.0
  bc_step
  bc_end '_23                   -- a recovers its value
  bc_clean
  bc_storage_dead               -- storage_dead(_22)
  bc_storage_dead               -- storage_dead(_21)
  bc_storage_dead               -- storage_dead(_20)
  bc_end '_7                    -- the lifetime of the type of _21
  -- a shl= a.0: _24 = &two_phase a, activation lifetime 'a7, borrow
  -- lifetime '_25 (the lifetime argument of the call)
  bc_fresh 'a7
  bc_fresh '_25
  bc_constraint 'a7 '_25
  bc_step with 'a7 '_25
  bc_step                       -- _25 = copy a.0 (a read through the reserved loan)
  bc_end 'a7                    -- activate the reserved borrow
  bc_clean
  bc_constraint '_25 'static
  bc_step                       -- _r28 = shl_assign::<'static, '_25>(move _24, move _25)
  bc_step                       -- match _r28
  pick_goal 2
  · bc_end '_25                 -- Panic
    bc_clean
    bc_run
  bc_step                       -- Ok: _23 = move _r28.0
  bc_step
  bc_end '_25                   -- a recovers its value
  bc_clean
  bc_storage_dead               -- storage_dead(_25)
  bc_storage_dead               -- storage_dead(_24)
  bc_storage_dead               -- storage_dead(_23)
  bc_end '_8                    -- the lifetime of the type of _24
  -- a shr= a.0: _27 = &two_phase a, activation lifetime 'a8, borrow
  -- lifetime '_27 (the lifetime argument of the call)
  bc_fresh 'a8
  bc_fresh '_27
  bc_constraint 'a8 '_27
  bc_step with 'a8 '_27
  bc_step                       -- _28 = copy a.0 (a read through the reserved loan)
  bc_end 'a8                    -- activate the reserved borrow
  bc_clean
  bc_constraint '_27 'static
  bc_step                       -- _r32 = shr_assign::<'static, '_27>(move _27, move _28)
  bc_step                       -- match _r32
  pick_goal 2
  · bc_end '_27                 -- Panic
    bc_clean
    bc_run
  bc_step                       -- Ok: _26 = move _r32.0
  bc_step
  bc_end '_27                   -- a recovers its value
  bc_clean
  bc_storage_dead               -- storage_dead(_28)
  bc_storage_dead               -- storage_dead(_27)
  bc_storage_dead               -- storage_dead(_26)
  bc_end '_9                    -- the lifetime of the type of _27
  bc_step                       -- _0 = ()
  bc_storage_dead          -- storage_dead(a)
  bc_run                        -- @out = Ok(move _0); return

set_option maxHeartbeats 4000000 in
theorem borrowChecks_add_assign' (ext : Externals) :
    ∀ hwf : Fn.add_assign.WellFormed (decls ext), Fn.add_assign.BorrowChecks (decls ext) hwf := by
  bc_function
  -- (*self).0 = move _3 needs self unfolded
  bc_unfold self
  bc_run

set_option maxHeartbeats 4000000 in
theorem borrowChecks_sub_assign' (ext : Externals) :
    ∀ hwf : Fn.sub_assign.WellFormed (decls ext), Fn.sub_assign.BorrowChecks (decls ext) hwf := by
  bc_function
  -- (*self).0 = move _3 needs self unfolded
  bc_unfold self
  bc_run

set_option maxHeartbeats 4000000 in
theorem borrowChecks_mul_assign' (ext : Externals) :
    ∀ hwf : Fn.mul_assign.WellFormed (decls ext), Fn.mul_assign.BorrowChecks (decls ext) hwf := by
  bc_function
  -- (*self).0 = move _3 needs self unfolded
  bc_unfold self
  bc_run

set_option maxHeartbeats 4000000 in
theorem borrowChecks_div_assign' (ext : Externals) :
    ∀ hwf : Fn.div_assign.WellFormed (decls ext), Fn.div_assign.BorrowChecks (decls ext) hwf := by
  bc_function
  -- (*self).0 = move _3 needs self unfolded
  bc_unfold self
  bc_run

set_option maxHeartbeats 4000000 in
theorem borrowChecks_rem_assign' (ext : Externals) :
    ∀ hwf : Fn.rem_assign.WellFormed (decls ext), Fn.rem_assign.BorrowChecks (decls ext) hwf := by
  bc_function
  -- (*self).0 = move _3 needs self unfolded
  bc_unfold self
  bc_run

set_option maxHeartbeats 4000000 in
theorem borrowChecks_bitand_assign' (ext : Externals) :
    ∀ hwf : Fn.bitand_assign.WellFormed (decls ext), Fn.bitand_assign.BorrowChecks (decls ext) hwf := by
  bc_function
  -- (*self).0 = move _3 needs self unfolded
  bc_unfold self
  bc_run

set_option maxHeartbeats 4000000 in
theorem borrowChecks_bitor_assign' (ext : Externals) :
    ∀ hwf : Fn.bitor_assign.WellFormed (decls ext), Fn.bitor_assign.BorrowChecks (decls ext) hwf := by
  bc_function
  -- (*self).0 = move _3 needs self unfolded
  bc_unfold self
  bc_run

set_option maxHeartbeats 4000000 in
theorem borrowChecks_bitxor_assign' (ext : Externals) :
    ∀ hwf : Fn.bitxor_assign.WellFormed (decls ext), Fn.bitxor_assign.BorrowChecks (decls ext) hwf := by
  bc_function
  -- (*self).0 = move _3 needs self unfolded
  bc_unfold self
  bc_run

set_option maxHeartbeats 4000000 in
theorem borrowChecks_shl_assign' (ext : Externals) :
    ∀ hwf : Fn.shl_assign.WellFormed (decls ext), Fn.shl_assign.BorrowChecks (decls ext) hwf := by
  bc_function
  -- (*self).0 = move _3 needs self unfolded
  bc_unfold self
  bc_run

set_option maxHeartbeats 4000000 in
theorem borrowChecks_shr_assign' (ext : Externals) :
    ∀ hwf : Fn.shr_assign.WellFormed (decls ext), Fn.shr_assign.BorrowChecks (decls ext) hwf := by
  bc_function
  -- (*self).0 = move _3 needs self unfolded
  bc_unfold self
  bc_run

theorem borrowChecks' (ext : Externals) (h_wf : ext.WellFormed) (h : ext.BorrowChecks) :
    (decls ext).BorrowChecks := by
  bc_borrow_checks h using wellFormed' ext h_wf, borrowChecks_main' ext, borrowChecks_add_assign' ext, borrowChecks_sub_assign' ext, borrowChecks_mul_assign' ext, borrowChecks_div_assign' ext, borrowChecks_rem_assign' ext, borrowChecks_bitand_assign' ext, borrowChecks_bitor_assign' ext, borrowChecks_bitxor_assign' ext, borrowChecks_shl_assign' ext, borrowChecks_shr_assign' ext

end BorrowCheck.Tests.Borrowck.TwoPhaseBinOps
