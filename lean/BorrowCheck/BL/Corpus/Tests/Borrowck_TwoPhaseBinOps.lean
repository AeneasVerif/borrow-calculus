import BorrowCheck.Tests.Borrowck.TwoPhaseBinOps.Proofs
import BorrowCheck.BL.Typing.FragTac.Tactic

namespace BorrowCheck.Tests.Borrowck.TwoPhaseBinOps


open BorrowCheck.BC.Tactics.Frag

-- the proofs grow with the size of the crate
set_option maxHeartbeats 4000000 in
set_option maxHeartbeats 4000000 in
theorem frag_borrowChecks_main' (ext : Externals) :
    ∀ hwf : Fn.main.WellFormed (decls ext), Fn.main.BorrowChecksF (decls ext) hwf := by
  bcf_function
  bcf_step                       -- _0 = ()
  bcf_step                       -- a = A(10)
  -- a add= a.0: _3 = &two_phase a, activation lifetime 'a0, borrow
  -- lifetime '_11 (the lifetime argument of the call)
  bcf_fresh 'a0
  bcf_fresh '_11
  bcf_constraint 'a0 '_11
  bcf_step with 'a0 '_11
  bcf_step                       -- _4 = copy a.0 (a read through the reserved loan)
  bcf_end 'a0                    -- activate the reserved borrow
  bcf_clean
  bcf_constraint '_11 'static
  bcf_step                       -- _r0 = add_assign::<'static, '_11>(move _3, move _4)
  bcf_step                       -- match _r0
  pick_goal 2
  · bcf_end '_11                 -- Panic
    bcf_clean
    bcf_run
  bcf_step                       -- Ok: _2 = move _r0.0
  bcf_step
  bcf_end '_11                   -- a recovers its value
  bcf_clean
  bcf_storage_dead               -- storage_dead(_4)
  bcf_storage_dead               -- storage_dead(_3)
  bcf_storage_dead               -- storage_dead(_2)
  bcf_end '_1                    -- the lifetime of the type of _3
  -- a sub= a.0: _6 = &two_phase a, activation lifetime 'a1, borrow
  -- lifetime '_13 (the lifetime argument of the call)
  bcf_fresh 'a1
  bcf_fresh '_13
  bcf_constraint 'a1 '_13
  bcf_step with 'a1 '_13
  bcf_step                       -- _7 = copy a.0 (a read through the reserved loan)
  bcf_end 'a1                    -- activate the reserved borrow
  bcf_clean
  bcf_constraint '_13 'static
  bcf_step                       -- _r4 = sub_assign::<'static, '_13>(move _6, move _7)
  bcf_step                       -- match _r4
  pick_goal 2
  · bcf_end '_13                 -- Panic
    bcf_clean
    bcf_run
  bcf_step                       -- Ok: _5 = move _r4.0
  bcf_step
  bcf_end '_13                   -- a recovers its value
  bcf_clean
  bcf_storage_dead               -- storage_dead(_7)
  bcf_storage_dead               -- storage_dead(_6)
  bcf_storage_dead               -- storage_dead(_5)
  bcf_end '_2                    -- the lifetime of the type of _6
  -- a mul= a.0: _9 = &two_phase a, activation lifetime 'a2, borrow
  -- lifetime '_15 (the lifetime argument of the call)
  bcf_fresh 'a2
  bcf_fresh '_15
  bcf_constraint 'a2 '_15
  bcf_step with 'a2 '_15
  bcf_step                       -- _10 = copy a.0 (a read through the reserved loan)
  bcf_end 'a2                    -- activate the reserved borrow
  bcf_clean
  bcf_constraint '_15 'static
  bcf_step                       -- _r8 = mul_assign::<'static, '_15>(move _9, move _10)
  bcf_step                       -- match _r8
  pick_goal 2
  · bcf_end '_15                 -- Panic
    bcf_clean
    bcf_run
  bcf_step                       -- Ok: _8 = move _r8.0
  bcf_step
  bcf_end '_15                   -- a recovers its value
  bcf_clean
  bcf_storage_dead               -- storage_dead(_10)
  bcf_storage_dead               -- storage_dead(_9)
  bcf_storage_dead               -- storage_dead(_8)
  bcf_end '_3                    -- the lifetime of the type of _9
  -- a div= a.0: _12 = &two_phase a, activation lifetime 'a3, borrow
  -- lifetime '_17 (the lifetime argument of the call)
  bcf_fresh 'a3
  bcf_fresh '_17
  bcf_constraint 'a3 '_17
  bcf_step with 'a3 '_17
  bcf_step                       -- _13 = copy a.0 (a read through the reserved loan)
  bcf_end 'a3                    -- activate the reserved borrow
  bcf_clean
  bcf_constraint '_17 'static
  bcf_step                       -- _r12 = div_assign::<'static, '_17>(move _12, move _13)
  bcf_step                       -- match _r12
  pick_goal 2
  · bcf_end '_17                 -- Panic
    bcf_clean
    bcf_run
  bcf_step                       -- Ok: _11 = move _r12.0
  bcf_step
  bcf_end '_17                   -- a recovers its value
  bcf_clean
  bcf_storage_dead               -- storage_dead(_13)
  bcf_storage_dead               -- storage_dead(_12)
  bcf_storage_dead               -- storage_dead(_11)
  bcf_end '_4                    -- the lifetime of the type of _12
  -- a bitand= a.0: _15 = &two_phase a, activation lifetime 'a4, borrow
  -- lifetime '_19 (the lifetime argument of the call)
  bcf_fresh 'a4
  bcf_fresh '_19
  bcf_constraint 'a4 '_19
  bcf_step with 'a4 '_19
  bcf_step                       -- _16 = copy a.0 (a read through the reserved loan)
  bcf_end 'a4                    -- activate the reserved borrow
  bcf_clean
  bcf_constraint '_19 'static
  bcf_step                       -- _r16 = bitand_assign::<'static, '_19>(move _15, move _16)
  bcf_step                       -- match _r16
  pick_goal 2
  · bcf_end '_19                 -- Panic
    bcf_clean
    bcf_run
  bcf_step                       -- Ok: _14 = move _r16.0
  bcf_step
  bcf_end '_19                   -- a recovers its value
  bcf_clean
  bcf_storage_dead               -- storage_dead(_16)
  bcf_storage_dead               -- storage_dead(_15)
  bcf_storage_dead               -- storage_dead(_14)
  bcf_end '_5                    -- the lifetime of the type of _15
  -- a bitor= a.0: _18 = &two_phase a, activation lifetime 'a5, borrow
  -- lifetime '_21 (the lifetime argument of the call)
  bcf_fresh 'a5
  bcf_fresh '_21
  bcf_constraint 'a5 '_21
  bcf_step with 'a5 '_21
  bcf_step                       -- _19 = copy a.0 (a read through the reserved loan)
  bcf_end 'a5                    -- activate the reserved borrow
  bcf_clean
  bcf_constraint '_21 'static
  bcf_step                       -- _r20 = bitor_assign::<'static, '_21>(move _18, move _19)
  bcf_step                       -- match _r20
  pick_goal 2
  · bcf_end '_21                 -- Panic
    bcf_clean
    bcf_run
  bcf_step                       -- Ok: _17 = move _r20.0
  bcf_step
  bcf_end '_21                   -- a recovers its value
  bcf_clean
  bcf_storage_dead               -- storage_dead(_19)
  bcf_storage_dead               -- storage_dead(_18)
  bcf_storage_dead               -- storage_dead(_17)
  bcf_end '_6                    -- the lifetime of the type of _18
  -- a bitxor= a.0: _21 = &two_phase a, activation lifetime 'a6, borrow
  -- lifetime '_23 (the lifetime argument of the call)
  bcf_fresh 'a6
  bcf_fresh '_23
  bcf_constraint 'a6 '_23
  bcf_step with 'a6 '_23
  bcf_step                       -- _22 = copy a.0 (a read through the reserved loan)
  bcf_end 'a6                    -- activate the reserved borrow
  bcf_clean
  bcf_constraint '_23 'static
  bcf_step                       -- _r24 = bitxor_assign::<'static, '_23>(move _21, move _22)
  bcf_step                       -- match _r24
  pick_goal 2
  · bcf_end '_23                 -- Panic
    bcf_clean
    bcf_run
  bcf_step                       -- Ok: _20 = move _r24.0
  bcf_step
  bcf_end '_23                   -- a recovers its value
  bcf_clean
  bcf_storage_dead               -- storage_dead(_22)
  bcf_storage_dead               -- storage_dead(_21)
  bcf_storage_dead               -- storage_dead(_20)
  bcf_end '_7                    -- the lifetime of the type of _21
  -- a shl= a.0: _24 = &two_phase a, activation lifetime 'a7, borrow
  -- lifetime '_25 (the lifetime argument of the call)
  bcf_fresh 'a7
  bcf_fresh '_25
  bcf_constraint 'a7 '_25
  bcf_step with 'a7 '_25
  bcf_step                       -- _25 = copy a.0 (a read through the reserved loan)
  bcf_end 'a7                    -- activate the reserved borrow
  bcf_clean
  bcf_constraint '_25 'static
  bcf_step                       -- _r28 = shl_assign::<'static, '_25>(move _24, move _25)
  bcf_step                       -- match _r28
  pick_goal 2
  · bcf_end '_25                 -- Panic
    bcf_clean
    bcf_run
  bcf_step                       -- Ok: _23 = move _r28.0
  bcf_step
  bcf_end '_25                   -- a recovers its value
  bcf_clean
  bcf_storage_dead               -- storage_dead(_25)
  bcf_storage_dead               -- storage_dead(_24)
  bcf_storage_dead               -- storage_dead(_23)
  bcf_end '_8                    -- the lifetime of the type of _24
  -- a shr= a.0: _27 = &two_phase a, activation lifetime 'a8, borrow
  -- lifetime '_27 (the lifetime argument of the call)
  bcf_fresh 'a8
  bcf_fresh '_27
  bcf_constraint 'a8 '_27
  bcf_step with 'a8 '_27
  bcf_step                       -- _28 = copy a.0 (a read through the reserved loan)
  bcf_end 'a8                    -- activate the reserved borrow
  bcf_clean
  bcf_constraint '_27 'static
  bcf_step                       -- _r32 = shr_assign::<'static, '_27>(move _27, move _28)
  bcf_step                       -- match _r32
  pick_goal 2
  · bcf_end '_27                 -- Panic
    bcf_clean
    bcf_run
  bcf_step                       -- Ok: _26 = move _r32.0
  bcf_step
  bcf_end '_27                   -- a recovers its value
  bcf_clean
  bcf_storage_dead               -- storage_dead(_28)
  bcf_storage_dead               -- storage_dead(_27)
  bcf_storage_dead               -- storage_dead(_26)
  bcf_end '_9                    -- the lifetime of the type of _27
  bcf_step                       -- _0 = ()
  bcf_storage_dead          -- storage_dead(a)
  bcf_run                        -- @out = Ok(move _0); return

set_option maxHeartbeats 4000000 in
theorem frag_borrowChecks_add_assign' (ext : Externals) :
    ∀ hwf : Fn.add_assign.WellFormed (decls ext), Fn.add_assign.BorrowChecksF (decls ext) hwf := by
  bcf_function
  -- (*self).0 = move _3 needs self unfolded
  bcf_unfold self
  bcf_run

set_option maxHeartbeats 4000000 in
theorem frag_borrowChecks_sub_assign' (ext : Externals) :
    ∀ hwf : Fn.sub_assign.WellFormed (decls ext), Fn.sub_assign.BorrowChecksF (decls ext) hwf := by
  bcf_function
  -- (*self).0 = move _3 needs self unfolded
  bcf_unfold self
  bcf_run

set_option maxHeartbeats 4000000 in
theorem frag_borrowChecks_mul_assign' (ext : Externals) :
    ∀ hwf : Fn.mul_assign.WellFormed (decls ext), Fn.mul_assign.BorrowChecksF (decls ext) hwf := by
  bcf_function
  -- (*self).0 = move _3 needs self unfolded
  bcf_unfold self
  bcf_run

set_option maxHeartbeats 4000000 in
theorem frag_borrowChecks_div_assign' (ext : Externals) :
    ∀ hwf : Fn.div_assign.WellFormed (decls ext), Fn.div_assign.BorrowChecksF (decls ext) hwf := by
  bcf_function
  -- (*self).0 = move _3 needs self unfolded
  bcf_unfold self
  bcf_run

set_option maxHeartbeats 4000000 in
theorem frag_borrowChecks_rem_assign' (ext : Externals) :
    ∀ hwf : Fn.rem_assign.WellFormed (decls ext), Fn.rem_assign.BorrowChecksF (decls ext) hwf := by
  bcf_function
  -- (*self).0 = move _3 needs self unfolded
  bcf_unfold self
  bcf_run

set_option maxHeartbeats 4000000 in
theorem frag_borrowChecks_bitand_assign' (ext : Externals) :
    ∀ hwf : Fn.bitand_assign.WellFormed (decls ext), Fn.bitand_assign.BorrowChecksF (decls ext) hwf := by
  bcf_function
  -- (*self).0 = move _3 needs self unfolded
  bcf_unfold self
  bcf_run

set_option maxHeartbeats 4000000 in
theorem frag_borrowChecks_bitor_assign' (ext : Externals) :
    ∀ hwf : Fn.bitor_assign.WellFormed (decls ext), Fn.bitor_assign.BorrowChecksF (decls ext) hwf := by
  bcf_function
  -- (*self).0 = move _3 needs self unfolded
  bcf_unfold self
  bcf_run

set_option maxHeartbeats 4000000 in
theorem frag_borrowChecks_bitxor_assign' (ext : Externals) :
    ∀ hwf : Fn.bitxor_assign.WellFormed (decls ext), Fn.bitxor_assign.BorrowChecksF (decls ext) hwf := by
  bcf_function
  -- (*self).0 = move _3 needs self unfolded
  bcf_unfold self
  bcf_run

set_option maxHeartbeats 4000000 in
theorem frag_borrowChecks_shl_assign' (ext : Externals) :
    ∀ hwf : Fn.shl_assign.WellFormed (decls ext), Fn.shl_assign.BorrowChecksF (decls ext) hwf := by
  bcf_function
  -- (*self).0 = move _3 needs self unfolded
  bcf_unfold self
  bcf_run

set_option maxHeartbeats 4000000 in
theorem frag_borrowChecks_shr_assign' (ext : Externals) :
    ∀ hwf : Fn.shr_assign.WellFormed (decls ext), Fn.shr_assign.BorrowChecksF (decls ext) hwf := by
  bcf_function
  -- (*self).0 = move _3 needs self unfolded
  bcf_unfold self
  bcf_run

end BorrowCheck.Tests.Borrowck.TwoPhaseBinOps
