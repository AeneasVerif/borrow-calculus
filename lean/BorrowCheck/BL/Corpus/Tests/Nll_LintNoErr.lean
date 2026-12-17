import BorrowCheck.Tests.Nll.LintNoErr.Proofs
import BorrowCheck.BL.Typing.FragTac.Tactic

namespace BorrowCheck.Tests.Nll.LintNoErr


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
  bcf_step                       -- _g0 = main__PromotedConst::<'static>()
  bcf_step                       -- _11 = copy _g0
  -- x = &*_11 ('_1), a reborrow of the 'static promoted constant
  bcf_fresh '_1
  bcf_constraint '_1 'static
  bcf_step with 'static '_1
  bcf_step                       -- conflict = Repro
  -- _4 = &conflict ('_10, the lifetime argument of the call)
  bcf_fresh '_10
  bcf_step with '_10 '_10
  bcf_constraint '_10 'static
  bcf_step                       -- _r1 = impl_Repro__get::<'static, '_10>(move _4)
  bcf_step                       -- match _r1
  · -- Ok
    bcf_step                     -- prev = move _r1.0
    bcf_step                     -- leave the Ok block
    bcf_storage_dead             -- StorageDead(_4)
    -- _6 = &two_phase conflict: activation lifetime 'b, borrow lifetime '_12
    bcf_fresh 'b
    bcf_fresh '_12
    bcf_constraint 'b '_12
    bcf_step with 'b '_12
    bcf_step                     -- _8 = copy *prev
    bcf_end '_10                 -- last use of prev
    bcf_step                     -- _9 = copy *x
    bcf_end '_1                  -- last use of x
    bcf_end 'b                   -- activate the reserved borrow
    bcf_clean
    bcf_step                     -- _10 = checked_add_i32::<'static>(copy _8, copy _9)
    bcf_step                     -- _c6 = move _10.1
    bcf_step                     -- if _c6
    · -- overflow: StorageDead(_11, _10); panic
      bcf_end '_12
      bcf_clean
      bcf_run
    · bcf_step                   -- end of the branch
      bcf_step                   -- _7 = move _10.0
      bcf_storage_dead           -- StorageDead(_9)
      bcf_storage_dead           -- StorageDead(_8)
      bcf_constraint '_12 'static
      bcf_step                   -- _r11 = insert::<'static, '_12>(move _6, move _7)
      bcf_end '_12
      bcf_clean
      bcf_step                   -- match _r11
      · -- Ok: StorageDead(_7, _6, _5, prev, conflict, x, _11, _10); @out = Ok(move _0)
        bcf_run
      · -- Panic: StorageDead(_11, _10); @out = Panic
        bcf_run
  · -- Panic: StorageDead(_11, _10); @out = Panic
    bcf_end '_10 '_1
    bcf_clean
    bcf_run

set_option maxHeartbeats 4000000 in
theorem frag_borrowChecks_impl_Repro__get' (ext : Externals) :
    ∀ hwf : Fn.impl_Repro__get.WellFormed (decls ext), Fn.impl_Repro__get.BorrowChecksF (decls ext) hwf := by
  bcf_function
  bcf_step                       -- _g0 = impl_Repro__get__PromotedConst::<'static>()
  bcf_step                       -- _3 = copy _g0
  -- _2 = &*_3, _0 = &*_2: reborrows of the 'static promoted constant, for the
  -- signature lifetime '_s0 of the output
  bcf_step with 'static '_s0
  bcf_step with '_s0 '_s0
  bcf_run                        -- StorageDead(_2, _3, self); @out = Ok(move _0)

set_option maxHeartbeats 4000000 in
theorem frag_borrowChecks_insert' (ext : Externals) :
    ∀ hwf : Fn.insert.WellFormed (decls ext), Fn.insert.BorrowChecksF (decls ext) hwf := by
  bcf_function
  bcf_run

end BorrowCheck.Tests.Nll.LintNoErr
