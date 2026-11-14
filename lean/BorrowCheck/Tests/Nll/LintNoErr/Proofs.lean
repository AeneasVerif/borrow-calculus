import BorrowCheck.Tests.Nll.LintNoErr.Crate
import BorrowCheck.BC.Tactics.WellFormed

namespace BorrowCheck.Tests.Nll.LintNoErr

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
  bc_step                       -- _g0 = main__PromotedConst::<'static>()
  bc_step                       -- _11 = copy _g0
  -- x = &*_11 ('_1), a reborrow of the 'static promoted constant
  bc_fresh '_1
  bc_constraint '_1 'static
  bc_step with 'static '_1
  bc_step                       -- conflict = Repro
  -- _4 = &conflict ('_10, the lifetime argument of the call)
  bc_fresh '_10
  bc_step with '_10 '_10
  bc_constraint '_10 'static
  bc_step                       -- _r1 = impl_Repro__get::<'static, '_10>(move _4)
  bc_step                       -- match _r1
  · -- Ok
    bc_step                     -- prev = move _r1.0
    bc_step                     -- leave the Ok block
    bc_storage_dead             -- StorageDead(_4)
    -- _6 = &two_phase conflict: activation lifetime 'b, borrow lifetime '_12
    bc_fresh 'b
    bc_fresh '_12
    bc_constraint 'b '_12
    bc_step with 'b '_12
    bc_step                     -- _8 = copy *prev
    bc_end '_10                 -- last use of prev
    bc_step                     -- _9 = copy *x
    bc_end '_1                  -- last use of x
    bc_end 'b                   -- activate the reserved borrow
    bc_clean
    bc_step                     -- _10 = checked_add_i32::<'static>(copy _8, copy _9)
    bc_step                     -- _c6 = move _10.1
    bc_step                     -- if _c6
    · -- overflow: StorageDead(_11, _10); panic
      bc_end '_12
      bc_clean
      bc_run
    · bc_step                   -- end of the branch
      bc_step                   -- _7 = move _10.0
      bc_storage_dead           -- StorageDead(_9)
      bc_storage_dead           -- StorageDead(_8)
      bc_constraint '_12 'static
      bc_step                   -- _r11 = insert::<'static, '_12>(move _6, move _7)
      bc_end '_12
      bc_clean
      bc_step                   -- match _r11
      · -- Ok: StorageDead(_7, _6, _5, prev, conflict, x, _11, _10); @out = Ok(move _0)
        bc_run
      · -- Panic: StorageDead(_11, _10); @out = Panic
        bc_run
  · -- Panic: StorageDead(_11, _10); @out = Panic
    bc_end '_10 '_1
    bc_clean
    bc_run

set_option maxHeartbeats 4000000 in
theorem borrowChecks_impl_Repro__get' (ext : Externals) :
    ∀ hwf : Fn.impl_Repro__get.WellFormed (decls ext), Fn.impl_Repro__get.BorrowChecks (decls ext) hwf := by
  bc_function
  bc_step                       -- _g0 = impl_Repro__get__PromotedConst::<'static>()
  bc_step                       -- _3 = copy _g0
  -- _2 = &*_3, _0 = &*_2: reborrows of the 'static promoted constant, for the
  -- signature lifetime '_s0 of the output
  bc_step with 'static '_s0
  bc_step with '_s0 '_s0
  bc_run                        -- StorageDead(_2, _3, self); @out = Ok(move _0)

set_option maxHeartbeats 4000000 in
theorem borrowChecks_insert' (ext : Externals) :
    ∀ hwf : Fn.insert.WellFormed (decls ext), Fn.insert.BorrowChecks (decls ext) hwf := by
  bc_function
  bc_run

theorem borrowChecks' (ext : Externals) (h_wf : ext.WellFormed) (h : ext.BorrowChecks) :
    (decls ext).BorrowChecks := by
  bc_borrow_checks h using wellFormed' ext h_wf, borrowChecks_main' ext, borrowChecks_impl_Repro__get' ext, borrowChecks_insert' ext

end BorrowCheck.Tests.Nll.LintNoErr
