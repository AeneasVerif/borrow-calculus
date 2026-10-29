import BorrowCheck.Tests.Borrowck.RefcellBorrowComparison12033.Crate
import BorrowCheck.BC.Tactics.WellFormed

namespace BorrowCheck.Tests.Borrowck.RefcellBorrowComparison12033

open BorrowCheck.BC.Tactics

-- the automatic proof grows with the size of the crate
set_option maxHeartbeats 4000000 in
theorem wellFormed' (ext : Externals) (h : ext.WellFormed) : (decls ext).WellFormed := by
  bc_wf h

set_option maxHeartbeats 4000000 in
theorem borrowChecks_main' (ext : Externals) :
    ∀ hwf : Fn.main.WellFormed (decls ext), Fn.main.BorrowChecks (decls ext) hwf := by
  bc_function
  -- _0 = ()
  bc_step
  -- _r0 = new::<'static, i32>(0i32)
  bc_step
  bc_step
  · -- Ok: x = move _r0.0
    bc_step
    -- _7 = &x ('_11)
    bc_fresh '_11
    bc_constraint '_11 'static
    bc_step with '_11 '_11
    -- _r1 = borrow::<'static, '_11, i32>(move _7)
    bc_step
    bc_step
    · -- Ok: _6 = move _r1.0
      bc_step
      -- the call to deref names the lifetime of _6 : Ref<'_11, i32> '_12:
      -- '_11 is fused with '_12
      bc_fresh '_12
      bc_constraint '_12 '_11
      bc_constraint '_11 '_12
      bc_collapse '_11 '_12
      -- _5 = &_6 ('_14), for the call deref::<'static, '_12, '_14, i32>
      bc_fresh '_14
      bc_constraint '_14 '_12
      bc_constraint '_14 'static
      bc_step with '_14 '_14
      -- _r2 = deref::<'static, '_12, '_14, i32>(move _5)
      bc_step
      bc_step
      · -- Ok: _4 = move _r2.0
        bc_step
        -- end of the branch
        bc_step
        -- _3 = copy *_4; _2 = move _3 == 0i32; _c5 = move _2
        bc_step
        bc_step
        bc_step
        bc_end '_14
        -- the drops of _6 name its lifetime '_7: '_12 is fused with '_7
        bc_fresh '_7
        bc_constraint '_7 '_12
        bc_constraint '_12 '_7
        bc_collapse '_12 '_7
        bc_step
        · -- then: end of the (empty) branch, then the drop of _6 ('_d8)
          bc_step
          bc_drop_glue
          bc_step
          · -- Ok
            bc_end '_7
            bc_run
          · -- Panic
            bc_end '_7
            bc_run
        · -- else: the drop of _6 ('_d6)
          bc_drop_glue
          bc_step
          · -- Ok
            bc_end '_7
            bc_run
          · -- Panic
            bc_end '_7
            bc_run
      · -- Panic: the drop of _6 ('_d3)
        bc_end '_14
        -- the drops of _6 name its lifetime '_7: '_12 is fused with '_7
        bc_fresh '_7
        bc_constraint '_7 '_12
        bc_constraint '_12 '_7
        bc_collapse '_12 '_7
        bc_drop_glue
        bc_step
        bc_end '_7
        bc_run
    · -- Panic
      bc_end '_11
      bc_run
  · -- Panic
    bc_run

theorem borrowChecks' (ext : Externals) (h : ext.BorrowChecks) : (decls ext).BorrowChecks := by
  bc_borrow_checks h using borrowChecks_main' ext

end BorrowCheck.Tests.Borrowck.RefcellBorrowComparison12033
