import BorrowCheck.Tests.Borrowck.TupleFieldMoveWithDropBorrow.Crate
import BorrowCheck.BC.Tactics.WellFormed

namespace BorrowCheck.Tests.Borrowck.TupleFieldMoveWithDropBorrow

open BorrowCheck.BC.Tactics

-- names of Rust items joined with `__`
set_option linter.style.nameCheck false

-- the proofs grow with the size of the crate
set_option maxHeartbeats 4000000 in
theorem wellFormed' (ext : Externals) (h : ext.WellFormed) : (decls ext).WellFormed := by
  bc_wf h

set_option maxHeartbeats 4000000 in
theorem borrowChecks_consume' (ext : Externals) :
    ∀ hwf : Fn.consume.WellFormed (decls ext), Fn.consume.BorrowChecks (decls ext) hwf := by
  bc_function
  -- _2 = &mut *x.0 ('x)
  bc_fresh 'x
  bc_step with 'x 'x
  -- _0 = &mut *_2 ('y)
  bc_fresh 'y
  bc_step with 'y 'y
  -- the storage of _2 ends while _0 reborrows *_2: 'y ≤ 'x makes the borrow
  -- _2 forgettable
  bc_constraint 'y 'x
  bc_storage_dead               -- storage_dead(_2)
  bc_end '_4                    -- the lifetime of the type of _2
  -- the drop of x.1: _d2 = &mut x.1 ('_d2), promising ⊥(WithDrop)
  bc_drop_glue                  -- _r3 = drop_glue::<'static, '_d2, WithDrop>(move _d2)
  bc_step                       -- match _r3
  · -- Ok: the output reborrows *x.0 for '_s0: 'x and 'y are fused with '_s0
    bc_constraint '_s0 'y
    bc_constraint 'y '_s0
    bc_collapse 'y '_s0
    bc_constraint '_s0 'x
    bc_constraint 'x '_s0
    bc_collapse 'x '_s0
    bc_run
  · -- Panic: the reborrows end
    bc_end 'y
    bc_clean
    bc_end 'x
    bc_clean
    bc_run

set_option maxHeartbeats 4000000 in
theorem borrowChecks_main' (ext : Externals) :
    ∀ hwf : Fn.main.WellFormed (decls ext), Fn.main.BorrowChecks (decls ext) hwf := by
  bc_function
  bc_run

set_option maxHeartbeats 4000000 in
theorem borrowChecks_impl_Drop_for_WithDrop__drop' (ext : Externals) :
    ∀ hwf : Fn.impl_Drop_for_WithDrop__drop.WellFormed (decls ext), Fn.impl_Drop_for_WithDrop__drop.BorrowChecks (decls ext) hwf := by
  bc_function
  bc_run

theorem borrowChecks' (ext : Externals) (h_wf : ext.WellFormed) (h : ext.BorrowChecks) :
    (decls ext).BorrowChecks := by
  bc_borrow_checks h using wellFormed' ext h_wf, borrowChecks_consume' ext, borrowChecks_main' ext, borrowChecks_impl_Drop_for_WithDrop__drop' ext

end BorrowCheck.Tests.Borrowck.TupleFieldMoveWithDropBorrow
