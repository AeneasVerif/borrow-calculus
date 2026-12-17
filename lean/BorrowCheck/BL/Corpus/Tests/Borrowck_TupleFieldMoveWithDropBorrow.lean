import BorrowCheck.Tests.Borrowck.TupleFieldMoveWithDropBorrow.Proofs
import BorrowCheck.BL.Typing.FragTac.Tactic

namespace BorrowCheck.Tests.Borrowck.TupleFieldMoveWithDropBorrow


open BorrowCheck.BC.Tactics.Frag
open BorrowCheck.BC.Tactics (killSetB killSet_eq_killSetB)

-- names of Rust items joined with `__`
set_option linter.style.nameCheck false

-- the proofs grow with the size of the crate
set_option maxHeartbeats 4000000 in
set_option maxHeartbeats 4000000 in
theorem frag_borrowChecks_consume' (ext : Externals) :
    ∀ hwf : Fn.consume.WellFormed (decls ext), Fn.consume.BorrowChecksF (decls ext) hwf := by
  bcf_function
  -- _2 = &mut *x.0 ('x)
  bcf_fresh 'x
  bcf_step with 'x 'x
  -- _0 = &mut *_2 ('y)
  bcf_fresh 'y
  bcf_step with 'y 'y
  -- the storage of _2 ends while _0 reborrows *_2: 'y ≤ 'x makes the borrow
  -- _2 forgettable
  bcf_constraint 'y 'x
  bcf_storage_dead               -- storage_dead(_2)
  bcf_end '_4                    -- the lifetime of the type of _2
  -- the drop of x.1: _d2 = &mut x.1 ('_d2), promising ⊥(WithDrop)
  bcf_drop_glue                  -- _r3 = drop_glue::<'static, '_d2, WithDrop>(move _d2)
  bcf_step                       -- match _r3
  · -- Ok: the output reborrows *x.0 for '_s0: 'x and 'y are fused with '_s0
    bcf_constraint '_s0 'y
    bcf_constraint 'y '_s0
    bcf_collapse 'y '_s0
    bcf_constraint '_s0 'x
    bcf_constraint 'x '_s0
    bcf_collapse 'x '_s0
    bcf_run
  · -- Panic: the reborrows end
    bcf_end 'y
    bcf_clean
    bcf_end 'x
    bcf_clean
    bcf_run

set_option maxHeartbeats 4000000 in
theorem frag_borrowChecks_main' (ext : Externals) :
    ∀ hwf : Fn.main.WellFormed (decls ext), Fn.main.BorrowChecksF (decls ext) hwf := by
  bcf_function
  bcf_run

set_option maxHeartbeats 4000000 in
theorem frag_borrowChecks_impl_Drop_for_WithDrop__drop' (ext : Externals) :
    ∀ hwf : Fn.impl_Drop_for_WithDrop__drop.WellFormed (decls ext), Fn.impl_Drop_for_WithDrop__drop.BorrowChecksF (decls ext) hwf := by
  bcf_function
  bcf_run

end BorrowCheck.Tests.Borrowck.TupleFieldMoveWithDropBorrow
