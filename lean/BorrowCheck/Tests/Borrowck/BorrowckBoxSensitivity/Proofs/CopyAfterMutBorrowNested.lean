/- The function `copy_after_mut_borrow_nested` borrow-checks. -/
import BorrowCheck.Tests.Borrowck.BorrowckBoxSensitivity.Crate
import BorrowCheck.BC.Tactics.WellFormed

namespace BorrowCheck.Tests.Borrowck.BorrowckBoxSensitivity

open BorrowCheck.BC.Tactics
open Lean Meta Elab Tactic BorrowCheck.BC

set_option maxHeartbeats 4000000 in
theorem borrowChecks_copy_after_mut_borrow_nested' (ext : Externals) :
    ∀ hwf : Fn.copy_after_mut_borrow_nested.WellFormed (decls ext), Fn.copy_after_mut_borrow_nested.BorrowChecks (decls ext) hwf := by
  bc_function
  bc_run
  -- _x_6 = &mut (*(*a).0).0 ('_1)
  bc_fresh '_1
  bc_step with '_1 '_1
  bc_run
  -- _9 = &two_phase *_x_6: activation lifetime '_x, borrow lifetime '_4
  bc_fresh '_x
  bc_fresh '_4
  bc_constraint '_x '_4
  bc_constraint '_4 '_1
  bc_step with '_x '_4
  bc_end '_x
  bc_clean
  bc_constraint '_4 'static
  bc_step
  bc_step
  · -- Ok
    bc_end '_4 '_1
    bc_clean
    bc_run
    -- drop of a
    bc_drop_glue
    bc_step
    · -- Ok
      bc_run
    · -- Panic
      bc_end '_1 '_2
      bc_run
  · -- Panic: drop of a
    bc_end '_4 '_1
    bc_clean
    bc_drop_glue
    bc_step
    -- Ok (Panic aborts)
    bc_run

end BorrowCheck.Tests.Borrowck.BorrowckBoxSensitivity
