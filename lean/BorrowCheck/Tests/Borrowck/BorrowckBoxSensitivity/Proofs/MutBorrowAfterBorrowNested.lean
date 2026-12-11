/- The function `mut_borrow_after_borrow_nested` borrow-checks. -/
import BorrowCheck.Tests.Borrowck.BorrowckBoxSensitivity.Crate
import BorrowCheck.BC.Tactics.WellFormed

namespace BorrowCheck.Tests.Borrowck.BorrowckBoxSensitivity

open BorrowCheck.BC.Tactics
open Lean Meta Elab Tactic BorrowCheck.BC

set_option maxHeartbeats 4000000 in
theorem borrowChecks_mut_borrow_after_borrow_nested' (ext : Externals) :
    ∀ hwf : Fn.mut_borrow_after_borrow_nested.WellFormed (decls ext), Fn.mut_borrow_after_borrow_nested.BorrowChecks (decls ext) hwf := by
  bc_function
  bc_run
  -- _x_6 = &(*(*a).0).0 ('_1)
  bc_fresh '_1
  bc_step with '_1 '_1
  -- _y_7 = &mut (*a).1 ('_3)
  bc_fresh '_3
  bc_step with '_3 '_3
  bc_end '_3
  bc_clean
  -- _9 = &*_x_6 ('_6, the lifetime argument of the call)
  bc_fresh '_6
  bc_constraint '_6 '_1
  bc_step with '_1 '_6
  bc_constraint '_6 'static
  bc_step
  bc_step
  · -- Ok
    bc_end '_6 '_1
    bc_clean
    bc_run
    -- drop of a
    bc_drop_glue
    bc_step
    · -- Ok
      bc_run
    · -- Panic
      bc_end '_1 '_3 '_4
      bc_run
  · -- Panic: drop of a
    bc_end '_6 '_1
    bc_clean
    bc_drop_glue
    bc_step
    -- Ok (Panic aborts)
    bc_run

end BorrowCheck.Tests.Borrowck.BorrowckBoxSensitivity
