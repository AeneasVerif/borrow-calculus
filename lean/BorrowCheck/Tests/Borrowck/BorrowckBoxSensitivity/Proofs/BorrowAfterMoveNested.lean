/- The function `borrow_after_move_nested` borrow-checks. -/
import BorrowCheck.Tests.Borrowck.BorrowckBoxSensitivity.Crate
import BorrowCheck.BC.Tactics.WellFormed

namespace BorrowCheck.Tests.Borrowck.BorrowckBoxSensitivity

open BorrowCheck.BC.Tactics
open Lean Meta Elab Tactic BorrowCheck.BC

set_option maxHeartbeats 4000000 in
theorem borrowChecks_borrow_after_move_nested' (ext : Externals) :
    ∀ hwf : Fn.borrow_after_move_nested.WellFormed (decls ext), Fn.borrow_after_move_nested.BorrowChecks (decls ext) hwf := by
  bc_function
  bc_run
  -- _y_7 = &(*a).1 ('_1)
  bc_fresh '_1
  bc_step with '_1 '_1
  bc_end '_1
  bc_clean
  bc_run
  -- drop of _x_6
  bc_drop_glue
  bc_step
  · -- Ok
    bc_run
    -- free the box (*a).0 through '_7, then the box a through '_3
    bc_fresh '_7
    bc_drop '_7
    bc_step
    bc_end '_7
    bc_clean
    bc_fresh '_3
    bc_drop '_3
    bc_step
    bc_end '_3
    bc_clean
    bc_run
  · -- Panic
    -- free the box (*a).0 through '_10, then the box a through '_9
    bc_fresh '_10
    bc_drop '_10
    bc_step
    bc_end '_10
    bc_clean
    bc_fresh '_9
    bc_drop '_9
    bc_step
    bc_end '_9
    bc_clean
    bc_run

end BorrowCheck.Tests.Borrowck.BorrowckBoxSensitivity
