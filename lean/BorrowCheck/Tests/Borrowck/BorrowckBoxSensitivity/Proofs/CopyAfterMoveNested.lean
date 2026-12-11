/- The function `copy_after_move_nested` borrow-checks. -/
import BorrowCheck.Tests.Borrowck.BorrowckBoxSensitivity.Crate
import BorrowCheck.BC.Tactics.WellFormed

namespace BorrowCheck.Tests.Borrowck.BorrowckBoxSensitivity

open BorrowCheck.BC.Tactics
open Lean Meta Elab Tactic BorrowCheck.BC

set_option maxHeartbeats 4000000 in
theorem borrowChecks_copy_after_move_nested' (ext : Externals) :
    ∀ hwf : Fn.copy_after_move_nested.WellFormed (decls ext), Fn.copy_after_move_nested.BorrowChecks (decls ext) hwf := by
  bc_function
  bc_run
  -- drop of _x_6
  bc_drop_glue
  bc_step
  · -- Ok
    bc_run
    -- free the box (*a).0 through '_5, then the box a through '_1
    bc_fresh '_5
    bc_drop '_5
    bc_step
    bc_end '_5
    bc_clean
    bc_fresh '_1
    bc_drop '_1
    bc_step
    bc_end '_1
    bc_clean
    bc_run
  · -- Panic
    -- free the box (*a).0 through '_8, then the box a through '_7
    bc_fresh '_8
    bc_drop '_8
    bc_step
    bc_end '_8
    bc_clean
    bc_fresh '_7
    bc_drop '_7
    bc_step
    bc_end '_7
    bc_clean
    bc_run

end BorrowCheck.Tests.Borrowck.BorrowckBoxSensitivity
