/- The function `move_after_move` borrow-checks. -/
import BorrowCheck.Tests.Borrowck.BorrowckBoxSensitivity.Crate
import BorrowCheck.BC.Tactics.WellFormed

namespace BorrowCheck.Tests.Borrowck.BorrowckBoxSensitivity

open BorrowCheck.BC.Tactics
open Lean Meta Elab Tactic BorrowCheck.BC

set_option maxHeartbeats 4000000 in
theorem borrowChecks_move_after_move' (ext : Externals) :
    ∀ hwf : Fn.move_after_move.WellFormed (decls ext), Fn.move_after_move.BorrowChecks (decls ext) hwf := by
  bc_function
  bc_run
  -- drop of _y_6
  bc_drop_glue
  bc_step
  · -- Ok: drop of _x_5
    bc_run
    bc_drop_glue
    bc_step
    · -- Ok: free the box a through _7 ('_1)
      bc_run
      bc_fresh '_1
      bc_drop '_1
      bc_step
      bc_end '_1
      bc_clean
      bc_run
    · -- Panic: free the box a through _9 ('_3)
      bc_fresh '_3
      bc_drop '_3
      bc_step
      bc_end '_3
      bc_clean
      bc_run
  · -- Panic: drop of _x_5
    bc_drop_glue
    bc_step
    · -- Ok: free the box a through _9 ('_3)
      bc_fresh '_3
      bc_drop '_3
      bc_step
      bc_end '_3
      bc_clean
      bc_run
    · -- Panic: abort
      bc_run

end BorrowCheck.Tests.Borrowck.BorrowckBoxSensitivity
