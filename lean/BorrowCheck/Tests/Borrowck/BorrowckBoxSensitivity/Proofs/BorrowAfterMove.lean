/- The function `borrow_after_move` borrow-checks. -/
import BorrowCheck.Tests.Borrowck.BorrowckBoxSensitivity.Crate
import BorrowCheck.BC.Tactics.WellFormed

namespace BorrowCheck.Tests.Borrowck.BorrowckBoxSensitivity

open BorrowCheck.BC.Tactics
open Lean Meta Elab Tactic BorrowCheck.BC

set_option maxHeartbeats 4000000 in
theorem borrowChecks_borrow_after_move' (ext : Externals) :
    ∀ hwf : Fn.borrow_after_move.WellFormed (decls ext), Fn.borrow_after_move.BorrowChecks (decls ext) hwf := by
  bc_function
  bc_run
  -- _y_5 = &(*a).1 ('_1)
  bc_fresh '_1
  bc_step with '_1 '_1
  bc_end '_1
  bc_clean
  bc_run
  -- drop of _x_4
  bc_drop_glue
  bc_step
  · -- Ok: free the box a through _6 ('_3)
    bc_run
    bc_fresh '_3
    bc_drop '_3
    bc_step
    bc_end '_3
    bc_clean
    bc_run
  · -- Panic: free the box a through _8 ('_5)
    bc_fresh '_5
    bc_drop '_5
    bc_step
    bc_end '_5
    bc_clean
    bc_run

end BorrowCheck.Tests.Borrowck.BorrowckBoxSensitivity
