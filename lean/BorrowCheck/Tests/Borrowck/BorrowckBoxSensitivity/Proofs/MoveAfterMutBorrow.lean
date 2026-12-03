/- The function `move_after_mut_borrow` borrow-checks. -/
import BorrowCheck.Tests.Borrowck.BorrowckBoxSensitivity.Crate
import BorrowCheck.BC.Tactics.WellFormed

namespace BorrowCheck.Tests.Borrowck.BorrowckBoxSensitivity

open BorrowCheck.BC.Tactics
open Lean Meta Elab Tactic BorrowCheck.BC

-- a large environment (more than 70 locals): a larger budget
set_option maxHeartbeats 40000000 in
theorem borrowChecks_move_after_mut_borrow' (ext : Externals) :
    ∀ hwf : Fn.move_after_mut_borrow.WellFormed (decls ext), Fn.move_after_mut_borrow.BorrowChecks (decls ext) hwf := by
  bc_function
  bc_run
  -- _x_5 = &mut (*a).0 ('_1)
  bc_fresh '_1
  bc_step with '_1 '_1
  bc_run
  -- _8 = &two_phase *_x_5: activation lifetime '_x, borrow lifetime '_9
  bc_fresh '_x
  bc_fresh '_9
  bc_constraint '_x '_9
  bc_constraint '_9 '_1
  bc_step with '_x '_9
  bc_end '_x
  bc_clean
  bc_constraint '_9 'static
  bc_step
  bc_step
  · -- Ok
    bc_end '_9 '_1
    bc_clean
    bc_run
    -- drop of _y_6
    bc_drop_glue
    bc_step
    · -- Ok: drop of (*a).0
      bc_run
      bc_drop_glue
      bc_step
      · -- Ok: free the box a through _9 ('_4)
        bc_run
        bc_fresh '_4
        bc_drop '_4
        bc_step
        bc_end '_4
        bc_clean
        bc_run
      · -- Panic: free the box a through _11 ('_5)
        bc_fresh '_5
        bc_drop '_5
        bc_step
        bc_end '_5
        bc_clean
        bc_run
    · -- Panic: drop of (*a).0
      bc_drop_glue
      bc_step
      · -- Ok: free the box a through _13 ('_6)
        bc_fresh '_6
        bc_drop '_6
        bc_step
        bc_end '_6
        bc_clean
        bc_run
      · -- Panic: abort
        bc_run
  · -- Panic: drop of _y_6
    bc_end '_9 '_1
    bc_clean
    bc_drop_glue
    bc_step
    · -- Ok: drop of (*a).0
      bc_drop_glue
      bc_step
      · -- Ok: free the box a through _13 ('_6)
        bc_fresh '_6
        bc_drop '_6
        bc_step
        bc_end '_6
        bc_clean
        bc_run
      · -- Panic: abort
        bc_run
    · -- Panic: abort
      bc_run

end BorrowCheck.Tests.Borrowck.BorrowckBoxSensitivity
