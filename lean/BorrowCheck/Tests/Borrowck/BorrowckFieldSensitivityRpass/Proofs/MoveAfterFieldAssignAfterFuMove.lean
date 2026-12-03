/- The function `move_after_field_assign_after_fu_move` borrow-checks. -/
import BorrowCheck.Tests.Borrowck.BorrowckFieldSensitivityRpass.Crate
import BorrowCheck.BC.Tactics.WellFormed
import BorrowCheck.Tests.Borrowck.BorrowckFieldSensitivityRpass.Proofs.Lemmas

namespace BorrowCheck.Tests.Borrowck.BorrowckFieldSensitivityRpass

open BorrowCheck.BC.Tactics

set_option maxHeartbeats 4000000 in
theorem borrowChecks_move_after_field_assign_after_fu_move' (ext : Externals) :
    ∀ hwf : Fn.move_after_field_assign_after_fu_move.WellFormed (decls ext), Fn.move_after_field_assign_after_fu_move.BorrowChecks (decls ext) hwf := by
  bc_function
  bc_run
  · -- Ok of `drop(x.b)`
    -- the drop of _y_3.1 ('_d8), promising ⊥(Box<isize>)
    bc_drop_glue
    bc_run
  · -- panic of `drop(x.b)`
    -- the drop of _y_3.1 ('_d4), promising ⊥(Box<isize>)
    bc_drop_glue
    bc_run

end BorrowCheck.Tests.Borrowck.BorrowckFieldSensitivityRpass
