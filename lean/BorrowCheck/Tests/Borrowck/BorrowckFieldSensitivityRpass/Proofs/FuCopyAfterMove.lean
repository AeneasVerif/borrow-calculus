/- The function `fu_copy_after_move` borrow-checks. -/
import BorrowCheck.Tests.Borrowck.BorrowckFieldSensitivityRpass.Crate
import BorrowCheck.BC.Tactics.WellFormed
import BorrowCheck.Tests.Borrowck.BorrowckFieldSensitivityRpass.Proofs.Lemmas

namespace BorrowCheck.Tests.Borrowck.BorrowckFieldSensitivityRpass

open BorrowCheck.BC.Tactics

set_option maxHeartbeats 4000000 in
theorem borrowChecks_fu_copy_after_move' (ext : Externals) :
    ∀ hwf : Fn.fu_copy_after_move.WellFormed (decls ext), Fn.fu_copy_after_move.BorrowChecks (decls ext) hwf := by
  bc_function
  bc_run
  · -- Ok of `drop(x.b)`
    -- the drop of _y_5.1 ('_d6), promising ⊥(Box<isize>)
    bc_drop_glue
    bc_run
  · -- panic of `drop(x.b)`: return
    bc_run

end BorrowCheck.Tests.Borrowck.BorrowckFieldSensitivityRpass
