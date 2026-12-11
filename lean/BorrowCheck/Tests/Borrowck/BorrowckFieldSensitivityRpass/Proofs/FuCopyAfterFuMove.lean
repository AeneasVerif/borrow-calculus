/- The function `fu_copy_after_fu_move` borrow-checks. -/
import BorrowCheck.Tests.Borrowck.BorrowckFieldSensitivityRpass.Crate
import BorrowCheck.BC.Tactics.WellFormed
import BorrowCheck.Tests.Borrowck.BorrowckFieldSensitivityRpass.Proofs.Lemmas

namespace BorrowCheck.Tests.Borrowck.BorrowckFieldSensitivityRpass

open BorrowCheck.BC.Tactics

set_option maxHeartbeats 4000000 in
theorem borrowChecks_fu_copy_after_fu_move' (ext : Externals) :
    ∀ hwf : Fn.fu_copy_after_fu_move.WellFormed (decls ext), Fn.fu_copy_after_fu_move.BorrowChecks (decls ext) hwf := by
  bc_function
  bc_run
  -- the drop of _z_4.1 ('_d3), promising ⊥(Box<isize>)
  bc_drop_glue
  bc_run
  · -- Ok of the drop of _z_4.1
    -- the drop of _y_3.1 ('_d8), promising ⊥(Box<isize>)
    bc_drop_glue
    bc_run
  · -- panic of the drop of _z_4.1
    -- the drop of _y_3.1 ('_d5), promising ⊥(Box<isize>)
    bc_drop_glue
    bc_run

end BorrowCheck.Tests.Borrowck.BorrowckFieldSensitivityRpass
