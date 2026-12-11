/- The function `fu_move_after_borrow` borrow-checks. -/
import BorrowCheck.Tests.Borrowck.BorrowckFieldSensitivityRpass.Crate
import BorrowCheck.BC.Tactics.WellFormed
import BorrowCheck.Tests.Borrowck.BorrowckFieldSensitivityRpass.Proofs.Lemmas

namespace BorrowCheck.Tests.Borrowck.BorrowckFieldSensitivityRpass

open BorrowCheck.BC.Tactics

set_option maxHeartbeats 4000000 in
theorem borrowChecks_fu_move_after_borrow' (ext : Externals) :
    ∀ hwf : Fn.fu_move_after_borrow.WellFormed (decls ext), Fn.fu_move_after_borrow.BorrowChecks (decls ext) hwf := by
  bc_function
  bc_run
  -- p = &x.0 ('_1)
  bc_fresh '_1
  bc_step with '_1 '_1
  bc_run
  · -- Ok of `drop(*p)`
    -- the drop of _y_4.1 ('_d7), promising ⊥(Box<isize>)
    bc_drop_glue
    bc_run
    · -- Ok of the drop of _y_4.1, before the end of the storage of x: '_1 ends
      bc_end '_1
      bc_clean
      bc_run
    · -- panic of the drop of _y_4.1: '_1 ends
      bc_end '_1
      bc_clean
      bc_run
  · -- panic of `drop(*p)`
    -- the drop of _y_4.1 ('_d3), promising ⊥(Box<isize>)
    bc_drop_glue
    bc_run
    -- '_1 ends
    bc_end '_1
    bc_clean
    bc_run

end BorrowCheck.Tests.Borrowck.BorrowckFieldSensitivityRpass
