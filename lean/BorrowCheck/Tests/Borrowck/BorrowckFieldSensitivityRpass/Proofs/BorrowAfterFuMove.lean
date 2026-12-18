/- The function `borrow_after_fu_move` borrow-checks. -/
import BorrowCheck.Tests.Borrowck.BorrowckFieldSensitivityRpass.Crate
import BorrowCheck.BC.Tactics.WellFormed
import BorrowCheck.Tests.Borrowck.BorrowckFieldSensitivityRpass.Proofs.Lemmas

namespace BorrowCheck.Tests.Borrowck.BorrowckFieldSensitivityRpass

open BorrowCheck.BC.Tactics

set_option maxHeartbeats 4000000 in
theorem borrowChecks_borrow_after_fu_move' (ext : Externals) :
    ∀ hwf : Fn.borrow_after_fu_move.WellFormed (decls ext), Fn.borrow_after_fu_move.BorrowChecks (decls ext) hwf := by
  bc_function
  bc_run
  -- p = &x.0 ('_1)
  bc_fresh '_1
  bc_step with '_1 '_1
  bc_run
  · -- Ok of `drop(*p)`, after the end of the storage of p: '_1 ends
    bc_end '_1
    bc_clean
    -- the drop of _y_3.1 ('_d8), promising ⊥(Box<isize>)
    bc_drop_glue
    bc_run
  · -- panic of `drop(*p)`: '_1 ends
    bc_end '_1
    bc_clean
    -- the drop of _y_3.1 ('_d3), promising ⊥(Box<isize>)
    bc_drop_glue
    bc_run

end BorrowCheck.Tests.Borrowck.BorrowckFieldSensitivityRpass
