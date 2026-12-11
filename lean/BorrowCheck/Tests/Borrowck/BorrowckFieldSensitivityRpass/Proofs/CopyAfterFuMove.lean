/- The function `copy_after_fu_move` borrow-checks. -/
import BorrowCheck.Tests.Borrowck.BorrowckFieldSensitivityRpass.Crate
import BorrowCheck.BC.Tactics.WellFormed
import BorrowCheck.Tests.Borrowck.BorrowckFieldSensitivityRpass.Proofs.Lemmas

namespace BorrowCheck.Tests.Borrowck.BorrowckFieldSensitivityRpass

open BorrowCheck.BC.Tactics

set_option maxHeartbeats 4000000 in
theorem borrowChecks_copy_after_fu_move' (ext : Externals) :
    ∀ hwf : Fn.copy_after_fu_move.WellFormed (decls ext), Fn.copy_after_fu_move.BorrowChecks (decls ext) hwf := by
  bc_function
  bc_run
  · -- Ok of `drop(x.a)`
    -- the drop of y.1 ('_d7), promising ⊥(Box<isize>)
    bc_drop_glue
    bc_run
  · -- panic of `drop(x.a)`
    -- the drop of y.1 ('_d3), promising ⊥(Box<isize>)
    bc_drop_glue
    bc_run

end BorrowCheck.Tests.Borrowck.BorrowckFieldSensitivityRpass
