/- The function `borrow_after_move` borrow-checks. -/
import BorrowCheck.Tests.Borrowck.BorrowckFieldSensitivityRpass.Crate
import BorrowCheck.BC.Tactics.WellFormed
import BorrowCheck.Tests.Borrowck.BorrowckFieldSensitivityRpass.Proofs.Lemmas

namespace BorrowCheck.Tests.Borrowck.BorrowckFieldSensitivityRpass

open BorrowCheck.BC.Tactics

set_option maxHeartbeats 4000000 in
theorem borrowChecks_borrow_after_move' (ext : Externals) :
    ∀ hwf : Fn.borrow_after_move.WellFormed (decls ext), Fn.borrow_after_move.BorrowChecks (decls ext) hwf := by
  bc_function
  bc_run
  · -- Ok of `drop(x.b)`: p = &x.0 ('_1)
    bc_fresh '_1
    bc_step with '_1 '_1
    bc_run
    · -- Ok of `drop(*p)`, before the end of the storage of x: '_1 ends
      bc_end '_1
      bc_clean
      bc_run
    · -- panic of `drop(*p)`: '_1 ends
      bc_end '_1
      bc_clean
      bc_run
  · -- panic of `drop(x.b)`: return
    bc_run

end BorrowCheck.Tests.Borrowck.BorrowckFieldSensitivityRpass
