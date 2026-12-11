/- The function `move_after_assign_after_uninit` borrow-checks. -/
import BorrowCheck.Tests.Borrowck.BorrowckFieldSensitivityRpass.Crate
import BorrowCheck.BC.Tactics.WellFormed
import BorrowCheck.Tests.Borrowck.BorrowckFieldSensitivityRpass.Proofs.Lemmas

namespace BorrowCheck.Tests.Borrowck.BorrowckFieldSensitivityRpass

open BorrowCheck.BC.Tactics

set_option maxHeartbeats 4000000 in
theorem borrowChecks_move_after_assign_after_uninit' (ext : Externals) :
    ∀ hwf : Fn.move_after_assign_after_uninit.WellFormed (decls ext), Fn.move_after_assign_after_uninit.BorrowChecks (decls ext) hwf := by
  bc_function
  bc_run

end BorrowCheck.Tests.Borrowck.BorrowckFieldSensitivityRpass
