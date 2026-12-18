/- The function `copy_after_assign_after_uninit` borrow-checks. -/
import BorrowCheck.Tests.Borrowck.BorrowckFieldSensitivityRpass.Crate
import BorrowCheck.BC.Tactics.WellFormed
import BorrowCheck.Tests.Borrowck.BorrowckFieldSensitivityRpass.Proofs.Lemmas

namespace BorrowCheck.Tests.Borrowck.BorrowckFieldSensitivityRpass

open BorrowCheck.BC.Tactics

set_option maxHeartbeats 4000000 in
theorem borrowChecks_copy_after_assign_after_uninit' (ext : Externals) :
    ∀ hwf : Fn.copy_after_assign_after_uninit.WellFormed (decls ext), Fn.copy_after_assign_after_uninit.BorrowChecks (decls ext) hwf := by
  bc_function
  bc_run
  · -- Ok of `drop(x.a)`
    -- the drop of x.1 ('_d12), promising ⊥(Box<isize>)
    bc_drop_glue
    bc_run
  · -- panic of `drop(x.a)`: _c4 = copy _6; if _c4
    bc_run
    · -- drop flag set
      -- the drop of x.1 ('_d6), promising ⊥(Box<isize>)
      bc_drop_glue
      bc_run
    · -- drop flag unset: return
      bc_run

end BorrowCheck.Tests.Borrowck.BorrowckFieldSensitivityRpass
