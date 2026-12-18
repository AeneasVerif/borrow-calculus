/- The function `borrow_after_assign_after_uninit` borrow-checks. -/
import BorrowCheck.Tests.Borrowck.BorrowckFieldSensitivityRpass.Crate
import BorrowCheck.BC.Tactics.WellFormed
import BorrowCheck.Tests.Borrowck.BorrowckFieldSensitivityRpass.Proofs.Lemmas

namespace BorrowCheck.Tests.Borrowck.BorrowckFieldSensitivityRpass

open BorrowCheck.BC.Tactics

set_option maxHeartbeats 4000000 in
theorem borrowChecks_borrow_after_assign_after_uninit' (ext : Externals) :
    ∀ hwf : Fn.borrow_after_assign_after_uninit.WellFormed (decls ext), Fn.borrow_after_assign_after_uninit.BorrowChecks (decls ext) hwf := by
  bc_function
  bc_run
  -- p = &x.0 ('_1)
  bc_fresh '_1
  bc_step with '_1 '_1
  bc_run
  · -- Ok of `drop(*p)`
    -- '_1 ends
    bc_end '_1
    bc_clean
    -- the drop of x.1 ('_d13), promising ⊥(Box<isize>)
    bc_drop_glue
    bc_run
  · -- panic of `drop(*p)`: _c4 = copy _7; if _c4
    bc_run
    · -- drop flag set
      -- '_1 ends
      bc_end '_1
      bc_clean
      -- the drop of x.1 ('_d6), promising ⊥(Box<isize>)
      bc_drop_glue
      bc_run
    · -- drop flag unset
      -- '_1 ends
      bc_end '_1
      bc_clean
      -- return
      bc_run

end BorrowCheck.Tests.Borrowck.BorrowckFieldSensitivityRpass
