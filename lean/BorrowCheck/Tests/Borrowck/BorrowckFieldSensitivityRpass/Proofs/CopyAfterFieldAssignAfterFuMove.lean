/- The function `copy_after_field_assign_after_fu_move` borrow-checks. -/
import BorrowCheck.Tests.Borrowck.BorrowckFieldSensitivityRpass.Crate
import BorrowCheck.BC.Tactics.WellFormed
import BorrowCheck.Tests.Borrowck.BorrowckFieldSensitivityRpass.Proofs.Lemmas

namespace BorrowCheck.Tests.Borrowck.BorrowckFieldSensitivityRpass

open BorrowCheck.BC.Tactics

set_option maxHeartbeats 4000000 in
theorem borrowChecks_copy_after_field_assign_after_fu_move' (ext : Externals) :
    ∀ hwf : Fn.copy_after_field_assign_after_fu_move.WellFormed (decls ext), Fn.copy_after_field_assign_after_fu_move.BorrowChecks (decls ext) hwf := by
  bc_function
  bc_run
  · -- Ok of `drop(*x.b)`
    -- the drop of _y_3.1 ('_d15), promising ⊥(Box<isize>)
    bc_drop_glue
    bc_run
    · -- Ok of the drop of _y_3.1
      -- the drop of x.1 ('_d24), promising ⊥(Box<isize>)
      bc_drop_glue
      bc_run
    · -- panic of the drop of _y_3.1: _c17 = copy _7; if _c17
      bc_run
      · -- drop flag set
        -- the drop of x.1 ('_d19), promising ⊥(Box<isize>)
        bc_drop_glue
        bc_run
      · -- drop flag unset: return
        bc_run
  · -- panic of `drop(*x.b)`
    -- the drop of _y_3.1 ('_d4), promising ⊥(Box<isize>)
    bc_drop_glue
    bc_run
    · -- drop flag `_7` set
      -- the drop of x.1 ('_d9), promising ⊥(Box<isize>)
      bc_drop_glue
      bc_run
    · -- drop flag unset: return
      bc_run
    · -- panic of the drop of _y_3.1: abort
      bc_run

end BorrowCheck.Tests.Borrowck.BorrowckFieldSensitivityRpass
