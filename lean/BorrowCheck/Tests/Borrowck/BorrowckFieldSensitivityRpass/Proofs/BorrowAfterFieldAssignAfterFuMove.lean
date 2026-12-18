/- The function `borrow_after_field_assign_after_fu_move` borrow-checks. -/
import BorrowCheck.Tests.Borrowck.BorrowckFieldSensitivityRpass.Crate
import BorrowCheck.BC.Tactics.WellFormed
import BorrowCheck.Tests.Borrowck.BorrowckFieldSensitivityRpass.Proofs.Lemmas

namespace BorrowCheck.Tests.Borrowck.BorrowckFieldSensitivityRpass

open BorrowCheck.BC.Tactics

set_option maxHeartbeats 4000000 in
theorem borrowChecks_borrow_after_field_assign_after_fu_move' (ext : Externals) :
    ∀ hwf : Fn.borrow_after_field_assign_after_fu_move.WellFormed (decls ext), Fn.borrow_after_field_assign_after_fu_move.BorrowChecks (decls ext) hwf := by
  bc_function
  bc_run
  -- p = &x.1 ('_1)
  bc_fresh '_1
  bc_step with '_1 '_1
  bc_run
  · -- Ok of `drop(**p)`
    -- '_1 ends
    bc_end '_1
    bc_clean
    -- the drop of _y_3.1 ('_d16), promising ⊥(Box<isize>)
    bc_drop_glue
    bc_run
    · -- Ok of the drop of _y_3.1
      -- the drop of x.1 ('_d25), promising ⊥(Box<isize>)
      bc_drop_glue
      bc_run
    · -- panic of the drop of _y_3.1: _c18 = copy _8; if _c18
      bc_run
      · -- drop flag set
        -- the drop of x.1 ('_d20), promising ⊥(Box<isize>)
        bc_drop_glue
        bc_run
      · -- drop flag unset: return
        bc_run
  · -- panic of `drop(**p)`
    -- '_1 ends
    bc_end '_1
    bc_clean
    -- the drop of _y_3.1 ('_d4), promising ⊥(Box<isize>)
    bc_drop_glue
    bc_run
    · -- drop flag set
      -- the drop of x.1 ('_d9), promising ⊥(Box<isize>)
      bc_drop_glue
      bc_run
    · -- drop flag unset: return
      bc_run
    · -- panic of the drop of _y_3.1: abort
      bc_run

end BorrowCheck.Tests.Borrowck.BorrowckFieldSensitivityRpass
