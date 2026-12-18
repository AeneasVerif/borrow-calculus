/- The function `copy_after_assign_after_fu_move` borrow-checks. -/
import BorrowCheck.Tests.Borrowck.BorrowckFieldSensitivityRpass.Crate
import BorrowCheck.BC.Tactics.WellFormed
import BorrowCheck.Tests.Borrowck.BorrowckFieldSensitivityRpass.Proofs.Lemmas

namespace BorrowCheck.Tests.Borrowck.BorrowckFieldSensitivityRpass

open BorrowCheck.BC.Tactics

set_option maxHeartbeats 4000000 in
theorem borrowChecks_copy_after_assign_after_fu_move' (ext : Externals) :
    ∀ hwf : Fn.copy_after_assign_after_fu_move.WellFormed (decls ext), Fn.copy_after_assign_after_fu_move.BorrowChecks (decls ext) hwf := by
  bc_function
  bc_run
  -- x = move _4 overwrites the partially moved x, folded first
  bc_reorg { x : ⊥(A) }
  bc_run
  · -- Ok of `drop(*x.b)`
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
  · -- panic of `drop(*x.b)`
    -- the drop of _y_3.1 ('_d5), promising ⊥(Box<isize>)
    bc_drop_glue
    bc_run
    · -- drop flag `_8` set
      -- the drop of x.1 ('_d10), promising ⊥(Box<isize>)
      bc_drop_glue
      bc_run
    · -- drop flag unset: return
      bc_run
    · -- panic of the drop of _y_3.1: abort
      bc_run

end BorrowCheck.Tests.Borrowck.BorrowckFieldSensitivityRpass
