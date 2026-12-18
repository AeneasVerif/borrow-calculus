/- The function `mut_borrow_after_mut_borrow` borrow-checks. -/
import BorrowCheck.Tests.Borrowck.BorrowckFieldSensitivityRpass.Crate
import BorrowCheck.BC.Tactics.WellFormed
import BorrowCheck.Tests.Borrowck.BorrowckFieldSensitivityRpass.Proofs.Lemmas

namespace BorrowCheck.Tests.Borrowck.BorrowckFieldSensitivityRpass

open BorrowCheck.BC.Tactics

set_option maxHeartbeats 4000000 in
theorem borrowChecks_mut_borrow_after_mut_borrow' (ext : Externals) :
    ∀ hwf : Fn.mut_borrow_after_mut_borrow.WellFormed (decls ext), Fn.mut_borrow_after_mut_borrow.BorrowChecks (decls ext) hwf := by
  bc_function
  bc_run
  -- p = &mut x.0 ('_1), q = &mut x.1 ('_3)
  bc_fresh '_1
  bc_step with '_1 '_1
  bc_fresh '_3
  bc_step with '_3 '_3
  bc_run
  · -- Ok of `drop(**q)`: '_1 and '_3 end
    bc_end '_1 '_3
    bc_clean
    -- the drop of x.1 ('_d14), promising ⊥(Box<isize>)
    bc_drop_glue
    bc_run
  · -- panic of `drop(**q)`: '_1 and '_3 end
    bc_end '_1 '_3
    bc_clean
    -- the drop of x.1 ('_d8), promising ⊥(Box<isize>)
    bc_drop_glue
    bc_run
  · -- panic of `drop(*p)`: '_1 and '_3 end
    bc_end '_1 '_3
    bc_clean
    -- the drop of x.1 ('_d3), promising ⊥(Box<isize>)
    bc_drop_glue
    bc_run

end BorrowCheck.Tests.Borrowck.BorrowckFieldSensitivityRpass
