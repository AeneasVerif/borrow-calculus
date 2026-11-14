import BorrowCheck.Tests.Borrowck.BorrowckLocalBorrow.Crate
import BorrowCheck.BC.Tactics.WellFormed

namespace BorrowCheck.Tests.Borrowck.BorrowckLocalBorrow

open BorrowCheck.BC.Tactics

-- the proofs grow with the size of the crate
set_option maxHeartbeats 4000000 in
theorem wellFormed' (ext : Externals) (h : ext.WellFormed) : (decls ext).WellFormed := by
  bc_wf h

set_option maxHeartbeats 4000000 in
theorem borrowChecks_main' (ext : Externals) :
    ∀ hwf : Fn.main.WellFormed (decls ext), Fn.main.BorrowChecks (decls ext) hwf := by
  bc_function
  bc_step                       -- _0 = ()
  bc_step                       -- x = 2
  bc_fresh '_1
  bc_step with '_1 '_1          -- y = &x
  bc_storage_dead               -- storage_dead(y)
  bc_end '_1                    -- the loan of x ends
  bc_clean
  bc_storage_dead               -- storage_dead(x)
  bc_run                        -- @out = Result::<()>::Panic; return

theorem borrowChecks' (ext : Externals) (h_wf : ext.WellFormed) (h : ext.BorrowChecks) :
    (decls ext).BorrowChecks := by
  bc_borrow_checks h using wellFormed' ext h_wf, borrowChecks_main' ext

end BorrowCheck.Tests.Borrowck.BorrowckLocalBorrow
