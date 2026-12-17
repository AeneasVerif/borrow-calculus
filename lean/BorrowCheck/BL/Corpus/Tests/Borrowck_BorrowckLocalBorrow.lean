import BorrowCheck.Tests.Borrowck.BorrowckLocalBorrow.Proofs
import BorrowCheck.BL.Typing.FragTac.Tactic

namespace BorrowCheck.Tests.Borrowck.BorrowckLocalBorrow


open BorrowCheck.BC.Tactics.Frag

-- the proofs grow with the size of the crate
set_option maxHeartbeats 4000000 in
set_option maxHeartbeats 4000000 in
theorem frag_borrowChecks_main' (ext : Externals) :
    ∀ hwf : Fn.main.WellFormed (decls ext), Fn.main.BorrowChecksF (decls ext) hwf := by
  bcf_function
  bcf_step                       -- _0 = ()
  bcf_step                       -- x = 2
  bcf_fresh '_1
  bcf_step with '_1 '_1          -- y = &x
  bcf_storage_dead               -- storage_dead(y)
  bcf_end '_1                    -- the loan of x ends
  bcf_clean
  bcf_storage_dead               -- storage_dead(x)
  bcf_run                        -- @out = Result::<()>::Panic; return

end BorrowCheck.Tests.Borrowck.BorrowckLocalBorrow
