import BorrowCheck.Tests.Nll.Issue572801.Proofs
import BorrowCheck.BL.Typing.FragTac.Tactic

namespace BorrowCheck.Tests.Nll.Issue572801


open BorrowCheck.BC.Tactics.Frag

-- the proofs grow with the size of the crate
set_option maxHeartbeats 4000000 in
set_option maxHeartbeats 4000000 in
theorem frag_borrowChecks_foo' (ext : Externals) :
    ∀ hwf : Fn.foo.WellFormed (decls ext), Fn.foo.BorrowChecksF (decls ext) hwf := by
  bcf_function
  -- _0 = (); a = 22
  bcf_step
  bcf_step
  -- _2 = &a, with loan and borrow lifetime '_1
  bcf_fresh '_1
  bcf_step with '_1 '_1
  -- _c0 = copy *_2
  bcf_step
  -- end '_1 before the switch (the storage of `a` ends in both branches)
  bcf_end '_1
  bcf_clean
  -- switch _c0
  bcf_step
  · -- 22: storage_dead of a and _2 (which makes '_1 live again)
    bcf_run
  · -- _: storage_dead of a and _2 (which makes '_1 live again)
    bcf_run

set_option maxHeartbeats 4000000 in
theorem frag_borrowChecks_main' (ext : Externals) :
    ∀ hwf : Fn.main.WellFormed (decls ext), Fn.main.BorrowChecksF (decls ext) hwf := by
  bcf_function
  bcf_run

end BorrowCheck.Tests.Nll.Issue572801
