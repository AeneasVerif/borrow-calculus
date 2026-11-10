import BorrowCheck.Tests.Nll.Issue572801.Crate
import BorrowCheck.BC.Tactics.WellFormed

namespace BorrowCheck.Tests.Nll.Issue572801

open BorrowCheck.BC.Tactics

-- the proofs grow with the size of the crate
set_option maxHeartbeats 4000000 in
theorem wellFormed' (ext : Externals) (h : ext.WellFormed) : (decls ext).WellFormed := by
  bc_wf h

set_option maxHeartbeats 4000000 in
theorem borrowChecks_foo' (ext : Externals) :
    ∀ hwf : Fn.foo.WellFormed (decls ext), Fn.foo.BorrowChecks (decls ext) hwf := by
  bc_function
  -- _0 = (); a = 22
  bc_step
  bc_step
  -- _2 = &a, with loan and borrow lifetime '_1
  bc_fresh '_1
  bc_step with '_1 '_1
  -- _c0 = copy *_2
  bc_step
  -- end '_1 before the switch (the storage of `a` ends in both branches)
  bc_end '_1
  bc_clean
  -- switch _c0
  bc_step
  · -- 22: storage_dead of a and _2 (which makes '_1 live again)
    bc_run
  · -- _: storage_dead of a and _2 (which makes '_1 live again)
    bc_run

set_option maxHeartbeats 4000000 in
theorem borrowChecks_main' (ext : Externals) :
    ∀ hwf : Fn.main.WellFormed (decls ext), Fn.main.BorrowChecks (decls ext) hwf := by
  bc_function
  bc_run

theorem borrowChecks' (ext : Externals) (h_wf : ext.WellFormed) (h : ext.BorrowChecks) :
    (decls ext).BorrowChecks := by
  bc_borrow_checks h using wellFormed' ext h_wf, borrowChecks_foo' ext, borrowChecks_main' ext

end BorrowCheck.Tests.Nll.Issue572801
