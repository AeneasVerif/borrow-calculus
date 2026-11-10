import BorrowCheck.Tests.Nll.Issue51770.Crate
import BorrowCheck.BC.Tactics.WellFormed

namespace BorrowCheck.Tests.Nll.Issue51770

open BorrowCheck.BC.Tactics

-- names of Rust items joined with `__`
set_option linter.style.nameCheck false

-- the proofs grow with the size of the crate
set_option maxHeartbeats 4000000 in
theorem wellFormed' (ext : Externals) (h : ext.WellFormed) : (decls ext).WellFormed := by
  bc_wf h

set_option maxHeartbeats 4000000 in
theorem borrowChecks_impl_Index_for_Test__index' (ext : Externals) :
    ∀ hwf : Fn.impl_Index_for_Test__index.WellFormed (decls ext), Fn.impl_Index_for_Test__index.BorrowChecks (decls ext) hwf := by
  bc_function
  bc_unfold self
  bc_step with '_s0 '_s0        -- _3 = &(*self).0
  bc_step with '_s0 '_s0        -- _0 = &*_3
  bc_run                        -- storage_dead of _3, _index_2, self; @out = Ok(move _0)

theorem borrowChecks' (ext : Externals) (h_wf : ext.WellFormed) (h : ext.BorrowChecks) :
    (decls ext).BorrowChecks := by
  bc_borrow_checks h using wellFormed' ext h_wf, borrowChecks_impl_Index_for_Test__index' ext

end BorrowCheck.Tests.Nll.Issue51770
