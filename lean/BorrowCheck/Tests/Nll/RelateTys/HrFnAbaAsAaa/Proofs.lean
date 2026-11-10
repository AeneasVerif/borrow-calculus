import BorrowCheck.Tests.Nll.RelateTys.HrFnAbaAsAaa.Crate
import BorrowCheck.BC.Tactics.WellFormed

namespace BorrowCheck.Tests.Nll.RelateTys.HrFnAbaAsAaa

open BorrowCheck.BC.Tactics

-- the proofs grow with the size of the crate
set_option maxHeartbeats 4000000 in
theorem wellFormed' (ext : Externals) (h : ext.WellFormed) : (decls ext).WellFormed := by
  bc_wf h

set_option maxHeartbeats 4000000 in
theorem borrowChecks_make_it' (ext : Externals) :
    ∀ hwf : Fn.make_it.WellFormed (decls ext), Fn.make_it.BorrowChecks (decls ext) hwf := by
  bc_function
  bc_run

set_option maxHeartbeats 4000000 in
theorem borrowChecks_main' (ext : Externals) :
    ∀ hwf : Fn.main.WellFormed (decls ext), Fn.main.BorrowChecks (decls ext) hwf := by
  bc_function
  bc_step                       -- _0 = ()
  bc_step                       -- _r0 = make_it::<'static>()
  bc_step                       -- match _r0
  · bc_step                     -- Ok: a = move _r0.0
    bc_step                     -- end of the branch
    -- `a` holds `for<'a, 'b> fn(&'a u32, &'b u32) -> &'a u32`: reorganized into
    -- its declared type `for<'a> fn(&'a u32, &'a u32) -> &'a u32` (Subtype-FnPtr)
    bc_reorg { a : (for<'x0> fn(&'x0 u32, &'x0 u32) -> Result<&'x0 u32> where 'x0 <= 'static) }
    bc_run
  · bc_run                      -- Panic: @out = Panic; return

theorem borrowChecks' (ext : Externals) (h_wf : ext.WellFormed) (h : ext.BorrowChecks) :
    (decls ext).BorrowChecks := by
  bc_borrow_checks h using wellFormed' ext h_wf, borrowChecks_make_it' ext, borrowChecks_main' ext

end BorrowCheck.Tests.Nll.RelateTys.HrFnAbaAsAaa
