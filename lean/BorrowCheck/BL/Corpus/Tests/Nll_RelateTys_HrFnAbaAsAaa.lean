import BorrowCheck.Tests.Nll.RelateTys.HrFnAbaAsAaa.Proofs
import BorrowCheck.BL.Typing.FragTac.Tactic

namespace BorrowCheck.Tests.Nll.RelateTys.HrFnAbaAsAaa


open BorrowCheck.BC.Tactics.Frag

-- the proofs grow with the size of the crate
set_option maxHeartbeats 4000000 in
set_option maxHeartbeats 4000000 in
theorem frag_borrowChecks_make_it' (ext : Externals) :
    ∀ hwf : Fn.make_it.WellFormed (decls ext), Fn.make_it.BorrowChecksF (decls ext) hwf := by
  bcf_function
  bcf_run

set_option maxHeartbeats 4000000 in
theorem frag_borrowChecks_main' (ext : Externals) :
    ∀ hwf : Fn.main.WellFormed (decls ext), Fn.main.BorrowChecksF (decls ext) hwf := by
  bcf_function
  bcf_step                       -- _0 = ()
  bcf_step                       -- _r0 = make_it::<'static>()
  bcf_step                       -- match _r0
  · bcf_step                     -- Ok: a = move _r0.0
    bcf_step                     -- end of the branch
    -- `a` holds `for<'a, 'b> fn(&'a u32, &'b u32) -> &'a u32`: reorganized into
    -- its declared type `for<'a> fn(&'a u32, &'a u32) -> &'a u32` (Subtype-FnPtr)
    bcf_reorg { a : (for<'x0> fn(&'x0 u32, &'x0 u32) -> Result<&'x0 u32> where 'x0 <= 'static) }
    bcf_run
  · bcf_run                      -- Panic: @out = Panic; return

end BorrowCheck.Tests.Nll.RelateTys.HrFnAbaAsAaa
