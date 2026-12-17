import BorrowCheck.Tests.Nll.AssignWhileToImmutable.Proofs
import BorrowCheck.BL.Typing.FragTac.Tactic

namespace BorrowCheck.Tests.Nll.AssignWhileToImmutable


open BorrowCheck.BC.Tactics.Frag

-- the proofs grow with the size of the crate
set_option maxHeartbeats 4000000 in
set_option maxHeartbeats 4000000 in
theorem frag_borrowChecks_main' (ext : Externals) :
    ∀ hwf : Fn.main.WellFormed (decls ext), Fn.main.BorrowChecksF (decls ext) hwf := by
  bcf_function
  bcf_step                       -- _0 = ()
  bcf_step                       -- _1 = false
  bcf_step                       -- _c0 = move _1
  -- if _c0, joined in the current state
  bcf_join { }
  · bcf_step                     -- then: nothing to do
  · bcf_step                     -- else: nothing to do
  · bcf_run                      -- storage_dead(_1); _0 = (); @out = Ok(move _0)

end BorrowCheck.Tests.Nll.AssignWhileToImmutable
