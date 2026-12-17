import BorrowCheck.Tests.Nll.ClosureRequirements.RegionLbr1DoesOutliveLbr2BecauseImpliedBound.Proofs
import BorrowCheck.BL.Typing.FragTac.Tactic

namespace BorrowCheck.Tests.Nll.ClosureRequirements.RegionLbr1DoesOutliveLbr2BecauseImpliedBound


open BorrowCheck.BC.Tactics.Frag

-- the proofs grow with the size of the crate
set_option maxHeartbeats 4000000 in
set_option maxHeartbeats 4000000 in
theorem frag_borrowChecks_foo' (ext : Externals) :
    ∀ hwf : Fn.foo.WellFormed (decls ext), Fn.foo.BorrowChecksF (decls ext) hwf := by
  bcf_function
  -- _2 = &**x: reborrow through the shared borrow x : &'a &'b u32
  -- (SharedBorrow-Borrow), directly at the signature lifetime 'a
  bcf_step with 'a 'a
  -- _0 = &*_2: reborrow of _2 : &'a u32, again at 'a
  bcf_step with 'a 'a
  bcf_run                        -- storage_dead of _2 and x; @out = Ok(move _0)

set_option maxHeartbeats 4000000 in
theorem frag_borrowChecks_main' (ext : Externals) :
    ∀ hwf : Fn.main.WellFormed (decls ext), Fn.main.BorrowChecksF (decls ext) hwf := by
  bcf_function
  bcf_run

end BorrowCheck.Tests.Nll.ClosureRequirements.RegionLbr1DoesOutliveLbr2BecauseImpliedBound
