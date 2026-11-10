import BorrowCheck.Tests.Nll.ClosureRequirements.RegionLbr1DoesOutliveLbr2BecauseImpliedBound.Crate
import BorrowCheck.BC.Tactics.WellFormed

namespace BorrowCheck.Tests.Nll.ClosureRequirements.RegionLbr1DoesOutliveLbr2BecauseImpliedBound

open BorrowCheck.BC.Tactics

-- the proofs grow with the size of the crate
set_option maxHeartbeats 4000000 in
theorem wellFormed' (ext : Externals) (h : ext.WellFormed) : (decls ext).WellFormed := by
  bc_wf h

set_option maxHeartbeats 4000000 in
theorem borrowChecks_foo' (ext : Externals) :
    ∀ hwf : Fn.foo.WellFormed (decls ext), Fn.foo.BorrowChecks (decls ext) hwf := by
  bc_function
  -- _2 = &**x: reborrow through the shared borrow x : &'a &'b u32
  -- (SharedBorrow-Borrow), directly at the signature lifetime 'a
  bc_step with 'a 'a
  -- _0 = &*_2: reborrow of _2 : &'a u32, again at 'a
  bc_step with 'a 'a
  bc_run                        -- storage_dead of _2 and x; @out = Ok(move _0)

set_option maxHeartbeats 4000000 in
theorem borrowChecks_main' (ext : Externals) :
    ∀ hwf : Fn.main.WellFormed (decls ext), Fn.main.BorrowChecks (decls ext) hwf := by
  bc_function
  bc_run

theorem borrowChecks' (ext : Externals) (h_wf : ext.WellFormed) (h : ext.BorrowChecks) :
    (decls ext).BorrowChecks := by
  bc_borrow_checks h using wellFormed' ext h_wf, borrowChecks_foo' ext, borrowChecks_main' ext

end BorrowCheck.Tests.Nll.ClosureRequirements.RegionLbr1DoesOutliveLbr2BecauseImpliedBound
