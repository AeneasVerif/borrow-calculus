import BorrowCheck.Tests.Borrowck.BorrowckBorrowOfMutBasePtrSafe.Crate
import BorrowCheck.BC.Tactics.WellFormed

namespace BorrowCheck.Tests.Borrowck.BorrowckBorrowOfMutBasePtrSafe

open BorrowCheck.BC.Tactics

-- the proofs grow with the size of the crate
set_option maxHeartbeats 4000000 in
theorem wellFormed' (ext : Externals) (h : ext.WellFormed) : (decls ext).WellFormed := by
  bc_wf h

set_option maxHeartbeats 4000000 in
theorem borrowChecks_foo' (ext : Externals) :
    ∀ hwf : Fn.foo.WellFormed (decls ext), Fn.foo.BorrowChecks (decls ext) hwf := by
  bc_function
  bc_step                       -- _0 = ()
  bc_fresh '_5
  bc_step with '_5 '_5          -- _4 = &*t0
  bc_fresh '_6
  bc_constraint '_6 '_5
  bc_step with '_5 '_6          -- p = &*_4
  bc_storage_dead               -- StorageDead(_4)
  -- t2 = &t0: shared loan '_8 on t0 (with '_8 ≤ 'a, to reborrow through *t2)
  bc_fresh '_8
  bc_constraint '_8 'a
  bc_step with '_8 '_8          -- t2 = &t0
  -- the next reborrows go through (or into) the shared loan '_8
  bc_step with '_8 '_8          -- _7 = &**t2
  bc_step with '_8 '_8          -- q = &*_7
  bc_storage_dead               -- StorageDead(_7)
  bc_step with '_8 '_8          -- _9 = &*t0
  bc_step with '_8 '_8          -- r = &*_9
  bc_storage_dead               -- StorageDead(_9)
  bc_step                       -- _0 = ()
  bc_end '_5 '_6 '_8            -- end the body lifetimes
  bc_clean
  bc_run                        -- StorageDead(r, q, t2, p, t1, t0)

set_option maxHeartbeats 4000000 in
theorem borrowChecks_main' (ext : Externals) :
    ∀ hwf : Fn.main.WellFormed (decls ext), Fn.main.BorrowChecks (decls ext) hwf := by
  bc_function
  bc_run

theorem borrowChecks' (ext : Externals) (h_wf : ext.WellFormed) (h : ext.BorrowChecks) :
    (decls ext).BorrowChecks := by
  bc_borrow_checks h using wellFormed' ext h_wf, borrowChecks_foo' ext, borrowChecks_main' ext

end BorrowCheck.Tests.Borrowck.BorrowckBorrowOfMutBasePtrSafe
