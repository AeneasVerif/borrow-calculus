import BorrowCheck.Tests.Borrowck.BorrowckBorrowOfMutBasePtrSafe.Proofs
import BorrowCheck.BL.Typing.FragTac.Tactic

namespace BorrowCheck.Tests.Borrowck.BorrowckBorrowOfMutBasePtrSafe


open BorrowCheck.BC.Tactics.Frag
open BorrowCheck.BC.Tactics (killSetB killSet_eq_killSetB)

-- the proofs grow with the size of the crate
set_option maxHeartbeats 4000000 in
set_option maxHeartbeats 4000000 in
theorem frag_borrowChecks_foo' (ext : Externals) :
    ∀ hwf : Fn.foo.WellFormed (decls ext), Fn.foo.BorrowChecksF (decls ext) hwf := by
  bcf_function
  bcf_step                       -- _0 = ()
  bcf_fresh '_5
  bcf_step with '_5 '_5          -- _4 = &*t0
  bcf_fresh '_6
  bcf_constraint '_6 '_5
  bcf_step with '_5 '_6          -- p = &*_4
  bcf_storage_dead               -- StorageDead(_4)
  -- t2 = &t0: shared loan '_8 on t0 (with '_8 ≤ 'a, to reborrow through *t2)
  bcf_fresh '_8
  bcf_constraint '_8 'a
  bcf_step with '_8 '_8          -- t2 = &t0
  -- the next reborrows go through (or into) the shared loan '_8
  bcf_step with '_8 '_8          -- _7 = &**t2
  bcf_step with '_8 '_8          -- q = &*_7
  bcf_storage_dead               -- StorageDead(_7)
  -- Loan from the root `t0` with the projection `[*]`, which `bcf_step` does not try
  bcf_step_by BorrowCheck.BC.EvalRvF.shrBorrowLoan (α := ({ name := "_8" } : BorrowCheck.BC.Lifetime))
    (β := ({ name := "_8" } : BorrowCheck.BC.Lifetime))
    (p := ⟨"t0", []⟩) (P := [.deref])  -- _9 = &*t0
  bcf_step with '_8 '_8          -- r = &*_9
  bcf_storage_dead               -- StorageDead(_9)
  bcf_step                       -- _0 = ()
  bcf_end '_5 '_6 '_8            -- end the body lifetimes
  bcf_clean
  bcf_run                        -- StorageDead(r, q, t2, p, t1, t0)

set_option maxHeartbeats 4000000 in
theorem frag_borrowChecks_main' (ext : Externals) :
    ∀ hwf : Fn.main.WellFormed (decls ext), Fn.main.BorrowChecksF (decls ext) hwf := by
  bcf_function
  bcf_run

end BorrowCheck.Tests.Borrowck.BorrowckBorrowOfMutBasePtrSafe
