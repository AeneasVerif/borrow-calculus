import BorrowCheck.Tests.Nll.Issue51770.Proofs
import BorrowCheck.BL.Typing.FragTac.Tactic

namespace BorrowCheck.Tests.Nll.Issue51770


open BorrowCheck.BC.Tactics.Frag
open BorrowCheck.BC.Tactics (killSetB killSet_eq_killSetB)

-- names of Rust items joined with `__`
set_option linter.style.nameCheck false

-- the proofs grow with the size of the crate
set_option maxHeartbeats 4000000 in
set_option maxHeartbeats 4000000 in
theorem frag_borrowChecks_impl_Index_for_Test__index' (ext : Externals) :
    ∀ hwf : Fn.impl_Index_for_Test__index.WellFormed (decls ext), Fn.impl_Index_for_Test__index.BorrowChecksF (decls ext) hwf := by
  bcf_function
  bcf_unfold self
  bcf_step with '_s0 '_s0        -- _3 = &(*self).0
  bcf_step with '_s0 '_s0        -- _0 = &*_3
  bcf_run                        -- storage_dead of _3, _index_2, self; @out = Ok(move _0)

end BorrowCheck.Tests.Nll.Issue51770
