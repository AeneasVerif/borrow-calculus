import BorrowCheck.Tests.Nll.SelfAssignRefMut.Proofs
import BorrowCheck.BL.Typing.FragTac.Tactic

namespace BorrowCheck.Tests.Nll.SelfAssignRefMut


open BorrowCheck.BC.Tactics.Frag

-- the proofs grow with the size of the crate
set_option maxHeartbeats 4000000 in
set_option maxHeartbeats 4000000 in
theorem frag_borrowChecks_main' (ext : Externals) :
    ∀ hwf : Fn.main.WellFormed (decls ext), Fn.main.BorrowChecksF (decls ext) hwf := by
  bcf_function
  -- _0 = (); x = 1
  bcf_step
  bcf_step
  -- y_2 = &mut x, with loan and borrow lifetime '_1
  bcf_fresh '_1
  bcf_step with '_1 '_1
  -- _3 = &mut *y_2, with '_2 ≤ '_1
  bcf_fresh '_2
  bcf_constraint '_2 '_1
  bcf_step with '_2 '_2
  -- y_2 = move _3: the overwritten &'_1 mut (i32 | ⌊'_2 mut i32⌋) is forgettable
  bcf_step
  -- storage_dead(_3); _4 = move y_2; storage_dead(_4) (its loan ⌊'_2⌋ is
  -- dead when '_1 is killed); storage_dead(y_2)
  bcf_storage_dead
  bcf_step
  bcf_storage_dead
  bcf_storage_dead
  -- end '_2 and '_1 ('_3 was made live by storage_dead(_4)): x recovers its
  -- value; _5 = copy x; storage_dead(_5)
  bcf_end '_2
  bcf_clean
  bcf_end '_1 '_3
  bcf_clean
  bcf_step
  bcf_storage_dead
  -- y_6 = &mut x, with loan and borrow lifetime '_4
  bcf_fresh '_4
  bcf_step with '_4 '_4
  -- _7 = &mut *y_6, with '_5 ≤ '_4; y_6 = move _7; storage_dead(_7)
  bcf_fresh '_5
  bcf_constraint '_5 '_4
  bcf_step with '_5 '_5
  bcf_step
  bcf_storage_dead
  -- _8 = &mut *y_6, with '_6 ≤ '_5; y_6 = move _8; storage_dead(_8)
  bcf_fresh '_6
  bcf_constraint '_6 '_5
  bcf_step with '_6 '_6
  bcf_step
  bcf_storage_dead
  -- _9 = move y_6; storage_dead(_9); storage_dead(y_6)
  bcf_step
  bcf_storage_dead
  bcf_storage_dead
  -- end '_6, '_5 then '_4 ('_7 was made live by storage_dead(_9)): x recovers
  -- its value; _10 = copy x; storage_dead(_10); _0 = (); storage_dead(x); return
  bcf_end '_6
  bcf_clean
  bcf_end '_5
  bcf_clean
  bcf_end '_4 '_7
  bcf_clean
  bcf_run

end BorrowCheck.Tests.Nll.SelfAssignRefMut
