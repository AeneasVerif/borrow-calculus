import BorrowCheck.Tests.Nll.SelfAssignRefMut.Crate
import BorrowCheck.BC.Tactics.WellFormed

namespace BorrowCheck.Tests.Nll.SelfAssignRefMut

open BorrowCheck.BC.Tactics

-- the proofs grow with the size of the crate
set_option maxHeartbeats 4000000 in
theorem wellFormed' (ext : Externals) (h : ext.WellFormed) : (decls ext).WellFormed := by
  bc_wf h

set_option maxHeartbeats 4000000 in
theorem borrowChecks_main' (ext : Externals) :
    ∀ hwf : Fn.main.WellFormed (decls ext), Fn.main.BorrowChecks (decls ext) hwf := by
  bc_function
  -- _0 = (); x = 1
  bc_step
  bc_step
  -- y_2 = &mut x, with loan and borrow lifetime '_1
  bc_fresh '_1
  bc_step with '_1 '_1
  -- _3 = &mut *y_2, with '_2 ≤ '_1
  bc_fresh '_2
  bc_constraint '_2 '_1
  bc_step with '_2 '_2
  -- y_2 = move _3: the overwritten &'_1 mut (i32 | ⌊'_2 mut i32⌋) is forgettable
  bc_step
  -- storage_dead(_3); _4 = move y_2; storage_dead(_4) (its loan ⌊'_2⌋ is
  -- dead when '_1 is killed); storage_dead(y_2)
  bc_storage_dead
  bc_step
  bc_storage_dead
  bc_storage_dead
  -- end '_2 and '_1 ('_3 was made live by storage_dead(_4)): x recovers its
  -- value; _5 = copy x; storage_dead(_5)
  bc_end '_2
  bc_clean
  bc_end '_1 '_3
  bc_clean
  bc_step
  bc_storage_dead
  -- y_6 = &mut x, with loan and borrow lifetime '_4
  bc_fresh '_4
  bc_step with '_4 '_4
  -- _7 = &mut *y_6, with '_5 ≤ '_4; y_6 = move _7; storage_dead(_7)
  bc_fresh '_5
  bc_constraint '_5 '_4
  bc_step with '_5 '_5
  bc_step
  bc_storage_dead
  -- _8 = &mut *y_6, with '_6 ≤ '_5; y_6 = move _8; storage_dead(_8)
  bc_fresh '_6
  bc_constraint '_6 '_5
  bc_step with '_6 '_6
  bc_step
  bc_storage_dead
  -- _9 = move y_6; storage_dead(_9); storage_dead(y_6)
  bc_step
  bc_storage_dead
  bc_storage_dead
  -- end '_6, '_5 then '_4 ('_7 was made live by storage_dead(_9)): x recovers
  -- its value; _10 = copy x; storage_dead(_10); _0 = (); storage_dead(x); return
  bc_end '_6
  bc_clean
  bc_end '_5
  bc_clean
  bc_end '_4 '_7
  bc_clean
  bc_run

theorem borrowChecks' (ext : Externals) (h_wf : ext.WellFormed) (h : ext.BorrowChecks) :
    (decls ext).BorrowChecks := by
  bc_borrow_checks h using wellFormed' ext h_wf, borrowChecks_main' ext

end BorrowCheck.Tests.Nll.SelfAssignRefMut
