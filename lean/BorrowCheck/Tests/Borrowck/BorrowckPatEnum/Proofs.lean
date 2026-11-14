import BorrowCheck.Tests.Borrowck.BorrowckPatEnum.Crate
import BorrowCheck.BC.Tactics.WellFormed

namespace BorrowCheck.Tests.Borrowck.BorrowckPatEnum

open BorrowCheck.BC.Tactics

-- the proofs grow with the size of the crate
set_option maxHeartbeats 4000000 in
theorem wellFormed' (ext : Externals) (h : ext.WellFormed) : (decls ext).WellFormed := by
  bc_wf h

set_option maxHeartbeats 4000000 in
theorem borrowChecks_match_ref' (ext : Externals) :
    ∀ hwf : Fn.match_ref.WellFormed (decls ext), Fn.match_ref.BorrowChecks (decls ext) hwf := by
  bc_function
  bc_step                       -- match v
  · bc_run                      -- None: _0 = 0; storage_dead(v); return
  · -- Some: i = &v.0 ('_1); _0 = copy *i; storage_dead(i)
    bc_fresh '_1
    bc_step with '_1 '_1
    bc_step
    bc_storage_dead
    -- the loan of v.0 ends; storage_dead(v); @out = Ok(move _0); return
    bc_end '_1
    bc_clean
    bc_run

set_option maxHeartbeats 4000000 in
theorem borrowChecks_match_ref_unused' (ext : Externals) :
    ∀ hwf : Fn.match_ref_unused.WellFormed (decls ext), Fn.match_ref_unused.BorrowChecks (decls ext) hwf := by
  bc_function
  bc_run

set_option maxHeartbeats 4000000 in
theorem borrowChecks_impure' (ext : Externals) :
    ∀ hwf : Fn.impure.WellFormed (decls ext), Fn.impure.BorrowChecks (decls ext) hwf := by
  bc_function
  bc_run

set_option maxHeartbeats 4000000 in
theorem borrowChecks_match_imm_reg' (ext : Externals) :
    ∀ hwf : Fn.match_imm_reg.WellFormed (decls ext), Fn.match_imm_reg.BorrowChecks (decls ext) hwf := by
  bc_function
  bc_step                       -- _0 = ()
  bc_step                       -- match *v
  · bc_run                      -- None: _0 = (); storage_dead(v); return
  · -- Some: i = &(*v).0, a shared reborrow of *v ('_3 ≤ '_s0)
    bc_fresh '_3
    bc_constraint '_3 '_s0
    bc_step with '_s0 '_3
    bc_step                     -- _3 = copy *i
    bc_step                     -- _r0 = impure::<'static>(move _3)
    bc_step                     -- match _r0
    · bc_step                   -- Ok: _0 = move _r0.0
      bc_step                   -- leave the branch
      bc_storage_dead           -- storage_dead(_3)
      bc_storage_dead           -- storage_dead(i)
      -- '_3 ends; storage_dead(v); @out = Ok(move _0); return
      bc_end '_3
      bc_clean
      bc_run
    · -- Panic: '_3 ends; storage_dead(v); @out = Panic; return
      bc_end '_3
      bc_clean
      bc_run

set_option maxHeartbeats 4000000 in
theorem borrowChecks_match_mut_reg' (ext : Externals) :
    ∀ hwf : Fn.match_mut_reg.WellFormed (decls ext), Fn.match_mut_reg.BorrowChecks (decls ext) hwf := by
  bc_function
  bc_step                       -- _0 = ()
  bc_step                       -- match *v
  · bc_run                      -- None: _0 = (); storage_dead(v); return
  · -- Some: i = &(*v).0, a shared borrow under the mutable borrow v ('_3)
    bc_fresh '_3
    bc_step with '_3 '_3
    bc_step                     -- _3 = copy *i
    bc_step                     -- _r0 = impure::<'static>(move _3)
    bc_step                     -- match _r0
    · bc_step                   -- Ok: _0 = move _r0.0
      bc_step                   -- leave the branch
      bc_storage_dead           -- storage_dead(_3)
      bc_storage_dead           -- storage_dead(i)
      -- '_3 ends; storage_dead(v); @out = Ok(move _0); return
      bc_end '_3
      bc_clean
      bc_run
    · -- Panic: '_3 ends; storage_dead(v); @out = Panic; return
      bc_end '_3
      bc_clean
      bc_run

set_option maxHeartbeats 4000000 in
theorem borrowChecks_main' (ext : Externals) :
    ∀ hwf : Fn.main.WellFormed (decls ext), Fn.main.BorrowChecks (decls ext) hwf := by
  bc_function
  bc_run

theorem borrowChecks' (ext : Externals) (h_wf : ext.WellFormed) (h : ext.BorrowChecks) :
    (decls ext).BorrowChecks := by
  bc_borrow_checks h using wellFormed' ext h_wf, borrowChecks_match_ref' ext, borrowChecks_match_ref_unused' ext, borrowChecks_impure' ext, borrowChecks_match_imm_reg' ext, borrowChecks_match_mut_reg' ext, borrowChecks_main' ext

end BorrowCheck.Tests.Borrowck.BorrowckPatEnum
