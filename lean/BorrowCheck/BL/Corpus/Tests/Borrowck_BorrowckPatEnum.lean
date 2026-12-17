import BorrowCheck.Tests.Borrowck.BorrowckPatEnum.Proofs
import BorrowCheck.BL.Typing.FragTac.Tactic

namespace BorrowCheck.Tests.Borrowck.BorrowckPatEnum


open BorrowCheck.BC.Tactics.Frag
open BorrowCheck.BC.Tactics (killSetB killSet_eq_killSetB)

-- the proofs grow with the size of the crate
set_option maxHeartbeats 4000000 in
set_option maxHeartbeats 4000000 in
theorem frag_borrowChecks_match_ref' (ext : Externals) :
    ∀ hwf : Fn.match_ref.WellFormed (decls ext), Fn.match_ref.BorrowChecksF (decls ext) hwf := by
  bcf_function
  bcf_step                       -- match v
  · bcf_run                      -- None: _0 = 0; storage_dead(v); return
  · -- Some: i = &v.0 ('_1); _0 = copy *i; storage_dead(i)
    bcf_fresh '_1
    bcf_step with '_1 '_1
    bcf_step
    bcf_storage_dead
    -- the loan of v.0 ends; storage_dead(v); @out = Ok(move _0); return
    bcf_end '_1
    bcf_clean
    bcf_run

set_option maxHeartbeats 4000000 in
theorem frag_borrowChecks_match_ref_unused' (ext : Externals) :
    ∀ hwf : Fn.match_ref_unused.WellFormed (decls ext), Fn.match_ref_unused.BorrowChecksF (decls ext) hwf := by
  bcf_function
  bcf_run

set_option maxHeartbeats 4000000 in
theorem frag_borrowChecks_impure' (ext : Externals) :
    ∀ hwf : Fn.impure.WellFormed (decls ext), Fn.impure.BorrowChecksF (decls ext) hwf := by
  bcf_function
  bcf_run

set_option maxHeartbeats 4000000 in
theorem frag_borrowChecks_match_imm_reg' (ext : Externals) :
    ∀ hwf : Fn.match_imm_reg.WellFormed (decls ext), Fn.match_imm_reg.BorrowChecksF (decls ext) hwf := by
  bcf_function
  bcf_step                       -- _0 = ()
  bcf_step                       -- match *v
  · bcf_run                      -- None: _0 = (); storage_dead(v); return
  · -- Some: i = &(*v).0, a shared reborrow of *v ('_3 ≤ '_s0)
    bcf_fresh '_3
    bcf_constraint '_3 '_s0
    bcf_step with '_s0 '_3
    bcf_step                     -- _3 = copy *i
    bcf_step                     -- _r0 = impure::<'static>(move _3)
    bcf_step                     -- match _r0
    · bcf_step                   -- Ok: _0 = move _r0.0
      bcf_step                   -- leave the branch
      bcf_storage_dead           -- storage_dead(_3)
      bcf_storage_dead           -- storage_dead(i)
      -- '_3 ends; storage_dead(v); @out = Ok(move _0); return
      bcf_end '_3
      bcf_clean
      bcf_run
    · -- Panic: '_3 ends; storage_dead(v); @out = Panic; return
      bcf_end '_3
      bcf_clean
      bcf_run

set_option maxHeartbeats 4000000 in
theorem frag_borrowChecks_match_mut_reg' (ext : Externals) :
    ∀ hwf : Fn.match_mut_reg.WellFormed (decls ext), Fn.match_mut_reg.BorrowChecksF (decls ext) hwf := by
  bcf_function
  bcf_step                       -- _0 = ()
  bcf_step                       -- match *v
  · bcf_run                      -- None: _0 = (); storage_dead(v); return
  · -- Some: i = &(*v).0, a shared borrow under the mutable borrow v ('_3)
    bcf_fresh '_3
    bcf_step with '_3 '_3
    bcf_step                     -- _3 = copy *i
    bcf_step                     -- _r0 = impure::<'static>(move _3)
    bcf_step                     -- match _r0
    · bcf_step                   -- Ok: _0 = move _r0.0
      bcf_step                   -- leave the branch
      bcf_storage_dead           -- storage_dead(_3)
      bcf_storage_dead           -- storage_dead(i)
      -- '_3 ends; storage_dead(v); @out = Ok(move _0); return
      bcf_end '_3
      bcf_clean
      bcf_run
    · -- Panic: '_3 ends; storage_dead(v); @out = Panic; return
      bcf_end '_3
      bcf_clean
      bcf_run

set_option maxHeartbeats 4000000 in
theorem frag_borrowChecks_main' (ext : Externals) :
    ∀ hwf : Fn.main.WellFormed (decls ext), Fn.main.BorrowChecksF (decls ext) hwf := by
  bcf_function
  bcf_run

end BorrowCheck.Tests.Borrowck.BorrowckPatEnum
