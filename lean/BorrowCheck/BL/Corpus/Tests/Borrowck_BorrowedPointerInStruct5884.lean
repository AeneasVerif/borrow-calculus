import BorrowCheck.Tests.Borrowck.BorrowedPointerInStruct5884.Proofs
import BorrowCheck.BL.Typing.FragTac.Tactic

namespace BorrowCheck.Tests.Borrowck.BorrowedPointerInStruct5884


open BorrowCheck.BC.Tactics.Frag

-- the proofs grow with the size of the crate
set_option maxHeartbeats 4000000 in
set_option maxHeartbeats 4000000 in
theorem frag_borrowChecks_check' (ext : Externals) :
    ∀ hwf : Fn.check.WellFormed (decls ext), Fn.check.BorrowChecksF (decls ext) hwf := by
  bcf_function
  bcf_step                       -- _0 = ()
  -- _4 = &*a, with lifetime '_4
  bcf_fresh '_4
  bcf_step with '_4 '_4
  -- _3 = &*_4, a shared reborrow with lifetime '_6 ≤ '_4
  bcf_fresh '_6
  bcf_constraint '_6 '_4
  bcf_step with '_4 '_6
  bcf_step                       -- _6 = None
  bcf_step                       -- _5 = Box::new(move _6)
  bcf_storage_dead               -- StorageDead(_6)
  bcf_step                       -- _ic_2 = Bar::<'_6>(move _5, move _3)
  bcf_storage_dead               -- StorageDead(_5)
  bcf_storage_dead               -- StorageDead(_3)
  bcf_storage_dead               -- StorageDead(_4)
  bcf_step                       -- _0 = ()
  -- the drop of _ic_2 is that of its field _ic_2.0: _d5 = &mut _ic_2.0
  -- ('_d5), promising ⊥(Box<Option<isize>>)
  bcf_drop_glue                  -- _r6 = drop_glue::<'static, '_d5, Box<Option<isize>>>(move _d5)
  bcf_step                       -- match _r6
  · -- Ok: end '_d5, '_6 and '_4 (the loan of a is dead)
    bcf_end '_6 '_4
    bcf_clean
    bcf_step                     -- leave the empty Ok block
    bcf_storage_dead             -- StorageDead(_ic_2)
    -- the drop of a: _d12 = &mut a ('_d12), promising ⊥(Box<Foo>)
    bcf_drop_glue                -- _r13 = drop_glue::<'static, '_d12, Box<Foo>>(move _d12)
    bcf_step                     -- match _r13
    · -- Ok: StorageDead(a); @out = Ok(move _0)
      bcf_run
    · -- Panic: StorageDead(a); @out = Panic
      bcf_run
  · -- Panic: end '_d5, '_6 and '_4
    bcf_end '_6 '_4
    bcf_clean
    -- the drop of a: _d7 = &mut a ('_d7), promising ⊥(Box<Foo>)
    bcf_drop_glue                -- _r8 = drop_glue::<'static, '_d7, Box<Foo>>(move _d7)
    bcf_step                     -- match _r8
    · -- Ok: StorageDead(a); @out = Panic
      bcf_run
    · -- Panic: StorageDead(a) (the loan '_d7 of a ended first); abort
      bcf_run

set_option maxHeartbeats 4000000 in
theorem frag_borrowChecks_main' (ext : Externals) :
    ∀ hwf : Fn.main.WellFormed (decls ext), Fn.main.BorrowChecksF (decls ext) hwf := by
  bcf_function
  bcf_run

end BorrowCheck.Tests.Borrowck.BorrowedPointerInStruct5884
