import BorrowCheck.Tests.Borrowck.BorrowedPointerInStruct5884.Crate
import BorrowCheck.BC.Tactics.WellFormed

namespace BorrowCheck.Tests.Borrowck.BorrowedPointerInStruct5884

open BorrowCheck.BC.Tactics

-- the proofs grow with the size of the crate
set_option maxHeartbeats 4000000 in
theorem wellFormed' (ext : Externals) (h : ext.WellFormed) : (decls ext).WellFormed := by
  bc_wf h

set_option maxHeartbeats 4000000 in
theorem borrowChecks_check' (ext : Externals) :
    ∀ hwf : Fn.check.WellFormed (decls ext), Fn.check.BorrowChecks (decls ext) hwf := by
  bc_function
  bc_step                       -- _0 = ()
  -- _4 = &*a, with lifetime '_4
  bc_fresh '_4
  bc_step with '_4 '_4
  -- _3 = &*_4, a shared reborrow with lifetime '_6 ≤ '_4
  bc_fresh '_6
  bc_constraint '_6 '_4
  bc_step with '_4 '_6
  bc_step                       -- _6 = None
  bc_step                       -- _5 = Box::new(move _6)
  bc_storage_dead               -- StorageDead(_6)
  bc_step                       -- _ic_2 = Bar::<'_6>(move _5, move _3)
  bc_storage_dead               -- StorageDead(_5)
  bc_storage_dead               -- StorageDead(_3)
  bc_storage_dead               -- StorageDead(_4)
  bc_step                       -- _0 = ()
  -- the drop of _ic_2 is that of its field _ic_2.0: _d5 = &mut _ic_2.0
  -- ('_d5), promising ⊥(Box<Option<isize>>)
  bc_drop_glue                  -- _r6 = drop_glue::<'static, '_d5, Box<Option<isize>>>(move _d5)
  bc_step                       -- match _r6
  · -- Ok: end '_d5, '_6 and '_4 (the loan of a is dead)
    bc_end '_6 '_4
    bc_clean
    bc_step                     -- leave the empty Ok block
    bc_storage_dead             -- StorageDead(_ic_2)
    -- the drop of a: _d12 = &mut a ('_d12), promising ⊥(Box<Foo>)
    bc_drop_glue                -- _r13 = drop_glue::<'static, '_d12, Box<Foo>>(move _d12)
    bc_step                     -- match _r13
    · -- Ok: StorageDead(a); @out = Ok(move _0)
      bc_run
    · -- Panic: StorageDead(a); @out = Panic
      bc_run
  · -- Panic: end '_d5, '_6 and '_4
    bc_end '_6 '_4
    bc_clean
    -- the drop of a: _d7 = &mut a ('_d7), promising ⊥(Box<Foo>)
    bc_drop_glue                -- _r8 = drop_glue::<'static, '_d7, Box<Foo>>(move _d7)
    bc_step                     -- match _r8
    · -- Ok: StorageDead(a); @out = Panic
      bc_run
    · -- Panic: StorageDead(a) (the loan '_d7 of a ended first); abort
      bc_run

set_option maxHeartbeats 4000000 in
theorem borrowChecks_main' (ext : Externals) :
    ∀ hwf : Fn.main.WellFormed (decls ext), Fn.main.BorrowChecks (decls ext) hwf := by
  bc_function
  bc_run

theorem borrowChecks' (ext : Externals) (h_wf : ext.WellFormed) (h : ext.BorrowChecks) :
    (decls ext).BorrowChecks := by
  bc_borrow_checks h using wellFormed' ext h_wf, borrowChecks_check' ext, borrowChecks_main' ext

end BorrowCheck.Tests.Borrowck.BorrowedPointerInStruct5884
