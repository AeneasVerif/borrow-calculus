import BorrowCheck.Tests.Borrowck.ReborrowInMatchRefMutOption.Crate
import BorrowCheck.BC.Tactics.WellFormed

namespace BorrowCheck.Tests.Borrowck.ReborrowInMatchRefMutOption

open BorrowCheck.BC.Tactics

-- the proofs grow with the size of the crate
set_option maxHeartbeats 4000000 in
theorem wellFormed' (ext : Externals) (h : ext.WellFormed) : (decls ext).WellFormed := by
  bc_wf h

set_option maxHeartbeats 4000000 in
theorem borrowChecks_get_foo2' (ext : Externals) :
    ∀ hwf : Fn.get_foo2.WellFormed (decls ext), Fn.get_foo2.BorrowChecks (decls ext) hwf := by
  bc_function
  bc_step                       -- match *foo
  · bc_run                      -- None: storage_dead foo; @out = Panic; return
  · -- Some: x = &mut (*foo).0, with lifetime '_15
    bc_fresh '_15
    bc_step with '_15 '_15
    -- _3 = &mut **x, with lifetime '_12 ≤ '_15 ≤ 'a (x can be forgotten when
    -- its storage ends)
    bc_fresh '_12
    bc_step with '_12 '_12
    bc_constraint '_12 '_15
    bc_constraint '_15 'a
    -- storage_dead x (its type argument `&'_15 mut &'_16 mut Foo` needs '_16
    -- live)
    bc_fresh '_x0
    bc_drop '_x0
    bc_fresh '_16
    bc_step
    bc_end '_x0 '_16
    bc_clean
    -- _2 = &mut *_3, with lifetime '_11
    bc_fresh '_11
    bc_step with '_11 '_11
    -- _0 = &mut *_2, with lifetime '_1
    bc_fresh '_1
    bc_step with '_1 '_1
    -- the storage of _3, _2 and foo ends: '_1 ≤ '_11 ≤ '_12; the output
    -- &'_1 mut Foo ≤ &'a mut Foo requires 'a ≤ '_1: all these lifetimes are
    -- fused with 'a
    bc_constraint '_1 '_11
    bc_constraint '_11 '_12
    bc_constraint 'a '_1
    bc_collapse '_1 'a
    bc_collapse '_11 'a
    bc_collapse '_12 'a
    bc_collapse '_15 'a
    -- storage_dead _3, _2 (which make '_12 and '_11 live again), foo;
    -- @out = Ok(move _0)
    bc_run

set_option maxHeartbeats 4000000 in
theorem borrowChecks_main' (ext : Externals) :
    ∀ hwf : Fn.main.WellFormed (decls ext), Fn.main.BorrowChecks (decls ext) hwf := by
  bc_function
  bc_run

theorem borrowChecks' (ext : Externals) (h_wf : ext.WellFormed) (h : ext.BorrowChecks) :
    (decls ext).BorrowChecks := by
  bc_borrow_checks h using wellFormed' ext h_wf, borrowChecks_get_foo2' ext, borrowChecks_main' ext

end BorrowCheck.Tests.Borrowck.ReborrowInMatchRefMutOption
