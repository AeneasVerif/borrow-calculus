import BorrowCheck.Tests.Borrowck.ReborrowInMatchRefMutOption.Proofs
import BorrowCheck.BL.Typing.FragTac.Tactic

namespace BorrowCheck.Tests.Borrowck.ReborrowInMatchRefMutOption


open BorrowCheck.BC.Tactics.Frag

-- the proofs grow with the size of the crate
set_option maxHeartbeats 4000000 in
set_option maxHeartbeats 4000000 in
theorem frag_borrowChecks_get_foo2' (ext : Externals) :
    ∀ hwf : Fn.get_foo2.WellFormed (decls ext), Fn.get_foo2.BorrowChecksF (decls ext) hwf := by
  bcf_function
  bcf_step                       -- match *foo
  · bcf_run                      -- None: storage_dead foo; @out = Panic; return
  · -- Some: x = &mut (*foo).0, with lifetime '_15
    bcf_fresh '_15
    bcf_step with '_15 '_15
    -- _3 = &mut **x, with lifetime '_12 ≤ '_15 ≤ 'a (x can be forgotten when
    -- its storage ends)
    bcf_fresh '_12
    bcf_step with '_12 '_12
    bcf_constraint '_12 '_15
    bcf_constraint '_15 'a
    -- storage_dead x (its type argument `&'_15 mut &'_16 mut Foo` needs '_16
    -- live)
    bcf_fresh '_x0
    bcf_drop '_x0
    bcf_fresh '_16
    bcf_step
    bcf_end '_x0 '_16
    bcf_clean
    -- _2 = &mut *_3, with lifetime '_11
    bcf_fresh '_11
    bcf_step with '_11 '_11
    -- _0 = &mut *_2, with lifetime '_1
    bcf_fresh '_1
    bcf_step with '_1 '_1
    -- the storage of _3, _2 and foo ends: '_1 ≤ '_11 ≤ '_12; the output
    -- &'_1 mut Foo ≤ &'a mut Foo requires 'a ≤ '_1: all these lifetimes are
    -- fused with 'a
    bcf_constraint '_1 '_11
    bcf_constraint '_11 '_12
    bcf_constraint 'a '_1
    bcf_collapse '_1 'a
    bcf_collapse '_11 'a
    bcf_collapse '_12 'a
    bcf_collapse '_15 'a
    -- storage_dead _3, _2 (which make '_12 and '_11 live again), foo;
    -- @out = Ok(move _0)
    bcf_run

set_option maxHeartbeats 4000000 in
theorem frag_borrowChecks_main' (ext : Externals) :
    ∀ hwf : Fn.main.WellFormed (decls ext), Fn.main.BorrowChecksF (decls ext) hwf := by
  bcf_function
  bcf_run

end BorrowCheck.Tests.Borrowck.ReborrowInMatchRefMutOption
