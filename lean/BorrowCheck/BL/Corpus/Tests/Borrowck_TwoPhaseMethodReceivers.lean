import BorrowCheck.Tests.Borrowck.TwoPhaseMethodReceivers.Proofs
import BorrowCheck.BL.Typing.FragTac.Tactic

namespace BorrowCheck.Tests.Borrowck.TwoPhaseMethodReceivers


open BorrowCheck.BC.Tactics.Frag

-- the proofs grow with the size of the crate
set_option maxHeartbeats 4000000 in
set_option maxHeartbeats 4000000 in
theorem frag_borrowChecks_main' (ext : Externals) :
    ∀ hwf : Fn.main.WellFormed (decls ext), Fn.main.BorrowChecksF (decls ext) hwf := by
  bcf_function
  bcf_step                       -- _0 = ()
  bcf_step                       -- _g0 = main__PromotedConst::<'static>()
  bcf_step                       -- _8 = copy _g0
  -- _4 = &*_8, a reborrow of the 'static promoted constant ('_19, the lifetime
  -- argument 'a of the call)
  bcf_fresh '_19
  bcf_constraint '_19 'static
  bcf_step with 'static '_19
  bcf_step with '_19 '_19        -- _3 = &*_4
  -- _2 = Foo::<'_15>(move _3): '_15 is fused with '_19
  bcf_fresh '_15
  bcf_constraint '_15 '_19
  bcf_step
  bcf_constraint '_19 '_15
  bcf_collapse '_15 '_19
  bcf_storage_dead               -- StorageDead(_3)
  -- a = &mut _2 ('_3)
  bcf_fresh '_3
  bcf_step with '_3 '_3
  bcf_storage_dead               -- StorageDead(_4)
  -- _6 = &two_phase *a: activation lifetime 'b, borrow lifetime '_22
  bcf_fresh 'b
  bcf_fresh '_22
  bcf_constraint 'b '_22
  bcf_constraint '_22 '_3
  bcf_step with 'b '_22
  -- _7 = &*(*a).0 ('_23), a reborrow of the shared borrow (*a).0 : &'_19 i32
  -- (Rv-SharedBorrow-Borrow, explicit: `bcf_step` splits the place at its first
  -- deref, *a, and does not try the last one)
  bcf_fresh '_23
  bcf_constraint '_23 '_19
  refine wpBlock_cons BorrowCheck.BC.ReorgF.refl ?_
  apply wpStmt_assign (BorrowCheck.BC.EvalRvF.shrBorrowBorrow (α := ⟨"_19"⟩) (β := ⟨"_23"⟩)
    (p := ⟨"a", [.deref, .consField "Foo" 0 0]⟩) (P := []) rfl ?hp ?hlive ?hge ?hP ?hvalid rfl)
  case hp => bcf_solve
  case hlive => bcf_solve
  case hge => bcf_solve
  case hP => bcf_solve
  case hvalid => bcf_solve
  case hacc => bcf_solve
  case hforget => bcf_solve
  case hcompat => bcf_solve
  case hwrite => bcf_solve
  rw [SeqPost.unit]
  bcf_end 'b                     -- activate the reserved borrow
  bcf_clean
  bcf_constraint '_22 '_19
  bcf_constraint '_22 'static
  bcf_constraint '_23 'static
  bcf_step                       -- _r4 = method::<'static, '_19, '_22, '_23>(move _6, move _7)
  bcf_end '_22 '_23 '_3 '_19
  bcf_clean
  bcf_step                       -- match _r4
  · -- Ok: StorageDead(_7, _6, _5, _2, a, _8); @out = Ok(move _0)
    bcf_run
  · -- Panic: StorageDead(_8); @out = Panic
    bcf_run

set_option maxHeartbeats 4000000 in
theorem frag_borrowChecks_method' (ext : Externals) :
    ∀ hwf : Fn.method.WellFormed (decls ext), Fn.method.BorrowChecksF (decls ext) hwf := by
  bcf_function
  bcf_run

end BorrowCheck.Tests.Borrowck.TwoPhaseMethodReceivers
