import BorrowCheck.Tests.Borrowck.TwoPhaseMethodReceivers.Crate
import BorrowCheck.BC.Tactics.WellFormed

namespace BorrowCheck.Tests.Borrowck.TwoPhaseMethodReceivers

open BorrowCheck.BC.Tactics

-- the proofs grow with the size of the crate
set_option maxHeartbeats 4000000 in
theorem wellFormed' (ext : Externals) (h : ext.WellFormed) : (decls ext).WellFormed := by
  bc_wf h

set_option maxHeartbeats 4000000 in
theorem borrowChecks_main' (ext : Externals) :
    ∀ hwf : Fn.main.WellFormed (decls ext), Fn.main.BorrowChecks (decls ext) hwf := by
  bc_function
  bc_step                       -- _0 = ()
  bc_step                       -- _g0 = main__PromotedConst::<'static>()
  bc_step                       -- _8 = copy _g0
  -- _4 = &*_8, a reborrow of the 'static promoted constant ('_19, the lifetime
  -- argument 'a of the call)
  bc_fresh '_19
  bc_constraint '_19 'static
  bc_step with 'static '_19
  bc_step with '_19 '_19        -- _3 = &*_4
  -- _2 = Foo::<'_15>(move _3): '_15 is fused with '_19
  bc_fresh '_15
  bc_constraint '_15 '_19
  bc_step
  bc_constraint '_19 '_15
  bc_collapse '_15 '_19
  bc_storage_dead               -- StorageDead(_3)
  -- a = &mut _2 ('_3)
  bc_fresh '_3
  bc_step with '_3 '_3
  bc_storage_dead               -- StorageDead(_4)
  -- _6 = &two_phase *a: activation lifetime 'b, borrow lifetime '_22
  bc_fresh 'b
  bc_fresh '_22
  bc_constraint 'b '_22
  bc_constraint '_22 '_3
  bc_step with 'b '_22
  -- _7 = &*(*a).0 ('_23), a reborrow of the shared borrow (*a).0 : &'_19 i32
  -- (Rv-SharedBorrow-Borrow, explicit: `bc_step` splits the place at its first
  -- deref, *a, and does not try the last one)
  bc_fresh '_23
  bc_constraint '_23 '_19
  refine wpBlock_cons BorrowCheck.BC.Reorg.refl ?_
  apply wpStmt_assign (BorrowCheck.BC.EvalRv.shrBorrowBorrow (α := ⟨"_19"⟩) (β := ⟨"_23"⟩)
    (p := ⟨"a", [.deref, .consField "Foo" 0 0]⟩) (P := []) rfl ?hp ?hlive ?hge ?hP ?hvalid rfl)
  case hp => bc_solve
  case hlive => bc_solve
  case hge => bc_solve
  case hP => bc_solve
  case hvalid => bc_solve
  case hacc => bc_solve
  case hforget => bc_solve
  case hcompat => bc_solve
  case hwrite => bc_solve
  rw [SeqPost.unit]
  bc_end 'b                     -- activate the reserved borrow
  bc_clean
  bc_constraint '_22 '_19
  bc_constraint '_22 'static
  bc_constraint '_23 'static
  bc_step                       -- _r4 = method::<'static, '_19, '_22, '_23>(move _6, move _7)
  bc_end '_22 '_23 '_3 '_19
  bc_clean
  bc_step                       -- match _r4
  · -- Ok: StorageDead(_7, _6, _5, _2, a, _8); @out = Ok(move _0)
    bc_run
  · -- Panic: StorageDead(_8); @out = Panic
    bc_run

set_option maxHeartbeats 4000000 in
theorem borrowChecks_method' (ext : Externals) :
    ∀ hwf : Fn.method.WellFormed (decls ext), Fn.method.BorrowChecks (decls ext) hwf := by
  bc_function
  bc_run

theorem borrowChecks' (ext : Externals) (h_wf : ext.WellFormed) (h : ext.BorrowChecks) :
    (decls ext).BorrowChecks := by
  bc_borrow_checks h using wellFormed' ext h_wf, borrowChecks_main' ext, borrowChecks_method' ext

end BorrowCheck.Tests.Borrowck.TwoPhaseMethodReceivers
