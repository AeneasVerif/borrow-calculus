import BorrowCheck.Tests.Borrowck.SelfFieldConsumeWithDropType.Crate
import BorrowCheck.BC.Tactics.WellFormed

namespace BorrowCheck.Tests.Borrowck.SelfFieldConsumeWithDropType

open BorrowCheck.BC.Tactics

-- names of Rust items joined with `__`
set_option linter.style.nameCheck false

-- the proofs grow with the size of the crate
set_option maxHeartbeats 4000000 in
theorem wellFormed' (ext : Externals) (h : ext.WellFormed) : (decls ext).WellFormed := by
  bc_wf h

set_option maxHeartbeats 4000000 in
theorem borrowChecks_main' (ext : Externals) :
    ∀ hwf : Fn.main.WellFormed (decls ext), Fn.main.BorrowChecks (decls ext) hwf := by
  bc_function
  bc_run

set_option maxHeartbeats 4000000 in
theorem borrowChecks_impl_Drop_for_WithDrop__drop' (ext : Externals) :
    ∀ hwf : Fn.impl_Drop_for_WithDrop__drop.WellFormed (decls ext), Fn.impl_Drop_for_WithDrop__drop.BorrowChecks (decls ext) hwf := by
  bc_function
  bc_run

set_option maxHeartbeats 4000000 in
theorem borrowChecks_consume' (ext : Externals) :
    ∀ hwf : Fn.consume.WellFormed (decls ext), Fn.consume.BorrowChecks (decls ext) hwf := by
  bc_function
  -- unfold self : MyStruct<'a> into its constructor, to access self.0
  bc_unfold self
  -- _2 = &mut *self.0 ('_4): self holds MyStruct(&'a mut (() | ⌊'_4 mut ()⌋), WithDrop)
  bc_fresh '_4
  bc_step with '_4 '_4
  -- _0 = &mut *_2, with the same lifetime '_4: the loan ⌊'_4⌋ in _2 is dead
  -- when _2 is forgotten by storage_dead(_2) (which kills '_4)
  bc_step with '_4 '_4
  bc_storage_dead
  -- the drop of self.1: _d2 = &mut self.1 ('_d2), promising ⊥(WithDrop)
  bc_drop_glue
  bc_step
  · -- Ok: the output reborrows *self.0 for 'a: '_4 is fused with 'a;
    -- storage_dead(self); @out = Ok(move _0); return
    bc_constraint 'a '_4
    bc_constraint '_4 'a
    bc_collapse '_4 'a
    bc_run
  · -- Panic: the reborrows end; storage_dead(self); @out = Panic; return
    bc_end '_4
    bc_clean
    bc_run

theorem borrowChecks' (ext : Externals) (h_wf : ext.WellFormed) (h : ext.BorrowChecks) :
    (decls ext).BorrowChecks := by
  bc_borrow_checks h using wellFormed' ext h_wf, borrowChecks_main' ext, borrowChecks_impl_Drop_for_WithDrop__drop' ext, borrowChecks_consume' ext

end BorrowCheck.Tests.Borrowck.SelfFieldConsumeWithDropType
