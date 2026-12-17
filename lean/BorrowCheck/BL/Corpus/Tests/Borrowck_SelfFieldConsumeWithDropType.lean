import BorrowCheck.Tests.Borrowck.SelfFieldConsumeWithDropType.Proofs
import BorrowCheck.BL.Typing.FragTac.Tactic

namespace BorrowCheck.Tests.Borrowck.SelfFieldConsumeWithDropType


open BorrowCheck.BC.Tactics.Frag

-- names of Rust items joined with `__`
set_option linter.style.nameCheck false

-- the proofs grow with the size of the crate
set_option maxHeartbeats 4000000 in
set_option maxHeartbeats 4000000 in
theorem frag_borrowChecks_main' (ext : Externals) :
    ∀ hwf : Fn.main.WellFormed (decls ext), Fn.main.BorrowChecksF (decls ext) hwf := by
  bcf_function
  bcf_run

set_option maxHeartbeats 4000000 in
theorem frag_borrowChecks_impl_Drop_for_WithDrop__drop' (ext : Externals) :
    ∀ hwf : Fn.impl_Drop_for_WithDrop__drop.WellFormed (decls ext), Fn.impl_Drop_for_WithDrop__drop.BorrowChecksF (decls ext) hwf := by
  bcf_function
  bcf_run

set_option maxHeartbeats 4000000 in
theorem frag_borrowChecks_consume' (ext : Externals) :
    ∀ hwf : Fn.consume.WellFormed (decls ext), Fn.consume.BorrowChecksF (decls ext) hwf := by
  bcf_function
  -- unfold self : MyStruct<'a> into its constructor, to access self.0
  bcf_unfold self
  -- _2 = &mut *self.0 ('_4): self holds MyStruct(&'a mut (() | ⌊'_4 mut ()⌋), WithDrop)
  bcf_fresh '_4
  bcf_step with '_4 '_4
  -- _0 = &mut *_2, with the same lifetime '_4: the loan ⌊'_4⌋ in _2 is dead
  -- when _2 is forgotten by storage_dead(_2) (which kills '_4)
  bcf_step with '_4 '_4
  bcf_storage_dead
  -- the drop of self.1: _d2 = &mut self.1 ('_d2), promising ⊥(WithDrop)
  bcf_drop_glue
  bcf_step
  · -- Ok: the output reborrows *self.0 for 'a: '_4 is fused with 'a;
    -- storage_dead(self); @out = Ok(move _0); return
    bcf_constraint 'a '_4
    bcf_constraint '_4 'a
    bcf_collapse '_4 'a
    bcf_run
  · -- Panic: the reborrows end; storage_dead(self); @out = Panic; return
    bcf_end '_4
    bcf_clean
    bcf_run

end BorrowCheck.Tests.Borrowck.SelfFieldConsumeWithDropType
