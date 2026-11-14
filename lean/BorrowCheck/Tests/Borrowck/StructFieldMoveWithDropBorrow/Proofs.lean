import BorrowCheck.Tests.Borrowck.StructFieldMoveWithDropBorrow.Crate
import BorrowCheck.BC.Tactics.WellFormed

namespace BorrowCheck.Tests.Borrowck.StructFieldMoveWithDropBorrow

open BorrowCheck.BC.Tactics

-- names of Rust items joined with `__`
set_option linter.style.nameCheck false

-- the proofs grow with the size of the crate
set_option maxHeartbeats 4000000 in
theorem wellFormed' (ext : Externals) (h : ext.WellFormed) : (decls ext).WellFormed := by
  bc_wf h

set_option maxHeartbeats 4000000 in
theorem borrowChecks_map' (ext : Externals) :
    ∀ hwf : Fn.map.WellFormed (decls ext), Fn.map.BorrowChecks (decls ext) hwf := by
  bc_function
  -- unfold the struct `orig : AtomicRefMut<'_s0>` into its constructor
  bc_unfold orig
  -- _2 = &mut *orig.0: reborrow directly at the signature lifetime '_s0,
  -- which the result must have
  bc_step with '_s0 '_s0
  bc_step                       -- _3 = move orig.1
  bc_fresh '_7                  -- the lifetime argument of the constructor
  bc_step                       -- _0 = AtomicRefMut::<'_7>(move _2, move _3)
  bc_run                        -- StorageDead(_3, _2, orig); @out = Ok(move _0)
  -- end the constructor's lifetime and the one made live again by `storage_dead`
  bc_end '_4 '_7
  bc_run                        -- return

set_option maxHeartbeats 4000000 in
theorem borrowChecks_main' (ext : Externals) :
    ∀ hwf : Fn.main.WellFormed (decls ext), Fn.main.BorrowChecks (decls ext) hwf := by
  bc_function
  bc_run

set_option maxHeartbeats 4000000 in
theorem borrowChecks_impl_Drop_for_AtomicBorrowRefMut__drop' (ext : Externals) :
    ∀ hwf : Fn.impl_Drop_for_AtomicBorrowRefMut__drop.WellFormed (decls ext), Fn.impl_Drop_for_AtomicBorrowRefMut__drop.BorrowChecks (decls ext) hwf := by
  bc_function
  bc_run

theorem borrowChecks' (ext : Externals) (h_wf : ext.WellFormed) (h : ext.BorrowChecks) :
    (decls ext).BorrowChecks := by
  bc_borrow_checks h using wellFormed' ext h_wf, borrowChecks_map' ext, borrowChecks_main' ext, borrowChecks_impl_Drop_for_AtomicBorrowRefMut__drop' ext

end BorrowCheck.Tests.Borrowck.StructFieldMoveWithDropBorrow
