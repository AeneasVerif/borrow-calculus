import BorrowCheck.Tests.Borrowck.StructFieldMoveWithDropBorrow.Proofs
import BorrowCheck.BL.Typing.FragTac.Tactic

namespace BorrowCheck.Tests.Borrowck.StructFieldMoveWithDropBorrow


open BorrowCheck.BC.Tactics.Frag

-- names of Rust items joined with `__`
set_option linter.style.nameCheck false

-- the proofs grow with the size of the crate
set_option maxHeartbeats 4000000 in
set_option maxHeartbeats 4000000 in
theorem frag_borrowChecks_map' (ext : Externals) :
    ∀ hwf : Fn.map.WellFormed (decls ext), Fn.map.BorrowChecksF (decls ext) hwf := by
  bcf_function
  -- unfold the struct `orig : AtomicRefMut<'_s0>` into its constructor
  bcf_unfold orig
  -- _2 = &mut *orig.0: reborrow directly at the signature lifetime '_s0,
  -- which the result must have
  bcf_step with '_s0 '_s0
  bcf_step                       -- _3 = move orig.1
  bcf_fresh '_7                  -- the lifetime argument of the constructor
  bcf_step                       -- _0 = AtomicRefMut::<'_7>(move _2, move _3)
  bcf_run                        -- StorageDead(_3, _2, orig); @out = Ok(move _0)
  -- end the constructor's lifetime and the one made live again by `storage_dead`
  bcf_end '_4 '_7
  bcf_run                        -- return

set_option maxHeartbeats 4000000 in
theorem frag_borrowChecks_main' (ext : Externals) :
    ∀ hwf : Fn.main.WellFormed (decls ext), Fn.main.BorrowChecksF (decls ext) hwf := by
  bcf_function
  bcf_run

set_option maxHeartbeats 4000000 in
theorem frag_borrowChecks_impl_Drop_for_AtomicBorrowRefMut__drop' (ext : Externals) :
    ∀ hwf : Fn.impl_Drop_for_AtomicBorrowRefMut__drop.WellFormed (decls ext), Fn.impl_Drop_for_AtomicBorrowRefMut__drop.BorrowChecksF (decls ext) hwf := by
  bcf_function
  bcf_run

end BorrowCheck.Tests.Borrowck.StructFieldMoveWithDropBorrow
