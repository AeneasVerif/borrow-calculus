import BorrowCheck.Tests.Borrowck.BorrowckLendArgs.Proofs
import BorrowCheck.BL.Typing.FragTac.Tactic

namespace BorrowCheck.Tests.Borrowck.BorrowckLendArgs


open BorrowCheck.BC.Tactics.Frag

-- the proofs grow with the size of the crate
set_option maxHeartbeats 4000000 in
set_option maxHeartbeats 4000000 in
theorem frag_borrowChecks_borrow' (ext : Externals) :
    ∀ hwf : Fn.borrow.WellFormed (decls ext), Fn.borrow.BorrowChecksF (decls ext) hwf := by
  bcf_function
  bcf_run

set_option maxHeartbeats 4000000 in
theorem frag_borrowChecks_borrow_from_arg_imm_ref' (ext : Externals) :
    ∀ hwf : Fn.borrow_from_arg_imm_ref.WellFormed (decls ext), Fn.borrow_from_arg_imm_ref.BorrowChecksF (decls ext) hwf := by
  bcf_function
  bcf_step                       -- _0 = ()
  bcf_fresh '_2
  bcf_step with '_2 '_2          -- _4 = &*v
  bcf_fresh '_4
  bcf_constraint '_4 '_2
  bcf_step with '_2 '_4          -- _3 = &*_4
  bcf_constraint '_4 'static
  bcf_step                       -- _r0 = borrow::<'static, '_4>(move _3)
  bcf_step                       -- match _r0
  · bcf_step                     -- Ok: _2 = move _r0.0
    bcf_end '_2 '_4
    bcf_clean
    bcf_step                     -- end of the branch
    -- storage_dead _3 ('_1 live again), _4 ('_2 live again), _2; _0 = ()
    bcf_run
    -- the drop of v: _d9 = &mut v ('_d9), promising ⊥(Box<isize>)
    bcf_drop_glue                -- _r10 = drop_glue::<'static, '_d9, Box<isize>>(move _d9)
    bcf_step                     -- match _r10
    · -- Ok
      -- storage_dead v; @out = Ok(move _0)
      bcf_run
    · -- Panic
      -- storage_dead v; @out = Panic
      bcf_run
  · bcf_end '_2 '_4              -- Panic
    bcf_clean
    -- the drop of v: _d1 = &mut v ('_d1), promising ⊥(Box<isize>)
    bcf_drop_glue                -- _r2 = drop_glue::<'static, '_d1, Box<isize>>(move _d1)
    bcf_step                     -- match _r2
    · -- Ok
      bcf_run                    -- storage_dead v; @out = Panic; return
    · -- Panic
      bcf_run                    -- storage_dead v; abort

set_option maxHeartbeats 4000000 in
theorem frag_borrowChecks_borrow_from_arg_mut_ref' (ext : Externals) :
    ∀ hwf : Fn.borrow_from_arg_mut_ref.WellFormed (decls ext), Fn.borrow_from_arg_mut_ref.BorrowChecksF (decls ext) hwf := by
  bcf_function
  bcf_step                       -- _0 = ()
  bcf_fresh '_4
  bcf_step with '_4 '_4          -- _4 = &**v
  bcf_fresh '_6
  bcf_constraint '_6 '_4
  bcf_step with '_4 '_6          -- _3 = &*_4
  bcf_constraint '_6 'static
  bcf_step                       -- _r0 = borrow::<'static, '_6>(move _3)
  bcf_step                       -- match _r0
  · bcf_step                     -- Ok: _2 = move _r0.0
    bcf_end '_4 '_6
    bcf_clean
    -- storage_dead _3 ('_3 live again), _4 ('_4 live again), _2; _0 = ();
    -- storage_dead v; @out = Ok(move _0)
    bcf_run
  · bcf_end '_4 '_6              -- Panic
    bcf_clean
    bcf_run                      -- storage_dead v; @out = Panic; return

set_option maxHeartbeats 4000000 in
theorem frag_borrowChecks_borrow_from_arg_copy' (ext : Externals) :
    ∀ hwf : Fn.borrow_from_arg_copy.WellFormed (decls ext), Fn.borrow_from_arg_copy.BorrowChecksF (decls ext) hwf := by
  bcf_function
  bcf_step                       -- _0 = ()
  bcf_fresh '_2
  bcf_step with '_2 '_2          -- _4 = &*v
  bcf_fresh '_4
  bcf_constraint '_4 '_2
  bcf_step with '_2 '_4          -- _3 = &*_4
  bcf_constraint '_4 'static
  bcf_step                       -- _r0 = borrow::<'static, '_4>(move _3)
  bcf_step                       -- match _r0
  · bcf_step                     -- Ok: _2 = move _r0.0
    bcf_end '_2 '_4
    bcf_clean
    bcf_step                     -- end of the branch
    -- storage_dead _3 ('_1 live again), _4 ('_2 live again), _2; _0 = ()
    bcf_run
    -- the drop of v: _d9 = &mut v ('_d9), promising ⊥(Box<isize>)
    bcf_drop_glue                -- _r10 = drop_glue::<'static, '_d9, Box<isize>>(move _d9)
    bcf_step                     -- match _r10
    · -- Ok
      -- storage_dead v; @out = Ok(move _0)
      bcf_run
    · -- Panic
      -- storage_dead v; @out = Panic
      bcf_run
  · bcf_end '_2 '_4              -- Panic
    bcf_clean
    -- the drop of v: _d1 = &mut v ('_d1), promising ⊥(Box<isize>)
    bcf_drop_glue                -- _r2 = drop_glue::<'static, '_d1, Box<isize>>(move _d1)
    bcf_step                     -- match _r2
    · -- Ok
      bcf_run                    -- storage_dead v; @out = Panic; return
    · -- Panic
      bcf_run                    -- storage_dead v; abort

set_option maxHeartbeats 4000000 in
theorem frag_borrowChecks_main' (ext : Externals) :
    ∀ hwf : Fn.main.WellFormed (decls ext), Fn.main.BorrowChecksF (decls ext) hwf := by
  bcf_function
  bcf_run

end BorrowCheck.Tests.Borrowck.BorrowckLendArgs
