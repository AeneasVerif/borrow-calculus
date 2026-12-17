import BorrowCheck.Tests.Borrowck.BorrowckUseMutBorrowRpass.Proofs
import BorrowCheck.BL.Typing.FragTac.Tactic

namespace BorrowCheck.Tests.Borrowck.BorrowckUseMutBorrowRpass


open BorrowCheck.BC.Tactics.Frag

-- the proofs grow with the size of the crate
set_option maxHeartbeats 4000000 in
set_option maxHeartbeats 4000000 in
theorem frag_borrowChecks_field_copy_after_field_borrow' (ext : Externals) :
    ∀ hwf : Fn.field_copy_after_field_borrow.WellFormed (decls ext), Fn.field_copy_after_field_borrow.BorrowChecksF (decls ext) hwf := by
  bcf_function
  bcf_run                        -- _0 = (); _2 = Box::new(2); x = A(1, move _2); storage_dead _2
  bcf_fresh '_1
  bcf_step with '_1 '_1          -- p = &mut x.1
  bcf_step                       -- _5 = copy x.0
  bcf_step                       -- _r2 = drop::<'static, isize>(move _5)
  bcf_step                       -- match
  · -- Ok: the storage of the temporaries ends; the assignment through p;
    -- _0 = (); storage_dead p
    bcf_run
    bcf_end '_1
    bcf_clean
    -- the drop of x.1: _d8 = &mut x.1 ('_d8), promising ⊥(Box<isize>)
    bcf_drop_glue                -- drop_glue::<'static, '_d8, Box<isize>>(move _d8)
    bcf_step                     -- match
    · -- Ok: storage_dead x; @out = Ok(move _0); return
      bcf_run
    · -- Panic: @out = Panic; return
      bcf_run
  · bcf_end '_1                  -- Panic
    bcf_clean
    -- the drop of x.1: _d3 = &mut x.1 ('_d3), promising ⊥(Box<isize>)
    bcf_drop_glue                -- drop_glue::<'static, '_d3, Box<isize>>(move _d3)
    bcf_step                     -- match (the Panic branch aborts)
    bcf_run                      -- @out = Panic; return

set_option maxHeartbeats 4000000 in
theorem frag_borrowChecks_fu_field_copy_after_field_borrow' (ext : Externals) :
    ∀ hwf : Fn.fu_field_copy_after_field_borrow.WellFormed (decls ext), Fn.fu_field_copy_after_field_borrow.BorrowChecksF (decls ext) hwf := by
  bcf_function
  bcf_run                        -- _0 = (); _2 = Box::new(2); x = A(1, move _2); storage_dead _2
  bcf_fresh '_1
  bcf_step with '_1 '_1          -- p = &mut x.1
  bcf_step                       -- _5 = Box::new(3isize)
  bcf_step                       -- y = A(copy x.0, move _5)
  bcf_storage_dead               -- storage_dead _5
  bcf_step                       -- _7 = move y
  bcf_step                       -- _r3 = drop::<'static, A>(move _7)
  bcf_step                       -- match
  · -- Ok: the storage of the temporaries ends; the assignment through p;
    -- _0 = (); storage_dead p
    bcf_run
    bcf_end '_1
    bcf_clean
    -- the drop of x.1: _d10 = &mut x.1 ('_d10), promising ⊥(Box<isize>)
    bcf_drop_glue                -- drop_glue::<'static, '_d10, Box<isize>>(move _d10)
    bcf_step                     -- match
    · -- Ok: storage_dead x; @out = Ok(move _0); return
      bcf_run
    · -- Panic: @out = Panic; return
      bcf_run
  · bcf_end '_1                  -- Panic
    bcf_clean
    -- the drop of x.1: _d4 = &mut x.1 ('_d4), promising ⊥(Box<isize>)
    bcf_drop_glue                -- drop_glue::<'static, '_d4, Box<isize>>(move _d4)
    bcf_step                     -- match (the Panic branch aborts)
    bcf_run                      -- @out = Panic; return

set_option maxHeartbeats 4000000 in
theorem frag_borrowChecks_field_deref_after_field_borrow' (ext : Externals) :
    ∀ hwf : Fn.field_deref_after_field_borrow.WellFormed (decls ext), Fn.field_deref_after_field_borrow.BorrowChecksF (decls ext) hwf := by
  bcf_function
  bcf_run                        -- _0 = (); _2 = Box::new(2); x = A(1, move _2); storage_dead _2
  bcf_fresh '_1
  bcf_step with '_1 '_1          -- p = &mut x.0
  bcf_step                       -- _5 = copy *x.1
  bcf_step                       -- _r2 = drop::<'static, isize>(move _5)
  bcf_step                       -- match
  · -- Ok: the storage of the temporaries ends; the assignment through p;
    -- _0 = (); storage_dead p
    bcf_run
    bcf_end '_1
    bcf_clean
    -- the drop of x.1: _d8 = &mut x.1 ('_d8), promising ⊥(Box<isize>)
    bcf_drop_glue                -- drop_glue::<'static, '_d8, Box<isize>>(move _d8)
    bcf_step                     -- match
    · -- Ok: storage_dead x; @out = Ok(move _0); return
      bcf_run
    · -- Panic: @out = Panic; return
      bcf_run
  · bcf_end '_1                  -- Panic
    bcf_clean
    -- the drop of x.1: _d3 = &mut x.1 ('_d3), promising ⊥(Box<isize>)
    bcf_drop_glue                -- drop_glue::<'static, '_d3, Box<isize>>(move _d3)
    bcf_step                     -- match (the Panic branch aborts)
    bcf_run                      -- @out = Panic; return

set_option maxHeartbeats 4000000 in
theorem frag_borrowChecks_field_move_after_field_borrow' (ext : Externals) :
    ∀ hwf : Fn.field_move_after_field_borrow.WellFormed (decls ext), Fn.field_move_after_field_borrow.BorrowChecksF (decls ext) hwf := by
  bcf_function
  bcf_run                        -- _0 = (); _2 = Box::new(2); x = A(1, move _2); storage_dead _2
  bcf_fresh '_1
  bcf_step with '_1 '_1          -- p = &mut x.0
  bcf_step                       -- _5 = move x.1
  bcf_step                       -- _r2 = drop::<'static, Box<isize>>(move _5)
  bcf_step                       -- match _r2
  · -- Ok: _4 = move _r2.0; storage_dead _5, _4; *p = 3; _0 = ();
    -- storage_dead p
    bcf_run
    bcf_end '_1
    bcf_clean
    bcf_run                      -- storage_dead x; @out = Ok(move _0); return
  · bcf_end '_1                  -- Panic: @out = Panic; return
    bcf_clean
    bcf_run

set_option maxHeartbeats 4000000 in
theorem frag_borrowChecks_fu_field_move_after_field_borrow' (ext : Externals) :
    ∀ hwf : Fn.fu_field_move_after_field_borrow.WellFormed (decls ext), Fn.fu_field_move_after_field_borrow.BorrowChecksF (decls ext) hwf := by
  bcf_function
  bcf_run                        -- _0 = (); _2 = Box::new(2); x = A(1, move _2); storage_dead _2
  bcf_fresh '_1
  bcf_step with '_1 '_1          -- p = &mut x.0
  bcf_step                       -- y = A(3isize, move x.1)
  bcf_step                       -- _6 = move y
  bcf_step                       -- _r2 = drop::<'static, A>(move _6)
  bcf_step                       -- match _r2
  · -- Ok: _5 = move _r2.0; storage_dead _6, _5; *p = 4; _0 = ();
    -- storage_dead y, p
    bcf_run
    bcf_end '_1
    bcf_clean
    bcf_run                      -- storage_dead x; @out = Ok(move _0); return
  · bcf_end '_1                  -- Panic: @out = Panic; return
    bcf_clean
    bcf_run

set_option maxHeartbeats 4000000 in
theorem frag_borrowChecks_main' (ext : Externals) :
    ∀ hwf : Fn.main.WellFormed (decls ext), Fn.main.BorrowChecksF (decls ext) hwf := by
  bcf_function
  bcf_run

end BorrowCheck.Tests.Borrowck.BorrowckUseMutBorrowRpass
