import BorrowCheck.Tests.Borrowck.BorrowckUseMutBorrowRpass.Crate
import BorrowCheck.BC.Tactics.WellFormed

namespace BorrowCheck.Tests.Borrowck.BorrowckUseMutBorrowRpass

open BorrowCheck.BC.Tactics

-- the proofs grow with the size of the crate
set_option maxHeartbeats 4000000 in
theorem wellFormed' (ext : Externals) (h : ext.WellFormed) : (decls ext).WellFormed := by
  bc_wf h

set_option maxHeartbeats 4000000 in
theorem borrowChecks_field_copy_after_field_borrow' (ext : Externals) :
    ∀ hwf : Fn.field_copy_after_field_borrow.WellFormed (decls ext), Fn.field_copy_after_field_borrow.BorrowChecks (decls ext) hwf := by
  bc_function
  bc_run                        -- _0 = (); _2 = Box::new(2); x = A(1, move _2); storage_dead _2
  bc_fresh '_1
  bc_step with '_1 '_1          -- p = &mut x.1
  bc_step                       -- _5 = copy x.0
  bc_step                       -- _r2 = drop::<'static, isize>(move _5)
  bc_step                       -- match
  · -- Ok: the storage of the temporaries ends; the assignment through p;
    -- _0 = (); storage_dead p
    bc_run
    bc_end '_1
    bc_clean
    -- the drop of x.1: _d8 = &mut x.1 ('_d8), promising ⊥(Box<isize>)
    bc_drop_glue                -- drop_glue::<'static, '_d8, Box<isize>>(move _d8)
    bc_step                     -- match
    · -- Ok: storage_dead x; @out = Ok(move _0); return
      bc_run
    · -- Panic: @out = Panic; return
      bc_run
  · bc_end '_1                  -- Panic
    bc_clean
    -- the drop of x.1: _d3 = &mut x.1 ('_d3), promising ⊥(Box<isize>)
    bc_drop_glue                -- drop_glue::<'static, '_d3, Box<isize>>(move _d3)
    bc_step                     -- match (the Panic branch aborts)
    bc_run                      -- @out = Panic; return

set_option maxHeartbeats 4000000 in
theorem borrowChecks_fu_field_copy_after_field_borrow' (ext : Externals) :
    ∀ hwf : Fn.fu_field_copy_after_field_borrow.WellFormed (decls ext), Fn.fu_field_copy_after_field_borrow.BorrowChecks (decls ext) hwf := by
  bc_function
  bc_run                        -- _0 = (); _2 = Box::new(2); x = A(1, move _2); storage_dead _2
  bc_fresh '_1
  bc_step with '_1 '_1          -- p = &mut x.1
  bc_step                       -- _5 = Box::new(3isize)
  bc_step                       -- y = A(copy x.0, move _5)
  bc_storage_dead               -- storage_dead _5
  bc_step                       -- _7 = move y
  bc_step                       -- _r3 = drop::<'static, A>(move _7)
  bc_step                       -- match
  · -- Ok: the storage of the temporaries ends; the assignment through p;
    -- _0 = (); storage_dead p
    bc_run
    bc_end '_1
    bc_clean
    -- the drop of x.1: _d10 = &mut x.1 ('_d10), promising ⊥(Box<isize>)
    bc_drop_glue                -- drop_glue::<'static, '_d10, Box<isize>>(move _d10)
    bc_step                     -- match
    · -- Ok: storage_dead x; @out = Ok(move _0); return
      bc_run
    · -- Panic: @out = Panic; return
      bc_run
  · bc_end '_1                  -- Panic
    bc_clean
    -- the drop of x.1: _d4 = &mut x.1 ('_d4), promising ⊥(Box<isize>)
    bc_drop_glue                -- drop_glue::<'static, '_d4, Box<isize>>(move _d4)
    bc_step                     -- match (the Panic branch aborts)
    bc_run                      -- @out = Panic; return

set_option maxHeartbeats 4000000 in
theorem borrowChecks_field_deref_after_field_borrow' (ext : Externals) :
    ∀ hwf : Fn.field_deref_after_field_borrow.WellFormed (decls ext), Fn.field_deref_after_field_borrow.BorrowChecks (decls ext) hwf := by
  bc_function
  bc_run                        -- _0 = (); _2 = Box::new(2); x = A(1, move _2); storage_dead _2
  bc_fresh '_1
  bc_step with '_1 '_1          -- p = &mut x.0
  bc_step                       -- _5 = copy *x.1
  bc_step                       -- _r2 = drop::<'static, isize>(move _5)
  bc_step                       -- match
  · -- Ok: the storage of the temporaries ends; the assignment through p;
    -- _0 = (); storage_dead p
    bc_run
    bc_end '_1
    bc_clean
    -- the drop of x.1: _d8 = &mut x.1 ('_d8), promising ⊥(Box<isize>)
    bc_drop_glue                -- drop_glue::<'static, '_d8, Box<isize>>(move _d8)
    bc_step                     -- match
    · -- Ok: storage_dead x; @out = Ok(move _0); return
      bc_run
    · -- Panic: @out = Panic; return
      bc_run
  · bc_end '_1                  -- Panic
    bc_clean
    -- the drop of x.1: _d3 = &mut x.1 ('_d3), promising ⊥(Box<isize>)
    bc_drop_glue                -- drop_glue::<'static, '_d3, Box<isize>>(move _d3)
    bc_step                     -- match (the Panic branch aborts)
    bc_run                      -- @out = Panic; return

set_option maxHeartbeats 4000000 in
theorem borrowChecks_field_move_after_field_borrow' (ext : Externals) :
    ∀ hwf : Fn.field_move_after_field_borrow.WellFormed (decls ext), Fn.field_move_after_field_borrow.BorrowChecks (decls ext) hwf := by
  bc_function
  bc_run                        -- _0 = (); _2 = Box::new(2); x = A(1, move _2); storage_dead _2
  bc_fresh '_1
  bc_step with '_1 '_1          -- p = &mut x.0
  bc_step                       -- _5 = move x.1
  bc_step                       -- _r2 = drop::<'static, Box<isize>>(move _5)
  bc_step                       -- match _r2
  · -- Ok: _4 = move _r2.0; storage_dead _5, _4; *p = 3; _0 = ();
    -- storage_dead p
    bc_run
    bc_end '_1
    bc_clean
    bc_run                      -- storage_dead x; @out = Ok(move _0); return
  · bc_end '_1                  -- Panic: @out = Panic; return
    bc_clean
    bc_run

set_option maxHeartbeats 4000000 in
theorem borrowChecks_fu_field_move_after_field_borrow' (ext : Externals) :
    ∀ hwf : Fn.fu_field_move_after_field_borrow.WellFormed (decls ext), Fn.fu_field_move_after_field_borrow.BorrowChecks (decls ext) hwf := by
  bc_function
  bc_run                        -- _0 = (); _2 = Box::new(2); x = A(1, move _2); storage_dead _2
  bc_fresh '_1
  bc_step with '_1 '_1          -- p = &mut x.0
  bc_step                       -- y = A(3isize, move x.1)
  bc_step                       -- _6 = move y
  bc_step                       -- _r2 = drop::<'static, A>(move _6)
  bc_step                       -- match _r2
  · -- Ok: _5 = move _r2.0; storage_dead _6, _5; *p = 4; _0 = ();
    -- storage_dead y, p
    bc_run
    bc_end '_1
    bc_clean
    bc_run                      -- storage_dead x; @out = Ok(move _0); return
  · bc_end '_1                  -- Panic: @out = Panic; return
    bc_clean
    bc_run

set_option maxHeartbeats 4000000 in
theorem borrowChecks_main' (ext : Externals) :
    ∀ hwf : Fn.main.WellFormed (decls ext), Fn.main.BorrowChecks (decls ext) hwf := by
  bc_function
  bc_run

theorem borrowChecks' (ext : Externals) (h_wf : ext.WellFormed) (h : ext.BorrowChecks) :
    (decls ext).BorrowChecks := by
  bc_borrow_checks h using wellFormed' ext h_wf, borrowChecks_field_copy_after_field_borrow' ext, borrowChecks_fu_field_copy_after_field_borrow' ext, borrowChecks_field_deref_after_field_borrow' ext, borrowChecks_field_move_after_field_borrow' ext, borrowChecks_fu_field_move_after_field_borrow' ext, borrowChecks_main' ext

end BorrowCheck.Tests.Borrowck.BorrowckUseMutBorrowRpass
