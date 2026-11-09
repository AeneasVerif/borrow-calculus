import BorrowCheck.Tests.Borrowck.BorrowckBoxSensitivity.Crate
import BorrowCheck.BC.Tactics.WellFormed

namespace BorrowCheck.Tests.Borrowck.BorrowckBoxSensitivity

open BorrowCheck.BC.Tactics

open Lean Meta Elab Tactic BorrowCheck.BC

set_option maxHeartbeats 4000000 in
theorem wellFormed' (ext : Externals) (h : ext.WellFormed) : (decls ext).WellFormed := by
  bc_wf h

set_option maxHeartbeats 4000000 in
theorem borrowChecks_copy_after_move' (ext : Externals) :
    ∀ hwf : Fn.copy_after_move.WellFormed (decls ext), Fn.copy_after_move.BorrowChecks (decls ext) hwf := by
  bc_function
  bc_run
  -- drop of _x_4
  bc_drop_glue
  bc_step
  · -- Ok: free the box a through _6 ('_1)
    bc_run
    bc_fresh '_1
    bc_drop '_1
    bc_step
    bc_end '_1
    bc_clean
    bc_run
  · -- Panic: free the box a through _8 ('_3)
    bc_fresh '_3
    bc_drop '_3
    bc_step
    bc_end '_3
    bc_clean
    bc_run

set_option maxHeartbeats 4000000 in
theorem borrowChecks_move_after_move' (ext : Externals) :
    ∀ hwf : Fn.move_after_move.WellFormed (decls ext), Fn.move_after_move.BorrowChecks (decls ext) hwf := by
  bc_function
  bc_run
  -- drop of _y_6
  bc_drop_glue
  bc_step
  · -- Ok: drop of _x_5
    bc_run
    bc_drop_glue
    bc_step
    · -- Ok: free the box a through _7 ('_1)
      bc_run
      bc_fresh '_1
      bc_drop '_1
      bc_step
      bc_end '_1
      bc_clean
      bc_run
    · -- Panic: free the box a through _9 ('_3)
      bc_fresh '_3
      bc_drop '_3
      bc_step
      bc_end '_3
      bc_clean
      bc_run
  · -- Panic: drop of _x_5
    bc_drop_glue
    bc_step
    · -- Ok: free the box a through _9 ('_3)
      bc_fresh '_3
      bc_drop '_3
      bc_step
      bc_end '_3
      bc_clean
      bc_run
    · -- Panic: abort
      bc_run

set_option maxHeartbeats 4000000 in
theorem borrowChecks_borrow_after_move' (ext : Externals) :
    ∀ hwf : Fn.borrow_after_move.WellFormed (decls ext), Fn.borrow_after_move.BorrowChecks (decls ext) hwf := by
  bc_function
  bc_run
  -- _y_5 = &(*a).1 ('_1)
  bc_fresh '_1
  bc_step with '_1 '_1
  bc_end '_1
  bc_clean
  bc_run
  -- drop of _x_4
  bc_drop_glue
  bc_step
  · -- Ok: free the box a through _6 ('_3)
    bc_run
    bc_fresh '_3
    bc_drop '_3
    bc_step
    bc_end '_3
    bc_clean
    bc_run
  · -- Panic: free the box a through _8 ('_5)
    bc_fresh '_5
    bc_drop '_5
    bc_step
    bc_end '_5
    bc_clean
    bc_run

-- a large environment (more than 70 locals): a larger budget
set_option maxHeartbeats 40000000 in
theorem borrowChecks_move_after_borrow' (ext : Externals) :
    ∀ hwf : Fn.move_after_borrow.WellFormed (decls ext), Fn.move_after_borrow.BorrowChecks (decls ext) hwf := by
  bc_function
  bc_run
  -- _x_5 = &(*a).0 ('_1)
  bc_fresh '_1
  bc_step with '_1 '_1
  bc_run
  -- _8 = &*_x_5 ('_9, the lifetime argument of the call)
  bc_fresh '_9
  bc_constraint '_9 '_1
  bc_step with '_1 '_9
  bc_constraint '_9 'static
  bc_step
  bc_step
  · -- Ok
    bc_end '_9 '_1
    bc_clean
    bc_run
    -- drop of _y_6
    bc_drop_glue
    bc_step
    · -- Ok: drop of (*a).0
      bc_run
      bc_drop_glue
      bc_step
      · -- Ok: free the box a through _9 ('_4)
        bc_run
        bc_fresh '_4
        bc_drop '_4
        bc_step
        bc_end '_4
        bc_clean
        bc_run
      · -- Panic: free the box a through _11 ('_5)
        bc_fresh '_5
        bc_drop '_5
        bc_step
        bc_end '_5
        bc_clean
        bc_run
    · -- Panic: drop of (*a).0
      bc_drop_glue
      bc_step
      · -- Ok: free the box a through _13 ('_6)
        bc_fresh '_6
        bc_drop '_6
        bc_step
        bc_end '_6
        bc_clean
        bc_run
      · -- Panic: abort
        bc_run
  · -- Panic: drop of _y_6
    bc_end '_9 '_1
    bc_clean
    bc_drop_glue
    bc_step
    · -- Ok: drop of (*a).0
      bc_drop_glue
      bc_step
      · -- Ok: free the box a through _13 ('_6)
        bc_fresh '_6
        bc_drop '_6
        bc_step
        bc_end '_6
        bc_clean
        bc_run
      · -- Panic: abort
        bc_run
    · -- Panic: abort
      bc_run

set_option maxHeartbeats 4000000 in
theorem borrowChecks_copy_after_mut_borrow' (ext : Externals) :
    ∀ hwf : Fn.copy_after_mut_borrow.WellFormed (decls ext), Fn.copy_after_mut_borrow.BorrowChecks (decls ext) hwf := by
  bc_function
  bc_run
  -- _x_4 = &mut (*a).0 ('_1)
  bc_fresh '_1
  bc_step with '_1 '_1
  bc_run
  -- _7 = &two_phase *_x_4: activation lifetime '_x, borrow lifetime '_4
  bc_fresh '_x
  bc_fresh '_4
  bc_constraint '_x '_4
  bc_constraint '_4 '_1
  bc_step with '_x '_4
  bc_end '_x
  bc_clean
  bc_constraint '_4 'static
  bc_step
  bc_step
  · -- Ok
    bc_end '_4 '_1
    bc_clean
    bc_run
    -- drop of a
    bc_drop_glue
    bc_step
    · -- Ok
      bc_run
    · -- Panic
      bc_end '_1 '_2
      bc_run
  · -- Panic: drop of a
    bc_end '_4 '_1
    bc_clean
    bc_drop_glue
    bc_step
    -- Ok (Panic aborts)
    bc_run

-- a large environment (more than 70 locals): a larger budget
set_option maxHeartbeats 40000000 in
theorem borrowChecks_move_after_mut_borrow' (ext : Externals) :
    ∀ hwf : Fn.move_after_mut_borrow.WellFormed (decls ext), Fn.move_after_mut_borrow.BorrowChecks (decls ext) hwf := by
  bc_function
  bc_run
  -- _x_5 = &mut (*a).0 ('_1)
  bc_fresh '_1
  bc_step with '_1 '_1
  bc_run
  -- _8 = &two_phase *_x_5: activation lifetime '_x, borrow lifetime '_9
  bc_fresh '_x
  bc_fresh '_9
  bc_constraint '_x '_9
  bc_constraint '_9 '_1
  bc_step with '_x '_9
  bc_end '_x
  bc_clean
  bc_constraint '_9 'static
  bc_step
  bc_step
  · -- Ok
    bc_end '_9 '_1
    bc_clean
    bc_run
    -- drop of _y_6
    bc_drop_glue
    bc_step
    · -- Ok: drop of (*a).0
      bc_run
      bc_drop_glue
      bc_step
      · -- Ok: free the box a through _9 ('_4)
        bc_run
        bc_fresh '_4
        bc_drop '_4
        bc_step
        bc_end '_4
        bc_clean
        bc_run
      · -- Panic: free the box a through _11 ('_5)
        bc_fresh '_5
        bc_drop '_5
        bc_step
        bc_end '_5
        bc_clean
        bc_run
    · -- Panic: drop of (*a).0
      bc_drop_glue
      bc_step
      · -- Ok: free the box a through _13 ('_6)
        bc_fresh '_6
        bc_drop '_6
        bc_step
        bc_end '_6
        bc_clean
        bc_run
      · -- Panic: abort
        bc_run
  · -- Panic: drop of _y_6
    bc_end '_9 '_1
    bc_clean
    bc_drop_glue
    bc_step
    · -- Ok: drop of (*a).0
      bc_drop_glue
      bc_step
      · -- Ok: free the box a through _13 ('_6)
        bc_fresh '_6
        bc_drop '_6
        bc_step
        bc_end '_6
        bc_clean
        bc_run
      · -- Panic: abort
        bc_run
    · -- Panic: abort
      bc_run

set_option maxHeartbeats 4000000 in
theorem borrowChecks_borrow_after_mut_borrow' (ext : Externals) :
    ∀ hwf : Fn.borrow_after_mut_borrow.WellFormed (decls ext), Fn.borrow_after_mut_borrow.BorrowChecks (decls ext) hwf := by
  bc_function
  bc_run
  -- _x_4 = &mut (*a).0 ('_1)
  bc_fresh '_1
  bc_step with '_1 '_1
  -- _y_5 = &(*a).1 ('_3)
  bc_fresh '_3
  bc_step with '_3 '_3
  bc_end '_3
  bc_clean
  -- _7 = &two_phase *_x_4: activation lifetime '_x, borrow lifetime '_6
  bc_fresh '_x
  bc_fresh '_6
  bc_constraint '_x '_6
  bc_constraint '_6 '_1
  bc_step with '_x '_6
  bc_end '_x
  bc_clean
  bc_constraint '_6 'static
  bc_step
  bc_step
  · -- Ok
    bc_end '_6 '_1
    bc_clean
    bc_run
    -- drop of a
    bc_drop_glue
    bc_step
    · -- Ok
      bc_run
    · -- Panic
      bc_end '_1 '_3 '_4
      bc_run
  · -- Panic: drop of a
    bc_end '_6 '_1
    bc_clean
    bc_drop_glue
    bc_step
    -- Ok (Panic aborts)
    bc_run

set_option maxHeartbeats 4000000 in
theorem borrowChecks_mut_borrow_after_borrow' (ext : Externals) :
    ∀ hwf : Fn.mut_borrow_after_borrow.WellFormed (decls ext), Fn.mut_borrow_after_borrow.BorrowChecks (decls ext) hwf := by
  bc_function
  bc_run
  -- _x_4 = &(*a).0 ('_1)
  bc_fresh '_1
  bc_step with '_1 '_1
  -- _y_5 = &mut (*a).1 ('_3)
  bc_fresh '_3
  bc_step with '_3 '_3
  bc_end '_3
  bc_clean
  -- _7 = &*_x_4 ('_6, the lifetime argument of the call)
  bc_fresh '_6
  bc_constraint '_6 '_1
  bc_step with '_1 '_6
  bc_constraint '_6 'static
  bc_step
  bc_step
  · -- Ok
    bc_end '_6 '_1
    bc_clean
    bc_run
    -- drop of a
    bc_drop_glue
    bc_step
    · -- Ok
      bc_run
    · -- Panic
      bc_end '_1 '_3 '_4
      bc_run
  · -- Panic: drop of a
    bc_end '_6 '_1
    bc_clean
    bc_drop_glue
    bc_step
    -- Ok (Panic aborts)
    bc_run

set_option maxHeartbeats 4000000 in
theorem borrowChecks_copy_after_move_nested' (ext : Externals) :
    ∀ hwf : Fn.copy_after_move_nested.WellFormed (decls ext), Fn.copy_after_move_nested.BorrowChecks (decls ext) hwf := by
  bc_function
  bc_run
  -- drop of _x_6
  bc_drop_glue
  bc_step
  · -- Ok
    bc_run
    -- free the box (*a).0 through '_5, then the box a through '_1
    bc_fresh '_5
    bc_drop '_5
    bc_step
    bc_end '_5
    bc_clean
    bc_fresh '_1
    bc_drop '_1
    bc_step
    bc_end '_1
    bc_clean
    bc_run
  · -- Panic
    -- free the box (*a).0 through '_8, then the box a through '_7
    bc_fresh '_8
    bc_drop '_8
    bc_step
    bc_end '_8
    bc_clean
    bc_fresh '_7
    bc_drop '_7
    bc_step
    bc_end '_7
    bc_clean
    bc_run

-- a large environment (more than 70 locals): a larger budget
set_option maxHeartbeats 40000000 in
theorem borrowChecks_move_after_move_nested' (ext : Externals) :
    ∀ hwf : Fn.move_after_move_nested.WellFormed (decls ext), Fn.move_after_move_nested.BorrowChecks (decls ext) hwf := by
  bc_function
  bc_run
  -- drop of _y_8
  bc_drop_glue
  bc_step
  · -- Ok: drop of _x_7
    bc_run
    bc_drop_glue
    bc_step
    · -- Ok
      bc_run
      -- free the box (*a).0 through '_5, then the box a through '_1
      bc_fresh '_5
      bc_drop '_5
      bc_step
      bc_end '_5
      bc_clean
      bc_fresh '_1
      bc_drop '_1
      bc_step
      bc_end '_1
      bc_clean
      bc_run
    · -- Panic
      -- free the box (*a).0 through '_8, then the box a through '_7
      bc_fresh '_8
      bc_drop '_8
      bc_step
      bc_end '_8
      bc_clean
      bc_fresh '_7
      bc_drop '_7
      bc_step
      bc_end '_7
      bc_clean
      bc_run
  · -- Panic: drop of _x_7
    bc_drop_glue
    bc_step
    · -- Ok
      -- free the box (*a).0 through '_8, then the box a through '_7
      bc_fresh '_8
      bc_drop '_8
      bc_step
      bc_end '_8
      bc_clean
      bc_fresh '_7
      bc_drop '_7
      bc_step
      bc_end '_7
      bc_clean
      bc_run
    · -- Panic: abort
      bc_run

set_option maxHeartbeats 4000000 in
theorem borrowChecks_borrow_after_move_nested' (ext : Externals) :
    ∀ hwf : Fn.borrow_after_move_nested.WellFormed (decls ext), Fn.borrow_after_move_nested.BorrowChecks (decls ext) hwf := by
  bc_function
  bc_run
  -- _y_7 = &(*a).1 ('_1)
  bc_fresh '_1
  bc_step with '_1 '_1
  bc_end '_1
  bc_clean
  bc_run
  -- drop of _x_6
  bc_drop_glue
  bc_step
  · -- Ok
    bc_run
    -- free the box (*a).0 through '_7, then the box a through '_3
    bc_fresh '_7
    bc_drop '_7
    bc_step
    bc_end '_7
    bc_clean
    bc_fresh '_3
    bc_drop '_3
    bc_step
    bc_end '_3
    bc_clean
    bc_run
  · -- Panic
    -- free the box (*a).0 through '_10, then the box a through '_9
    bc_fresh '_10
    bc_drop '_10
    bc_step
    bc_end '_10
    bc_clean
    bc_fresh '_9
    bc_drop '_9
    bc_step
    bc_end '_9
    bc_clean
    bc_run

-- a large environment (more than 70 locals): a larger budget
set_option maxHeartbeats 40000000 in
theorem borrowChecks_move_after_borrow_nested' (ext : Externals) :
    ∀ hwf : Fn.move_after_borrow_nested.WellFormed (decls ext), Fn.move_after_borrow_nested.BorrowChecks (decls ext) hwf := by
  bc_function
  bc_run
  -- _x_7 = &(*(*a).0).0 ('_1)
  bc_fresh '_1
  bc_step with '_1 '_1
  bc_run
  -- _10 = &*_x_7 ('_9, the lifetime argument of the call)
  bc_fresh '_9
  bc_constraint '_9 '_1
  bc_step with '_1 '_9
  bc_constraint '_9 'static
  bc_step
  bc_step
  · -- Ok
    bc_end '_9 '_1
    bc_clean
    bc_run
    -- drop of _y_8
    bc_drop_glue
    bc_step
    · -- Ok: drop of (*a).0
      bc_run
      bc_drop_glue
      bc_step
      · -- Ok: free the box a through _11 ('_4)
        bc_run
        bc_fresh '_4
        bc_drop '_4
        bc_step
        bc_end '_4
        bc_clean
        bc_run
      · -- Panic: free the box a through _13 ('_5)
        bc_fresh '_5
        bc_drop '_5
        bc_step
        bc_end '_5
        bc_clean
        bc_run
    · -- Panic: drop of (*a).0
      bc_drop_glue
      bc_step
      · -- Ok: free the box a through _15 ('_6)
        bc_fresh '_6
        bc_drop '_6
        bc_step
        bc_end '_6
        bc_clean
        bc_run
      · -- Panic: abort
        bc_run
  · -- Panic: drop of _y_8
    bc_end '_9 '_1
    bc_clean
    bc_drop_glue
    bc_step
    · -- Ok: drop of (*a).0
      bc_drop_glue
      bc_step
      · -- Ok: free the box a through _15 ('_6)
        bc_fresh '_6
        bc_drop '_6
        bc_step
        bc_end '_6
        bc_clean
        bc_run
      · -- Panic: abort
        bc_run
    · -- Panic: abort
      bc_run

set_option maxHeartbeats 4000000 in
theorem borrowChecks_copy_after_mut_borrow_nested' (ext : Externals) :
    ∀ hwf : Fn.copy_after_mut_borrow_nested.WellFormed (decls ext), Fn.copy_after_mut_borrow_nested.BorrowChecks (decls ext) hwf := by
  bc_function
  bc_run
  -- _x_6 = &mut (*(*a).0).0 ('_1)
  bc_fresh '_1
  bc_step with '_1 '_1
  bc_run
  -- _9 = &two_phase *_x_6: activation lifetime '_x, borrow lifetime '_4
  bc_fresh '_x
  bc_fresh '_4
  bc_constraint '_x '_4
  bc_constraint '_4 '_1
  bc_step with '_x '_4
  bc_end '_x
  bc_clean
  bc_constraint '_4 'static
  bc_step
  bc_step
  · -- Ok
    bc_end '_4 '_1
    bc_clean
    bc_run
    -- drop of a
    bc_drop_glue
    bc_step
    · -- Ok
      bc_run
    · -- Panic
      bc_end '_1 '_2
      bc_run
  · -- Panic: drop of a
    bc_end '_4 '_1
    bc_clean
    bc_drop_glue
    bc_step
    -- Ok (Panic aborts)
    bc_run

-- a large environment (more than 70 locals): a larger budget
set_option maxHeartbeats 40000000 in
theorem borrowChecks_move_after_mut_borrow_nested' (ext : Externals) :
    ∀ hwf : Fn.move_after_mut_borrow_nested.WellFormed (decls ext), Fn.move_after_mut_borrow_nested.BorrowChecks (decls ext) hwf := by
  bc_function
  bc_run
  -- _x_7 = &mut (*(*a).0).0 ('_1)
  bc_fresh '_1
  bc_step with '_1 '_1
  bc_run
  -- _10 = &two_phase *_x_7: activation lifetime '_x, borrow lifetime '_9
  bc_fresh '_x
  bc_fresh '_9
  bc_constraint '_x '_9
  bc_constraint '_9 '_1
  bc_step with '_x '_9
  bc_end '_x
  bc_clean
  bc_constraint '_9 'static
  bc_step
  bc_step
  · -- Ok
    bc_end '_9 '_1
    bc_clean
    bc_run
    -- drop of _y_8
    bc_drop_glue
    bc_step
    · -- Ok: drop of (*a).0
      bc_run
      bc_drop_glue
      bc_step
      · -- Ok: free the box a through _11 ('_4)
        bc_run
        bc_fresh '_4
        bc_drop '_4
        bc_step
        bc_end '_4
        bc_clean
        bc_run
      · -- Panic: free the box a through _13 ('_5)
        bc_fresh '_5
        bc_drop '_5
        bc_step
        bc_end '_5
        bc_clean
        bc_run
    · -- Panic: drop of (*a).0
      bc_drop_glue
      bc_step
      · -- Ok: free the box a through _15 ('_6)
        bc_fresh '_6
        bc_drop '_6
        bc_step
        bc_end '_6
        bc_clean
        bc_run
      · -- Panic: abort
        bc_run
  · -- Panic: drop of _y_8
    bc_end '_9 '_1
    bc_clean
    bc_drop_glue
    bc_step
    · -- Ok: drop of (*a).0
      bc_drop_glue
      bc_step
      · -- Ok: free the box a through _15 ('_6)
        bc_fresh '_6
        bc_drop '_6
        bc_step
        bc_end '_6
        bc_clean
        bc_run
      · -- Panic: abort
        bc_run
    · -- Panic: abort
      bc_run

set_option maxHeartbeats 4000000 in
theorem borrowChecks_borrow_after_mut_borrow_nested' (ext : Externals) :
    ∀ hwf : Fn.borrow_after_mut_borrow_nested.WellFormed (decls ext), Fn.borrow_after_mut_borrow_nested.BorrowChecks (decls ext) hwf := by
  bc_function
  bc_run
  -- _x_6 = &mut (*(*a).0).0 ('_1)
  bc_fresh '_1
  bc_step with '_1 '_1
  -- _y_7 = &(*a).1 ('_3)
  bc_fresh '_3
  bc_step with '_3 '_3
  bc_end '_3
  bc_clean
  -- _9 = &two_phase *_x_6: activation lifetime '_x, borrow lifetime '_6
  bc_fresh '_x
  bc_fresh '_6
  bc_constraint '_x '_6
  bc_constraint '_6 '_1
  bc_step with '_x '_6
  bc_end '_x
  bc_clean
  bc_constraint '_6 'static
  bc_step
  bc_step
  · -- Ok
    bc_end '_6 '_1
    bc_clean
    bc_run
    -- drop of a
    bc_drop_glue
    bc_step
    · -- Ok
      bc_run
    · -- Panic
      bc_end '_1 '_3 '_4
      bc_run
  · -- Panic: drop of a
    bc_end '_6 '_1
    bc_clean
    bc_drop_glue
    bc_step
    -- Ok (Panic aborts)
    bc_run

set_option maxHeartbeats 4000000 in
theorem borrowChecks_mut_borrow_after_borrow_nested' (ext : Externals) :
    ∀ hwf : Fn.mut_borrow_after_borrow_nested.WellFormed (decls ext), Fn.mut_borrow_after_borrow_nested.BorrowChecks (decls ext) hwf := by
  bc_function
  bc_run
  -- _x_6 = &(*(*a).0).0 ('_1)
  bc_fresh '_1
  bc_step with '_1 '_1
  -- _y_7 = &mut (*a).1 ('_3)
  bc_fresh '_3
  bc_step with '_3 '_3
  bc_end '_3
  bc_clean
  -- _9 = &*_x_6 ('_6, the lifetime argument of the call)
  bc_fresh '_6
  bc_constraint '_6 '_1
  bc_step with '_1 '_6
  bc_constraint '_6 'static
  bc_step
  bc_step
  · -- Ok
    bc_end '_6 '_1
    bc_clean
    bc_run
    -- drop of a
    bc_drop_glue
    bc_step
    · -- Ok
      bc_run
    · -- Panic
      bc_end '_1 '_3 '_4
      bc_run
  · -- Panic: drop of a
    bc_end '_6 '_1
    bc_clean
    bc_drop_glue
    bc_step
    -- Ok (Panic aborts)
    bc_run

set_option maxHeartbeats 4000000 in
theorem borrowChecks_main' (ext : Externals) :
    ∀ hwf : Fn.main.WellFormed (decls ext), Fn.main.BorrowChecks (decls ext) hwf := by
  bc_function
  bc_run

set_option maxHeartbeats 4000000 in
theorem borrowChecks_use_mut' (ext : Externals) :
    ∀ hwf : Fn.use_mut.WellFormed (decls ext), Fn.use_mut.BorrowChecks (decls ext) hwf := by
  bc_function
  bc_run

set_option maxHeartbeats 4000000 in
theorem borrowChecks_use_imm' (ext : Externals) :
    ∀ hwf : Fn.use_imm.WellFormed (decls ext), Fn.use_imm.BorrowChecks (decls ext) hwf := by
  bc_function
  bc_run

theorem borrowChecks' (ext : Externals) (h_wf : ext.WellFormed) (h : ext.BorrowChecks) :
    (decls ext).BorrowChecks := by
  bc_borrow_checks h using wellFormed' ext h_wf, borrowChecks_copy_after_move' ext, borrowChecks_move_after_move' ext, borrowChecks_borrow_after_move' ext, borrowChecks_move_after_borrow' ext, borrowChecks_copy_after_mut_borrow' ext, borrowChecks_move_after_mut_borrow' ext, borrowChecks_borrow_after_mut_borrow' ext, borrowChecks_mut_borrow_after_borrow' ext, borrowChecks_copy_after_move_nested' ext, borrowChecks_move_after_move_nested' ext, borrowChecks_borrow_after_move_nested' ext, borrowChecks_move_after_borrow_nested' ext, borrowChecks_copy_after_mut_borrow_nested' ext, borrowChecks_move_after_mut_borrow_nested' ext, borrowChecks_borrow_after_mut_borrow_nested' ext, borrowChecks_mut_borrow_after_borrow_nested' ext, borrowChecks_main' ext, borrowChecks_use_mut' ext, borrowChecks_use_imm' ext

end BorrowCheck.Tests.Borrowck.BorrowckBoxSensitivity
