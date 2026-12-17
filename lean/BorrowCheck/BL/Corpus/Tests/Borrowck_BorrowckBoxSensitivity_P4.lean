import BorrowCheck.Tests.Borrowck.BorrowckBoxSensitivity.Proofs
import BorrowCheck.BL.Typing.FragTac.Tactic

namespace BorrowCheck.Tests.Borrowck.BorrowckBoxSensitivity


open BorrowCheck.BC.Tactics.Frag
open BorrowCheck.BC.Tactics (killSetB killSet_eq_killSetB)

open Lean Meta Elab Tactic BorrowCheck.BC

set_option maxHeartbeats 40000000 in
theorem frag_borrowChecks_move_after_borrow_nested' (ext : Externals) :
    ∀ hwf : Fn.move_after_borrow_nested.WellFormed (decls ext), Fn.move_after_borrow_nested.BorrowChecksF (decls ext) hwf := by
  bcf_function
  bcf_run
  -- _x_7 = &(*(*a).0).0 ('_1)
  bcf_fresh '_1
  bcf_step with '_1 '_1
  bcf_run
  -- _10 = &*_x_7 ('_9, the lifetime argument of the call)
  bcf_fresh '_9
  bcf_constraint '_9 '_1
  bcf_step with '_1 '_9
  bcf_constraint '_9 'static
  bcf_step
  bcf_step
  · -- Ok
    bcf_end '_9 '_1
    bcf_clean
    bcf_run
    -- drop of _y_8
    bcf_drop_glue
    bcf_step
    · -- Ok: drop of (*a).0
      bcf_run
      bcf_drop_glue
      bcf_step
      · -- Ok: free the box a through _11 ('_4)
        bcf_run
        bcf_fresh '_4
        bcf_drop '_4
        bcf_step
        bcf_end '_4
        bcf_clean
        bcf_run
      · -- Panic: free the box a through _13 ('_5)
        bcf_fresh '_5
        bcf_drop '_5
        bcf_step
        bcf_end '_5
        bcf_clean
        bcf_run
    · -- Panic: drop of (*a).0
      bcf_drop_glue
      bcf_step
      · -- Ok: free the box a through _15 ('_6)
        bcf_fresh '_6
        bcf_drop '_6
        bcf_step
        bcf_end '_6
        bcf_clean
        bcf_run
      · -- Panic: abort
        bcf_run
  · -- Panic: drop of _y_8
    bcf_end '_9 '_1
    bcf_clean
    bcf_drop_glue
    bcf_step
    · -- Ok: drop of (*a).0
      bcf_drop_glue
      bcf_step
      · -- Ok: free the box a through _15 ('_6)
        bcf_fresh '_6
        bcf_drop '_6
        bcf_step
        bcf_end '_6
        bcf_clean
        bcf_run
      · -- Panic: abort
        bcf_run
    · -- Panic: abort
      bcf_run

set_option maxHeartbeats 4000000 in
theorem frag_borrowChecks_move_after_move' (ext : Externals) :
    ∀ hwf : Fn.move_after_move.WellFormed (decls ext), Fn.move_after_move.BorrowChecksF (decls ext) hwf := by
  bcf_function
  bcf_run
  -- drop of _y_6
  bcf_drop_glue
  bcf_step
  · -- Ok: drop of _x_5
    bcf_run
    bcf_drop_glue
    bcf_step
    · -- Ok: free the box a through _7 ('_1)
      bcf_run
      bcf_fresh '_1
      bcf_drop '_1
      bcf_step
      bcf_end '_1
      bcf_clean
      bcf_run
    · -- Panic: free the box a through _9 ('_3)
      bcf_fresh '_3
      bcf_drop '_3
      bcf_step
      bcf_end '_3
      bcf_clean
      bcf_run
  · -- Panic: drop of _x_5
    bcf_drop_glue
    bcf_step
    · -- Ok: free the box a through _9 ('_3)
      bcf_fresh '_3
      bcf_drop '_3
      bcf_step
      bcf_end '_3
      bcf_clean
      bcf_run
    · -- Panic: abort
      bcf_run

set_option maxHeartbeats 4000000 in
theorem frag_borrowChecks_borrow_after_mut_borrow' (ext : Externals) :
    ∀ hwf : Fn.borrow_after_mut_borrow.WellFormed (decls ext), Fn.borrow_after_mut_borrow.BorrowChecksF (decls ext) hwf := by
  bcf_function
  bcf_run
  -- _x_4 = &mut (*a).0 ('_1)
  bcf_fresh '_1
  bcf_step with '_1 '_1
  -- _y_5 = &(*a).1 ('_3)
  bcf_fresh '_3
  bcf_step with '_3 '_3
  bcf_end '_3
  bcf_clean
  -- _7 = &two_phase *_x_4: activation lifetime '_x, borrow lifetime '_6
  bcf_fresh '_x
  bcf_fresh '_6
  bcf_constraint '_x '_6
  bcf_constraint '_6 '_1
  bcf_step with '_x '_6
  bcf_end '_x
  bcf_clean
  bcf_constraint '_6 'static
  bcf_step
  bcf_step
  · -- Ok
    bcf_end '_6 '_1
    bcf_clean
    bcf_run
    -- drop of a
    bcf_drop_glue
    bcf_step
    · -- Ok
      bcf_run
    · -- Panic
      bcf_end '_1 '_3 '_4
      bcf_run
  · -- Panic: drop of a
    bcf_end '_6 '_1
    bcf_clean
    bcf_drop_glue
    bcf_step
    -- Ok (Panic aborts)
    bcf_run

set_option maxHeartbeats 4000000 in
theorem frag_borrowChecks_borrow_after_move_nested' (ext : Externals) :
    ∀ hwf : Fn.borrow_after_move_nested.WellFormed (decls ext), Fn.borrow_after_move_nested.BorrowChecksF (decls ext) hwf := by
  bcf_function
  bcf_run
  -- _y_7 = &(*a).1 ('_1)
  bcf_fresh '_1
  bcf_step with '_1 '_1
  bcf_end '_1
  bcf_clean
  bcf_run
  -- drop of _x_6
  bcf_drop_glue
  bcf_step
  · -- Ok
    bcf_run
    -- free the box (*a).0 through '_7, then the box a through '_3
    bcf_fresh '_7
    bcf_drop '_7
    bcf_step
    bcf_end '_7
    bcf_clean
    bcf_fresh '_3
    bcf_drop '_3
    bcf_step
    bcf_end '_3
    bcf_clean
    bcf_run
  · -- Panic
    -- free the box (*a).0 through '_10, then the box a through '_9
    bcf_fresh '_10
    bcf_drop '_10
    bcf_step
    bcf_end '_10
    bcf_clean
    bcf_fresh '_9
    bcf_drop '_9
    bcf_step
    bcf_end '_9
    bcf_clean
    bcf_run

-- a large environment (more than 70 locals): a larger budget

set_option maxHeartbeats 4000000 in
theorem frag_borrowChecks_main' (ext : Externals) :
    ∀ hwf : Fn.main.WellFormed (decls ext), Fn.main.BorrowChecksF (decls ext) hwf := by
  bcf_function
  bcf_run

end BorrowCheck.Tests.Borrowck.BorrowckBoxSensitivity
