import BorrowCheck.Tests.Borrowck.BorrowckBoxSensitivity.Proofs
import BorrowCheck.BL.Typing.FragTac.Tactic

namespace BorrowCheck.Tests.Borrowck.BorrowckBoxSensitivity


open BorrowCheck.BC.Tactics.Frag
open BorrowCheck.BC.Tactics (killSetB killSet_eq_killSetB)

open Lean Meta Elab Tactic BorrowCheck.BC

set_option maxHeartbeats 40000000 in
theorem frag_borrowChecks_move_after_borrow' (ext : Externals) :
    ∀ hwf : Fn.move_after_borrow.WellFormed (decls ext), Fn.move_after_borrow.BorrowChecksF (decls ext) hwf := by
  bcf_function
  bcf_run
  -- _x_5 = &(*a).0 ('_1)
  bcf_fresh '_1
  bcf_step with '_1 '_1
  bcf_run
  -- _8 = &*_x_5 ('_9, the lifetime argument of the call)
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
    -- drop of _y_6
    bcf_drop_glue
    bcf_step
    · -- Ok: drop of (*a).0
      bcf_run
      bcf_drop_glue
      bcf_step
      · -- Ok: free the box a through _9 ('_4)
        bcf_run
        bcf_fresh '_4
        bcf_drop '_4
        bcf_step
        bcf_end '_4
        bcf_clean
        bcf_run
      · -- Panic: free the box a through _11 ('_5)
        bcf_fresh '_5
        bcf_drop '_5
        bcf_step
        bcf_end '_5
        bcf_clean
        bcf_run
    · -- Panic: drop of (*a).0
      bcf_drop_glue
      bcf_step
      · -- Ok: free the box a through _13 ('_6)
        bcf_fresh '_6
        bcf_drop '_6
        bcf_step
        bcf_end '_6
        bcf_clean
        bcf_run
      · -- Panic: abort
        bcf_run
  · -- Panic: drop of _y_6
    bcf_end '_9 '_1
    bcf_clean
    bcf_drop_glue
    bcf_step
    · -- Ok: drop of (*a).0
      bcf_drop_glue
      bcf_step
      · -- Ok: free the box a through _13 ('_6)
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

set_option maxHeartbeats 40000000 in
theorem frag_borrowChecks_move_after_mut_borrow_nested' (ext : Externals) :
    ∀ hwf : Fn.move_after_mut_borrow_nested.WellFormed (decls ext), Fn.move_after_mut_borrow_nested.BorrowChecksF (decls ext) hwf := by
  bcf_function
  bcf_run
  -- _x_7 = &mut (*(*a).0).0 ('_1)
  bcf_fresh '_1
  bcf_step with '_1 '_1
  bcf_run
  -- _10 = &two_phase *_x_7: activation lifetime '_x, borrow lifetime '_9
  bcf_fresh '_x
  bcf_fresh '_9
  bcf_constraint '_x '_9
  bcf_constraint '_9 '_1
  bcf_step with '_x '_9
  bcf_end '_x
  bcf_clean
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
theorem frag_borrowChecks_copy_after_mut_borrow_nested' (ext : Externals) :
    ∀ hwf : Fn.copy_after_mut_borrow_nested.WellFormed (decls ext), Fn.copy_after_mut_borrow_nested.BorrowChecksF (decls ext) hwf := by
  bcf_function
  bcf_run
  -- _x_6 = &mut (*(*a).0).0 ('_1)
  bcf_fresh '_1
  bcf_step with '_1 '_1
  bcf_run
  -- _9 = &two_phase *_x_6: activation lifetime '_x, borrow lifetime '_4
  bcf_fresh '_x
  bcf_fresh '_4
  bcf_constraint '_x '_4
  bcf_constraint '_4 '_1
  bcf_step with '_x '_4
  bcf_end '_x
  bcf_clean
  bcf_constraint '_4 'static
  bcf_step
  bcf_step
  · -- Ok
    bcf_end '_4 '_1
    bcf_clean
    bcf_run
    -- drop of a
    bcf_drop_glue
    bcf_step
    · -- Ok
      bcf_run
    · -- Panic
      bcf_end '_1 '_2
      bcf_run
  · -- Panic: drop of a
    bcf_end '_4 '_1
    bcf_clean
    bcf_drop_glue
    bcf_step
    -- Ok (Panic aborts)
    bcf_run

-- a large environment (more than 70 locals): a larger budget

set_option maxHeartbeats 4000000 in
theorem frag_borrowChecks_use_mut' (ext : Externals) :
    ∀ hwf : Fn.use_mut.WellFormed (decls ext), Fn.use_mut.BorrowChecksF (decls ext) hwf := by
  bcf_function
  bcf_run

end BorrowCheck.Tests.Borrowck.BorrowckBoxSensitivity
