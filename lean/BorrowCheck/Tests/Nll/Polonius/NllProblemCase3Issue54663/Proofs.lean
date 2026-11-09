import BorrowCheck.Tests.Nll.Polonius.NllProblemCase3Issue54663.Crate
import BorrowCheck.BC.Tactics.WellFormed

namespace BorrowCheck.Tests.Nll.Polonius.NllProblemCase3Issue54663

open BorrowCheck.BC.Tactics

-- the proofs grow with the size of the crate
set_option maxHeartbeats 4000000 in
theorem wellFormed' (ext : Externals) (h : ext.WellFormed) : (decls ext).WellFormed := by
  bc_wf h

set_option maxHeartbeats 4000000 in
theorem borrowChecks_foo' (ext : Externals) :
    ∀ hwf : Fn.foo.WellFormed (decls ext), Fn.foo.BorrowChecks (decls ext) hwf := by
  bc_function
  bc_fresh '_a
  bc_fresh '_15
  bc_constraint '_a '_15
  bc_constraint '_15 '_s0
  bc_step with '_a '_15         -- _3 = &two_phase *x
  bc_end '_a                    -- activate the reserved borrow
  bc_clean
  bc_constraint '_15 'static
  bc_step                       -- _r0 = bar::<'static, '_15>(move _3)
  bc_step                       -- match _r0
  · bc_step                     -- Ok: _2 = move _r0.0
    bc_step                     -- end of the branch
    bc_storage_dead             -- storage_dead(_3)
    bc_end '_10                 -- the lifetime of the type of _3
    bc_step                     -- match _2
    · -- None: _2 holds no borrow, end the first borrow of *x
      bc_end '_15
      bc_clean
      bc_storage_dead           -- storage_dead(_2)
      bc_end '_8                -- the lifetime of the type of _2
      bc_fresh '_b
      bc_fresh '_23
      bc_constraint '_b '_23
      bc_constraint '_23 '_s0
      bc_step with '_b '_23       -- _6 = &two_phase *x
      bc_end '_b                  -- activate the reserved borrow
      bc_clean
      bc_constraint '_23 'static
      bc_step                     -- _r5 = bar::<'static, '_23>(move _6)
      bc_step                     -- match _r5
      · bc_step                   -- Ok: _0 = move _r5.0
        bc_step                   -- end of the branch
        -- the result must live for '_s0: '_23 is equal to '_s0
        bc_constraint '_s0 '_23
        bc_collapse '_23 '_s0
        bc_run                    -- storage_dead(_6), storage_dead(x); @out = Ok(move _0)
      · bc_end '_23               -- Panic
        bc_clean
        bc_run
    · -- Some
      bc_step                     -- end of the branch
      bc_step                     -- y = copy _2.0
      bc_step with '_15 '_15      -- _5 = &*y
      bc_fresh '_19               -- the lifetime argument of the constructor
      bc_step                     -- _0 = Option::<&'_19 u8>::Some(move _5)
      -- the result must live for '_s0: '_15 is equal to '_s0
      bc_constraint '_s0 '_15
      bc_collapse '_15 '_s0
      bc_end '_19
      bc_clean
      bc_run                      -- storage_dead(_5, y, _2, x); @out = Ok(move _0)
  · bc_end '_15                 -- Panic
    bc_clean
    bc_run

set_option maxHeartbeats 4000000 in
theorem borrowChecks_bar' (ext : Externals) :
    ∀ hwf : Fn.bar.WellFormed (decls ext), Fn.bar.BorrowChecks (decls ext) hwf := by
  bc_function
  bc_step with '_s0 '_s0        -- _2 = &*x, at the signature lifetime '_s0
  bc_fresh '_9                  -- the lifetime argument of the constructor
  bc_step                       -- _0 = Option::<&'_9 u8>::Some(move _2)
  bc_end '_9
  bc_clean
  bc_run                        -- storage_dead(_2), storage_dead(x); @out = Ok(move _0)

theorem borrowChecks' (ext : Externals) (h_wf : ext.WellFormed) (h : ext.BorrowChecks) :
    (decls ext).BorrowChecks := by
  bc_borrow_checks h using wellFormed' ext h_wf, borrowChecks_foo' ext, borrowChecks_bar' ext

end BorrowCheck.Tests.Nll.Polonius.NllProblemCase3Issue54663
