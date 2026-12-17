import BorrowCheck.Tests.Nll.Polonius.NllProblemCase3Issue54663.Proofs
import BorrowCheck.BL.Typing.FragTac.Tactic

namespace BorrowCheck.Tests.Nll.Polonius.NllProblemCase3Issue54663


open BorrowCheck.BC.Tactics.Frag

-- the proofs grow with the size of the crate
set_option maxHeartbeats 4000000 in
set_option maxHeartbeats 4000000 in
theorem frag_borrowChecks_foo' (ext : Externals) :
    ∀ hwf : Fn.foo.WellFormed (decls ext), Fn.foo.BorrowChecksF (decls ext) hwf := by
  bcf_function
  bcf_fresh '_a
  bcf_fresh '_15
  bcf_constraint '_a '_15
  bcf_constraint '_15 '_s0
  bcf_step with '_a '_15         -- _3 = &two_phase *x
  bcf_end '_a                    -- activate the reserved borrow
  bcf_clean
  bcf_constraint '_15 'static
  bcf_step                       -- _r0 = bar::<'static, '_15>(move _3)
  bcf_step                       -- match _r0
  · bcf_step                     -- Ok: _2 = move _r0.0
    bcf_step                     -- end of the branch
    bcf_storage_dead             -- storage_dead(_3)
    bcf_end '_10                 -- the lifetime of the type of _3
    bcf_step                     -- match _2
    · -- None: _2 holds no borrow, end the first borrow of *x
      bcf_end '_15
      bcf_clean
      bcf_storage_dead           -- storage_dead(_2)
      bcf_end '_8                -- the lifetime of the type of _2
      bcf_fresh '_b
      bcf_fresh '_23
      bcf_constraint '_b '_23
      bcf_constraint '_23 '_s0
      bcf_step with '_b '_23       -- _6 = &two_phase *x
      bcf_end '_b                  -- activate the reserved borrow
      bcf_clean
      bcf_constraint '_23 'static
      bcf_step                     -- _r5 = bar::<'static, '_23>(move _6)
      bcf_step                     -- match _r5
      · bcf_step                   -- Ok: _0 = move _r5.0
        bcf_step                   -- end of the branch
        -- the result must live for '_s0: '_23 is equal to '_s0
        bcf_constraint '_s0 '_23
        bcf_collapse '_23 '_s0
        bcf_run                    -- storage_dead(_6), storage_dead(x); @out = Ok(move _0)
      · bcf_end '_23               -- Panic
        bcf_clean
        bcf_run
    · -- Some
      bcf_step                     -- end of the branch
      bcf_step                     -- y = copy _2.0
      bcf_step with '_15 '_15      -- _5 = &*y
      bcf_fresh '_19               -- the lifetime argument of the constructor
      bcf_step                     -- _0 = Option::<&'_19 u8>::Some(move _5)
      -- the result must live for '_s0: '_15 is equal to '_s0
      bcf_constraint '_s0 '_15
      bcf_collapse '_15 '_s0
      bcf_end '_19
      bcf_clean
      bcf_run                      -- storage_dead(_5, y, _2, x); @out = Ok(move _0)
  · bcf_end '_15                 -- Panic
    bcf_clean
    bcf_run

set_option maxHeartbeats 4000000 in
theorem frag_borrowChecks_bar' (ext : Externals) :
    ∀ hwf : Fn.bar.WellFormed (decls ext), Fn.bar.BorrowChecksF (decls ext) hwf := by
  bcf_function
  bcf_step with '_s0 '_s0        -- _2 = &*x, at the signature lifetime '_s0
  bcf_fresh '_9                  -- the lifetime argument of the constructor
  bcf_step                       -- _0 = Option::<&'_9 u8>::Some(move _2)
  bcf_end '_9
  bcf_clean
  bcf_run                        -- storage_dead(_2), storage_dead(x); @out = Ok(move _0)

end BorrowCheck.Tests.Nll.Polonius.NllProblemCase3Issue54663
