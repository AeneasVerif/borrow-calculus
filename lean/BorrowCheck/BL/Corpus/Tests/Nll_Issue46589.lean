import BorrowCheck.Tests.Nll.Issue46589.Proofs
import BorrowCheck.BL.Typing.FragTac.Tactic

namespace BorrowCheck.Tests.Nll.Issue46589


open BorrowCheck.BC.Tactics.Frag
open BorrowCheck.BC.Tactics (killSetB killSet_eq_killSetB)

-- the proofs grow with the size of the crate
set_option maxHeartbeats 4000000 in
set_option maxHeartbeats 4000000 in
theorem frag_borrowChecks_main' (ext : Externals) :
    ∀ hwf : Fn.main.WellFormed (decls ext), Fn.main.BorrowChecksF (decls ext) hwf := by
  bcf_function
  bcf_run

set_option maxHeartbeats 4000000 in
theorem frag_borrowChecks_get_self' (ext : Externals) :
    ∀ hwf : Fn.get_self.WellFormed (decls ext), Fn.get_self.BorrowChecksF (decls ext) hwf := by
  bcf_function
  -- _2 = &two_phase *self: activation lifetime 'a, borrow lifetime '_s0
  bcf_fresh 'a
  bcf_constraint 'a '_s0
  bcf_step with 'a '_s0
  bcf_end 'a                     -- activate the reserved borrow
  bcf_clean
  bcf_fresh '_8
  bcf_step                       -- _0 = Option::<'_8>::Some(move _2)
  bcf_end '_8
  bcf_clean
  bcf_run                        -- storage_dead(_2), storage_dead(self); @out = Ok(move _0)

set_option maxHeartbeats 4000000 in
theorem frag_borrowChecks_new_self' (ext : Externals) :
    ∀ hwf : Fn.new_self.WellFormed (decls ext), Fn.new_self.BorrowChecksF (decls ext) hwf := by
  bcf_function
  -- reborrows directly at the signature lifetime '_s0
  bcf_step with '_s0 '_s0        -- _2 = &mut *self
  bcf_step with '_s0 '_s0        -- _0 = &mut *_2
  bcf_run                        -- storage_dead(_2), storage_dead(self); @out = Ok(move _0)

set_option maxHeartbeats 4000000 in
theorem frag_borrowChecks_trigger_bug' (ext : Externals) :
    ∀ hwf : Fn.trigger_bug.WellFormed (decls ext), Fn.trigger_bug.BorrowChecksF (decls ext) hwf := by
  bcf_function
  bcf_step                       -- _0 = ()
  bcf_fresh '_6
  bcf_step with '_6 '_6          -- _3 = &mut *self
  bcf_fresh '_4
  bcf_step with '_4 '_4          -- other = &mut _3
  -- _7 = &two_phase **other: activation lifetime 'a, borrow lifetime '_24
  bcf_fresh 'a
  bcf_fresh '_24
  bcf_constraint 'a '_24
  bcf_step with 'a '_24
  bcf_end 'a                     -- activate the reserved borrow
  bcf_clean
  bcf_constraint '_24 'static
  bcf_step                       -- _r0 = get_self::<'static, '_24>(move _7)
  bcf_step                       -- match _r0
  · bcf_step                     -- Ok: _6 = move _r0.0
    bcf_step
    bcf_storage_dead             -- storage_dead(_7)
    bcf_end '_14                 -- the lifetime of the type of _7
    -- match _6, joined: in both branches *other holds a loan of '_24, and _5
    -- reborrows it at 'e ≤ '_24
    bcf_join with '_24 '_4 '_6 'e where '_24 <= 'static, 'e <= '_24
      { _5 : &'e mut Foo, _6 : ⊥(Option<&'_24 mut Foo>) }
    · -- None: _6 holds no borrow of '_24, which can end: the loan of '_24
      -- in **other is dead (Polonius accepts this case, NLL rejects it)
      bcf_end '_24
      bcf_clean
      -- _10 = &two_phase **other: activation lifetime 'b, borrow lifetime '_27
      bcf_fresh 'b
      bcf_fresh '_27
      bcf_constraint 'b '_27
      bcf_step with 'b '_27
      bcf_end 'b                 -- activate the reserved borrow
      bcf_clean
      bcf_constraint '_27 'static
      bcf_step                   -- _r4 = new_self::<'static, '_27>(move _10)
      bcf_step                   -- match _r4
      · bcf_step                 -- Ok: _9 = move _r4.0
        bcf_step
        bcf_fresh 'e
        bcf_step with 'e 'e      -- _5 = &mut *_9
        bcf_storage_dead         -- storage_dead(_10)
        bcf_end '_17             -- the lifetime of the type of _10
        -- storage_dead(_9) while _5 reborrows *_9: 'e ≤ '_27
        bcf_constraint 'e '_27
        bcf_storage_dead
        bcf_end '_16             -- the lifetime of the type of _9
        -- '_24 has ended, so it is fresh again: rename '_27 into '_24
        bcf_fresh '_24
        bcf_constraint '_24 '_27
        bcf_constraint '_27 '_24
        bcf_collapse '_27 '_24
        bcf_step                 -- end of the branch: rejoin
      · bcf_end '_27 '_4 '_6     -- Panic
        bcf_clean
        bcf_run
    · -- Some
      bcf_step                   -- s = move _6.0
      bcf_fresh 'e
      bcf_step with 'e 'e        -- _5 = &mut *s
      -- storage_dead(s) while _5 reborrows *s: 'e ≤ '_24
      bcf_constraint 'e '_24
      bcf_storage_dead
      bcf_end '_15               -- the lifetime of the type of s
      bcf_step                   -- end of the branch: rejoin
    · -- after the match, from the join
      bcf_fresh 'f
      bcf_step with 'f 'f        -- _4 = &mut *_5
      -- *other = move _4: overwriting *other requires its loan of '_24 to
      -- be dead when '_6 ends: '_24 ≤ '_6
      bcf_constraint '_24 '_6
      bcf_step
      bcf_storage_dead           -- storage_dead(_4)
      bcf_end '_7                -- the lifetime of the type of _4
      bcf_storage_dead           -- storage_dead(_6)
      bcf_end '_12               -- the lifetime of the type of _6
      -- storage_dead(_5) while *other reborrows *_5: 'f ≤ 'e
      bcf_constraint 'f 'e
      bcf_storage_dead
      bcf_end '_8                -- the lifetime of the type of _5
      bcf_step                   -- c = move other
      bcf_step                   -- _0 = ()
      -- the borrows of *self end
      bcf_end '_4 '_6 '_24 'e 'f
      bcf_clean
      bcf_run                    -- storage_dead(c, _3, other, self); @out = Ok(move _0)
  · bcf_end '_24 '_4 '_6         -- Panic
    bcf_clean
    bcf_run

end BorrowCheck.Tests.Nll.Issue46589
