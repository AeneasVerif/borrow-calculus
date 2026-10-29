import BorrowCheck.Tests.Nll.Issue46589.Crate
import BorrowCheck.BC.Tactics.WellFormed

namespace BorrowCheck.Tests.Nll.Issue46589

open BorrowCheck.BC.Tactics

-- the proofs grow with the size of the crate
set_option maxHeartbeats 4000000 in
theorem wellFormed' (ext : Externals) (h : ext.WellFormed) : (decls ext).WellFormed := by
  bc_wf h

set_option maxHeartbeats 4000000 in
theorem borrowChecks_main' (ext : Externals) :
    ∀ hwf : Fn.main.WellFormed (decls ext), Fn.main.BorrowChecks (decls ext) hwf := by
  bc_function
  bc_run

set_option maxHeartbeats 4000000 in
theorem borrowChecks_get_self' (ext : Externals) :
    ∀ hwf : Fn.get_self.WellFormed (decls ext), Fn.get_self.BorrowChecks (decls ext) hwf := by
  bc_function
  -- _2 = &two_phase *self: activation lifetime 'a, borrow lifetime '_s0
  bc_fresh 'a
  bc_constraint 'a '_s0
  bc_step with 'a '_s0
  bc_end 'a                     -- activate the reserved borrow
  bc_clean
  bc_fresh '_8
  bc_step                       -- _0 = Option::<'_8>::Some(move _2)
  bc_end '_8
  bc_clean
  bc_run                        -- storage_dead(_2), storage_dead(self); @out = Ok(move _0)

set_option maxHeartbeats 4000000 in
theorem borrowChecks_new_self' (ext : Externals) :
    ∀ hwf : Fn.new_self.WellFormed (decls ext), Fn.new_self.BorrowChecks (decls ext) hwf := by
  bc_function
  -- reborrows directly at the signature lifetime '_s0
  bc_step with '_s0 '_s0        -- _2 = &mut *self
  bc_step with '_s0 '_s0        -- _0 = &mut *_2
  bc_run                        -- storage_dead(_2), storage_dead(self); @out = Ok(move _0)

set_option maxHeartbeats 4000000 in
theorem borrowChecks_trigger_bug' (ext : Externals) :
    ∀ hwf : Fn.trigger_bug.WellFormed (decls ext), Fn.trigger_bug.BorrowChecks (decls ext) hwf := by
  bc_function
  bc_step                       -- _0 = ()
  bc_fresh '_6
  bc_step with '_6 '_6          -- _3 = &mut *self
  bc_fresh '_4
  bc_step with '_4 '_4          -- other = &mut _3
  -- _7 = &two_phase **other: activation lifetime 'a, borrow lifetime '_24
  bc_fresh 'a
  bc_fresh '_24
  bc_constraint 'a '_24
  bc_step with 'a '_24
  bc_end 'a                     -- activate the reserved borrow
  bc_clean
  bc_constraint '_24 'static
  bc_step                       -- _r0 = get_self::<'static, '_24>(move _7)
  bc_step                       -- match _r0
  · bc_step                     -- Ok: _6 = move _r0.0
    bc_step
    bc_storage_dead             -- storage_dead(_7)
    bc_end '_14                 -- the lifetime of the type of _7
    bc_step                     -- match _6 (the branches are checked separately)
    · -- None: _6 holds no borrow of '_24, which can end: the loan of '_24
      -- in **other is dead (Polonius accepts this case, NLL rejects it)
      bc_end '_24
      bc_clean
      -- _10 = &two_phase **other: activation lifetime 'b, borrow lifetime '_27
      bc_fresh 'b
      bc_fresh '_27
      bc_constraint 'b '_27
      bc_step with 'b '_27
      bc_end 'b                 -- activate the reserved borrow
      bc_clean
      bc_constraint '_27 'static
      bc_step                   -- _r4 = new_self::<'static, '_27>(move _10)
      bc_step                   -- match _r4
      · bc_step                 -- Ok: _9 = move _r4.0
        bc_step
        bc_fresh 'e
        bc_step with 'e 'e      -- _5 = &mut *_9
        bc_storage_dead         -- storage_dead(_10)
        bc_end '_17             -- the lifetime of the type of _10
        -- storage_dead(_9) while _5 reborrows *_9: 'e ≤ '_27
        bc_constraint 'e '_27
        bc_storage_dead
        bc_end '_16             -- the lifetime of the type of _9
        bc_step                 -- end of the branch
        bc_fresh 'f
        bc_step with 'f 'f      -- _4 = &mut *_5
        -- *other = move _4: overwriting *other requires its loan of '_27 to
        -- be dead when '_6 ends: '_27 ≤ '_6
        bc_constraint '_27 '_6
        bc_step
        bc_storage_dead         -- storage_dead(_4)
        bc_end '_7              -- the lifetime of the type of _4
        bc_storage_dead         -- storage_dead(_6)
        bc_end '_12             -- the lifetime of the type of _6
        -- storage_dead(_5) while *other reborrows *_5: 'f ≤ 'e
        bc_constraint 'f 'e
        bc_storage_dead
        bc_end '_8              -- the lifetime of the type of _5
        bc_step                 -- c = move other
        bc_step                 -- _0 = ()
        -- the borrows of *self end
        bc_end '_4 '_6 '_27 'e 'f
        bc_clean
        bc_run                  -- storage_dead(c, _3, other, self); @out = Ok(move _0)
      · bc_end '_27 '_4 '_6     -- Panic
        bc_clean
        bc_run
    · -- Some
      bc_step                   -- s = move _6.0
      bc_fresh 'e
      bc_step with 'e 'e        -- _5 = &mut *s
      -- storage_dead(s) while _5 reborrows *s: 'e ≤ '_24
      bc_constraint 'e '_24
      bc_storage_dead
      bc_end '_15               -- the lifetime of the type of s
      bc_step                   -- end of the branch
      bc_fresh 'f
      bc_step with 'f 'f      -- _4 = &mut *_5
      -- *other = move _4: overwriting *other requires its loan of '_24 to
      -- be dead when '_6 ends: '_24 ≤ '_6
      bc_constraint '_24 '_6
      bc_step
      bc_storage_dead         -- storage_dead(_4)
      bc_end '_7              -- the lifetime of the type of _4
      bc_storage_dead         -- storage_dead(_6)
      bc_end '_12             -- the lifetime of the type of _6
      -- storage_dead(_5) while *other reborrows *_5: 'f ≤ 'e
      bc_constraint 'f 'e
      bc_storage_dead
      bc_end '_8              -- the lifetime of the type of _5
      bc_step                 -- c = move other
      bc_step                 -- _0 = ()
      -- the borrows of *self end
      bc_end '_4 '_6 '_24 'e 'f
      bc_clean
      bc_run                  -- storage_dead(c, _3, other, self); @out = Ok(move _0)
  · bc_end '_24 '_4 '_6         -- Panic
    bc_clean
    bc_run

theorem borrowChecks' (ext : Externals) (h : ext.BorrowChecks) : (decls ext).BorrowChecks := by
  bc_borrow_checks h using borrowChecks_main' ext, borrowChecks_get_self' ext, borrowChecks_new_self' ext, borrowChecks_trigger_bug' ext

end BorrowCheck.Tests.Nll.Issue46589
