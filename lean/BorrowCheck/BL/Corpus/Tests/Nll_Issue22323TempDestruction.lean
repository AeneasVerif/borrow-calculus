import BorrowCheck.Tests.Nll.Issue22323TempDestruction.Proofs
import BorrowCheck.BL.Typing.FragTac.Tactic

namespace BorrowCheck.Tests.Nll.Issue22323TempDestruction


open BorrowCheck.BC.Tactics.Frag
open BorrowCheck.BC.Tactics (killSetB killSet_eq_killSetB)

-- names of Rust items joined with `__`
set_option linter.style.nameCheck false

-- the proofs grow with the size of the crate
set_option maxHeartbeats 4000000 in
set_option maxHeartbeats 4000000 in
theorem frag_borrowChecks_main' (ext : Externals) :
    ∀ hwf : Fn.main.WellFormed (decls ext), Fn.main.BorrowChecksF (decls ext) hwf := by
  bcf_function
  bcf_step                       -- _0 = ()
  bcf_step                       -- _r0 = construct::<'static>()
  bcf_step                       -- match _r0
  · bcf_step                     -- Ok: _4 = move _r0.0
    bcf_fresh '_5
    bcf_step with '_5 '_5        -- _3 = &_4 ('_5, the lifetime of the call)
    bcf_constraint '_5 'static
    bcf_step                     -- _r1 = borrow::<'static, '_5>(move _3)
    bcf_step                     -- match _r1
    · bcf_step                   -- Ok: _2 = move _r1.0
      -- '_5 is fused with the lifetime '_6 of the call: `bcf_step` cannot
      -- prove Borrowed<'_5> ≤ Borrowed<'_6> from '_6 ≤ '_5 (see the report)
      bcf_fresh '_6
      bcf_constraint '_6 '_5
      bcf_constraint '_5 '_6
      bcf_collapse '_5 '_6
      bcf_step                   -- leave the branch
      bcf_storage_dead           -- storage_dead(_3) (makes '_3 live)
      bcf_step                   -- _r4 = consume_borrowed::<'static, '_6>(move _2)
      bcf_step                   -- match _r4
      · bcf_step                 -- Ok: _s_1 = move _r4.0
        bcf_step                 -- leave the branch
        bcf_storage_dead         -- storage_dead(_2) (makes '_1 live)
        bcf_end '_6              -- _4 recovers its value
        bcf_clean
        bcf_storage_dead         -- storage_dead(_4)
        bcf_step                 -- _0 = ()
        -- the drop of _s_1: _d7 = &mut _s_1 ('_d7), promising ⊥(String)
        bcf_drop_glue            -- _r8 = drop_glue::<'_d7, String>(move _d7)
        bcf_step                 -- match _r8
        · -- Ok: storage_dead(_s_1); @out = Ok(move _0)
          bcf_run
        · bcf_end '_1 '_3  -- Panic: @out = Panic; return
          bcf_clean
          bcf_run
      · bcf_end '_6 '_3          -- Panic: @out = Panic; return
        bcf_clean
        bcf_run
    · bcf_end '_5                -- Panic: @out = Panic; return
      bcf_clean
      bcf_run
  · bcf_run                      -- Panic: @out = Panic; return

set_option maxHeartbeats 4000000 in
theorem frag_borrowChecks_construct' (ext : Externals) :
    ∀ hwf : Fn.construct.WellFormed (decls ext), Fn.construct.BorrowChecksF (decls ext) hwf := by
  bcf_function
  bcf_run

set_option maxHeartbeats 4000000 in
theorem frag_borrowChecks_borrow' (ext : Externals) :
    ∀ hwf : Fn.borrow.WellFormed (decls ext), Fn.borrow.BorrowChecksF (decls ext) hwf := by
  bcf_function
  bcf_run

set_option maxHeartbeats 4000000 in
theorem frag_borrowChecks_consume_borrowed' (ext : Externals) :
    ∀ hwf : Fn.consume_borrowed.WellFormed (decls ext), Fn.consume_borrowed.BorrowChecksF (decls ext) hwf := by
  bcf_function
  bcf_unfold self                -- self : Borrowed<'a> into its constructor
  -- the drop of self.0: _d0 = &mut self.0 ('_d0), promising ⊥(Guard<'a, Value>)
  bcf_drop_glue                  -- _r1 = drop_glue::<'_d0, Guard<'a, Value>>(move _d0)
  bcf_step                       -- match _r1
  · -- Ok: storage_dead(self); @out = Panic; return
    bcf_run
  · -- Panic: storage_dead(self); abort
    bcf_run

set_option maxHeartbeats 4000000 in
theorem frag_borrowChecks_impl_Drop_for_Guard__drop' (ext : Externals) :
    ∀ hwf : Fn.impl_Drop_for_Guard__drop.WellFormed (decls ext), Fn.impl_Drop_for_Guard__drop.BorrowChecksF (decls ext) hwf := by
  bcf_function
  bcf_run

end BorrowCheck.Tests.Nll.Issue22323TempDestruction
