import BorrowCheck.Tests.Nll.Issue22323TempDestruction.Crate
import BorrowCheck.BC.Tactics.WellFormed

namespace BorrowCheck.Tests.Nll.Issue22323TempDestruction

open BorrowCheck.BC.Tactics

-- names of Rust items joined with `__`
set_option linter.style.nameCheck false

-- the proofs grow with the size of the crate
set_option maxHeartbeats 4000000 in
theorem wellFormed' (ext : Externals) (h : ext.WellFormed) : (decls ext).WellFormed := by
  bc_wf h

set_option maxHeartbeats 4000000 in
theorem borrowChecks_main' (ext : Externals) :
    ∀ hwf : Fn.main.WellFormed (decls ext), Fn.main.BorrowChecks (decls ext) hwf := by
  bc_function
  bc_step                       -- _0 = ()
  bc_step                       -- _r0 = construct::<'static>()
  bc_step                       -- match _r0
  · bc_step                     -- Ok: _4 = move _r0.0
    bc_fresh '_5
    bc_step with '_5 '_5        -- _3 = &_4 ('_5, the lifetime of the call)
    bc_constraint '_5 'static
    bc_step                     -- _r1 = borrow::<'static, '_5>(move _3)
    bc_step                     -- match _r1
    · bc_step                   -- Ok: _2 = move _r1.0
      -- '_5 is fused with the lifetime '_6 of the call: `bc_step` cannot
      -- prove Borrowed<'_5> ≤ Borrowed<'_6> from '_6 ≤ '_5 (see the report)
      bc_fresh '_6
      bc_constraint '_6 '_5
      bc_constraint '_5 '_6
      bc_collapse '_5 '_6
      bc_step                   -- leave the branch
      bc_storage_dead           -- storage_dead(_3) (makes '_3 live)
      bc_step                   -- _r4 = consume_borrowed::<'static, '_6>(move _2)
      bc_step                   -- match _r4
      · bc_step                 -- Ok: _s_1 = move _r4.0
        bc_step                 -- leave the branch
        bc_storage_dead         -- storage_dead(_2) (makes '_1 live)
        bc_end '_6              -- _4 recovers its value
        bc_clean
        bc_storage_dead         -- storage_dead(_4)
        bc_step                 -- _0 = ()
        -- the drop of _s_1: _d7 = &mut _s_1 ('_d7), promising ⊥(String)
        bc_drop_glue            -- _r8 = drop_glue::<'_d7, String>(move _d7)
        bc_step                 -- match _r8
        · -- Ok: storage_dead(_s_1); @out = Ok(move _0)
          bc_run
        · bc_end '_1 '_3  -- Panic: @out = Panic; return
          bc_clean
          bc_run
      · bc_end '_6 '_3          -- Panic: @out = Panic; return
        bc_clean
        bc_run
    · bc_end '_5                -- Panic: @out = Panic; return
      bc_clean
      bc_run
  · bc_run                      -- Panic: @out = Panic; return

set_option maxHeartbeats 4000000 in
theorem borrowChecks_construct' (ext : Externals) :
    ∀ hwf : Fn.construct.WellFormed (decls ext), Fn.construct.BorrowChecks (decls ext) hwf := by
  bc_function
  bc_run

set_option maxHeartbeats 4000000 in
theorem borrowChecks_borrow' (ext : Externals) :
    ∀ hwf : Fn.borrow.WellFormed (decls ext), Fn.borrow.BorrowChecks (decls ext) hwf := by
  bc_function
  bc_run

set_option maxHeartbeats 4000000 in
theorem borrowChecks_consume_borrowed' (ext : Externals) :
    ∀ hwf : Fn.consume_borrowed.WellFormed (decls ext), Fn.consume_borrowed.BorrowChecks (decls ext) hwf := by
  bc_function
  bc_unfold self                -- self : Borrowed<'a> into its constructor
  -- the drop of self.0: _d0 = &mut self.0 ('_d0), promising ⊥(Guard<'a, Value>)
  bc_drop_glue                  -- _r1 = drop_glue::<'_d0, Guard<'a, Value>>(move _d0)
  bc_step                       -- match _r1
  · -- Ok: storage_dead(self); @out = Panic; return
    bc_run
  · -- Panic: storage_dead(self); abort
    bc_run

set_option maxHeartbeats 4000000 in
theorem borrowChecks_impl_Drop_for_Guard__drop' (ext : Externals) :
    ∀ hwf : Fn.impl_Drop_for_Guard__drop.WellFormed (decls ext), Fn.impl_Drop_for_Guard__drop.BorrowChecks (decls ext) hwf := by
  bc_function
  bc_run

theorem borrowChecks' (ext : Externals) (h_wf : ext.WellFormed) (h : ext.BorrowChecks) :
    (decls ext).BorrowChecks := by
  bc_borrow_checks h using wellFormed' ext h_wf, borrowChecks_main' ext, borrowChecks_construct' ext, borrowChecks_borrow' ext, borrowChecks_consume_borrowed' ext, borrowChecks_impl_Drop_for_Guard__drop' ext

end BorrowCheck.Tests.Nll.Issue22323TempDestruction
