import BorrowCheck.Tests.Nll.Issue48070.Crate
import BorrowCheck.BC.Tactics.WellFormed

namespace BorrowCheck.Tests.Nll.Issue48070

open BorrowCheck.BC.Tactics

-- the proofs grow with the size of the crate
set_option maxHeartbeats 4000000 in
theorem wellFormed' (ext : Externals) (h : ext.WellFormed) : (decls ext).WellFormed := by
  bc_wf h

set_option maxHeartbeats 4000000 in
theorem borrowChecks_main' (ext : Externals) :
    ∀ hwf : Fn.main.WellFormed (decls ext), Fn.main.BorrowChecks (decls ext) hwf := by
  bc_function
  bc_step                       -- _0 = ()
  bc_step                       -- foo = Foo(0u32)
  bc_step                       -- _5 = 22i32
  bc_step                       -- _c0 = copy _5
  -- forget the constructor of foo, so that the borrows of foo have the type
  -- of the parameters of twiddle and twaddle
  bc_reorg { foo : Foo }
  -- switch _c0, joined with foo mutably borrowed by _4 for '_2 (the
  -- lifetimes of the calls are fused with '_2)
  bc_join with '_2 where '_2 <= 'static { foo : mut_loan '_2 Foo, _4 : &'_2 mut Foo }
  · -- 22: _4 = &mut foo ('_2)
    bc_fresh '_2
    bc_constraint '_2 'static
    bc_step with '_2 '_2
    bc_step                     -- join
  · -- 44: _7 = &two_phase foo: activation lifetime 'a, borrow lifetime '_8
    bc_fresh 'a
    bc_fresh '_8
    bc_constraint 'a '_8
    bc_step with 'a '_8
    bc_end 'a                   -- activate _7
    bc_clean
    bc_constraint '_8 'static
    bc_step                     -- _r1 = twiddle::<'static, '_8>(move _7)
    bc_step                     -- match _r1
    · bc_step                   -- Ok: _6 = move _r1.0
      -- '_8 is fused with the lifetime '_2 of the join
      bc_fresh '_2
      bc_constraint '_8 '_2
      bc_constraint '_2 '_8
      bc_collapse '_8 '_2
      bc_step with '_2 '_2      -- _4 = &mut *_6
      -- storage_dead _7 (moved out), _6 (its loan of '_2 is dead when '_2
      -- ends); their types make '_4 and '_3 live again: ended at once
      bc_storage_dead
      bc_storage_dead
      bc_end '_3 '_4
      bc_step                   -- join
    · bc_end '_8                -- Panic
      bc_clean
      bc_run
  · -- _: _9 = &two_phase foo: activation lifetime 'a, borrow lifetime '_10
    bc_fresh 'a
    bc_fresh '_10
    bc_constraint 'a '_10
    bc_step with 'a '_10
    bc_end 'a                   -- activate _9
    bc_clean
    bc_constraint '_10 'static
    bc_step                     -- _r5 = twaddle::<'static, '_10>(move _9)
    bc_step                     -- match _r5
    · bc_step                   -- Ok: _8 = move _r5.0
      -- '_10 is fused with the lifetime '_2 of the join
      bc_fresh '_2
      bc_constraint '_10 '_2
      bc_constraint '_2 '_10
      bc_collapse '_10 '_2
      bc_step with '_2 '_2      -- _4 = &mut *_8
      -- storage_dead _9 (moved out), _8 (its loan of '_2 is dead when '_2
      -- ends); their types make '_6 and '_5 live again: ended at once
      bc_storage_dead
      bc_storage_dead
      bc_end '_5 '_6
      bc_step                   -- join
    · bc_end '_10               -- Panic
      bc_clean
      bc_run
  · -- after the join: _3 = &two_phase *_4: activation lifetime 'a, borrow
    -- lifetime '_12
    bc_fresh 'a
    bc_fresh '_12
    bc_constraint 'a '_12
    bc_step with 'a '_12
    bc_end 'a                   -- activate _3
    bc_clean
    bc_constraint '_12 'static
    bc_step                     -- _r8 = emit::<'static, '_12>(move _3)
    bc_step                     -- match _r8
    · bc_step                   -- Ok: _2 = move _r8.0
      bc_end '_12 '_2
      bc_clean
      -- storage_dead _3 ('_1 live again), _5, _4 ('_2 live again), _2, foo;
      -- @out = Ok(move _0)
      bc_run
    · bc_end '_12 '_2           -- Panic
      bc_clean
      bc_run

set_option maxHeartbeats 4000000 in
theorem borrowChecks_twiddle' (ext : Externals) :
    ∀ hwf : Fn.twiddle.WellFormed (decls ext), Fn.twiddle.BorrowChecks (decls ext) hwf := by
  bc_function
  -- reborrows directly at the signature lifetime '_s0
  bc_step with '_s0 '_s0        -- _2 = &mut *self
  bc_step with '_s0 '_s0        -- _0 = &mut *_2
  -- storage_dead _2 (its type makes '_3 live again), self;
  -- @out = Ok(move _0)
  bc_run

set_option maxHeartbeats 4000000 in
theorem borrowChecks_twaddle' (ext : Externals) :
    ∀ hwf : Fn.twaddle.WellFormed (decls ext), Fn.twaddle.BorrowChecks (decls ext) hwf := by
  bc_function
  -- reborrows directly at the signature lifetime '_s0
  bc_step with '_s0 '_s0        -- _2 = &mut *self
  bc_step with '_s0 '_s0        -- _0 = &mut *_2
  -- storage_dead _2 (its type makes '_3 live again), self;
  -- @out = Ok(move _0)
  bc_run

set_option maxHeartbeats 4000000 in
theorem borrowChecks_emit' (ext : Externals) :
    ∀ hwf : Fn.emit.WellFormed (decls ext), Fn.emit.BorrowChecks (decls ext) hwf := by
  bc_function
  bc_unfold self                -- *self : Foo into its constructor
  bc_run                        -- (*self).0 += 1 with the overflow check

theorem borrowChecks' (ext : Externals) (h_wf : ext.WellFormed) (h : ext.BorrowChecks) :
    (decls ext).BorrowChecks := by
  bc_borrow_checks h using wellFormed' ext h_wf, borrowChecks_main' ext, borrowChecks_twiddle' ext, borrowChecks_twaddle' ext, borrowChecks_emit' ext

end BorrowCheck.Tests.Nll.Issue48070
