import BorrowCheck.Tests.Nll.Issue48070.Proofs
import BorrowCheck.BL.Typing.FragTac.Tactic

namespace BorrowCheck.Tests.Nll.Issue48070


open BorrowCheck.BC.Tactics.Frag
open BorrowCheck.BC.Tactics (killSetB killSet_eq_killSetB)

-- the proofs grow with the size of the crate
set_option maxHeartbeats 4000000 in
set_option maxHeartbeats 4000000 in
theorem frag_borrowChecks_main' (ext : Externals) :
    ∀ hwf : Fn.main.WellFormed (decls ext), Fn.main.BorrowChecksF (decls ext) hwf := by
  bcf_function
  bcf_step                       -- _0 = ()
  bcf_step                       -- foo = Foo(0u32)
  bcf_step                       -- _5 = 22i32
  bcf_step                       -- _c0 = copy _5
  -- forget the constructor of foo, so that the borrows of foo have the type
  -- of the parameters of twiddle and twaddle
  bcf_reorg { foo : Foo }
  -- switch _c0, joined with foo mutably borrowed by _4 for '_2 (the
  -- lifetimes of the calls are fused with '_2)
  bcf_join with '_2 where '_2 <= 'static { foo : mut_loan '_2 Foo, _4 : &'_2 mut Foo }
  · -- 22: _4 = &mut foo ('_2)
    bcf_fresh '_2
    bcf_constraint '_2 'static
    bcf_step with '_2 '_2
    bcf_step                     -- join
  · -- 44: _7 = &two_phase foo: activation lifetime 'a, borrow lifetime '_8
    bcf_fresh 'a
    bcf_fresh '_8
    bcf_constraint 'a '_8
    bcf_step with 'a '_8
    bcf_end 'a                   -- activate _7
    bcf_clean
    bcf_constraint '_8 'static
    bcf_step                     -- _r1 = twiddle::<'static, '_8>(move _7)
    bcf_step                     -- match _r1
    · bcf_step                   -- Ok: _6 = move _r1.0
      -- '_8 is fused with the lifetime '_2 of the join
      bcf_fresh '_2
      bcf_constraint '_8 '_2
      bcf_constraint '_2 '_8
      bcf_collapse '_8 '_2
      bcf_step with '_2 '_2      -- _4 = &mut *_6
      -- storage_dead _7 (moved out), _6 (its loan of '_2 is dead when '_2
      -- ends); their types make '_4 and '_3 live again: ended at once
      bcf_storage_dead
      bcf_storage_dead
      bcf_end '_3 '_4
      bcf_step                   -- join
    · bcf_end '_8                -- Panic
      bcf_clean
      bcf_run
  · -- _: _9 = &two_phase foo: activation lifetime 'a, borrow lifetime '_10
    bcf_fresh 'a
    bcf_fresh '_10
    bcf_constraint 'a '_10
    bcf_step with 'a '_10
    bcf_end 'a                   -- activate _9
    bcf_clean
    bcf_constraint '_10 'static
    bcf_step                     -- _r5 = twaddle::<'static, '_10>(move _9)
    bcf_step                     -- match _r5
    · bcf_step                   -- Ok: _8 = move _r5.0
      -- '_10 is fused with the lifetime '_2 of the join
      bcf_fresh '_2
      bcf_constraint '_10 '_2
      bcf_constraint '_2 '_10
      bcf_collapse '_10 '_2
      bcf_step with '_2 '_2      -- _4 = &mut *_8
      -- storage_dead _9 (moved out), _8 (its loan of '_2 is dead when '_2
      -- ends); their types make '_6 and '_5 live again: ended at once
      bcf_storage_dead
      bcf_storage_dead
      bcf_end '_5 '_6
      bcf_step                   -- join
    · bcf_end '_10               -- Panic
      bcf_clean
      bcf_run
  · -- after the join: _3 = &two_phase *_4: activation lifetime 'a, borrow
    -- lifetime '_12
    bcf_fresh 'a
    bcf_fresh '_12
    bcf_constraint 'a '_12
    bcf_step with 'a '_12
    bcf_end 'a                   -- activate _3
    bcf_clean
    bcf_constraint '_12 'static
    bcf_step                     -- _r8 = emit::<'static, '_12>(move _3)
    bcf_step                     -- match _r8
    · bcf_step                   -- Ok: _2 = move _r8.0
      bcf_end '_12 '_2
      bcf_clean
      -- storage_dead _3 ('_1 live again), _5, _4 ('_2 live again), _2, foo;
      -- @out = Ok(move _0)
      bcf_run
    · bcf_end '_12 '_2           -- Panic
      bcf_clean
      bcf_run

set_option maxHeartbeats 4000000 in
theorem frag_borrowChecks_twiddle' (ext : Externals) :
    ∀ hwf : Fn.twiddle.WellFormed (decls ext), Fn.twiddle.BorrowChecksF (decls ext) hwf := by
  bcf_function
  -- reborrows directly at the signature lifetime '_s0
  bcf_step with '_s0 '_s0        -- _2 = &mut *self
  bcf_step with '_s0 '_s0        -- _0 = &mut *_2
  -- storage_dead _2 (its type makes '_3 live again), self;
  -- @out = Ok(move _0)
  bcf_run

set_option maxHeartbeats 4000000 in
theorem frag_borrowChecks_twaddle' (ext : Externals) :
    ∀ hwf : Fn.twaddle.WellFormed (decls ext), Fn.twaddle.BorrowChecksF (decls ext) hwf := by
  bcf_function
  -- reborrows directly at the signature lifetime '_s0
  bcf_step with '_s0 '_s0        -- _2 = &mut *self
  bcf_step with '_s0 '_s0        -- _0 = &mut *_2
  -- storage_dead _2 (its type makes '_3 live again), self;
  -- @out = Ok(move _0)
  bcf_run

set_option maxHeartbeats 4000000 in
theorem frag_borrowChecks_emit' (ext : Externals) :
    ∀ hwf : Fn.emit.WellFormed (decls ext), Fn.emit.BorrowChecksF (decls ext) hwf := by
  bcf_function
  bcf_unfold self                -- *self : Foo into its constructor
  bcf_run                        -- (*self).0 += 1 with the overflow check

end BorrowCheck.Tests.Nll.Issue48070
