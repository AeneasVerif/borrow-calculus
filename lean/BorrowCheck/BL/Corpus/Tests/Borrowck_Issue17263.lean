import BorrowCheck.Tests.Borrowck.Issue17263.Proofs
import BorrowCheck.BL.Typing.FragTac.Tactic

namespace BorrowCheck.Tests.Borrowck.Issue17263


open BorrowCheck.BC.Tactics.Frag
open BorrowCheck.BC.Tactics (killSetB killSet_eq_killSetB)

-- the proofs grow with the size of the crate
set_option maxHeartbeats 4000000 in
set_option maxHeartbeats 4000000 in
theorem frag_borrowChecks_main' (ext : Externals) :
    ∀ hwf : Fn.main.WellFormed (decls ext), Fn.main.BorrowChecksF (decls ext) hwf := by
  bcf_function
  -- _0 = (); _2 = Foo(1isize, 2isize); x = Box::new(move _2); storage_dead(_2)
  bcf_step
  bcf_step
  bcf_step
  bcf_storage_dead
  -- _6 = &mut (*x).0 ('_7); _7 = &mut (*x).1 ('_8)
  bcf_fresh '_7
  bcf_step with '_7 '_7
  bcf_fresh '_8
  bcf_step with '_8 '_8
  -- _5 = (move _6, move _7); storage_dead(_7); storage_dead(_6)
  bcf_step
  bcf_storage_dead
  bcf_storage_dead
  -- a = move _5.0; b = move _5.1; storage_dead(_5) (makes '_5 '_6 live: they end)
  bcf_step
  bcf_step
  bcf_storage_dead
  bcf_end '_5 '_6
  -- _9 = Foo(1isize, 2isize); foo = Box::new(move _9); storage_dead(_9)
  bcf_step
  bcf_step
  bcf_storage_dead
  -- _13 = &mut (*foo).0 ('_16); _14 = &(*foo).1 ('_17)
  bcf_fresh '_16
  bcf_step with '_16 '_16
  bcf_fresh '_17
  bcf_step with '_17 '_17
  -- _12 = (move _13, move _14); storage_dead(_14); storage_dead(_13)
  bcf_step
  bcf_storage_dead
  bcf_storage_dead
  -- c = move _12.0; d = copy _12.1; storage_dead(_12) (makes '_14 '_15 live:
  -- they end)
  bcf_step
  bcf_step
  bcf_storage_dead
  bcf_end '_14 '_15
  -- _16 = &*d, a shared reborrow of *d ('_32 ≤ '_17)
  bcf_fresh '_32
  bcf_constraint '_32 '_17
  bcf_constraint '_32 'static
  bcf_step with '_17 '_32
  -- _r9 = use_imm::<'static, '_32, isize>(move _16)
  bcf_step
  bcf_step
  · -- Ok: _15 = move _r9.0; end of the branch
    bcf_step
    bcf_step
    -- storage_dead(_16) (makes '_18 live); storage_dead(_15)
    bcf_storage_dead
    bcf_storage_dead
    bcf_end '_18 '_32
    -- _18 = &two_phase *c: activation lifetime 'r1, borrow lifetime '_35
    bcf_fresh 'r1
    bcf_fresh '_35
    bcf_constraint 'r1 '_35
    bcf_constraint '_35 '_16
    bcf_step with 'r1 '_35
    bcf_end 'r1
    bcf_clean
    -- _r16 = use_mut::<'static, '_35, isize>(move _18)
    bcf_constraint '_35 'static
    bcf_step
    bcf_step
    · -- Ok: _17 = move _r16.0; end of the branch
      bcf_step
      bcf_step
      -- storage_dead(_18) (makes '_19 live); storage_dead(_17)
      bcf_storage_dead
      bcf_storage_dead
      bcf_end '_19 '_35
      -- _20 = &two_phase *b: activation lifetime 'r2, borrow lifetime '_37
      bcf_fresh 'r2
      bcf_fresh '_37
      bcf_constraint 'r2 '_37
      bcf_constraint '_37 '_8
      bcf_step with 'r2 '_37
      bcf_end 'r2
      bcf_clean
      -- _r23 = use_mut::<'static, '_37, isize>(move _20)
      bcf_constraint '_37 'static
      bcf_step
      bcf_step
      · -- Ok: _19 = move _r23.0; end of the branch
        bcf_step
        bcf_step
        -- storage_dead(_20) (makes '_20 live); storage_dead(_19)
        bcf_storage_dead
        bcf_storage_dead
        bcf_end '_20 '_37
        -- _22 = &two_phase *a: activation lifetime 'r3, borrow lifetime '_39
        bcf_fresh 'r3
        bcf_fresh '_39
        bcf_constraint 'r3 '_39
        bcf_constraint '_39 '_7
        bcf_step with 'r3 '_39
        bcf_end 'r3
        bcf_clean
        -- _r30 = use_mut::<'static, '_39, isize>(move _22)
        bcf_constraint '_39 'static
        bcf_step
        bcf_step
        · -- Ok: _21 = move _r30.0; end of the branch
          bcf_step
          bcf_step
          -- storage_dead(_22) (makes '_21 live); storage_dead(_21)
          bcf_storage_dead
          bcf_storage_dead
          bcf_end '_21 '_39
          -- _0 = (); the borrows end; storage_dead(d); storage_dead(c)
          bcf_step
          bcf_end '_17 '_16 '_8 '_7
          bcf_clean
          bcf_storage_dead
          bcf_storage_dead
          bcf_end '_9 '_11          -- made live by storage_dead(d), (c)
          -- the drop of foo ('_d39)
          bcf_drop_glue
          bcf_step
          · -- Ok: end of the branch; storage_dead(foo), (b), (a)
            bcf_step
            bcf_storage_dead
            bcf_storage_dead
            bcf_storage_dead
            bcf_end '_1 '_2         -- made live by storage_dead(b), (a)
            -- the drop of x ('_d46)
            bcf_drop_glue
            bcf_step
            · -- Ok: end of the branch; storage_dead(x); @out = Ok(move _0); return
              bcf_step
              bcf_storage_dead
              bcf_run
            · -- Panic: @out = Panic; return
              bcf_run
          · -- Panic: the drop of x ('_d41)
            bcf_drop_glue
            bcf_step
            bcf_step
            bcf_run
        · -- Panic
          -- the borrows end
          bcf_end '_39 '_17 '_16 '_8 '_7
          bcf_clean
          -- the drop of foo ('_d31)
          bcf_drop_glue
          bcf_step
          -- end of the branch (Ok; the Panic branch aborts)
          bcf_step
          -- the drop of x ('_d33)
          bcf_drop_glue
          bcf_step
          bcf_step
          bcf_run
      · -- Panic
        -- the borrows end
        bcf_end '_37 '_17 '_16 '_8 '_7
        bcf_clean
        -- the drop of foo ('_d24)
        bcf_drop_glue
        bcf_step
        -- end of the branch (Ok; the Panic branch aborts)
        bcf_step
        -- the drop of x ('_d26)
        bcf_drop_glue
        bcf_step
        bcf_step
        bcf_run
    · -- Panic
      -- the borrows end
      bcf_end '_35 '_17 '_16 '_8 '_7
      bcf_clean
      -- the drop of foo ('_d17)
      bcf_drop_glue
      bcf_step
      -- end of the branch (Ok; the Panic branch aborts)
      bcf_step
      -- the drop of x ('_d19)
      bcf_drop_glue
      bcf_step
      bcf_step
      bcf_run
  · -- Panic
    -- the borrows end
    bcf_end '_32 '_17 '_16 '_8 '_7
    bcf_clean
    -- the drop of foo ('_d10)
    bcf_drop_glue
    bcf_step
    -- end of the branch (Ok; the Panic branch aborts)
    bcf_step
    -- the drop of x ('_d12)
    bcf_drop_glue
    bcf_step
    bcf_step
    bcf_run

set_option maxHeartbeats 4000000 in
theorem frag_borrowChecks_use_mut' (ext : Externals) :
    ∀ hwf : Fn.use_mut.WellFormed (decls ext), Fn.use_mut.BorrowChecksF (decls ext) hwf := by
  bcf_function
  bcf_run

set_option maxHeartbeats 4000000 in
theorem frag_borrowChecks_use_imm' (ext : Externals) :
    ∀ hwf : Fn.use_imm.WellFormed (decls ext), Fn.use_imm.BorrowChecksF (decls ext) hwf := by
  bcf_function
  bcf_run

end BorrowCheck.Tests.Borrowck.Issue17263
