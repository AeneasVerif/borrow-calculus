import BorrowCheck.Tests.Borrowck.Issue17263.Crate
import BorrowCheck.BC.Tactics.WellFormed

namespace BorrowCheck.Tests.Borrowck.Issue17263

open BorrowCheck.BC.Tactics

-- the proofs grow with the size of the crate
set_option maxHeartbeats 4000000 in
theorem wellFormed' (ext : Externals) (h : ext.WellFormed) : (decls ext).WellFormed := by
  bc_wf h

open Lean Meta Elab Tactic BorrowCheck.BC

set_option maxHeartbeats 4000000 in
theorem borrowChecks_main' (ext : Externals) :
    ∀ hwf : Fn.main.WellFormed (decls ext), Fn.main.BorrowChecks (decls ext) hwf := by
  bc_function
  -- _0 = (); _2 = Foo(1isize, 2isize); x = Box::new(move _2); storage_dead(_2)
  bc_step
  bc_step
  bc_step
  bc_storage_dead
  -- _6 = &mut (*x).0 ('_7); _7 = &mut (*x).1 ('_8)
  bc_fresh '_7
  bc_step with '_7 '_7
  bc_fresh '_8
  bc_step with '_8 '_8
  -- _5 = (move _6, move _7); storage_dead(_7); storage_dead(_6)
  bc_step
  bc_storage_dead
  bc_storage_dead
  -- a = move _5.0; b = move _5.1; storage_dead(_5) (makes '_5 '_6 live: they end)
  bc_step
  bc_step
  bc_storage_dead
  bc_end '_5 '_6
  -- _9 = Foo(1isize, 2isize); foo = Box::new(move _9); storage_dead(_9)
  bc_step
  bc_step
  bc_storage_dead
  -- _13 = &mut (*foo).0 ('_16); _14 = &(*foo).1 ('_17)
  bc_fresh '_16
  bc_step with '_16 '_16
  bc_fresh '_17
  bc_step with '_17 '_17
  -- _12 = (move _13, move _14); storage_dead(_14); storage_dead(_13)
  bc_step
  bc_storage_dead
  bc_storage_dead
  -- c = move _12.0; d = copy _12.1; storage_dead(_12) (makes '_14 '_15 live:
  -- they end)
  bc_step
  bc_step
  bc_storage_dead
  bc_end '_14 '_15
  -- _16 = &*d, a shared reborrow of *d ('_32 ≤ '_17)
  bc_fresh '_32
  bc_constraint '_32 '_17
  bc_constraint '_32 'static
  bc_step with '_17 '_32
  -- _r9 = use_imm::<'static, '_32, isize>(move _16)
  bc_step
  bc_step
  · -- Ok: _15 = move _r9.0; end of the branch
    bc_step
    bc_step
    -- storage_dead(_16) (makes '_18 live); storage_dead(_15)
    bc_storage_dead
    bc_storage_dead
    bc_end '_18 '_32
    -- _18 = &two_phase *c: activation lifetime 'r1, borrow lifetime '_35
    bc_fresh 'r1
    bc_fresh '_35
    bc_constraint 'r1 '_35
    bc_constraint '_35 '_16
    bc_step with 'r1 '_35
    bc_end 'r1
    bc_clean
    -- _r16 = use_mut::<'static, '_35, isize>(move _18)
    bc_constraint '_35 'static
    bc_step
    bc_step
    · -- Ok: _17 = move _r16.0; end of the branch
      bc_step
      bc_step
      -- storage_dead(_18) (makes '_19 live); storage_dead(_17)
      bc_storage_dead
      bc_storage_dead
      bc_end '_19 '_35
      -- _20 = &two_phase *b: activation lifetime 'r2, borrow lifetime '_37
      bc_fresh 'r2
      bc_fresh '_37
      bc_constraint 'r2 '_37
      bc_constraint '_37 '_8
      bc_step with 'r2 '_37
      bc_end 'r2
      bc_clean
      -- _r23 = use_mut::<'static, '_37, isize>(move _20)
      bc_constraint '_37 'static
      bc_step
      bc_step
      · -- Ok: _19 = move _r23.0; end of the branch
        bc_step
        bc_step
        -- storage_dead(_20) (makes '_20 live); storage_dead(_19)
        bc_storage_dead
        bc_storage_dead
        bc_end '_20 '_37
        -- _22 = &two_phase *a: activation lifetime 'r3, borrow lifetime '_39
        bc_fresh 'r3
        bc_fresh '_39
        bc_constraint 'r3 '_39
        bc_constraint '_39 '_7
        bc_step with 'r3 '_39
        bc_end 'r3
        bc_clean
        -- _r30 = use_mut::<'static, '_39, isize>(move _22)
        bc_constraint '_39 'static
        bc_step
        bc_step
        · -- Ok: _21 = move _r30.0; end of the branch
          bc_step
          bc_step
          -- storage_dead(_22) (makes '_21 live); storage_dead(_21)
          bc_storage_dead
          bc_storage_dead
          bc_end '_21 '_39
          -- _0 = (); the borrows end; storage_dead(d); storage_dead(c)
          bc_step
          bc_end '_17 '_16 '_8 '_7
          bc_clean
          bc_storage_dead
          bc_storage_dead
          bc_end '_9 '_11          -- made live by storage_dead(d), (c)
          -- the drop of foo ('_d39)
          bc_drop_glue
          bc_step
          · -- Ok: end of the branch; storage_dead(foo), (b), (a)
            bc_step
            bc_storage_dead
            bc_storage_dead
            bc_storage_dead
            bc_end '_1 '_2         -- made live by storage_dead(b), (a)
            -- the drop of x ('_d46)
            bc_drop_glue
            bc_step
            · -- Ok: end of the branch; storage_dead(x); @out = Ok(move _0); return
              bc_step
              bc_storage_dead
              bc_run
            · -- Panic: @out = Panic; return
              bc_run
          · -- Panic: the drop of x ('_d41)
            bc_drop_glue
            bc_step
            bc_step
            bc_run
        · -- Panic
          -- the borrows end
          bc_end '_39 '_17 '_16 '_8 '_7
          bc_clean
          -- the drop of foo ('_d31)
          bc_drop_glue
          bc_step
          -- end of the branch (Ok; the Panic branch aborts)
          bc_step
          -- the drop of x ('_d33)
          bc_drop_glue
          bc_step
          bc_step
          bc_run
      · -- Panic
        -- the borrows end
        bc_end '_37 '_17 '_16 '_8 '_7
        bc_clean
        -- the drop of foo ('_d24)
        bc_drop_glue
        bc_step
        -- end of the branch (Ok; the Panic branch aborts)
        bc_step
        -- the drop of x ('_d26)
        bc_drop_glue
        bc_step
        bc_step
        bc_run
    · -- Panic
      -- the borrows end
      bc_end '_35 '_17 '_16 '_8 '_7
      bc_clean
      -- the drop of foo ('_d17)
      bc_drop_glue
      bc_step
      -- end of the branch (Ok; the Panic branch aborts)
      bc_step
      -- the drop of x ('_d19)
      bc_drop_glue
      bc_step
      bc_step
      bc_run
  · -- Panic
    -- the borrows end
    bc_end '_32 '_17 '_16 '_8 '_7
    bc_clean
    -- the drop of foo ('_d10)
    bc_drop_glue
    bc_step
    -- end of the branch (Ok; the Panic branch aborts)
    bc_step
    -- the drop of x ('_d12)
    bc_drop_glue
    bc_step
    bc_step
    bc_run

set_option maxHeartbeats 4000000 in
theorem borrowChecks_use_mut' (ext : Externals) :
    ∀ hwf : Fn.use_mut.WellFormed (decls ext), Fn.use_mut.BorrowChecks (decls ext) hwf := by
  bc_function
  bc_run

set_option maxHeartbeats 4000000 in
theorem borrowChecks_use_imm' (ext : Externals) :
    ∀ hwf : Fn.use_imm.WellFormed (decls ext), Fn.use_imm.BorrowChecks (decls ext) hwf := by
  bc_function
  bc_run

theorem borrowChecks' (ext : Externals) (h_wf : ext.WellFormed) (h : ext.BorrowChecks) :
    (decls ext).BorrowChecks := by
  bc_borrow_checks h using wellFormed' ext h_wf, borrowChecks_main' ext, borrowChecks_use_mut' ext, borrowChecks_use_imm' ext

end BorrowCheck.Tests.Borrowck.Issue17263
