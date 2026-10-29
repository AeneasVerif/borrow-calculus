import BorrowCheck.Tests.Borrowck.Issue62007AssignField.Crate
import BorrowCheck.BC.Tactics.WellFormed

namespace BorrowCheck.Tests.Borrowck.Issue62007AssignField

open BorrowCheck.BC.Tactics

-- the automatic proof grows with the size of the crate
set_option maxHeartbeats 4000000 in
theorem wellFormed' (ext : Externals) (h : ext.WellFormed) : (decls ext).WellFormed := by
  bc_wf h

set_option maxHeartbeats 4000000 in
theorem borrowChecks_to_refs' (ext : Externals) :
    ∀ hwf : Fn.to_refs.WellFormed (decls ext), Fn.to_refs.BorrowChecks (decls ext) hwf := by
  bc_function
  -- every borrow pushed into result, and the reborrows stored
  -- into list.0, live for the signature lifetime '_s0
  bc_fresh '_31
  bc_step                       -- _r0 = new::<'static, &'_31 mut T>()
  bc_step                       -- match _r0
  · bc_step                     -- Ok: result = move _r0.0
    -- '_31 is fused with '_s0
    bc_constraint '_31 '_s0
    bc_constraint '_s0 '_31
    bc_collapse '_31 '_s0
    bc_step                     -- leave the branch
    -- loop, with invariant list ↦ (&'_s0 mut List<T>,),
    -- result ↦ Vec<&'_s0 mut T> (no body lifetime)
    bc_loop { result : Vec<&'_s0 mut T> }
    -- _4 = &two_phase result: activation lifetime 'a, borrow lifetime '_40
    bc_fresh 'a
    bc_fresh '_40
    bc_constraint 'a '_40
    bc_step with 'a '_40
    bc_unfold list              -- *list.0 : List<T> into its constructor
    bc_step with '_s0 '_s0      -- _5 = &mut (*list.0).0, for '_s0
    bc_end 'a                   -- activate _4
    bc_clean
    bc_constraint '_40 'static
    -- the type argument &'_36 mut T: '_36 equal to '_s0 (the type of the
    -- elements of result, and of _5)
    bc_fresh '_36
    bc_constraint '_36 '_s0
    bc_constraint '_s0 '_36
    bc_step                     -- _r1 = push::<'static, '_40, &'_36 mut T, Global>(move _4, move _5)
    bc_step                     -- match _r1
    · bc_step                   -- Ok: _3 = move _r1.0
      bc_end '_40               -- result recovers its value
      bc_collapse '_36 '_s0
      bc_clean
      -- _7 = &two_phase (*list.0).1: activation lifetime 'b, borrow lifetime '_53
      bc_fresh 'b
      bc_fresh '_53
      bc_constraint 'b '_53
      bc_step with 'b '_53
      bc_end 'b                 -- activate _7
      bc_clean
      bc_constraint '_53 'static
      bc_step                   -- _r4 = as_mut::<'static, '_53, Box<List<T>>>(move _7)
      bc_step                   -- match _r4
      · bc_step                 -- Ok: _6 = move _r4.0
        bc_step                 -- leave the branch
        bc_step                 -- match _6
        · -- None: break, '_53 ends (list.0 recovers (*list.0).1)
          bc_end '_53
          bc_clean
          bc_run                -- _0 = move result; @out = Ok(move _0); return
        · bc_step               -- Some: leave the branch
          bc_step               -- n = move _6.0
          -- '_53 is fused with '_s0: the reborrow **n lives for '_s0, and
          -- overwriting list.0 forgets its loan of '_53
          bc_constraint '_s0 '_53
          bc_constraint '_53 '_s0
          bc_collapse '_53 '_s0
          bc_step with '_s0 '_s0  -- _9 = &mut **n
          bc_step               -- list.0 = move _9
          bc_forget n
          bc_step               -- continue
      · -- Panic: '_53 ends; the drop of result
        bc_end '_53
        bc_clean
        -- the type argument Vec<&'_9 mut T>: '_9 equal to '_s0
        bc_fresh '_9
        bc_constraint '_9 '_s0
        bc_constraint '_s0 '_9
        -- _d5 = &mut result ('_d5), promising ⊥(Vec<&'_9 mut T>)
        bc_drop_glue            -- _r6 = drop_glue::<'_d5, Vec<&'_9 mut T>>(move _d5)
        bc_step                 -- match _r6 (the Panic branch aborts)
        bc_collapse '_9 '_s0
        bc_run                  -- @out = Panic; return
    · -- Panic: '_40 ends (result recovers its value); the drop of result
      bc_end '_40
      bc_collapse '_36 '_s0
      bc_clean
      -- the type argument Vec<&'_9 mut T>: '_9 equal to '_s0
      bc_fresh '_9
      bc_constraint '_9 '_s0
      bc_constraint '_s0 '_9
      -- _d2 = &mut result ('_d2), promising ⊥(Vec<&'_9 mut T>)
      bc_drop_glue              -- _r3 = drop_glue::<'_d2, Vec<&'_9 mut T>>(move _d2)
      bc_step                   -- match _r3 (the Panic branch aborts)
      bc_collapse '_9 '_s0
      bc_run                    -- @out = Panic; return
  · bc_end '_31                 -- Panic
    bc_clean
    bc_run

set_option maxHeartbeats 4000000 in
theorem borrowChecks_main' (ext : Externals) :
    ∀ hwf : Fn.main.WellFormed (decls ext), Fn.main.BorrowChecks (decls ext) hwf := by
  bc_function
  bc_run

theorem borrowChecks' (ext : Externals) (h : ext.BorrowChecks) : (decls ext).BorrowChecks := by
  bc_borrow_checks h using borrowChecks_to_refs' ext, borrowChecks_main' ext

end BorrowCheck.Tests.Borrowck.Issue62007AssignField
