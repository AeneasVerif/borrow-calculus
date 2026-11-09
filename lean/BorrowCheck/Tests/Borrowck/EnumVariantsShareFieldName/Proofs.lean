import BorrowCheck.Tests.Borrowck.EnumVariantsShareFieldName.Crate
import BorrowCheck.BC.Tactics.WellFormed

namespace BorrowCheck.Tests.Borrowck.EnumVariantsShareFieldName

open BorrowCheck.BC.Tactics

-- the proofs grow with the size of the crate
set_option maxHeartbeats 4000000 in
theorem wellFormed' (ext : Externals) (h : ext.WellFormed) : (decls ext).WellFormed := by
  bc_wf h

set_option maxHeartbeats 4000000 in
theorem borrowChecks_foo' (ext : Externals) :
    ∀ hwf : Fn.foo.WellFormed (decls ext), Fn.foo.BorrowChecks (decls ext) hwf := by
  bc_function
  bc_step                       -- _0 = ()
  -- y = None::<'_20>, z = None::<'_23>
  bc_fresh '_20
  bc_step
  bc_fresh '_23
  bc_step
  -- match x, joined: x ↦ Foo and z ↦ ⊥ (in X its borrow of x.0 ends first: z is
  -- never read afterwards), '_20 '_23 live
  bc_join with '_20 '_23
    { x : Foo, z : ⊥(Option<&'_23 u32>), _u1 : ⊥(()),
      _x0 : ⊥(&'_x0 mut &'_15 u32), _x2 : ⊥(&'_x2 mut Option<&'_13 u32>),
      _x3 : ⊥(&'_x3 mut &'_12 u32) }
  · -- X: foo_4 = &x.0, with lifetime '_26
    bc_fresh '_26
    bc_step with '_26 '_26
    bc_step                     -- _6 = copy foo_4
    bc_step                     -- _5 = Some::<'_26>(move _6)
    bc_storage_dead             -- storage_dead(_6)
    -- z = move _5: z (holding None) is first folded into Option<&'_23 u32>
    -- (Reorg-Subtype), with which Some(…) is compatible
    bc_reorg with '_15 '_20 '_23 '_26 { z : Option<&'_23 u32> }
    bc_step
    bc_storage_dead             -- storage_dead(_5)
    bc_storage_dead             -- storage_dead(foo_4)
    -- the loan of x.0 ends (z is never read again); x ↦ Foo::X(u32)
    bc_end '_15 '_26
    bc_clean
    bc_step                     -- end of the branch: rejoin
  · bc_step                     -- Y: end of the branch: rejoin
  · bc_step                     -- match x
    · bc_step                   -- X: _0 = ()
      bc_storage_dead           -- storage_dead(z)
      bc_storage_dead           -- storage_dead(y)
      bc_storage_dead           -- storage_dead(x)
      bc_step                   -- @out = Ok(move _0)
      -- the remaining lifetimes end; return
      bc_end '_20 '_23
      bc_step
    · bc_step                   -- Y: end of the branch
      -- foo_7 = &mut x.0, with lifetime '_29
      bc_fresh '_29
      bc_step with '_29 '_29
      bc_step                   -- _9 = move foo_7
      bc_step                   -- _8 = Some::<'_29>(move _9)
      bc_storage_dead           -- storage_dead(_9)
      -- y = move _8: y (holding None) is first folded into Option<&'_20 mut u32>
      bc_reorg with '_20 '_23 '_29 { y : Option<&'_20 mut u32> }
      bc_step
      bc_storage_dead           -- storage_dead(_8)
      bc_step                   -- _0 = ()
      bc_storage_dead           -- storage_dead(foo_7)
      bc_storage_dead           -- storage_dead(z)
      bc_storage_dead           -- storage_dead(y)
      -- the loan of x.0 ends; storage_dead(x); @out = Ok(move _0)
      bc_end '_29
      bc_clean
      bc_storage_dead
      bc_step
      -- the remaining lifetimes end; return
      bc_end '_20 '_23
      bc_step

set_option maxHeartbeats 4000000 in
theorem borrowChecks_main' (ext : Externals) :
    ∀ hwf : Fn.main.WellFormed (decls ext), Fn.main.BorrowChecks (decls ext) hwf := by
  bc_function
  bc_run

theorem borrowChecks' (ext : Externals) (h_wf : ext.WellFormed) (h : ext.BorrowChecks) :
    (decls ext).BorrowChecks := by
  bc_borrow_checks h using wellFormed' ext h_wf, borrowChecks_foo' ext, borrowChecks_main' ext

end BorrowCheck.Tests.Borrowck.EnumVariantsShareFieldName
