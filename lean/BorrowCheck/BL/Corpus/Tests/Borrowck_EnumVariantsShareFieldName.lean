import BorrowCheck.Tests.Borrowck.EnumVariantsShareFieldName.Proofs
import BorrowCheck.BL.Typing.FragTac.Tactic

namespace BorrowCheck.Tests.Borrowck.EnumVariantsShareFieldName


open BorrowCheck.BC.Tactics.Frag

-- the proofs grow with the size of the crate
set_option maxHeartbeats 4000000 in
set_option maxHeartbeats 4000000 in
theorem frag_borrowChecks_foo' (ext : Externals) :
    ∀ hwf : Fn.foo.WellFormed (decls ext), Fn.foo.BorrowChecksF (decls ext) hwf := by
  bcf_function
  bcf_step                       -- _0 = ()
  -- y = None::<'_20>, z = None::<'_23>
  bcf_fresh '_20
  bcf_step
  bcf_fresh '_23
  bcf_step
  -- match x, joined: x ↦ Foo and z ↦ ⊥ (in X its borrow of x.0 ends first: z is
  -- never read afterwards), '_20 '_23 live
  bcf_join with '_20 '_23
    { x : Foo, z : ⊥(Option<&'_23 u32>), _u1 : ⊥(()),
      _x0 : ⊥(&'_x0 mut &'_15 u32), _x2 : ⊥(&'_x2 mut Option<&'_13 u32>),
      _x3 : ⊥(&'_x3 mut &'_12 u32) }
  · -- X: foo_4 = &x.0, with lifetime '_26
    bcf_fresh '_26
    bcf_step with '_26 '_26
    bcf_step                     -- _6 = copy foo_4
    bcf_step                     -- _5 = Some::<'_26>(move _6)
    bcf_storage_dead             -- storage_dead(_6)
    -- z = move _5: z (holding None) is first folded into Option<&'_23 u32>
    -- (Reorg-Subtype), with which Some(…) is compatible
    bcf_reorg with '_15 '_20 '_23 '_26 { z : Option<&'_23 u32> }
    bcf_step
    bcf_storage_dead             -- storage_dead(_5)
    bcf_storage_dead             -- storage_dead(foo_4)
    -- the loan of x.0 ends (z is never read again); x ↦ Foo::X(u32)
    bcf_end '_15 '_26
    bcf_clean
    bcf_step                     -- end of the branch: rejoin
  · bcf_step                     -- Y: end of the branch: rejoin
  · bcf_step                     -- match x
    · bcf_step                   -- X: _0 = ()
      bcf_storage_dead           -- storage_dead(z)
      bcf_storage_dead           -- storage_dead(y)
      bcf_storage_dead           -- storage_dead(x)
      bcf_step                   -- @out = Ok(move _0)
      -- the remaining lifetimes end; return
      bcf_end '_20 '_23
      bcf_step
    · bcf_step                   -- Y: end of the branch
      -- foo_7 = &mut x.0, with lifetime '_29
      bcf_fresh '_29
      bcf_step with '_29 '_29
      bcf_step                   -- _9 = move foo_7
      bcf_step                   -- _8 = Some::<'_29>(move _9)
      bcf_storage_dead           -- storage_dead(_9)
      -- y = move _8: y (holding None) is first folded into Option<&'_20 mut u32>
      bcf_reorg with '_20 '_23 '_29 { y : Option<&'_20 mut u32> }
      bcf_step
      bcf_storage_dead           -- storage_dead(_8)
      bcf_step                   -- _0 = ()
      bcf_storage_dead           -- storage_dead(foo_7)
      bcf_storage_dead           -- storage_dead(z)
      bcf_storage_dead           -- storage_dead(y)
      -- the loan of x.0 ends; storage_dead(x); @out = Ok(move _0)
      bcf_end '_29
      bcf_clean
      bcf_storage_dead
      bcf_step
      -- the remaining lifetimes end; return
      bcf_end '_20 '_23
      bcf_step

set_option maxHeartbeats 4000000 in
theorem frag_borrowChecks_main' (ext : Externals) :
    ∀ hwf : Fn.main.WellFormed (decls ext), Fn.main.BorrowChecksF (decls ext) hwf := by
  bcf_function
  bcf_run

end BorrowCheck.Tests.Borrowck.EnumVariantsShareFieldName
