import BorrowCheck.Examples.Sec01_04_SharedReborrows.Ex03_SharedReborrowThroughMut.Crate
import BorrowCheck.BC.Tactics.WellFormed

/-! Scratch (never imported, never committed): `borrow-check3/reports/dbsl-design.md` §5.
Option (1) on `Ex03_SharedReborrowThroughMut`, the only ported example that shares a value
holding a live mutable borrow (`pp1 = &p`, `p : &'a mut u32`). Option (1) makes Rv-SharedBorrow-Fresh
require `'b ≤ 'a`; under the current rules this proof adds the constraint first, which checks that
the rest of the derivation (in particular the ending order `'c`, `'b`, `'a`) is unaffected. -/

namespace BorrowCheck.Examples.Sec01_04_SharedReborrows.Ex03_SharedReborrowThroughMut

open BorrowCheck.BC.Tactics

theorem borrowChecks_withImpliedBound : decls.BorrowChecks := by
  bc_borrow_checks
  bc_step
  bc_fresh 'a
  bc_step with 'a 'a
  bc_fresh 'b
  -- option (1): the implied bound of `&'b &'a mut u32`
  bc_constraint 'b 'a
  bc_step with 'b 'b
  bc_fresh 'c
  bc_constraint 'c 'a
  bc_constraint 'c 'b
  bc_step with 'b 'c
  bc_step
  bc_end 'c
  bc_clean
  bc_end 'b
  bc_clean
  bc_end 'a
  bc_clean
  bc_run

#print axioms borrowChecks_withImpliedBound

end BorrowCheck.Examples.Sec01_04_SharedReborrows.Ex03_SharedReborrowThroughMut
