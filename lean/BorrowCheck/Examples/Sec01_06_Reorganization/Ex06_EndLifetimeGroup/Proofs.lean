import BorrowCheck.Examples.Sec01_06_Reorganization.Ex06_EndLifetimeGroup.Crate
import BorrowCheck.BC.Tactics.WellFormed

namespace BorrowCheck.Examples.Sec01_06_Reorganization.Ex06_EndLifetimeGroup

open BorrowCheck.BC.Tactics

theorem wellFormed' : decls.WellFormed := by bc_wf

theorem borrowChecks' : decls.BorrowChecks := by
  bc_borrow_checks using wellFormed'
  -- x = 0
  bc_step
  -- p1 = &mut x, with loan and borrow lifetime 'a
  bc_fresh 'a
  bc_step with 'a 'a
  -- p2 = &mut *p1, with 'b ≤ 'a: p1 now holds a loan of lifetime 'b
  bc_fresh 'b
  bc_constraint 'b 'a
  bc_step with 'b 'b
  -- reading x requires ending 'a, hence 'b (shorter) too: we end them together;
  -- the current value of p1 (a loan of the dead lifetime 'b) is a subtype of
  -- its promised value u32
  bc_end 'a 'b
  bc_clean
  -- b = x == 0, the assertion, and the rest of the function
  bc_run

end BorrowCheck.Examples.Sec01_06_Reorganization.Ex06_EndLifetimeGroup
