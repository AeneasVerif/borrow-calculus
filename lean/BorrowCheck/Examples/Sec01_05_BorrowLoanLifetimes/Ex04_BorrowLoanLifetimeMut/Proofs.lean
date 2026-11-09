import BorrowCheck.Examples.Sec01_05_BorrowLoanLifetimes.Ex04_BorrowLoanLifetimeMut.Crate
import BorrowCheck.BC.Tactics.WellFormed

namespace BorrowCheck.Examples.Sec01_05_BorrowLoanLifetimes.Ex04_BorrowLoanLifetimeMut

open BorrowCheck.BC.Tactics

theorem wellFormed' : decls.WellFormed := by bc_wf

theorem borrowChecks' : decls.BorrowChecks := by
  bc_borrow_checks using wellFormed'
  -- x = 0
  bc_step
  -- p = &mut x: the loan has lifetime 'a, the borrow a shorter lifetime 'b ≤ 'a
  bc_fresh 'a
  bc_fresh 'b
  bc_constraint 'b 'a
  bc_step with 'a 'b
  -- *p = 1
  bc_step
  -- end 'b, then 'a: x recovers its value
  bc_end 'b
  bc_clean
  bc_end 'a
  bc_clean
  bc_run

end BorrowCheck.Examples.Sec01_05_BorrowLoanLifetimes.Ex04_BorrowLoanLifetimeMut
