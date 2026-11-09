import BorrowCheck.Examples.Sec01_05_BorrowLoanLifetimes.Ex05_TwoSharedBorrows.Crate
import BorrowCheck.BC.Tactics.WellFormed

namespace BorrowCheck.Examples.Sec01_05_BorrowLoanLifetimes.Ex05_TwoSharedBorrows

open BorrowCheck.BC.Tactics

theorem wellFormed' : decls.WellFormed := by bc_wf

theorem borrowChecks' : decls.BorrowChecks := by
  bc_borrow_checks using wellFormed'
  -- x = 0
  bc_step
  -- p0 = &x: fresh shared loan of lifetime 'a, borrow of lifetime 'b ≤ 'a
  bc_fresh 'a
  bc_fresh 'b
  bc_constraint 'b 'a
  bc_step with 'a 'b
  -- p1 = &x: borrow from the existing shared loan, with lifetime 'c ≤ 'a
  bc_fresh 'c
  bc_constraint 'c 'a
  bc_step with 'a 'c
  -- @out = ()
  bc_step
  -- end the borrows ('b, 'c), then the loan ('a)
  bc_end 'b
  bc_clean
  bc_end 'c
  bc_clean
  bc_end 'a
  bc_clean
  bc_run

end BorrowCheck.Examples.Sec01_05_BorrowLoanLifetimes.Ex05_TwoSharedBorrows
