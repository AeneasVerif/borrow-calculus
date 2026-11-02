import BorrowCheck.Examples.Sec01_05_BorrowLoanLifetimes.Ex04_BorrowLoanLifetimeMut.Crate
import BorrowCheck.BC.Tactics.WellFormed

namespace BorrowCheck.Examples.Sec01_05_BorrowLoanLifetimes.Ex04_BorrowLoanLifetimeMut

open BorrowCheck.BC.Tactics

theorem wellFormed' : decls.WellFormed := by bc_wf

theorem borrowChecks' : decls.BorrowChecks := by
  bc_borrow_checks
  -- x = 0
  bc_step
  -- p = &mut x: the loan and the borrow have lifetime 'a
  bc_fresh 'a
  bc_step with 'a
  -- reorganization: the borrow is given a shorter lifetime 'b ≤ 'a by subtyping
  bc_reorg with 'a 'b where 'b <= 'a { p : &'b mut u32 }
  -- *p = 1
  bc_step
  -- end 'b, then 'a: x recovers its value
  bc_end 'b
  bc_clean
  bc_end 'a
  bc_clean
  bc_run

end BorrowCheck.Examples.Sec01_05_BorrowLoanLifetimes.Ex04_BorrowLoanLifetimeMut
