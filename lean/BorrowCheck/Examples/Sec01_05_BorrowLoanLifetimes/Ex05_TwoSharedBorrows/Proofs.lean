import BorrowCheck.Examples.Sec01_05_BorrowLoanLifetimes.Ex05_TwoSharedBorrows.Crate
import BorrowCheck.BC.Tactics.WellFormed

namespace BorrowCheck.Examples.Sec01_05_BorrowLoanLifetimes.Ex05_TwoSharedBorrows

open BorrowCheck.BC.Tactics

theorem wellFormed' : decls.WellFormed := by bc_wf

theorem borrowChecks' : decls.BorrowChecks := by
  bc_borrow_checks
  -- x = 0
  bc_step
  -- p0 = &x: fresh shared loan of lifetime 'a, borrow of lifetime 'a
  bc_fresh 'a
  bc_step with 'a
  -- reorganization: p0 is given a shorter lifetime 'b ≤ 'a by subtyping
  bc_reorg with 'a 'b where 'b <= 'a { p0 : &'b u32 }
  -- p1 = &x: borrow from the existing shared loan, with lifetime 'a
  bc_step with 'a
  -- reorganization: p1 is given a shorter lifetime 'c ≤ 'a by subtyping
  bc_reorg with 'a 'b 'c where 'b <= 'a, 'c <= 'a { p1 : &'c u32 }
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
