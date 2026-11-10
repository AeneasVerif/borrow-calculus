import BorrowCheck.Examples.Sec01_11_MovesCopiesSharedBorrows.Ex17_MoveReborrowed.Crate
import BorrowCheck.BC.Tactics.WellFormed

namespace BorrowCheck.Examples.Sec01_11_MovesCopiesSharedBorrows.Ex17_MoveReborrowed

open BorrowCheck.BC.Tactics

theorem wellFormed' : decls.WellFormed := by bc_wf

theorem borrowChecks' : decls.BorrowChecks := by
  bc_borrow_checks using wellFormed'
  -- x = 0
  bc_step
  -- p0 = &mut x, with loan and borrow lifetime 'a
  bc_fresh 'a
  bc_step with 'a 'a
  -- p1 = &mut *p0, with 'b ≤ 'a: p0 now holds a loan of lifetime 'b
  bc_fresh 'b
  bc_constraint 'b 'a
  bc_step with 'b 'b
  -- p2 = move p0: the loan is behind the borrow, so p0 can be moved
  bc_step
  -- *p1 = 1
  bc_step
  -- end 'b then 'a: x recovers its value
  bc_end 'b
  bc_clean
  bc_end 'a
  bc_clean
  bc_run

end BorrowCheck.Examples.Sec01_11_MovesCopiesSharedBorrows.Ex17_MoveReborrowed
