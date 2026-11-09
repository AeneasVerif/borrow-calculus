import BorrowCheck.Examples.Sec01_11_MovesCopiesSharedBorrows.Ex19_CopyBorrowWithLoan.Crate
import BorrowCheck.BC.Tactics.WellFormed

namespace BorrowCheck.Examples.Sec01_11_MovesCopiesSharedBorrows.Ex19_CopyBorrowWithLoan

open BorrowCheck.BC.Tactics

theorem wellFormed' : decls.WellFormed := by bc_wf

theorem borrowChecks' : decls.BorrowChecks := by
  bc_borrow_checks using wellFormed'
  -- x = (0, 1)
  bc_step
  -- p = &x.0: fresh shared borrow, with loan and borrow lifetime 'a
  bc_fresh 'a
  bc_step with 'a 'a
  -- pp = &x: fresh shared borrow of x, which contains the shared loan of 'a,
  -- with loan and borrow lifetime 'b: pp holds &'b (⌊'a u32⌋, u32)
  bc_fresh 'b
  bc_step with 'b 'b
  -- pp1 = copy pp: the borrow is copied together with the loan it contains
  bc_step
  -- @out = ()
  bc_step
  -- end 'b, then 'a, before returning
  bc_end 'b
  bc_clean
  bc_end 'a
  bc_clean
  bc_run

end BorrowCheck.Examples.Sec01_11_MovesCopiesSharedBorrows.Ex19_CopyBorrowWithLoan
