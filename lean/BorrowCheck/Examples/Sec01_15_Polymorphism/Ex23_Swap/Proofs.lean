import BorrowCheck.Examples.Sec01_15_Polymorphism.Ex23_Swap.Crate
import BorrowCheck.BC.Tactics.WellFormed

namespace BorrowCheck.Examples.Sec01_15_Polymorphism.Ex23_Swap

open BorrowCheck.BC.Tactics

theorem wellFormed' : decls.WellFormed := by bc_wf

theorem borrowChecks' : decls.BorrowChecks := by
  bc_borrow_checks using wellFormed'
  -- tmp = move *x; *x = move *y; *y = move tmp: T is moveable, and both borrows
  -- hold a T again at the end
  bc_step
  bc_step
  bc_step
  bc_run

end BorrowCheck.Examples.Sec01_15_Polymorphism.Ex23_Swap
