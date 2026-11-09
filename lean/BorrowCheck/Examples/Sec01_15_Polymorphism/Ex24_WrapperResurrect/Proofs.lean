import BorrowCheck.Examples.Sec01_15_Polymorphism.Ex24_WrapperResurrect.Crate
import BorrowCheck.BC.Tactics.WellFormed

namespace BorrowCheck.Examples.Sec01_15_Polymorphism.Ex24_WrapperResurrect

open BorrowCheck.BC.Tactics

theorem wellFormed' : decls.WellFormed := by bc_wf

theorem borrowChecks' : decls.BorrowChecks := by
  bc_borrow_checks using wellFormed'
  -- x = 0
  bc_step
  -- r = &x: fresh shared borrow, with loan and borrow lifetime 'a
  bc_fresh 'a
  bc_step with 'a 'a
  -- w = Wrapper((move r, 0)): w holds a constructor whose field is (&'a u32, u32)
  bc_step
  -- x = 0 overwrites the loan of 'a: end 'a first; the borrow in w becomes ⊥
  bc_end 'a
  bc_clean
  bc_step
  -- b = w.0.1 == 0; assert_abort!(b) (the true branch is empty)
  bc_step
  bc_step
  bc_step
  -- r = &x, with loan and borrow lifetime 'b; w.0.0 = move r refills w
  bc_fresh 'b
  bc_step with 'b 'b
  bc_step
  -- @out = ()
  bc_step
  -- end 'b before returning (x recovers its value)
  bc_end 'b
  bc_clean
  bc_run

end BorrowCheck.Examples.Sec01_15_Polymorphism.Ex24_WrapperResurrect
