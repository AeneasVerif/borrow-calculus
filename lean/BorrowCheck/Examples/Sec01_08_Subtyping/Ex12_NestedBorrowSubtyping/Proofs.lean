import BorrowCheck.Examples.Sec01_08_Subtyping.Ex12_NestedBorrowSubtyping.Crate
import BorrowCheck.BC.Tactics.WellFormed

namespace BorrowCheck.Examples.Sec01_08_Subtyping.Ex12_NestedBorrowSubtyping

open BorrowCheck.BC.Tactics

theorem wellFormed' : decls.WellFormed := by bc_wf

theorem borrowChecks' : decls.BorrowChecks := by
  bc_borrow_checks using wellFormed'
  -- x = 0; y = 1
  bc_step
  bc_step
  -- p = &mut x, with loan and borrow lifetime 'a
  bc_fresh 'a
  bc_step with 'a 'a
  -- pp = &mut p, with loan and borrow lifetime 'b
  bc_fresh 'b
  bc_step with 'b 'b
  -- *pp = &mut y, with loan and borrow lifetime 'c:
  -- pp holds &'b mut (&'a mut u32 | &'c mut u32)
  bc_fresh 'c
  bc_step with 'c 'c
  -- reading x requires ending 'a, hence 'b (p holds a loan of 'b of a borrow of
  -- 'a): we end them together. Ending the borrow pp requires its current value
  -- &'c mut u32 to be a subtype of its promised value &'a mut u32, that is
  -- 'a ≤ 'c: this holds without adding the constraint, because 'a is dead in
  -- the context where the subtyping is checked
  bc_end 'a 'b
  bc_clean
  -- b = x == 0; assert_abort!(b) (the true branch is empty)
  bc_step
  bc_step
  bc_step
  -- end 'c (y recovers its value); @out = ()
  bc_end 'c
  bc_clean
  bc_run

end BorrowCheck.Examples.Sec01_08_Subtyping.Ex12_NestedBorrowSubtyping
