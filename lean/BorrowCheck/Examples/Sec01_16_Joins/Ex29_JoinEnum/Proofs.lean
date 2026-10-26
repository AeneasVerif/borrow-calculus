import BorrowCheck.Examples.Sec01_16_Joins.Ex29_JoinEnum.Crate
import BorrowCheck.BC.Tactics.WellFormed

namespace BorrowCheck.Examples.Sec01_16_Joins.Ex29_JoinEnum

open BorrowCheck.BC.Tactics

theorem wellFormed' : decls.WellFormed := by bc_wf

theorem borrowChecks' : decls.BorrowChecks := by
  bc_borrow_checks
  -- x = 0; y = 1
  bc_step
  bc_step
  -- if b, with the join of the document:
  -- 'a = 'a1 = 'a0, 'b = 'b1 = 'b0; x ↦ mut_loan 'a u32, y ↦ mut_loan 'b u32,
  -- e ↦ E<'a1, 'b1, u32>
  bc_join with 'a 'a0 'a1 'b 'b0 'b1
      where 'a1 <= 'a, 'a <= 'a1, 'a0 <= 'a1, 'a1 <= 'a0, 'b1 <= 'b, 'b <= 'b1, 'b0 <= 'b1, 'b1 <= 'b0
    { x : mut_loan 'a u32, y : mut_loan 'b u32, e : E<'a1, 'b1, u32> }
  · -- r = &mut x, with loan and borrow lifetime 'a; e = E::<'a, 'b0, u32>::Left(move r)
    -- ('b0 is the meta-variable of the document): e holds Left(&'a mut u32).
    -- At the join, the other lifetimes are created; Left(&'a mut u32) is a
    -- subtype of E<'a1, 'b1, u32> (Subtype-Cons-Adt, 'a1 ≤ 'a), and
    -- y : u32 becomes mut_loan 'b u32
    bc_fresh 'a
    bc_step with 'a 'a
    bc_fresh 'b0
    bc_step
    bc_step
  · -- r = &mut y, with loan and borrow lifetime 'b;
    -- e = E::<'a0, 'b, u32>::Right(move r); symmetrically
    bc_fresh 'b
    bc_step with 'b 'b
    bc_fresh 'a0
    bc_step
    bc_step
  · -- after the join, evaluated once: match e (Eval-Match-Adt), one goal per
    -- variant
    bc_step
    · -- e holds Left(&'a1 mut u32): *e.0 = 2
      bc_step
      bc_step
      -- end 'a, 'a0 and 'a1 (x recovers its value); @out = ()
      bc_end 'a 'a0 'a1
      bc_clean
      bc_step
      -- end 'b, 'b0 and 'b1 before returning
      bc_end 'b 'b0 'b1
      bc_clean
      bc_run
    · -- e holds Right(&'b1 mut u32): *e.0 = 3
      bc_step
      bc_step
      -- end 'a, 'a0 and 'a1; @out = ()
      bc_end 'a 'a0 'a1
      bc_clean
      bc_step
      -- end 'b, 'b0 and 'b1 before returning
      bc_end 'b 'b0 'b1
      bc_clean
      bc_run

end BorrowCheck.Examples.Sec01_16_Joins.Ex29_JoinEnum
