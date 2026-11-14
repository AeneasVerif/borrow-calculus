import BorrowCheck.Examples.Sec01_16_Joins.Ex29_JoinEnum.Crate
import BorrowCheck.BC.Tactics.WellFormed

namespace BorrowCheck.Examples.Sec01_16_Joins.Ex29_JoinEnum

open BorrowCheck.BC.Tactics

theorem wellFormed' : decls.WellFormed := by bc_wf

theorem borrowChecks' : decls.BorrowChecks := by
  bc_borrow_checks using wellFormed'
  -- x = 0; y = 1
  bc_step
  bc_step
  -- if b, with the join of the document:
  -- 'a = 'a1 = 'a0, 'b = 'b1 = 'b0; x ↦ mut_loan 'a u32, y ↦ mut_loan 'b u32,
  -- e ↦ E<'a1, 'b1, u32>
  bc_join with 'a 'a0 'a1 'b 'b0 'b1
      where 'a1 <= 'a, 'a <= 'a1, 'a0 <= 'a1, 'a1 <= 'a0, 'b1 <= 'b, 'b <= 'b1, 'b0 <= 'b1, 'b1 <= 'b0
    { x : mut_loan 'a u32, y : mut_loan 'b u32, e : E<'a1, 'b1, u32> }
  · -- r = &mut x, with loan and borrow lifetime 'a; e = E::<u32>::Left(move r):
    -- e holds Left(&'a mut u32).
    -- At the join, the other lifetimes are created; Left(&'a mut u32) is a
    -- subtype of E<'a1, 'b1, u32> (Subtype-Cons-Adt, 'a1 ≤ 'a), and
    -- y : u32 becomes mut_loan 'b u32
    bc_fresh 'a
    bc_step with 'a 'a
    bc_step
    bc_step
  · -- r = &mut y, with loan and borrow lifetime 'b;
    -- e = E::<u32>::Right(move r); symmetrically
    bc_fresh 'b
    bc_step with 'b 'b
    bc_step
    bc_step
  · -- after the join, evaluated once: match e (Eval-Match-Adt), with the join:
    -- the lifetimes and constraints of the first join, e ↦ ⊥(E<'a1, 'b1, u32>)
    bc_join with 'a 'a0 'a1 'b 'b0 'b1
        where 'a1 <= 'a, 'a <= 'a1, 'a0 <= 'a1, 'a1 <= 'a0, 'b1 <= 'b, 'b <= 'b1, 'b0 <= 'b1, 'b1 <= 'b0
      { e : ⊥(E<'a1, 'b1, u32>) }
    · -- e holds Left(&'a1 mut u32): *e.0 = 2; at the join, e is not used anymore
      -- and is forgotten into ⊥(E<'a1, 'b1, u32>) (Subtype-Bot)
      bc_step
      bc_step
    · -- e holds Right(&'b1 mut u32): *e.0 = 3; symmetrically
      bc_step
      bc_step
    · -- after the join, evaluated once: end 'a, 'a0 and 'a1 (x recovers its
      -- value); @out = ()
      bc_end 'a 'a0 'a1
      bc_clean
      bc_step
      -- end 'b, 'b0 and 'b1 before returning
      bc_end 'b 'b0 'b1
      bc_clean
      bc_run

end BorrowCheck.Examples.Sec01_16_Joins.Ex29_JoinEnum
