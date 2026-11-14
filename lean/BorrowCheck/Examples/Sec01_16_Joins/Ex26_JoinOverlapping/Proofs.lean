import BorrowCheck.Examples.Sec01_16_Joins.Ex26_JoinOverlapping.Crate
import BorrowCheck.BC.Tactics.WellFormed

namespace BorrowCheck.Examples.Sec01_16_Joins.Ex26_JoinOverlapping

open BorrowCheck.BC.Tactics

theorem wellFormed' : decls.WellFormed := by bc_wf

theorem borrowChecks' : decls.BorrowChecks := by
  bc_borrow_checks using wellFormed'
  -- x = 0; y = 1; z = 2
  bc_step
  bc_step
  bc_step
  -- if b, with the join of the document ("Result"):
  -- 'a1 ≤ 'c0, 'b0 ≤ 'c0, 'd0 ≤ 'a0, 'd0 ≤ 'b0, 'd1 ≤ 'a1, 'd1 ≤ 'b1;
  -- x ↦ mut_loan 'a0 u32, y ↦ mut_loan 'c0 u32, z ↦ mut_loan 'b1 u32,
  -- p0 ↦ &'d0 mut u32, p1 ↦ &'d1 mut u32
  bc_join with 'a0 'a1 'b0 'b1 'c0 'd0 'd1
      where 'a1 <= 'c0, 'b0 <= 'c0, 'd0 <= 'a0, 'd0 <= 'b0, 'd1 <= 'a1, 'd1 <= 'b1
    { x : mut_loan 'a0 u32, y : mut_loan 'c0 u32, z : mut_loan 'b1 u32,
      p0 : &'d0 mut u32, p1 : &'d1 mut u32 }
  · -- p0 = &mut x, p1 = &mut y, with lifetimes 'a0 and 'a1; at the join, the
    -- loan of y is lengthened ('a1 ≤ 'c0), z : u32 becomes mut_loan 'b1 u32,
    -- and the borrows are shortened ('d0 ≤ 'a0, 'd1 ≤ 'a1)
    bc_fresh 'a0
    bc_step with 'a0 'a0
    bc_fresh 'a1
    bc_step with 'a1 'a1
    bc_step
  · -- p0 = &mut y, p1 = &mut z, with lifetimes 'b0 and 'b1; symmetrically
    bc_fresh 'b0
    bc_step with 'b0 'b0
    bc_fresh 'b1
    bc_step with 'b1 'b1
    bc_step
  · -- simplification of the document: 'a1 and 'b0 are fused with 'd1 and 'd0
    -- (Reorg-AddConstraint, then Reorg-CollapseLifetimes):
    -- 'd0 ≤ 'a0, 'd0 ≤ 'c0, 'd1 ≤ 'c0, 'd1 ≤ 'b1
    bc_constraint 'a1 'd1
    bc_collapse 'a1 'd1
    bc_constraint 'b0 'd0
    bc_collapse 'b0 'd0
    bc_reorg with 'a0 'b1 'c0 'd0 'd1
        where 'd0 <= 'a0, 'd0 <= 'c0, 'd1 <= 'c0, 'd1 <= 'b1
      { x : mut_loan 'a0 u32, y : mut_loan 'c0 u32, z : mut_loan 'b1 u32,
        p0 : &'d0 mut u32, p1 : &'d1 mut u32 }
    -- after the join, evaluated once: reading x only requires ending 'a0
    -- (and 'd0 ≤ 'a0: p0 becomes ⊥); p1 stays usable
    bc_end 'a0
    bc_clean
    -- c = x == 0; assert_abort!(c) (and the end of its branch); *p1 = 3
    bc_step
    bc_step
    bc_step
    bc_step
    -- end 'b1 (and 'd1 ≤ 'b1: p1 becomes ⊥); @out = ()
    bc_end 'b1
    bc_clean
    bc_step
    -- end the remaining lifetimes before returning
    bc_end 'c0
    bc_clean
    bc_run

end BorrowCheck.Examples.Sec01_16_Joins.Ex26_JoinOverlapping
