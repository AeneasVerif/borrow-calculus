import BorrowCheck.Examples.Sec01_17_LifetimeResurrection.Ex31_EndInOneBranch.Crate
import BorrowCheck.BC.Tactics.WellFormed

namespace BorrowCheck.Examples.Sec01_17_LifetimeResurrection.Ex31_EndInOneBranch

open BorrowCheck.BC.Tactics

theorem wellFormed' : decls.WellFormed := by bc_wf

theorem borrowChecks' : decls.BorrowChecks := by
  bc_borrow_checks using wellFormed'
  -- x = 0
  bc_step
  -- p = &mut x, with loan and borrow lifetime 'a
  bc_fresh 'a
  bc_step with 'a 'a
  -- if b, with the join: 'a live; x ↦ mut_loan 'a u32, p ↦ &'a mut u32
  bc_join with 'a { x : mut_loan 'a u32, p : &'a mut u32 }
  · -- x = 1 overwrites the loan of 'a: end 'a first (p becomes ⊥)
    bc_end 'a
    bc_clean
    bc_step
    -- p = &mut x, with loan and borrow lifetime 'b
    bc_fresh 'b
    bc_step with 'b 'b
    -- the join: 'a is dead, hence not tracked anymore, and can be created
    -- again (lifetime resurrection); with 'b = 'a, 'b is fused with 'a
    -- (Reorg-CollapseLifetimes)
    bc_fresh 'a
    bc_constraint 'a 'b
    bc_constraint 'b 'a
    bc_collapse 'b 'a
    bc_step
  · -- the empty branch: already in the state of the join
    bc_step
  · -- after the join, evaluated once: *p = 2
    bc_step
    -- end 'a: x recovers its value; @out = ()
    bc_end 'a
    bc_clean
    bc_run

end BorrowCheck.Examples.Sec01_17_LifetimeResurrection.Ex31_EndInOneBranch
