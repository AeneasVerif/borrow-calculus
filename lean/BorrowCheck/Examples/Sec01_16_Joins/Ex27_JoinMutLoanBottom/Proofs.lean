import BorrowCheck.Examples.Sec01_16_Joins.Ex27_JoinMutLoanBottom.Crate
import BorrowCheck.BC.Tactics.WellFormed

namespace BorrowCheck.Examples.Sec01_16_Joins.Ex27_JoinMutLoanBottom

open BorrowCheck.BC.Tactics

theorem wellFormed' : decls.WellFormed := by bc_wf

theorem borrowChecks' : decls.BorrowChecks := by
  bc_borrow_checks using wellFormed'
  · -- drop: the input is dropped at the return
    bc_run
  · -- x = 0; y = 1
    bc_step
    bc_step
    -- p = &mut x, with loan and borrow lifetime 'a
    bc_fresh 'a
    bc_step with 'a 'a
    -- if b, with the join of the document:
    -- 'c ≤ 'a, 'c ≤ 'b; x ↦ mut_loan 'a u32, y ↦ mut_loan 'b ⊥(u32),
    -- p ↦ &'c mut u32
    bc_join with 'a 'b 'c where 'c <= 'a, 'c <= 'b
      { x : mut_loan 'a u32, y : mut_loan 'b ⊥(u32), p : &'c mut u32 }
    · -- p = &mut y, with loan and borrow lifetime 'b: the borrow of x is
      -- forgotten; at the join, 'c is created, the value u32 in the loan of y
      -- becomes ⊥(u32) (Subtype-MutableLoan, Subtype-Bot) and p : &'b mut u32
      -- becomes &'c mut u32 ('c ≤ 'b)
      bc_fresh 'b
      bc_step with 'b 'b
      bc_step
    · -- u = drop(move y): y holds ⊥(u32); at the join, 'b and 'c are created,
      -- y becomes mut_loan 'b ⊥(u32) (Subtype-MutableLoan-Right) and
      -- p : &'a mut u32 becomes &'c mut u32 ('c ≤ 'a)
      bc_step
      bc_step
    · -- after the join, evaluated once: *p = 2
      bc_step
      -- end 'a (and 'c ≤ 'a with it: p becomes ⊥); @out = ()
      bc_end 'a
      bc_clean
      bc_step
      -- end 'b before returning
      bc_end 'b
      bc_clean
      bc_run

end BorrowCheck.Examples.Sec01_16_Joins.Ex27_JoinMutLoanBottom
