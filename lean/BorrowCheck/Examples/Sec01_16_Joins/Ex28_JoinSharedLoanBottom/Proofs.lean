import BorrowCheck.Examples.Sec01_16_Joins.Ex28_JoinSharedLoanBottom.Crate
import BorrowCheck.BC.Tactics.WellFormed

namespace BorrowCheck.Examples.Sec01_16_Joins.Ex28_JoinSharedLoanBottom

open BorrowCheck.BC.Tactics

theorem wellFormed' : decls.WellFormed := by bc_wf

theorem borrowChecks' : decls.BorrowChecks := by
  bc_borrow_checks using wellFormed'
  · -- drop: the input is dropped at the return
    bc_run
  · -- x = 0; y = 1
    bc_step
    bc_step
    -- p = &x: fresh shared borrow, with loan and borrow lifetime 'a
    bc_fresh 'a
    bc_step with 'a 'a
    -- if b, with the join of the document:
    -- 'c ≤ 'a, 'c ≤ 'b; x ↦ shared_loan 'a u32, y ↦ shared_loan 'b ⊥(u32),
    -- p ↦ &'c u32
    bc_join with 'a 'b 'c where 'c <= 'a, 'c <= 'b
      { x : shared_loan 'a u32, y : shared_loan 'b ⊥(u32), p : &'c u32 }
    · -- p = &y, with loan and borrow lifetime 'b: the borrow of x is forgotten;
      -- at the join, 'c is created, the value u32 in the loan of y becomes
      -- ⊥(u32) (Subtype-SharedLoan, Subtype-Bot) and p : &'b u32 becomes
      -- &'c u32 ('c ≤ 'b)
      bc_fresh 'b
      bc_step with 'b 'b
      bc_step
    · -- u = drop(move y): y holds ⊥(u32); at the join, 'b and 'c are created,
      -- y becomes shared_loan 'b ⊥(u32) (Subtype-SharedLoan-Right) and
      -- p : &'a u32 becomes &'c u32 ('c ≤ 'a)
      bc_step
      bc_step
    · -- after the join, evaluated once: @out = ()
      bc_step
      -- end 'a and 'b before returning
      bc_end 'a 'b
      bc_clean
      bc_run

end BorrowCheck.Examples.Sec01_16_Joins.Ex28_JoinSharedLoanBottom
