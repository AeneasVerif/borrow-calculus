import BorrowCheck.Examples.Sec01_16_Joins.Ex30_JoinAdtLoan.Crate
import BorrowCheck.BC.Tactics.WellFormed

namespace BorrowCheck.Examples.Sec01_16_Joins.Ex30_JoinAdtLoan

open BorrowCheck.BC.Tactics

theorem wellFormed' : decls.WellFormed := by bc_wf

theorem borrowChecks' : decls.BorrowChecks := by
  bc_borrow_checks using wellFormed'
  -- if b, with the join: 'a live; x ↦ mut_loan 'a Option<u32>,
  -- p ↦ Option<&'a mut u32>
  bc_join with 'a { x : mut_loan 'a Option<u32>, p : Option<&'a mut u32> }
  · -- x = None; p = None. At the join, 'a is created, None is a subtype of
    -- mut_loan 'a Option<u32> (Subtype-MutableLoan-RightForget: None is forgettable,
    -- and a subtype of Option<u32>), and None of Option<&'a mut u32>
    bc_step
    bc_step
    bc_step
  · -- x = Some(0); r = &mut x.0, with loan and borrow lifetime 'a:
    -- x holds Some(⌊'a mut u32⌋); p = Some(move r). At the join, Some(⌊'a mut u32⌋)
    -- is a subtype of mut_loan 'a Option<u32> (Subtype-MutableLoan-RightForget: when
    -- 'a is dead, the inner loan is dead and Some(u32) is a subtype of
    -- Option<u32>), and Some(&'a mut u32) of Option<&'a mut u32>
    bc_step
    bc_fresh 'a
    bc_step with 'a 'a
    bc_step
    bc_step
  · -- after the join, evaluated once: match p (Eval-Match-Adt), with the join:
    -- 'a live; x ↦ mut_loan 'a Option<u32>, p ↦ ⊥(Option<&'a mut u32>)
    bc_join with 'a { p : ⊥(Option<&'a mut u32>) }
    · -- p holds None: nothing to do; at the join, p is not used anymore and is
      -- forgotten into ⊥(Option<&'a mut u32>) (Subtype-Bot)
      bc_step
    · -- p holds Some(&'a mut u32): *p.0 = 1; at the join, p is forgotten
      bc_step
      bc_step
    · -- after the join, evaluated once: end 'a (x recovers its value);
      -- @out = move x
      bc_end 'a
      bc_clean
      bc_run

end BorrowCheck.Examples.Sec01_16_Joins.Ex30_JoinAdtLoan
