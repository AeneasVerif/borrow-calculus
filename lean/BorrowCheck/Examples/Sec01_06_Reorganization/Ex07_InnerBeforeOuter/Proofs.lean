import BorrowCheck.Examples.Sec01_06_Reorganization.Ex07_InnerBeforeOuter.Crate
import BorrowCheck.BC.Tactics.WellFormed

namespace BorrowCheck.Examples.Sec01_06_Reorganization.Ex07_InnerBeforeOuter

open BorrowCheck.BC.Tactics

theorem wellFormed' : decls.WellFormed := by bc_wf

theorem borrowChecks' : decls.BorrowChecks := by
  bc_borrow_checks using wellFormed'
  · -- consume_nested_borrow: the input is dropped at the return
    bc_run
  · -- x = 0
    bc_step
    -- p = &mut x, with loan and borrow lifetime 'a
    bc_fresh 'a
    bc_step with 'a 'a
    -- pp = &mut p, with loan and borrow lifetime 'b
    bc_fresh 'b
    bc_step with 'b 'b
    -- end the inner lifetime 'a while 'b is alive: x recovers its value, and
    -- the borrow of x held in p and in the current value of pp becomes ⊥
    bc_end 'a
    bc_clean
    -- b = x == 0; assert_abort!(b) (the true branch is empty)
    bc_step
    bc_step
    bc_step
    -- *pp = &mut x, with loan and borrow lifetime 'c: pp holds
    -- &'b mut (&∅ mut u32 | &'c mut u32)
    bc_fresh 'c
    bc_step with 'c 'c
    -- the call: &'b mut (&∅ mut u32 | &'c mut u32) is a subtype of the input type
    -- &'b mut &'c mut u32, as the promised type is contravariant and the empty
    -- lifetime is shorter than 'c
    bc_step
    -- end 'b (p becomes ⊥), then 'c (x recovers its value)
    bc_end 'b
    bc_clean
    bc_end 'c
    bc_clean
    bc_run

end BorrowCheck.Examples.Sec01_06_Reorganization.Ex07_InnerBeforeOuter
