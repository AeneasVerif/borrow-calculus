import BorrowCheck.Examples.Sec01_12_ReservedBorrows.Ex20_TwoPhaseBorrow.Crate
import BorrowCheck.BC.Tactics.WellFormed

namespace BorrowCheck.Examples.Sec01_12_ReservedBorrows.Ex20_TwoPhaseBorrow

open BorrowCheck.BC.Tactics

theorem wellFormed' : decls.WellFormed := by bc_wf

theorem borrowChecks' : decls.BorrowChecks := by
  bc_borrow_checks using wellFormed'
  · -- f: the input is dropped at the return
    bc_run
  · -- x = 0
    bc_step
    -- p0 = &two_phase x: activation lifetime 'a, borrow lifetime 'b, with 'a ≤ 'b;
    -- x holds the reserved loan ⌊'a res (u32 | u32) 'b u32⌋
    bc_fresh 'a
    bc_fresh 'b
    bc_constraint 'a 'b
    bc_step with 'a 'b
    -- p1 = &x: the shared loan, of lifetime 'c, is created inside the current
    -- value of the reserved loan: x holds ⌊'a res (u32 | ⌊'c u32⌋) 'b u32⌋
    bc_fresh 'c
    bc_step with 'c 'c
    -- u = f::<'c>(move p1): p1 becomes ⊥
    bc_step
    -- end the activation lifetime 'a together with 'c: the dead loan of 'c is a
    -- subtype of u32, so p0 is activated into &'b mut u32 and x holds the mutable
    -- loan ⌊'b mut u32⌋
    bc_end 'a 'c
    bc_clean
    -- *p0 = 1
    bc_step
    -- end 'b: x recovers its value; @out = ()
    bc_end 'b
    bc_clean
    bc_run

end BorrowCheck.Examples.Sec01_12_ReservedBorrows.Ex20_TwoPhaseBorrow
