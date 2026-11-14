import BorrowCheck.Examples.Sec01_15_Polymorphism.Ex22_Retag.Crate
import BorrowCheck.BC.Tactics.WellFormed

namespace BorrowCheck.Examples.Sec01_15_Polymorphism.Ex22_Retag

open BorrowCheck.BC.Tactics

theorem wellFormed' : decls.WellFormed := by bc_wf

theorem borrowChecks' : decls.BorrowChecks := by
  bc_borrow_checks using wellFormed'
  · -- f: px = &*x, with lifetime 'c
    bc_fresh 'c
    bc_step with 'c 'c
    bc_step
    -- end 'c; x and px are forgotten at the return
    bc_end 'c
    bc_clean
    bc_run
  · -- b = Box::new(42)
    bc_step
    -- pb = &*b, with lifetime 'a: b holds Box<shared_loan 'a u32>
    bc_fresh 'a
    bc_step with 'a 'a
    -- q = &mut *b, with lifetime 'c: b holds Box<mut_loan 'c (shared_loan 'a u32)>
    bc_fresh 'c
    bc_step with 'c 'c
    -- the call: q is moved into f
    bc_step
    -- c = *pb == 42; assert_abort!(c): pb is still usable
    bc_step
    bc_step
    bc_step
    -- end 'c, then 'a, before returning
    bc_end 'c
    bc_clean
    bc_end 'a
    bc_clean
    bc_run

end BorrowCheck.Examples.Sec01_15_Polymorphism.Ex22_Retag
