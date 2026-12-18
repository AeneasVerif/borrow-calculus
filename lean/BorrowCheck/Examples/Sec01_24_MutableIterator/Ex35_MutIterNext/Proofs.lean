import BorrowCheck.Examples.Sec01_24_MutableIterator.Ex35_MutIterNext.Crate
import BorrowCheck.BC.Tactics.WellFormed

namespace BorrowCheck.Examples.Sec01_24_MutableIterator.Ex35_MutIterNext

open BorrowCheck.BC.Tactics

theorem wellFormed' : decls.WellFormed := by bc_wf

theorem borrowChecks' : decls.BorrowChecks := by
  bc_borrow_checks using wellFormed'
  -- match **it: one goal per constructor, in which **it holds that constructor
  bc_step
  · -- Nil: @out = None; it is dropped at the return
    bc_run
  · -- Cons: hd = &mut (**it).0 and tl = &mut *(**it).1, with loan and borrow
    -- lifetimes 'b1 and 'b2: it holds
    -- &'a mut (&'b mut List<T> | &'b mut (List<T> | Cons(⌊'b1 mut T⌋, Box<⌊'b2 mut List<T>⌋>)))
    bc_fresh 'b1
    bc_step with 'b1 'b1
    bc_fresh 'b2
    bc_step with 'b2 'b2
    -- *it = move tl: the overwritten value is forgettable if the loans of 'b1
    -- and 'b2 are dead when 'b ends, that is 'b1 ≤ 'b and 'b2 ≤ 'b
    bc_constraint 'b1 'b
    bc_constraint 'b2 'b
    bc_step
    -- @out = Some(move hd); end of the branch
    bc_step
    bc_step
    -- dropping it requires &'b2 mut List<T> ≤ &'b mut List<T>, that is 'b ≤ 'b2,
    -- and the output Some(&'b1 mut T) ≤ Option<&'b mut T> requires 'b ≤ 'b1: then
    -- 'b1 = 'b = 'b2, and Reorg-CollapseLifetimes replaces 'b1 and 'b2 by 'b
    bc_constraint 'b 'b2
    bc_constraint 'b 'b1
    bc_collapse 'b1 'b
    bc_collapse 'b2 'b
    bc_run

end BorrowCheck.Examples.Sec01_24_MutableIterator.Ex35_MutIterNext
