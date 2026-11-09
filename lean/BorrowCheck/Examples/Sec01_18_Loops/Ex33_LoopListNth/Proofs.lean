import BorrowCheck.Examples.Sec01_18_Loops.Ex33_LoopListNth.Crate
import BorrowCheck.BC.Tactics.WellFormed

namespace BorrowCheck.Examples.Sec01_18_Loops.Ex33_LoopListNth

open BorrowCheck.BC.Tactics

theorem wellFormed' : decls.WellFormed := by bc_wf

theorem borrowChecks' : decls.BorrowChecks := by
  bc_borrow_checks using wellFormed'
  -- loop, with the invariant (1) of the document, the direction of the
  -- constraint corrected: 'd ≤ 'a; l ↦ &'d mut List<T>, hd, tl ↦ ⊥.
  -- From the entry, 'd is created and l : &'a mut List<T> becomes
  -- &'d mut List<T> (Subtype-MutableBorrow, 'd ≤ 'a)
  bc_loop with 'd where 'd <= 'a { l : &'d mut List<T> }
  -- match *l: Nil aborts; in the Cons branch *l holds the constructor Cons
  bc_step
  -- hd = &mut (*l).0 and tl = &mut (*l).1, with loan and borrow lifetimes 'b and
  -- 'c: l holds &'d mut (List<T> | Cons(⌊'b mut T⌋, ⌊'c mut List<T>⌋))
  bc_fresh 'b
  bc_step with 'b 'b
  bc_fresh 'c
  bc_step with 'c 'c
  -- c = i == 0; if c: one goal per branch
  bc_step
  bc_step
  · -- @out = move hd; break
    bc_step
    bc_step
    -- after the loop, before the return: end 'c (tl becomes ⊥, its loan in l
    -- is dead); dropping l requires 'b ≤ 'd, and the output &'b mut T ≤ &'a mut T
    -- requires 'a ≤ 'b: 'b and 'd are fused with 'a
    bc_end 'c
    bc_clean
    bc_constraint 'b 'd
    bc_constraint 'a 'b
    bc_collapse 'b 'a
    bc_collapse 'd 'a
    bc_run
  · -- i = i - 1
    bc_step
    -- l = move tl: overwriting l requires the loans of 'b and 'c to be dead when
    -- 'd ends, that is 'b ≤ 'd and 'c ≤ 'd; l now holds &'c mut List<T>
    bc_constraint 'b 'd
    bc_constraint 'c 'd
    bc_step
    -- back to the invariant before the continue: end 'b (hd becomes ⊥), and
    -- unify 'c with 'd (we add 'd ≤ 'c, and fuse 'c with 'd), so that
    -- l holds &'d mut List<T> again, with 'd ≤ 'a
    bc_end 'b
    bc_clean
    bc_constraint 'd 'c
    bc_collapse 'c 'd
    bc_step

end BorrowCheck.Examples.Sec01_18_Loops.Ex33_LoopListNth
