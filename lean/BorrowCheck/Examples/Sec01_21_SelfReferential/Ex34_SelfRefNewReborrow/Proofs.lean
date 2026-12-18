import BorrowCheck.Examples.Sec01_21_SelfReferential.Ex34_SelfRefNewReborrow.Crate
import BorrowCheck.BC.Tactics.WellFormed

namespace BorrowCheck.Examples.Sec01_21_SelfReferential.Ex34_SelfRefNewReborrow

open BorrowCheck.BC.Tactics

theorem wellFormed' (ext : Externals) (h : ext.WellFormed) : (decls ext).WellFormed := by
  bc_wf h

theorem borrowChecks' (ext : Externals) (h_wf : ext.WellFormed) (h : ext.BorrowChecks) :
    (decls ext).BorrowChecks := by
  bc_borrow_checks h using wellFormed' ext h_wf
  · -- new: alloc = Box::new(0); r = &mut *alloc, with loan and borrow lifetime
    -- 'a: alloc holds Box<mut_loan 'a u32>
    bc_step
    bc_fresh 'a
    bc_step with 'a 'a
    -- p = split_at_mut(move r): p holds (&'a mut u32, &'a mut u32)
    bc_step
    -- s = S(move alloc, move p.0, move p.1): s holds the constructor application
    bc_step
    -- Reorg-Fold at s, hiding 'a (live, not frozen, unconstrained, and appearing
    -- nowhere else): s holds S
    bc_fold s with 'a
    -- @out = move s; return
    bc_step
    bc_step
  · -- reborrow: Reorg-Unfold at *s, revealing the existential lifetime as a
    -- fresh 'a: s holds &'b mut (S | S(Box<mut_loan 'a u32>, &'a mut u32, &'a mut u32))
    bc_reveal *s with 'a
    -- @out = &mut *(*s as S).1, with loan and borrow lifetime 'b:
    -- (*s).1 holds &'a mut (u32 | mut_loan 'b u32)
    bc_step with 'b 'b
    -- Reorg-Forget-MutableBorrow of s, hiding 'a: its kill-step folds *s in the
    -- context where 'b is dead (mut_loan 'b u32 ≤ u32), and the current of s is
    -- forgettable assuming 'b ≤ 'a; s becomes ⊥
    bc_forget_mut s { fold *s with 'a }
    -- return
    bc_step

end BorrowCheck.Examples.Sec01_21_SelfReferential.Ex34_SelfRefNewReborrow
