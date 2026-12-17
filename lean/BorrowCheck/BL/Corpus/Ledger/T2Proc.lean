/- T2 program 4d (proc): `p = &mut y; q = &'a p; s = &'b (*p).0; end 'a; t = copy *s` (`y : (u32, u32)` an input in
   place of the memo's `y = (0,1)`). BC accepts it: `s` by Fresh through Enter-SharedLoan('a), Deref-MutableBorrow, field
   at `noDerefShr` (`p : ⌊'a (&'e mut ((u32, u32) | (⌊'b u32⌋, u32)))⌋`). The fragment refuses `s` as in B9 (K): Fresh
   stops at the shared loan of `p` (`shrLoan_root_noDerefShr_stop`); Loan from `p` forces `'b ≤ 'a`. -/
import BorrowCheck.BC.Syntax.Elab
import BorrowCheck.BC.Tactics.WellFormed
import BorrowCheck.BC.Tactics.Driver
import BorrowCheck.BL.Typing.FragTac.Tactic
import BorrowCheck.BL.Corpus.Ledger.T1Tac

crate BorrowCheck.BL.Corpus.Ledger.T2.Proc begin
  fn main(y: (u32, u32)) -> u32 {
    let p: &'e mut (u32, u32);
    let q: &'a &'e mut (u32, u32);
    let s: &'b u32;
    let t: u32;

    p = &mut y;
    q = &p;
    s = &(*p).0;
    t = copy *s;
    @out = copy t;
    return;
  }
end

namespace BorrowCheck.BL.Corpus.Ledger.T2.Proc

open BorrowCheck.BC.Tactics in
theorem wellFormed' : decls.WellFormed := by bc_wf

set_option maxHeartbeats 4000000 in
open BorrowCheck.BC.Tactics in
theorem borrowChecks : decls.BorrowChecks := by
  bc_borrow_checks using wellFormed'
  bc_fresh 'e
  bc_step with 'e 'e
  bc_fresh 'a
  bc_step with 'a 'a
  bc_fresh 'b
  bc_step with 'b 'b
  bc_end 'a
  bc_clean
  bc_step
  bc_end 'b
  bc_clean
  bc_end 'e
  bc_clean
  bc_step
  bc_run

/--
error: bcf_step: no borrow rule applies with these lifetimes:
  EvalRvF.mutBorrow✝ (α✝ := ({ name✝ := "b" } : Lifetime✝)) (β✝ :=
    ({ name✝ := "b" } : Lifetime✝)): bc_solve: cannot prove the equality
    (&{ var := "p", projs := [(.deref : Proj), (.field✝ 0 : Proj✝)] }) = &mut ?_
  EvalRvF.shrBorrowFresh✝ (α✝ := ({ name✝ := "b" } : Lifetime✝)) (β✝ :=
    ({ name✝ := "b" } : Lifetime✝)): bc_solve: cannot prove the equality
    BC.Capa.noDerefShr = BC.Capa.immut
  EvalRvF.shrBorrowBorrow✝ (α✝ := ({ name✝ := "b" } : Lifetime✝)) (β✝ :=
    ({ name✝ := "b" } : Lifetime✝)): bc_solve: cannot prove the equality
    (&'b ?_) = &'e mut ((u32, u32) | (u32, u32))
  EvalRvF.shrBorrowLoan✝ (α✝ := ({ name✝ := "b" } : Lifetime✝)) (β✝ :=
    ({ name✝ := "b" } : Lifetime✝)): bc_solve: cannot prove the equality
    ⌊'b (?_)⌋ = u32
  EvalRvF.resBorrow✝ (α✝ := ({ name✝ := "b" } : Lifetime✝)) (β✝ :=
    ({ name✝ := "b" } : Lifetime✝)): bc_solve: cannot prove the equality
    (&{ var := "p", projs := [(.deref : Proj), (.field✝ 0 : Proj✝)] }) = &res ?_
-/
#guard_msgs (whitespace := lax) in
set_option pp.mvars false in
open BorrowCheck.BC.Tactics.Frag in
example : decls.FragChecks := by
  bcf_frag_checks using wellFormed'
  bcf_fresh 'e
  bcf_step with 'e 'e
  bcf_fresh 'a
  bcf_step with 'a 'a
  bcf_fresh 'b
  bcf_step with 'b 'b

/--
info: 'BorrowCheck.BL.Corpus.Ledger.T2.Proc.borrowChecks' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms borrowChecks

end BorrowCheck.BL.Corpus.Ledger.T2.Proc
