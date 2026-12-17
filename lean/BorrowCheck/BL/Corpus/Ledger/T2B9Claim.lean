/- T2 program 4b, adv B9 (claim): `p = &'c mut x.0; q = &'a x; end 'c; r = &'b x.0; end 'a; t = copy *r`
   (`x : (u32, u32)` an input). BC accepts it: `q` by Fresh at Base over the live loan (`x : ⌊'a ((⌊'c mut u32⌋, u32))⌋`),
   `end 'c` without a clean, `r` by Fresh through Enter-SharedLoan('a), Enter-MutableLoan(∅) at `noDerefShr`
   (`x : ⌊'a ((⌊∅ mut ⌊'b u32⌋⌋, u32))⌋`). The fragment replays `q = &x` and refuses `r = &x.0`: Fresh stops on
   `enterShrLoan`'s `k ≠ noDerefShr` at `k = noDerefShr` (a literal `False`: no conditional theorem); Loan from `x` with
   `'b ≤ 'a` passes `r` and the read after `end 'a` fails. -/
import BorrowCheck.BC.Syntax.Elab
import BorrowCheck.BC.Tactics.WellFormed
import BorrowCheck.BC.Tactics.Driver
import BorrowCheck.BL.Typing.FragTac.Tactic
import BorrowCheck.BL.Corpus.Ledger.T1Tac

crate BorrowCheck.BL.Corpus.Ledger.T2.B9Claim begin
  fn main(x: (u32, u32)) -> u32 {
    let p: &'c mut u32;
    let q: &'a (u32, u32);
    let r: &'b u32;
    let t: u32;

    p = &mut x.0;
    q = &x;
    r = &x.0;
    t = copy *r;
    @out = copy t;
    return;
  }
end

namespace BorrowCheck.BL.Corpus.Ledger.T2.B9Claim

open BorrowCheck.BC.Tactics in
theorem wellFormed' : decls.WellFormed := by bc_wf

set_option maxHeartbeats 4000000 in
open BorrowCheck.BC.Tactics in
theorem borrowChecks : decls.BorrowChecks := by
  bc_borrow_checks using wellFormed'
  bc_fresh 'c
  bc_step with 'c 'c
  bc_fresh 'a
  bc_step with 'a 'a
  bc_end 'c
  bc_fresh 'b
  bc_step with 'b 'b
  bc_end 'a
  bc_clean
  bc_step
  bc_end 'b
  bc_clean
  bc_step
  bc_run

/--
error: bcf_step: no borrow rule applies with these lifetimes:
  EvalRvF.mutBorrow✝ (α✝ := ({ name✝ := "b" } : Lifetime✝)) (β✝ :=
    ({ name✝ := "b" } : Lifetime✝)): bc_solve: cannot prove the equality
    (&x.0) = &mut ?_
  EvalRvF.shrBorrowFresh✝ (α✝ := ({ name✝ := "b" } : Lifetime✝)) (β✝ :=
    ({ name✝ := "b" } : Lifetime✝)): bc_solve: cannot prove
    Capa.noDerefShr ≠ Capa.noDerefShr
  EvalRvF.shrBorrowBorrow✝ (α✝ := ({ name✝ := "b" } : Lifetime✝)) (β✝ :=
    ({ name✝ := "b" } : Lifetime✝)): bc_solve: cannot prove the equality
    (&x.0) = &?_ ++ (.deref : Proj) :: ?_
  EvalRvF.shrBorrowLoan✝ (α✝ := ({ name✝ := "b" } : Lifetime✝)) (β✝ :=
    ({ name✝ := "b" } : Lifetime✝)): bc_solve: cannot prove the equality
    ⌊'b (?_)⌋ = «u32»
  EvalRvF.resBorrow✝ (α✝ := ({ name✝ := "b" } : Lifetime✝)) (β✝ :=
    ({ name✝ := "b" } : Lifetime✝)): bc_solve: cannot prove the equality
    (&x.0) = &res ?_
-/
#guard_msgs (whitespace := lax) in
set_option pp.mvars false in
open BorrowCheck.BC.Tactics.Frag BorrowCheck.BC in
example : decls.FragChecks := by
  bcf_frag_checks using wellFormed'
  bcf_fresh 'c
  bcf_step with 'c 'c
  bcf_fresh 'a
  bcf_step with 'a 'a
  bcf_end 'c
  bcf_fresh 'b
  bcf_step with 'b 'b

/--
error: bc_solve: no rule applies to
  Ty.PlaceProjF decls Γ⟨⟩ ("r", ⊥(&∅ «u32»)).2 r*.projs Capa.immut ?_ ?_
-/
#guard_msgs (whitespace := lax) in
set_option pp.mvars false in
open BorrowCheck.BC.Tactics.Frag BorrowCheck.BC in
example : decls.FragChecks := by
  bcf_frag_checks using wellFormed'
  bcf_fresh 'c
  bcf_step with 'c 'c
  bcf_fresh 'a
  bcf_step with 'a 'a
  bcf_end 'c
  bcf_fresh 'b
  bcf_constraint 'b 'a
  bcf_step_by EvalRvF.shrBorrowLoan (α := ({ name := "a" } : Lifetime)) (β := ({ name := "b" } : Lifetime))
    (p := ⟨"x", []⟩) (P := [.tupleField 0])
  bcf_end 'a
  bcf_clean
  bcf_step

/--
info: 'BorrowCheck.BL.Corpus.Ledger.T2.B9Claim.borrowChecks' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms borrowChecks

end BorrowCheck.BL.Corpus.Ledger.T2.B9Claim
