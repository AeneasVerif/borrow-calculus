/- T0, piece 1 and 2: the program P★ of the attack on the two shared-borrow rules. BC accepts it (`borrowChecks`,
   BC's script: `q2` by Rv-SharedBorrow-Fresh through Enter-SharedLoan('a) at `noDerefShr`). The fragment refuses
   `q2 = &x.0` by Fresh and by Loan from `x.0` (`shrLoan_noDerefShr_stop`); Loan from the root `x` passes but forces
   `'b ≤ 'a`, and then ending `'a` ends `'b` and `b = copy *q2` fails. -/
import BorrowCheck.BC.Syntax.Elab
import BorrowCheck.BC.Tactics.WellFormed
import BorrowCheck.BC.Tactics.Driver
import BorrowCheck.BL.Typing.FragTac.Tactic

crate BorrowCheck.BL.Corpus.Ledger.PStar begin
  fn main() -> u32 {
    let x: (u32, u32);
    let q1: &'a (u32, u32);
    let q2: &'b u32;
    let a: u32;
    let b: u32;

    x = (0u32, 1u32);
    q1 = &x;
    q2 = &x.0;
    a = copy (*q1).1;
    x.1 = 5u32;
    b = copy *q2;
    @out = copy b;
    return;
  }
end

namespace BorrowCheck.BL.Corpus.Ledger.PStar

open BorrowCheck.BC.Tactics in
theorem wellFormed' : decls.WellFormed := by bc_wf

open BorrowCheck.BC.Tactics in
theorem borrowChecks : decls.BorrowChecks := by
  bc_borrow_checks using wellFormed'
  bc_step
  bc_fresh 'a
  bc_step with 'a 'a
  bc_fresh 'b
  bc_step with 'b 'b
  bc_step
  bc_end 'a
  bc_clean
  bc_step
  bc_step
  bc_step
  bc_end 'b
  bc_clean
  bc_run

/--
info: 'BorrowCheck.BL.Corpus.Ledger.PStar.borrowChecks' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms borrowChecks

/--
error: bcf_step: no borrow rule applies with these lifetimes:
  EvalRvF.mutBorrow✝ (α✝ := ({ name✝ := "b" } : Lifetime✝)) (β✝ :=
    ({ name✝ := "b" } : Lifetime✝)): bc_solve: cannot prove the equality
    (&{ var := "x", projs := [(.field✝ 0 : Proj✝)] }) = &mut ?_
  EvalRvF.shrBorrowFresh✝ (α✝ := ({ name✝ := "b" } : Lifetime✝)) (β✝ :=
    ({ name✝ := "b" } : Lifetime✝)): bc_solve: cannot prove
    BC.Capa.noDerefShr ≠ BC.Capa.noDerefShr
  EvalRvF.shrBorrowBorrow✝ (α✝ := ({ name✝ := "b" } : Lifetime✝)) (β✝ :=
    ({ name✝ := "b" } : Lifetime✝)): bc_solve: cannot prove the equality
    (&{ var := "x", projs := [(.field✝ 0 : Proj✝)] }) = &?_ ++ (.deref : Proj) :: ?_
  EvalRvF.shrBorrowLoan✝ (α✝ := ({ name✝ := "b" } : Lifetime✝)) (β✝ :=
    ({ name✝ := "b" } : Lifetime✝)): bc_solve: cannot prove the equality
    ⌊'b (?_)⌋ = u32
  EvalRvF.resBorrow✝ (α✝ := ({ name✝ := "b" } : Lifetime✝)) (β✝ :=
    ({ name✝ := "b" } : Lifetime✝)): bc_solve: cannot prove the equality
    (&{ var := "x", projs := [(.field✝ 0 : Proj✝)] }) = &res ?_
-/
#guard_msgs (whitespace := lax) in
set_option pp.mvars false in
open BorrowCheck.BC.Tactics.Frag in
example : decls.FragChecks := by
  bcf_frag_checks using wellFormed'
  bcf_step
  bcf_fresh 'a
  bcf_step with 'a 'a
  bcf_fresh 'b
  bcf_step with 'b 'b

end BorrowCheck.BL.Corpus.Ledger.PStar

namespace BorrowCheck.BL.Corpus.Ledger.PStar

/--
error: bc_solve: cannot prove
  Capa.mut ≠ Capa.mut
-/
#guard_msgs (whitespace := lax) in
open BorrowCheck.BC.Tactics.Frag BorrowCheck.BC in
example : decls.FragChecks := by
  bcf_frag_checks using wellFormed'
  bcf_step
  bcf_fresh 'a
  bcf_step with 'a 'a
  bcf_fresh 'b
  bcf_constraint 'b 'a
  bcf_step_by EvalRvF.shrBorrowLoan (α := ({ name := "a" } : Lifetime)) (β := ({ name := "b" } : Lifetime))
    (p := ⟨"x", []⟩) (P := [.tupleField 0])
  bcf_step
  bcf_step

/--
error: bc_solve: no rule applies to
  Ty.PlaceProjF decls Γ⟨⟩ ("q2", ⊥(&∅ «u32»)).2 q2*.projs Capa.immut ?_ ?_
-/
#guard_msgs (whitespace := lax) in
set_option pp.mvars false in
open BorrowCheck.BC.Tactics.Frag BorrowCheck.BC in
example : decls.FragChecks := by
  bcf_frag_checks using wellFormed'
  bcf_step
  bcf_fresh 'a
  bcf_step with 'a 'a
  bcf_fresh 'b
  bcf_constraint 'b 'a
  bcf_step_by EvalRvF.shrBorrowLoan (α := ({ name := "a" } : Lifetime)) (β := ({ name := "b" } : Lifetime))
    (p := ⟨"x", []⟩) (P := [.tupleField 0])
  bcf_step
  bcf_end 'a
  bcf_clean
  bcf_step
  bcf_step

end BorrowCheck.BL.Corpus.Ledger.PStar
