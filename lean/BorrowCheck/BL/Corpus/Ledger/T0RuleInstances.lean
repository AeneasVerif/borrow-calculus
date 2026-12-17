/- T0, piece 2: the two rule instances of the attack's F1, as crates. `LoanInField`: `q2 = &x.0` under the shared
   loan of `q1` is in the fragment by Rv-SharedBorrow-Loan from the root `x` (`'b ≤ 'a`); the stock `bcf_step with 'a 'b`
   does not find it (it splits the place as `x.0 ++ []`), `bcf_step_by` gives the split. `LoanUnderLoan`:
   `s = &x` with `x : ⌊'a ⌊'c u32⌋⌋` is in the fragment by Fresh at Base; Loan at `'c` is refused (its place walk enters
   `'a` at `noDerefShr`, `PStar.shrLoan_noDerefShr_stop`). -/
import BorrowCheck.BC.Syntax.Elab
import BorrowCheck.BC.Tactics.WellFormed
import BorrowCheck.BL.Typing.FragTac.Tactic

crate BorrowCheck.BL.Corpus.Ledger.LoanInField begin
  fn main() -> u32 {
    let x: (u32, u32);
    let q1: &'a (u32, u32);
    let q2: &'b u32;

    x = (0u32, 1u32);
    q1 = &x;
    q2 = &x.0;
    @out = 0u32;
    return;
  }
end

namespace BorrowCheck.BL.Corpus.Ledger.LoanInField

open BorrowCheck.BC.Tactics in
theorem wellFormed' : decls.WellFormed := by bc_wf

open BorrowCheck.BC.Tactics.Frag BorrowCheck.BC in
theorem frag_borrowChecks : decls.FragChecks := by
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
  bcf_run

/--
info: 'BorrowCheck.BL.Corpus.Ledger.LoanInField.frag_borrowChecks' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms frag_borrowChecks

end BorrowCheck.BL.Corpus.Ledger.LoanInField

crate BorrowCheck.BL.Corpus.Ledger.LoanUnderLoan begin
  fn main() -> u32 {
    let x: u32;
    let r: &'c u32;
    let q: &'a u32;
    let s: &'d u32;

    x = 0u32;
    r = &x;
    q = &x;
    s = &x;
    @out = 0u32;
    return;
  }
end

namespace BorrowCheck.BL.Corpus.Ledger.LoanUnderLoan

open BorrowCheck.BC.Tactics in
theorem wellFormed' : decls.WellFormed := by bc_wf

open BorrowCheck.BC.Tactics.Frag BorrowCheck.BC in
theorem frag_borrowChecks : decls.FragChecks := by
  bcf_frag_checks using wellFormed'
  bcf_step
  bcf_fresh 'c
  bcf_step with 'c 'c
  bcf_fresh 'a
  bcf_step with 'a 'a
  bcf_fresh 'd
  bcf_step with 'd 'd
  bcf_step
  bcf_end 'd
  bcf_clean
  bcf_end 'a
  bcf_clean
  bcf_end 'c
  bcf_clean
  bcf_run

/--
info: 'BorrowCheck.BL.Corpus.Ledger.LoanUnderLoan.frag_borrowChecks' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms frag_borrowChecks

/--
error: bcf_step: no borrow rule applies with these lifetimes:
  EvalRvF.shrBorrowLoan (α := ({ name := "c" } : Lifetime)) (β := ({ name := "d" } : Lifetime)) (p := ⟨"x", []⟩) (P :=
    []): bc_solve: cannot prove the equality
    ⌊'c (?_)⌋ = «u32»
-/
#guard_msgs (whitespace := lax) in
set_option pp.mvars false in
open BorrowCheck.BC.Tactics.Frag BorrowCheck.BC in
example : decls.FragChecks := by
  bcf_frag_checks using wellFormed'
  bcf_step
  bcf_fresh 'c
  bcf_step with 'c 'c
  bcf_fresh 'a
  bcf_step with 'a 'a
  bcf_fresh 'd
  bcf_constraint 'd 'c
  bcf_step_by EvalRvF.shrBorrowLoan (α := ({ name := "c" } : Lifetime)) (β := ({ name := "d" } : Lifetime))
    (p := ⟨"x", []⟩) (P := [])

end BorrowCheck.BL.Corpus.Ledger.LoanUnderLoan
