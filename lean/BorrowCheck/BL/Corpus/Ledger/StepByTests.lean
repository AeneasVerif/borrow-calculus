/- `bcf_step_by` fails with an error when its rule term does not elaborate (it used to close the goal with `sorry`
   and only a warning), and still replays with a well-typed term. -/
import BorrowCheck.BL.Corpus.Ledger.T2B9Claim
import BorrowCheck.BL.Corpus.Ledger.T3B5

namespace BorrowCheck.BL.Corpus.Ledger.StepByTests

/--
error: bcf_step_by: the rule term does not elaborate:
  Unknown constant `BorrowCheck.BC.Proj.field`

  Note: Inferred this name from the expected resulting type of `.field`:
    Proj
-/
#guard_msgs (whitespace := lax) in
open BorrowCheck.BC.Tactics.Frag BorrowCheck.BC BorrowCheck.BL.Corpus.Ledger.T2.B9Claim in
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
    (p := ⟨"x", []⟩) (P := [.field 0])
  bcf_end 'a

set_option maxHeartbeats 4000000 in
open BorrowCheck.BC.Tactics.Frag BorrowCheck.BL.Corpus.Ledger.T3.B5 in
theorem stepBy_wellTyped : decls.FragChecks := by
  bcf_frag_checks using wellFormed'
  bcf_fresh 'r
  bcf_step with 'r 'r
  bcf_end 'r
  bcf_fresh 'a
  bcf_fresh 'b
  bcf_constraint 'a 'b
  bcf_step_by BorrowCheck.BC.EvalRvF.resBorrow (α := ({ name := "a" } : BorrowCheck.BC.Lifetime))
    (β := ({ name := "b" } : BorrowCheck.BC.Lifetime)) (π := ⟨2, []⟩) (τ_p := .adt "Opt" [] []) (τ_f := .adt "Opt" [] [])
  bcft_match
  all_goals
    bcf_end 'a
    bcf_clean
    bcf_end 'b
    bcf_clean
    bcf_step
    bcf_run

/--
info: 'BorrowCheck.BL.Corpus.Ledger.StepByTests.stepBy_wellTyped' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms stepBy_wellTyped

end BorrowCheck.BL.Corpus.Ledger.StepByTests
