/-
  The crate of `Crate.lean`, extracted from the rustc test `tests/ui/nll/unexpected-inference-var-ice-116599.rs`, is well
  formed and borrow-checks.
-/
import BorrowCheck.Tests.Nll.UnexpectedInferenceVarIce116599.Proofs

namespace BorrowCheck.Tests.Nll.UnexpectedInferenceVarIce116599

theorem wellFormed : decls.WellFormed := wellFormed'

theorem borrowChecks : decls.BorrowChecks := borrowChecks'

/--
info: 'BorrowCheck.Tests.Nll.UnexpectedInferenceVarIce116599.wellFormed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms wellFormed

/--
info: 'BorrowCheck.Tests.Nll.UnexpectedInferenceVarIce116599.borrowChecks' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms borrowChecks

end BorrowCheck.Tests.Nll.UnexpectedInferenceVarIce116599
