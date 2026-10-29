/-
  The crate of `Crate.lean`, extracted from the rustc test `tests/ui/nll/normalization-bounds.rs`, is well
  formed and borrow-checks.
-/
import BorrowCheck.Tests.Nll.NormalizationBounds.Proofs

namespace BorrowCheck.Tests.Nll.NormalizationBounds

theorem wellFormed : decls.WellFormed := wellFormed'

theorem borrowChecks : decls.BorrowChecks := borrowChecks'

/--
info: 'BorrowCheck.Tests.Nll.NormalizationBounds.wellFormed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms wellFormed

/--
info: 'BorrowCheck.Tests.Nll.NormalizationBounds.borrowChecks' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms borrowChecks

end BorrowCheck.Tests.Nll.NormalizationBounds
