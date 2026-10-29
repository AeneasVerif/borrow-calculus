/-
  The crate of `Crate.lean`, extracted from the rustc test `tests/ui/nll/polonius/allow-backward-incompatible-drop-hint.rs`, is well
  formed and borrow-checks.
-/
import BorrowCheck.Tests.Nll.Polonius.AllowBackwardIncompatibleDropHint.Proofs

namespace BorrowCheck.Tests.Nll.Polonius.AllowBackwardIncompatibleDropHint

theorem wellFormed : decls.WellFormed := wellFormed'

theorem borrowChecks : decls.BorrowChecks := borrowChecks'

/--
info: 'BorrowCheck.Tests.Nll.Polonius.AllowBackwardIncompatibleDropHint.wellFormed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms wellFormed

/--
info: 'BorrowCheck.Tests.Nll.Polonius.AllowBackwardIncompatibleDropHint.borrowChecks' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms borrowChecks

end BorrowCheck.Tests.Nll.Polonius.AllowBackwardIncompatibleDropHint
