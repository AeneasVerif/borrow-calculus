/-
  The crate of `Crate.lean`, extracted from the rustc test `tests/ui/borrowck/alias-liveness/gat-outlives.rs`, is well
  formed and borrow-checks.
-/
import BorrowCheck.Tests.Borrowck.AliasLiveness.GatOutlives.Proofs

namespace BorrowCheck.Tests.Borrowck.AliasLiveness.GatOutlives

theorem wellFormed : decls.WellFormed := wellFormed'

theorem borrowChecks : decls.BorrowChecks := borrowChecks'

/--
info: 'BorrowCheck.Tests.Borrowck.AliasLiveness.GatOutlives.wellFormed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms wellFormed

/--
info: 'BorrowCheck.Tests.Borrowck.AliasLiveness.GatOutlives.borrowChecks' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms borrowChecks

end BorrowCheck.Tests.Borrowck.AliasLiveness.GatOutlives
