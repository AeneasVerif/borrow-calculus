/-
  The crate of `Crate.lean` is well formed and borrow-checks.
-/
import BorrowCheck.Examples.Sec01_17_LifetimeResurrection.Ex32_InvariantJoin.Proofs

namespace BorrowCheck.Examples.Sec01_17_LifetimeResurrection.Ex32_InvariantJoin

theorem wellFormed : decls.WellFormed := wellFormed'

theorem borrowChecks : decls.BorrowChecks := borrowChecks'

/--
info: 'BorrowCheck.Examples.Sec01_17_LifetimeResurrection.Ex32_InvariantJoin.wellFormed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms wellFormed

/--
info: 'BorrowCheck.Examples.Sec01_17_LifetimeResurrection.Ex32_InvariantJoin.borrowChecks' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms borrowChecks

end BorrowCheck.Examples.Sec01_17_LifetimeResurrection.Ex32_InvariantJoin
