/-
  The crate of `Crate.lean` is well formed and borrow-checks.
-/
import BorrowCheck.Examples.Sec01_04_SharedReborrows.Ex03_SharedReborrowThroughMut.Proofs

namespace BorrowCheck.Examples.Sec01_04_SharedReborrows.Ex03_SharedReborrowThroughMut

theorem wellFormed : decls.WellFormed := wellFormed'

theorem borrowChecks : decls.BorrowChecks := borrowChecks'

/--
info: 'BorrowCheck.Examples.Sec01_04_SharedReborrows.Ex03_SharedReborrowThroughMut.wellFormed' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms wellFormed

/--
info: 'BorrowCheck.Examples.Sec01_04_SharedReborrows.Ex03_SharedReborrowThroughMut.borrowChecks' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms borrowChecks

end BorrowCheck.Examples.Sec01_04_SharedReborrows.Ex03_SharedReborrowThroughMut
