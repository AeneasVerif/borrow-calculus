/-
  The crate of `Crate.lean` is well formed and borrow-checks.
-/
import BorrowCheck.Examples.Sec01_03_MutableReborrows.Ex01_MutReborrow.Proofs

namespace BorrowCheck.Examples.Sec01_03_MutableReborrows.Ex01_MutReborrow

theorem wellFormed : decls.WellFormed := wellFormed'

theorem borrowChecks : decls.BorrowChecks := borrowChecks'

/--
info: 'BorrowCheck.Examples.Sec01_03_MutableReborrows.Ex01_MutReborrow.wellFormed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms wellFormed

/--
info: 'BorrowCheck.Examples.Sec01_03_MutableReborrows.Ex01_MutReborrow.borrowChecks' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms borrowChecks

end BorrowCheck.Examples.Sec01_03_MutableReborrows.Ex01_MutReborrow
