/-
  The crate of `Crate.lean` is well formed and borrow-checks, assuming that its
  external function is well formed and borrow-checks.
-/
import BorrowCheck.Examples.Sec01_21_SelfReferential.Ex34_SelfRefNewReborrow.Proofs

namespace BorrowCheck.Examples.Sec01_21_SelfReferential.Ex34_SelfRefNewReborrow

theorem wellFormed (ext : Externals) (h : ext.WellFormed) : (decls ext).WellFormed :=
  wellFormed' ext h

theorem borrowChecks (ext : Externals) (h_wf : ext.WellFormed) (h : ext.BorrowChecks) :
    (decls ext).BorrowChecks :=
  borrowChecks' ext h_wf h

/--
info: 'BorrowCheck.Examples.Sec01_21_SelfReferential.Ex34_SelfRefNewReborrow.wellFormed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms wellFormed

/--
info: 'BorrowCheck.Examples.Sec01_21_SelfReferential.Ex34_SelfRefNewReborrow.borrowChecks' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms borrowChecks

end BorrowCheck.Examples.Sec01_21_SelfReferential.Ex34_SelfRefNewReborrow
