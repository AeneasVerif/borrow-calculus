/-
  The crate of `Crate.lean`, extracted from the rustc test `tests/ui/nll/issue-45696-no-variant-box-recur.rs`, is well
  formed and borrow-checks.
-/
import BorrowCheck.Tests.Nll.Issue45696NoVariantBoxRecur.Proofs

namespace BorrowCheck.Tests.Nll.Issue45696NoVariantBoxRecur

theorem wellFormed (ext : Externals) (h : ext.WellFormed) : (decls ext).WellFormed :=
  wellFormed' ext h

theorem borrowChecks (ext : Externals) (h_wf : ext.WellFormed) (h : ext.BorrowChecks) :
    (decls ext).BorrowChecks :=
  borrowChecks' ext h_wf h

/--
info: 'BorrowCheck.Tests.Nll.Issue45696NoVariantBoxRecur.wellFormed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms wellFormed

/--
info: 'BorrowCheck.Tests.Nll.Issue45696NoVariantBoxRecur.borrowChecks' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms borrowChecks

end BorrowCheck.Tests.Nll.Issue45696NoVariantBoxRecur
