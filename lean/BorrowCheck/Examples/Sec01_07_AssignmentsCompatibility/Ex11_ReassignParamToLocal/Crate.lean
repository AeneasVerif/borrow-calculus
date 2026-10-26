/-
  Assignments and compatibility (`doc/BC/00-examples.typ`, § Assignments and
  compatibility, reinforcing the assignment constraints): rejected by rustc,
  accepted by BC; `p` is overwritten with a borrow of the input `x`, which only
  requires the two borrows to be compatible.
-/
import BorrowCheck.BC.Syntax.Elab

crate BorrowCheck.Examples.Sec01_07_AssignmentsCompatibility.Ex11_ReassignParamToLocal begin
  fn f<'a, T: Move + Forget>(p: &'a mut T, x: T) {
    p = &mut x;
    @out = ();
    return;
  }
end
