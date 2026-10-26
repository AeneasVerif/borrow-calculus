/-
  Assignments: forgettable judgement (`doc/BC/00-examples.typ`, § Assignments:
  forgettable judgement, self-reborrowing): `p` is overwritten with a reborrow
  of its own content, under the constraint `'b ≤ 'a`.
-/
import BorrowCheck.BC.Syntax.Elab

crate BorrowCheck.Examples.Sec01_10_AssignmentsForgettable.Ex14_SelfReborrow begin
  fn main() {
    let x: u32;
    let p: &'a mut u32;

    x = 0u32;
    p = &mut x;
    p = &mut *p;
    *p = 1u32;
    @out = ();
    return;
  }
end
