/-
  Assignments: forgettable judgement (`doc/BC/00-examples.typ`, § Assignments:
  forgettable judgement, first example): overwriting `p0`, which was reborrowed
  by `p1`, requires the constraint `'b ≤ 'a`.
-/
import BorrowCheck.BC.Syntax.Elab

crate BorrowCheck.Examples.Sec01_10_AssignmentsForgettable.Ex13_ForgettableReborrow begin
  fn main() {
    let x: u32;
    let y: u32;
    let p0: &'a mut u32;
    let p1: &'a mut u32;

    x = 0u32;
    p0 = &mut x;
    p1 = &mut *p0;
    y = 0u32;
    p0 = &mut y;
    *p1 = 1u32;
    @out = ();
    return;
  }
end
