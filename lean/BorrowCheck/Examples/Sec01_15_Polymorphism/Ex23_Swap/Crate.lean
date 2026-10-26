/-
  Polymorphism (`doc/BC/00-examples.typ`, § Polymorphism, swap): swapping
  the contents of two mutable borrows requires the type parameter to be
  moveable.
-/
import BorrowCheck.BC.Syntax.Elab

crate BorrowCheck.Examples.Sec01_15_Polymorphism.Ex23_Swap begin
  fn swap<'a, T: Move + Forget>(x: &'a mut T, y: &'a mut T) {
    let tmp: T;

    tmp = move *x;
    *x = move *y;
    *y = move tmp;
    @out = ();
    return;
  }
end
