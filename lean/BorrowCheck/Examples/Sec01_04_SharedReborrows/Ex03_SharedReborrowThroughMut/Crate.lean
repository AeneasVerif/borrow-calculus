/-
  Shared (re-)borrows (`doc/BC/00-examples.typ`, § Shared (re-)borrows, second
  example): `pp2` reborrows, through the shared borrow `pp1`, the content of the
  mutable borrow `p`; its lifetime is shorter than both.
-/
import BorrowCheck.BC.Syntax.Elab

crate BorrowCheck.Examples.Sec01_04_SharedReborrows.Ex03_SharedReborrowThroughMut begin
  fn main() {
    let x: u32;
    let p: &'a mut u32;
    let pp1: &'a &'a mut u32;
    let pp2: &'a u32;

    x = 0u32;
    p = &mut x;
    pp1 = &p;
    pp2 = &**pp1;
    @out = ();
    return;
  }
end
