/-
  Shared (re-)borrows (`doc/BC/00-examples.typ`, § Shared (re-)borrows, first
  example): `p2` reborrows the content of the shared borrow `p1`, for a lifetime
  `'b` shorter than `'a`.
-/
import BorrowCheck.BC.Syntax.Elab

crate BorrowCheck.Examples.Sec01_04_SharedReborrows.Ex02_SharedReborrow begin
  fn main() {
    let x: u32;
    let p1: &'a u32;
    let p2: &'a u32;

    x = 0u32;
    p1 = &x;
    p2 = &*p1;
    @out = ();
    return;
  }
end
