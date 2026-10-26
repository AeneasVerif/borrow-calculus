/-
  Mutable (re-)borrows (`doc/BC/00-examples.typ`, § Mutable (re-)borrows):
  `p2` reborrows the content of `p1`; `'b` must end before `'a`.
-/
import BorrowCheck.BC.Syntax.Elab

crate BorrowCheck.Examples.Sec01_03_MutableReborrows.Ex01_MutReborrow begin
  fn main() {
    let x: u32;
    let p1: &'a mut u32;
    let p2: &'a mut u32;

    x = 0u32;
    p1 = &mut x;
    p2 = &mut *p1;
    *p2 = 1u32;
    @out = ();
    return;
  }
end
