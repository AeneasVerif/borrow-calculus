/-
  Ending lifetimes (`doc/BC/00-examples.typ`, § Ending lifetimes, and § Empty
  lifetime, second example): to read `x` we end the lifetime `'a` of its loan
  together with the lifetime `'b` of the reborrow `p2`.
-/
import BorrowCheck.BC.Syntax.Elab

crate BorrowCheck.Examples.Sec01_06_Reorganization.Ex06_EndLifetimeGroup begin
  fn main() {
    let x: u32;
    let p1: &'a mut u32;
    let p2: &'a mut u32;
    let b: bool;

    x = 0u32;
    p1 = &mut x;
    p2 = &mut *p1;
    b = copy x == 0u32;
    assert_abort!(b);
    @out = ();
    return;
  }
end
