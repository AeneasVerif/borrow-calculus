/-
  Reserved borrows (`doc/BC/00-examples.typ`, § Reserved borrows): `x` is
  shared-borrowed by `p1` while reserved by `p0`; `p1` is given to a function
  `f` (a local function taking a shared borrow); ending the activation lifetime
  `'a` (together with the lifetime `'c` of the shared borrow) activates `p0`,
  which can then be written through.
-/
import BorrowCheck.BC.Syntax.Elab

crate BorrowCheck.Examples.Sec01_12_ReservedBorrows.Ex20_TwoPhaseBorrow begin
  fn f<'a>(x: &'a u32) {
    @out = ();
    return;
  }

  fn main() {
    let x: u32;
    let p0: &'a mut u32;
    let p1: &'a u32;
    let u: ();

    x = 0u32;
    p0 = &two_phase x;
    p1 = &x;
    u = f::<'c>(move p1);
    *p0 = 1u32;
    @out = ();
    return;
  }
end
