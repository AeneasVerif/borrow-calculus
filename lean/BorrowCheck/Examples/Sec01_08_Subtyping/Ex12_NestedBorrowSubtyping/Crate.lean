/-
  Subtyping (`doc/BC/00-examples.typ`, § Subtyping, nested borrows): after
  `*pp = &mut y`, ending `'a` and `'b` requires the current value
  `&'c mut u32` of `pp` to be a subtype of its promised value `&'a mut u32`,
  that is `'a ≤ 'c`.
-/
import BorrowCheck.BC.Syntax.Elab

crate BorrowCheck.Examples.Sec01_08_Subtyping.Ex12_NestedBorrowSubtyping begin
  fn main() {
    let x: u32;
    let y: u32;
    let p: &'a mut u32;
    let pp: &'a mut &'a mut u32;
    let b: bool;

    x = 0u32;
    y = 1u32;
    p = &mut x;
    pp = &mut p;
    *pp = &mut y;
    b = copy x == 0u32;
    assert_abort!(b);
    @out = ();
    return;
  }
end
