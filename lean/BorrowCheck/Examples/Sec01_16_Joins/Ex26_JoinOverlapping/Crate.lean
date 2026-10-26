/-
  Joins (`doc/BC/00-examples.typ`, § Joins (overlapping selection)): after the
  `if`, `x` can be read without ending the lifetime of `p1`. The two branches are
  joined into the state of the document ("Result": `'a1 ≤ 'c0`, `'b0 ≤ 'c0`,
  `'d0 ≤ 'a0`, `'d0 ≤ 'b0`, `'d1 ≤ 'a1`, `'d1 ≤ 'b1`), from which the rest of
  the function is evaluated once, after the simplification of the document
  (`'d0 ≤ 'a0`, `'d0 ≤ 'c0`, `'d1 ≤ 'c0`, `'d1 ≤ 'b1`).
-/
import BorrowCheck.BC.Syntax.Elab

crate BorrowCheck.Examples.Sec01_16_Joins.Ex26_JoinOverlapping begin
  fn main(b: bool) {
    let x: u32;
    let y: u32;
    let z: u32;
    let p0: &'a mut u32;
    let p1: &'a mut u32;
    let c: bool;

    x = 0u32;
    y = 1u32;
    z = 2u32;
    if b {
      p0 = &mut x;
      p1 = &mut y;
    } else {
      p0 = &mut y;
      p1 = &mut z;
    }
    c = copy x == 0u32;
    assert_abort!(c);
    *p1 = 3u32;
    @out = ();
    return;
  }
end
