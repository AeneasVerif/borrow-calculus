/-
  Joins (`doc/BC/00-examples.typ`, § Joins (inlined choose)): `p` borrows `x`
  or `y` depending on the branch. The two branches are joined into the state of
  the document (`'c ≤ 'a`, `'c ≤ 'b`, `x ↦ mut_loan 'a u32`,
  `y ↦ mut_loan 'b u32`, `p ↦ &'c mut u32`), from which the rest of the
  function is evaluated once.
-/
import BorrowCheck.BC.Syntax.Elab

crate BorrowCheck.Examples.Sec01_16_Joins.Ex25_JoinChoose begin
  fn main(b: bool) {
    let x: u32;
    let y: u32;
    let p: &'a mut u32;

    x = 0u32;
    y = 1u32;
    if b {
      p = &mut x;
    } else {
      p = &mut y;
    }
    *p = 2u32;
    @out = ();
    return;
  }
end
