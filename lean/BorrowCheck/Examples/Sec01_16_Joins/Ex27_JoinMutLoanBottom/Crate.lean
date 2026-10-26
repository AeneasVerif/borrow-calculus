/-
  Joins (`doc/BC/00-examples.typ`, § Joins (mutable loan and bottom)): `y` is
  mutably borrowed in one branch and dropped in the other (`drop` is a local
  function). The two branches are joined into the state of the document
  (`'c ≤ 'a`, `'c ≤ 'b`, `x ↦ mut_loan 'a u32`, `y ↦ mut_loan 'b ⊥(u32)`,
  `p ↦ &'c mut u32`), from which the rest of the function is evaluated once.
-/
import BorrowCheck.BC.Syntax.Elab

crate BorrowCheck.Examples.Sec01_16_Joins.Ex27_JoinMutLoanBottom begin
  fn drop<T: Move + Forget>(x: T) {
    @out = ();
    return;
  }

  fn main(b: bool) {
    let x: u32;
    let y: u32;
    let p: &'a mut u32;
    let u: ();

    x = 0u32;
    y = 1u32;
    p = &mut x;
    if b {
      p = &mut y;
    } else {
      u = drop::<u32>(move y);
    }
    *p = 2u32;
    @out = ();
    return;
  }
end
