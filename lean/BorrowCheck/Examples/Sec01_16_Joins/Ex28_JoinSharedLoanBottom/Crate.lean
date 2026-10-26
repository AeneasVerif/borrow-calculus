/-
  Joins (`doc/BC/00-examples.typ`, § Joins (shared loan and bottom)): `y` is
  shared-borrowed in one branch and dropped in the other (`drop` is a local
  function). The two branches are joined into the state of the document
  (`'c ≤ 'a`, `'c ≤ 'b`, `x ↦ shared_loan 'a u32`, `y ↦ shared_loan 'b ⊥(u32)`,
  `p ↦ &'c u32`), from which the rest of the function is evaluated once.
-/
import BorrowCheck.BC.Syntax.Elab

crate BorrowCheck.Examples.Sec01_16_Joins.Ex28_JoinSharedLoanBottom begin
  fn drop<T: Move + Forget>(x: T) {
    @out = ();
    return;
  }

  fn main(b: bool) {
    let x: u32;
    let y: u32;
    let p: &'a u32;
    let u: ();

    x = 0u32;
    y = 1u32;
    p = &x;
    if b {
      p = &y;
    } else {
      u = drop::<u32>(move y);
    }
    @out = ();
    return;
  }
end
