/-
  Moves, copies and shared borrows (`doc/BC/00-examples.typ`, § Moves, copies
  and shared borrows, moving a bottom): a value containing `⊥` can be moved.
  The final call `f(move z)` of the document is rejected by BC and omitted.
-/
import BorrowCheck.BC.Syntax.Elab

crate BorrowCheck.Examples.Sec01_11_MovesCopiesSharedBorrows.Ex15_MoveBottom begin
  fn main() {
    let x: (u32, u32);
    let y: u32;
    let z: (u32, u32);

    x = (0u32, 1u32);
    y = move x.0;
    z = move x;
    @out = ();
    return;
  }
end
