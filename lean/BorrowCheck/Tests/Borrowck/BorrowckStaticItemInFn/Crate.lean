/-
  Extracted by `bc-extract` from `borrowck-static-item-in-fn.rs` (Charon 0.1.299).
  Source: https://github.com/rust-lang/rust/blob/923c95cdf5ba65cea505aa2ea829f578e1506ed8/tests/ui/borrowck/borrowck-static-item-in-fn.rs
  rustc arguments: --edition=2015

  Rust source:

```rust
//@ run-pass
#![allow(dead_code)]
// Regression test for issue #7740


pub fn main() {
    static A: &'static char = &'A';
}
```
-/
import BorrowCheck.BC.Syntax.Elab

crate BorrowCheck.Tests.Borrowck.BorrowckStaticItemInFn begin
  -- The panic result of every function.
  enum Result<+T: Forget + Call> has Move if T: Move {
    Ok(T),
    Panic,
  }

  fn main<'static>() -> Result<()> {
    let _0: ();

    _0 = ();
    _0 = ();
    @out = Result::<()>::Ok(move _0);
    return;
  }

  -- Not extracted nor checked (initializers of globals): borrowck_static_item_in_fn::main::A, borrowck_static_item_in_fn::main::A::{PromotedConst}
end
