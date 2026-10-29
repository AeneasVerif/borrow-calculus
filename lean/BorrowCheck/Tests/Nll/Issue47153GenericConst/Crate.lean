/-
  Extracted by `bc-extract` from `issue-47153-generic-const.rs` (Charon 0.1.299).
  Source: https://github.com/rust-lang/rust/blob/923c95cdf5ba65cea505aa2ea829f578e1506ed8/tests/ui/nll/issue-47153-generic-const.rs
  rustc arguments: --edition=2015

  Rust source:

```rust
//@ run-pass

// Regression test for #47153: constants in a generic context (such as
// a trait) used to ICE.

#![allow(warnings)]

trait Foo {
    const B: bool = true;
}

struct Bar<T> { x: T }

impl<T> Bar<T> {
    const B: bool = true;
}

fn main() { }
```
-/
import BorrowCheck.BC.Syntax.Elab

crate BorrowCheck.Tests.Nll.Issue47153GenericConst begin
  -- The panic result of every function.
  enum Result<+T: Forget + Call> has Move if T: Move {
    Ok(T),
    Panic,
  }

  struct Bar<+T: Forget + Call> has Move if T: Move { x: T }

  fn main<'static>() -> Result<()> {
    let _0: ();

    _0 = ();
    _0 = ();
    @out = Result::<()>::Ok(move _0);
    return;
  }

  -- Not extracted nor checked (initializers of globals): issue_47153_generic_const::Foo::B, issue_47153_generic_const::{impl}::B
end
