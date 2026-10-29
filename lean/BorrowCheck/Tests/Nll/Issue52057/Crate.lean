/-
  Extracted by `bc-extract` from `issue-52057.rs` (Charon 0.1.299).
  Source: https://github.com/rust-lang/rust/blob/923c95cdf5ba65cea505aa2ea829f578e1506ed8/tests/ui/nll/issue-52057.rs
  rustc arguments: --edition=2015

  Rust source:

```rust
// Regression test for #52057. There is an implied bound
// that `I: 'x` where `'x` is the lifetime of the reference `&mut Self::Input`
// in `parse_first`; but to observe that, one must normalize first.
//
//@ run-pass

pub trait Parser {
    type Input;

    fn parse_first(input: &mut Self::Input);
}

impl<'a, I, P: ?Sized> Parser for &'a mut P
where
    P: Parser<Input = I>,
{
    type Input = I;

    fn parse_first(_: &mut Self::Input) {}
}

fn main() {}
```
-/
import BorrowCheck.BC.Syntax.Elab

crate BorrowCheck.Tests.Nll.Issue52057 begin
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

  -- Not extracted (unused): issue_52057::{impl}::parse_first
end
