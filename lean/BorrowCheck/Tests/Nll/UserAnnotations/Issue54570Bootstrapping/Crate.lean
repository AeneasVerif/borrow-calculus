/-
  Extracted by `bc-extract` from `issue-54570-bootstrapping.rs` (Charon 0.1.299).
  Source: https://github.com/rust-lang/rust/blob/923c95cdf5ba65cea505aa2ea829f578e1506ed8/tests/ui/nll/user-annotations/issue-54570-bootstrapping.rs
  rustc arguments: --edition=2015

  Rust source:

```rust
//@ check-pass

// This test is reduced from a scenario pnkfelix encountered while
// bootstrapping the compiler.

#[derive(Copy, Clone)]
pub struct Spanned<T> {
    pub node: T,
    pub span: Span,
}

pub type Variant = Spanned<VariantKind>;
// #[derive(Clone)] pub struct Variant { pub node: VariantKind, pub span: Span, }

#[derive(Clone)]
pub struct VariantKind { }

#[derive(Copy, Clone)]
pub struct Span;

pub fn variant_to_span(variant: Variant) {
    match variant {
        Variant {
            span: _span,
            ..
        } => { }
    };
}

fn main() { }
```
-/
import BorrowCheck.BC.Syntax.Elab

crate BorrowCheck.Tests.Nll.UserAnnotations.Issue54570Bootstrapping begin
  -- The panic result of every function.
  enum Result<+T: Forget + Call> has Move if T: Move {
    Ok(T),
    Panic,
  }

  struct Spanned<+T: Forget + Call> has Move if T: Move, has Copy if T: Copy { node: T, span: Span }

  struct VariantKind has Move;

  struct Span has Move, has Copy;

  fn variant_to_span<'static>(variant: Spanned<VariantKind>) -> Result<()> {
    let _0: ();
    let _span_2: Span;

    _0 = ();
    _span_2 = copy (variant as Spanned).1;
    _0 = ();
    @out = Result::<()>::Ok(move _0);
    return;
  }

  fn main<'static>() -> Result<()> {
    let _0: ();

    _0 = ();
    _0 = ();
    @out = Result::<()>::Ok(move _0);
    return;
  }

  -- Not extracted (unused): issue_54570_bootstrapping::{impl}::clone, issue_54570_bootstrapping::{impl}::clone, issue_54570_bootstrapping::{impl}::clone
end
