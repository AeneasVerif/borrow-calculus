/-
  Extracted by `bc-extract` from `type-annotation-with-hrtb.rs` (Charon 0.1.299).
  Source: https://github.com/rust-lang/rust/blob/923c95cdf5ba65cea505aa2ea829f578e1506ed8/tests/ui/nll/user-annotations/type-annotation-with-hrtb.rs
  rustc arguments: --edition=2015

  Rust source:

```rust
// Regression test for issue #69490

//@ check-pass

pub trait Trait<T> {
    const S: &'static str;
}

impl<T> Trait<()> for T
where
    T: for<'a> Trait<&'a ()>,
{
    // Use of `T::S` here caused an ICE
    const S: &'static str = T::S;
}

// Some similar cases that didn't ICE:

impl<'a, T> Trait<()> for (T,)
where
    T: Trait<&'a ()>,
{
    const S: &'static str = T::S;
}

impl<T> Trait<()> for [T; 1]
where
    T: Trait<for<'a> fn(&'a ())>,
{
    const S: &'static str = T::S;
}

fn main() {}
```
-/
import BorrowCheck.BC.Syntax.Elab

crate BorrowCheck.Tests.Nll.UserAnnotations.TypeAnnotationWithHrtb begin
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

  -- Not extracted nor checked (initializers of globals): type_annotation_with_hrtb::{impl}::S, type_annotation_with_hrtb::{impl}::S, type_annotation_with_hrtb::{impl}::S
end
