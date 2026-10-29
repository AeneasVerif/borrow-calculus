/-
  Extracted by `bc-extract` from `issue-52078.rs` (Charon 0.1.299).
  Source: https://github.com/rust-lang/rust/blob/923c95cdf5ba65cea505aa2ea829f578e1506ed8/tests/ui/nll/issue-52078.rs
  rustc arguments: --edition=2015

  Rust source:

```rust
// Regression test for #52078: we were failing to infer a relationship
// between `'a` and `'b` below due to inference variables introduced
// during the normalization process.
//
//@ check-pass

struct Drain<'a, T: 'a> {
    _marker: ::std::marker::PhantomData<&'a T>,
}

trait Join {
    type Value;
    fn get(value: &mut Self::Value);
}

impl<'a, T> Join for Drain<'a, T> {
    type Value = &'a mut Option<T>;

    fn get<'b>(value: &'b mut Self::Value) {
    }
}

fn main() {
}
```
-/
import BorrowCheck.BC.Syntax.Elab

crate BorrowCheck.Tests.Nll.Issue52078 begin
  -- The panic result of every function.
  enum Result<+T: Forget + Call> has Move if T: Move {
    Ok(T),
    Panic,
  }

  -- The end of the storage of a local (`StorageDead`), initialized or moved out.
  external fn storage_dead<'static, 'a, T>(x: &'a mut (⊥(T) | ⊥(T))) -> () where 'a <= 'static;

  struct Drain<+'a, +T: Forget + Call> has Move if T: Move { _marker: PhantomData<&'a T> }

  enum Option<+T: Forget + Call> has Move if T: Move {
    None,
    Some(T),
  }

  struct PhantomData<+T: Forget + Call> has Move if T: Move;

  fn main<'static>() -> Result<()> {
    let _0: ();

    _0 = ();
    _0 = ();
    @out = Result::<()>::Ok(move _0);
    return;
  }

  fn impl_Join_for_Drain__get<'static, 'a, '_s1, T: Move + Forget>(value: &'_s1 mut &'a mut Option<T>) -> Result<()> where '_s1 <= 'a, 'a <= 'static, '_s1 <= 'static {
    let _0: ();
    let _x0: &'_x0 mut &'_s1 mut &'a mut Option<T>;
    let _u1: ();

    _0 = ();
    _0 = ();
    _x0 = &mut value;
    _u1 = storage_dead::<'static, '_x0, &'_s1 mut &'a mut Option<T>>(move _x0);
    @out = Result::<()>::Ok(move _0);
    return;
  }
end
