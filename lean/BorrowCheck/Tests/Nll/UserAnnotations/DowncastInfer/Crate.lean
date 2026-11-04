/-
  Extracted by `bc-extract` from `downcast-infer.rs` (Charon 0.1.299).
  Source: https://github.com/rust-lang/rust/blob/923c95cdf5ba65cea505aa2ea829f578e1506ed8/tests/ui/nll/user-annotations/downcast-infer.rs
  rustc arguments: --edition=2015

  Rust source:

```rust
//@ check-pass

// Check that we don't try to downcast `_` when type-checking the annotation.
fn main() {
    let x = Some(Some(Some(1)));

    match x {
        Some::<Option<_>>(Some(Some(v))) => (),
        _ => (),
    }
}
```
-/
import BorrowCheck.BC.Syntax.Elab

crate BorrowCheck.Tests.Nll.UserAnnotations.DowncastInfer begin
  -- The panic result of every function.
  enum Result<+T: Forget + Call> has Move if T: Move {
    Ok(T),
    Panic,
  }

  -- The end of the storage of a local (`StorageDead`), initialized or moved out.
  external fn storage_dead<'static, 'a, T>(x: &'a mut (⊥(T) | ⊥(T))) -> () where 'a <= 'static;

  enum Option<+T: Forget + Call> has Move if T: Move {
    None,
    Some(T),
  }

  fn main<'static>() -> Result<()> {
    let _0: ();
    let x: Option<Option<Option<i32>>>;
    let _2: Option<Option<i32>>;
    let _3: Option<i32>;
    let v: i32;
    let _x0: &'_x0 mut Option<i32>;
    let _u1: ();
    let _x2: &'_x2 mut Option<Option<i32>>;
    let _x3: &'_x3 mut i32;
    let _x4: &'_x4 mut Option<Option<Option<i32>>>;
    let _x5: &'_x5 mut Option<Option<Option<i32>>>;

    _0 = ();
    _3 = Option::<i32>::Some(1i32);
    _2 = Option::<Option<i32>>::Some(move _3);
    _x0 = &mut _3;
    _u1 = storage_dead::<'static, '_x0, Option<i32>>(move _x0);
    x = Option::<Option<Option<i32>>>::Some(move _2);
    _x2 = &mut _2;
    _u1 = storage_dead::<'static, '_x2, Option<Option<i32>>>(move _x2);
    match x {
      Option::None => {
      },
      Option::Some => {
        match (x as Option::Some).0 {
          Option::None => {
          },
          Option::Some => {
            match ((x as Option::Some).0 as Option::Some).0 {
              Option::None => {
              },
              Option::Some => {
                v = copy (((x as Option::Some).0 as Option::Some).0 as Option::Some).0;
                _0 = ();
                _x3 = &mut v;
                _u1 = storage_dead::<'static, '_x3, i32>(move _x3);
                _x4 = &mut x;
                _u1 = storage_dead::<'static, '_x4, Option<Option<Option<i32>>>>(move _x4);
                @out = Result::<()>::Ok(move _0);
                return;
              },
            }
          },
        }
      },
    }
    _0 = ();
    _x5 = &mut x;
    _u1 = storage_dead::<'static, '_x5, Option<Option<Option<i32>>>>(move _x5);
    @out = Result::<()>::Ok(move _0);
    return;
  }
end
