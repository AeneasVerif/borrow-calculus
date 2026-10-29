/-
  Extracted by `bc-extract` from `tuple-field-move-with-drop-borrow.rs` (Charon 0.1.299).
  Source: https://github.com/rust-lang/rust/blob/923c95cdf5ba65cea505aa2ea829f578e1506ed8/tests/ui/borrowck/tuple-field-move-with-drop-borrow.rs
  rustc arguments: --edition=2015

  Rust source:

```rust
//! Regression test for https://github.com/rust-lang/rust/issues/47703
//@ check-pass

struct WithDrop;

impl Drop for WithDrop {
    fn drop(&mut self) {}
}

fn consume(x: (&mut (), WithDrop)) -> &mut () { x.0 }

fn main() {}
```
-/
import BorrowCheck.BC.Syntax.Elab

crate BorrowCheck.Tests.Borrowck.TupleFieldMoveWithDropBorrow begin
  -- The panic result of every function.
  enum Result<+T: Forget + Call> has Move if T: Move {
    Ok(T),
    Panic,
  }

  -- The drop glue of a type.
  external fn drop_glue<'static, 'a, T>(x: &'a mut (⊥(T) | T)) -> Result<()> where 'a <= 'static;

  -- The end of the storage of a local (`StorageDead`), initialized or moved out.
  external fn storage_dead<'static, 'a, T>(x: &'a mut (⊥(T) | ⊥(T))) -> () where 'a <= 'static;

  struct WithDrop has Move;

  fn consume<'static, '_s0>(x: (&'_s0 mut (), WithDrop)) -> Result<&'_s0 mut ()> where '_s0 <= 'static {
    let _0: &'_1 mut ();
    let _2: &'_4 mut ();
    let _x0: &'_x0 mut &'_4 mut ();
    let _u1: ();
    let _d2: &'_d2 mut WithDrop;
    let _r3: Result<()>;
    let _x4: &'_x4 mut (&'_s0 mut (), WithDrop);
    let _x5: &'_x5 mut (&'_s0 mut (), WithDrop);

    _2 = &mut *x.0;
    _0 = &mut *_2;
    _x0 = &mut _2;
    _u1 = storage_dead::<'static, '_x0, &'_4 mut ()>(move _x0);
    _d2 = &mut x.1;
    _r3 = drop_glue::<'static, '_d2, WithDrop>(move _d2);
    match _r3 {
      Result::Ok => {
      },
      Result::Panic => {
        _x4 = &mut x;
        _u1 = storage_dead::<'static, '_x4, (&'_s0 mut (), WithDrop)>(move _x4);
        @out = Result::<&'_s0 mut ()>::Panic;
        return;
      },
    }
    _x5 = &mut x;
    _u1 = storage_dead::<'static, '_x5, (&'_s0 mut (), WithDrop)>(move _x5);
    @out = Result::<&'_s0 mut ()>::Ok(move _0);
    return;
  }

  fn main<'static>() -> Result<()> {
    let _0: ();

    _0 = ();
    _0 = ();
    @out = Result::<()>::Ok(move _0);
    return;
  }

  fn impl_Drop_for_WithDrop__drop<'static, '_s0>(self: &'_s0 mut WithDrop) -> Result<()> where '_s0 <= 'static {
    let _0: ();
    let _x0: &'_x0 mut &'_s0 mut WithDrop;
    let _u1: ();

    _0 = ();
    _0 = ();
    _x0 = &mut self;
    _u1 = storage_dead::<'static, '_x0, &'_s0 mut WithDrop>(move _x0);
    @out = Result::<()>::Ok(move _0);
    return;
  }

  -- Not extracted (Charon's drop glue, replaced by `drop_glue`): tuple_field_move_with_drop_borrow::WithDrop::{impl}::{DropGlue}
end
