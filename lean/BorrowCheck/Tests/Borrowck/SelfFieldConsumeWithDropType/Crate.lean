/-
  Extracted by `bc-extract` from `self-field-consume-with-drop-type.rs` (Charon 0.1.299).
  Source: https://github.com/rust-lang/rust/blob/923c95cdf5ba65cea505aa2ea829f578e1506ed8/tests/ui/borrowck/self-field-consume-with-drop-type.rs
  rustc arguments: --edition=2015

  Rust source:

```rust
//! Regression test for https://github.com/rust-lang/rust/issues/47703
//@ check-pass

struct MyStruct<'a> {
    field: &'a mut (),
    field2: WithDrop
}

struct WithDrop;

impl Drop for WithDrop {
    fn drop(&mut self) {}
}

impl<'a> MyStruct<'a> {
    fn consume(self) -> &'a mut () { self.field }
}

fn main() {}
```
-/
import BorrowCheck.BC.Syntax.Elab

crate BorrowCheck.Tests.Borrowck.SelfFieldConsumeWithDropType begin
  -- The panic result of every function.
  enum Result<+T: Forget + Call> has Move if T: Move {
    Ok(T),
    Panic,
  }

  -- The drop glue of a type.
  external fn drop_glue<'static, 'a, T>(x: &'a mut (⊥(T) | T)) -> Result<()> where 'a <= 'static;

  -- The end of the storage of a local (`StorageDead`), initialized or moved out.
  external fn storage_dead<'static, 'a, T>(x: &'a mut (⊥(T) | ⊥(T))) -> () where 'a <= 'static;

  struct MyStruct<+'a> has Move { field: &'a mut (), field2: WithDrop }

  struct WithDrop has Move;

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

  fn consume<'static, 'a>(self: MyStruct<'a>) -> Result<&'a mut ()> where 'a <= 'static {
    let _0: &'_1 mut ();
    let _2: &'_4 mut ();
    let _x0: &'_x0 mut &'_4 mut ();
    let _u1: ();
    let _d2: &'_d2 mut WithDrop;
    let _r3: Result<()>;
    let _x4: &'_x4 mut MyStruct<'a>;
    let _x5: &'_x5 mut MyStruct<'a>;

    _2 = &mut *(self as MyStruct).0;
    _0 = &mut *_2;
    _x0 = &mut _2;
    _u1 = storage_dead::<'static, '_x0, &'_4 mut ()>(move _x0);
    _d2 = &mut (self as MyStruct).1;
    _r3 = drop_glue::<'static, '_d2, WithDrop>(move _d2);
    match _r3 {
      Result::Ok => {
      },
      Result::Panic => {
        _x4 = &mut self;
        _u1 = storage_dead::<'static, '_x4, MyStruct<'a>>(move _x4);
        @out = Result::<&'a mut ()>::Panic;
        return;
      },
    }
    _x5 = &mut self;
    _u1 = storage_dead::<'static, '_x5, MyStruct<'a>>(move _x5);
    @out = Result::<&'a mut ()>::Ok(move _0);
    return;
  }

  -- Not extracted (Charon's drop glue, replaced by `drop_glue`): self_field_consume_with_drop_type::WithDrop::{impl}::{DropGlue}, self_field_consume_with_drop_type::MyStruct::{impl}::{DropGlue}
end
