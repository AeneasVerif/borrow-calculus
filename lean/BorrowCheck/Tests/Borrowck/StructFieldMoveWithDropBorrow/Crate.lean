/-
  Extracted by `bc-extract` from `struct-field-move-with-drop-borrow.rs` (Charon 0.1.299).
  Source: https://github.com/rust-lang/rust/blob/923c95cdf5ba65cea505aa2ea829f578e1506ed8/tests/ui/borrowck/struct-field-move-with-drop-borrow.rs
  rustc arguments: --edition=2015

  Rust source:

```rust
//! Regression test for https://github.com/rust-lang/rust/issues/47703
//@ check-pass

struct AtomicRefMut<'a> {
    value: &'a mut i32,
    borrow: AtomicBorrowRefMut,
}

struct AtomicBorrowRefMut {
}

impl Drop for AtomicBorrowRefMut {
    fn drop(&mut self) {
    }
}

fn map(orig: AtomicRefMut) -> AtomicRefMut {
    AtomicRefMut {
        value: orig.value,
        borrow: orig.borrow,
    }
}

fn main() {}
```
-/
import BorrowCheck.BC.Syntax.Elab

crate BorrowCheck.Tests.Borrowck.StructFieldMoveWithDropBorrow begin
  -- The panic result of every function.
  enum Result<+T: Forget + Call> has Move if T: Move {
    Ok(T),
    Panic,
  }

  -- The end of the storage of a local (`StorageDead`), initialized or moved out.
  external fn storage_dead<'static, 'a, T>(x: &'a mut (⊥(T) | ⊥(T))) -> () where 'a <= 'static;

  struct AtomicRefMut<+'a> has Move { value: &'a mut i32, borrow: AtomicBorrowRefMut }

  struct AtomicBorrowRefMut has Move;

  fn map<'static, '_s0>(orig: AtomicRefMut<'_s0>) -> Result<AtomicRefMut<'_s0>> where '_s0 <= 'static {
    let _0: AtomicRefMut<'_1>;
    let _2: &'_4 mut i32;
    let _3: AtomicBorrowRefMut;
    let _x0: &'_x0 mut AtomicBorrowRefMut;
    let _u1: ();
    let _x2: &'_x2 mut &'_4 mut i32;
    let _x3: &'_x3 mut AtomicRefMut<'_s0>;

    _2 = &mut *(orig as AtomicRefMut).0;
    _3 = move (orig as AtomicRefMut).1;
    _0 = AtomicRefMut(move _2, move _3);
    _x0 = &mut _3;
    _u1 = storage_dead::<'static, '_x0, AtomicBorrowRefMut>(move _x0);
    _x2 = &mut _2;
    _u1 = storage_dead::<'static, '_x2, &'_4 mut i32>(move _x2);
    _x3 = &mut orig;
    _u1 = storage_dead::<'static, '_x3, AtomicRefMut<'_s0>>(move _x3);
    @out = Result::<AtomicRefMut<'_s0>>::Ok(move _0);
    return;
  }

  fn main<'static>() -> Result<()> {
    let _0: ();

    _0 = ();
    _0 = ();
    @out = Result::<()>::Ok(move _0);
    return;
  }

  fn impl_Drop_for_AtomicBorrowRefMut__drop<'static, '_s0>(self: &'_s0 mut AtomicBorrowRefMut) -> Result<()> where '_s0 <= 'static {
    let _0: ();
    let _x0: &'_x0 mut &'_s0 mut AtomicBorrowRefMut;
    let _u1: ();

    _0 = ();
    _0 = ();
    _x0 = &mut self;
    _u1 = storage_dead::<'static, '_x0, &'_s0 mut AtomicBorrowRefMut>(move _x0);
    @out = Result::<()>::Ok(move _0);
    return;
  }

  -- Not extracted (Charon's drop glue, replaced by `drop_glue`): struct_field_move_with_drop_borrow::AtomicBorrowRefMut::{impl}::{DropGlue}
end
