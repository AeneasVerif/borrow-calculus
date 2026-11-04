/-
  Extracted by `bc-extract` from `drops.rs` (Charon 0.1.299).
  rustc arguments: --edition=2015

  Rust source:

```rust
pub struct WithDrop;

impl Drop for WithDrop {
    fn drop(&mut self) {}
}

pub struct MyStruct<'a> {
    field: &'a mut u32,
    field2: WithDrop,
}

// the drop of `self` only drops `self.1`: `self.0` is still reborrowed
pub fn consume<'a>(s: MyStruct<'a>) -> &'a mut u32 {
    s.field
}

pub struct Wrap<'p> {
    p: &'p mut i32,
}

impl<'p> Drop for Wrap<'p> {
    // `*self.p` goes through copies of the mutable borrow `self.p`
    fn drop(&mut self) {
        *self.p += 1;
    }
}
```
-/
import BorrowCheck.BC.Syntax.Elab

crate Golden.Drops begin
  -- The panic result of every function.
  enum Result<+T: Forget + Call> has Move if T: Move {
    Ok(T),
    Panic,
  }

  -- The drop glue of a type.
  external fn drop_glue<'static, 'a, T>(x: &'a mut (⊥(T) | T)) -> Result<()> where 'a <= 'static;

  -- The end of the storage of a local (`StorageDead`), initialized or moved out.
  external fn storage_dead<'static, 'a, T>(x: &'a mut (⊥(T) | ⊥(T))) -> () where 'a <= 'static;

  -- `add` on `i32`, with the overflow flag.
  external fn checked_add_i32<'static>(x: i32, y: i32) -> (i32, bool);

  struct WithDrop has Move;

  struct MyStruct<+'a> has Move { field: &'a mut u32, field2: WithDrop }

  struct Wrap<+'p> has Move { p: &'p mut i32 }

  fn consume<'static, 'a>(s: MyStruct<'a>) -> Result<&'a mut u32> where 'a <= 'static {
    let _0: &'_1 mut u32;
    let _2: &'_4 mut u32;
    let _x0: &'_x0 mut &'_4 mut u32;
    let _u1: ();
    let _d2: &'_d2 mut WithDrop;
    let _r3: Result<()>;
    let _x4: &'_x4 mut MyStruct<'a>;
    let _x5: &'_x5 mut MyStruct<'a>;

    _2 = &mut *(s as MyStruct).0;
    _0 = &mut *_2;
    _x0 = &mut _2;
    _u1 = storage_dead::<'static, '_x0, &'_4 mut u32>(move _x0);
    _d2 = &mut (s as MyStruct).1;
    _r3 = drop_glue::<'static, '_d2, WithDrop>(move _d2);
    match _r3 {
      Result::Ok => {
      },
      Result::Panic => {
        _x4 = &mut s;
        _u1 = storage_dead::<'static, '_x4, MyStruct<'a>>(move _x4);
        @out = Result::<&'a mut u32>::Panic;
        return;
      },
    }
    _x5 = &mut s;
    _u1 = storage_dead::<'static, '_x5, MyStruct<'a>>(move _x5);
    @out = Result::<&'a mut u32>::Ok(move _0);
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

  fn impl_Drop_for_Wrap__drop<'static, 'p, '_s1>(self: &'_s1 mut Wrap<'p>) -> Result<()> where '_s1 <= 'p, 'p <= 'static, '_s1 <= 'static {
    let _0: ();
    let _2: (i32, bool);
    let _3: &'_7 mut i32;
    let _4: &'_8 mut i32;
    let _c0: bool;
    let _x1: &'_x1 mut &'_8 mut i32;
    let _u2: ();
    let _x3: &'_x3 mut &'_7 mut i32;
    let _x4: &'_x4 mut (i32, bool);
    let _x5: &'_x5 mut &'_s1 mut Wrap<'p>;
    let _x6: &'_x6 mut &'_8 mut i32;
    let _x7: &'_x7 mut &'_7 mut i32;
    let _x8: &'_x8 mut (i32, bool);
    let _x9: &'_x9 mut &'_s1 mut Wrap<'p>;

    _0 = ();
    _2 = checked_add_i32::<'static>(copy *(*self as Wrap).0, 1i32);
    _3 = &mut *(*self as Wrap).0;
    _c0 = move _2.1;
    if _c0 {
      _x1 = &mut _4;
      _u2 = storage_dead::<'static, '_x1, &'_8 mut i32>(move _x1);
      _x3 = &mut _3;
      _u2 = storage_dead::<'static, '_x3, &'_7 mut i32>(move _x3);
      _x4 = &mut _2;
      _u2 = storage_dead::<'static, '_x4, (i32, bool)>(move _x4);
      _x5 = &mut self;
      _u2 = storage_dead::<'static, '_x5, &'_s1 mut Wrap<'p>>(move _x5);
      @out = Result::<()>::Panic;
      return;
    } else {
    }
    _4 = &mut *(*self as Wrap).0;
    *_4 = move _2.0;
    _0 = ();
    _x6 = &mut _4;
    _u2 = storage_dead::<'static, '_x6, &'_8 mut i32>(move _x6);
    _x7 = &mut _3;
    _u2 = storage_dead::<'static, '_x7, &'_7 mut i32>(move _x7);
    _x8 = &mut _2;
    _u2 = storage_dead::<'static, '_x8, (i32, bool)>(move _x8);
    _x9 = &mut self;
    _u2 = storage_dead::<'static, '_x9, &'_s1 mut Wrap<'p>>(move _x9);
    @out = Result::<()>::Ok(move _0);
    return;
  }

  -- Not extracted (Charon's drop glue, replaced by `drop_glue`): drops::WithDrop::{impl}::{DropGlue}, drops::MyStruct::{impl}::{DropGlue}, drops::Wrap::{impl}::{DropGlue}
end
