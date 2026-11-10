/-
  Extracted by `bc-extract` from `maybe-initialized-drop-uninitialized.rs` (Charon 0.1.299).
  Source: https://github.com/rust-lang/rust/blob/923c95cdf5ba65cea505aa2ea829f578e1506ed8/tests/ui/nll/maybe-initialized-drop-uninitialized.rs
  rustc arguments: --edition=2015

  Rust source:

```rust
//@ check-pass

#![allow(warnings)]

struct Wrap<'p> { p: &'p mut i32 }

impl<'p> Drop for Wrap<'p> {
    fn drop(&mut self) {
        *self.p += 1;
    }
}

fn main() {
    let mut x = 0;
    let wrap = Wrap { p: &mut x };
    std::mem::drop(wrap);
    x = 1; // OK, drop is inert
}
```
-/
import BorrowCheck.BC.Syntax.Elab

crate BorrowCheck.Tests.Nll.MaybeInitializedDropUninitialized begin
  -- The panic result of every function.
  enum Result<+T: Forget + Call> has Move if T: Move {
    Ok(T),
    Panic,
  }

  -- The end of the storage of a local (`StorageDead`), initialized or moved out.
  external fn storage_dead<'static, 'a, T>(x: &'a mut (⊥(T) | ⊥(T))) -> () where 'a <= 'static;

  -- `add` on `i32`, with the overflow flag.
  external fn checked_add_i32<'static>(x: i32, y: i32) -> (i32, bool);

  struct Wrap<+'p> has Move { p: &'p mut i32 }

  fn main<'static>() -> Result<()> {
    let _0: ();
    let x: i32;
    let wrap: Wrap<'_1>;
    let _3: &'_3 mut i32;
    let _4: &'_4 mut i32;
    let _5: ();
    let _6: Wrap<'_5>;
    let _x0: &'_x0 mut &'_3 mut i32;
    let _u1: ();
    let _x2: &'_x2 mut &'_4 mut i32;
    let _r3: Result<()>;
    let _x4: &'_x4 mut Wrap<'_5>;
    let _x5: &'_x5 mut ();
    let _x6: &'_x6 mut Wrap<'_1>;
    let _x7: &'_x7 mut i32;

    _0 = ();
    x = 0i32;
    _4 = &mut x;
    _3 = &mut *_4;
    wrap = Wrap(move _3);
    _x0 = &mut _3;
    _u1 = storage_dead::<'static, '_x0, &'_3 mut i32>(move _x0);
    _x2 = &mut _4;
    _u1 = storage_dead::<'static, '_x2, &'_4 mut i32>(move _x2);
    _6 = move wrap;
    _r3 = core__mem__drop::<'static, Wrap<'_8>>(move _6);
    match _r3 {
      Result::Ok => {
        _5 = move (_r3 as Result::Ok).0;
      },
      Result::Panic => {
        @out = Result::<()>::Panic;
        return;
      },
    }
    _x4 = &mut _6;
    _u1 = storage_dead::<'static, '_x4, Wrap<'_5>>(move _x4);
    _x5 = &mut _5;
    _u1 = storage_dead::<'static, '_x5, ()>(move _x5);
    x = 1i32;
    _0 = ();
    _x6 = &mut wrap;
    _u1 = storage_dead::<'static, '_x6, Wrap<'_1>>(move _x6);
    _x7 = &mut x;
    _u1 = storage_dead::<'static, '_x7, i32>(move _x7);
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

  external fn core__mem__drop<'static, T: Move + Forget>(x0: T) -> Result<()>;

  -- Not extracted (Charon's drop glue, replaced by `drop_glue`): maybe_initialized_drop_uninitialized::Wrap::{impl}::{DropGlue}
end
