/-
  Extracted by `bc-extract` from `overflow_drop.rs` (Charon 0.1.299).
  rustc arguments: --edition=2015

  Rust source:

```rust
pub struct S<'a> {
    r: &'a mut u32,
}

impl<'a> Drop for S<'a> {
    fn drop(&mut self) {
        *self.r = 0;
    }
}

pub fn add(x: u32, y: u32) -> u32 {
    x + y
}

pub fn div(x: i32, y: i32) -> i32 {
    x / y
}

pub fn drop_gen<T>(x: T) {
    let _y = x;
}

pub fn use_s(a: &mut u32) {
    let _s = S { r: a };
}

#[derive(Clone, Copy)]
pub struct Q {
    x: u32,
    y: u32,
}

pub fn copy_q(q: &Q) -> Q {
    *q
}

pub fn copy_t<T: Copy>(t: &T) -> T {
    *t
}
```
-/
import BorrowCheck.BC.Syntax.Elab

crate Golden.OverflowDrop begin
  -- The panic result of every function.
  enum Result<+T: Forget + Call> has Move if T: Move {
    Ok(T),
    Panic,
  }

  -- The drop glue of a type.
  external fn drop_glue<'static, 'a, T>(x: &'a mut (⊥(T) | T)) -> Result<()> where 'a <= 'static;

  -- The end of the storage of a local (`StorageDead`), initialized or moved out.
  external fn storage_dead<'static, 'a, T>(x: &'a mut (⊥(T) | ⊥(T))) -> () where 'a <= 'static;

  -- `add` on `u32`, with the overflow flag.
  external fn checked_add_u32<'static>(x: u32, y: u32) -> (u32, bool);

  struct S<+'a> has Move { r: &'a mut u32 }

  struct Q has Move, has Copy { x: u32, y: u32 }

  fn add<'static>(x: u32, y: u32) -> Result<u32> {
    let _0: u32;
    let _3: u32;
    let _4: u32;
    let _5: (u32, bool);
    let _c0: bool;
    let _x1: &'_x1 mut (u32, bool);
    let _u2: ();
    let _x3: &'_x3 mut u32;
    let _x4: &'_x4 mut u32;
    let _x5: &'_x5 mut u32;
    let _x6: &'_x6 mut u32;
    let _x7: &'_x7 mut (u32, bool);
    let _x8: &'_x8 mut u32;
    let _x9: &'_x9 mut u32;

    _3 = copy x;
    _4 = copy y;
    _5 = checked_add_u32::<'static>(copy _3, copy _4);
    _c0 = move _5.1;
    if _c0 {
      _x1 = &mut _5;
      _u2 = storage_dead::<'static, '_x1, (u32, bool)>(move _x1);
      _x3 = &mut y;
      _u2 = storage_dead::<'static, '_x3, u32>(move _x3);
      _x4 = &mut x;
      _u2 = storage_dead::<'static, '_x4, u32>(move _x4);
      @out = Result::<u32>::Panic;
      return;
    } else {
    }
    _0 = move _5.0;
    _x5 = &mut _4;
    _u2 = storage_dead::<'static, '_x5, u32>(move _x5);
    _x6 = &mut _3;
    _u2 = storage_dead::<'static, '_x6, u32>(move _x6);
    _x7 = &mut _5;
    _u2 = storage_dead::<'static, '_x7, (u32, bool)>(move _x7);
    _x8 = &mut y;
    _u2 = storage_dead::<'static, '_x8, u32>(move _x8);
    _x9 = &mut x;
    _u2 = storage_dead::<'static, '_x9, u32>(move _x9);
    @out = Result::<u32>::Ok(move _0);
    return;
  }

  fn div<'static>(x: i32, y: i32) -> Result<i32> {
    let _0: i32;
    let _3: i32;
    let _4: i32;
    let _5: bool;
    let _6: bool;
    let _7: bool;
    let _8: bool;
    let _c0: bool;
    let _x1: &'_x1 mut bool;
    let _u2: ();
    let _x3: &'_x3 mut bool;
    let _x4: &'_x4 mut bool;
    let _x5: &'_x5 mut bool;
    let _x6: &'_x6 mut i32;
    let _x7: &'_x7 mut i32;
    let _c8: bool;
    let _x9: &'_x9 mut bool;
    let _x10: &'_x10 mut bool;
    let _x11: &'_x11 mut bool;
    let _x12: &'_x12 mut bool;
    let _x13: &'_x13 mut i32;
    let _x14: &'_x14 mut i32;
    let _x15: &'_x15 mut i32;
    let _x16: &'_x16 mut i32;
    let _x17: &'_x17 mut bool;
    let _x18: &'_x18 mut bool;
    let _x19: &'_x19 mut bool;
    let _x20: &'_x20 mut bool;
    let _x21: &'_x21 mut i32;
    let _x22: &'_x22 mut i32;

    _3 = copy x;
    _4 = copy y;
    _5 = copy _4 == 0i32;
    _c0 = move _5;
    if _c0 {
      _x1 = &mut _8;
      _u2 = storage_dead::<'static, '_x1, bool>(move _x1);
      _x3 = &mut _7;
      _u2 = storage_dead::<'static, '_x3, bool>(move _x3);
      _x4 = &mut _6;
      _u2 = storage_dead::<'static, '_x4, bool>(move _x4);
      _x5 = &mut _5;
      _u2 = storage_dead::<'static, '_x5, bool>(move _x5);
      _x6 = &mut y;
      _u2 = storage_dead::<'static, '_x6, i32>(move _x6);
      _x7 = &mut x;
      _u2 = storage_dead::<'static, '_x7, i32>(move _x7);
      @out = Result::<i32>::Panic;
      return;
    } else {
    }
    _6 = copy _4 == (-1i32);
    _7 = copy _3 == (-2147483648i32);
    _8 = move _6 & move _7;
    _c8 = move _8;
    if _c8 {
      _x9 = &mut _8;
      _u2 = storage_dead::<'static, '_x9, bool>(move _x9);
      _x10 = &mut _7;
      _u2 = storage_dead::<'static, '_x10, bool>(move _x10);
      _x11 = &mut _6;
      _u2 = storage_dead::<'static, '_x11, bool>(move _x11);
      _x12 = &mut _5;
      _u2 = storage_dead::<'static, '_x12, bool>(move _x12);
      _x13 = &mut y;
      _u2 = storage_dead::<'static, '_x13, i32>(move _x13);
      _x14 = &mut x;
      _u2 = storage_dead::<'static, '_x14, i32>(move _x14);
      @out = Result::<i32>::Panic;
      return;
    } else {
    }
    _0 = move _3 / move _4;
    _x15 = &mut _4;
    _u2 = storage_dead::<'static, '_x15, i32>(move _x15);
    _x16 = &mut _3;
    _u2 = storage_dead::<'static, '_x16, i32>(move _x16);
    _x17 = &mut _8;
    _u2 = storage_dead::<'static, '_x17, bool>(move _x17);
    _x18 = &mut _7;
    _u2 = storage_dead::<'static, '_x18, bool>(move _x18);
    _x19 = &mut _6;
    _u2 = storage_dead::<'static, '_x19, bool>(move _x19);
    _x20 = &mut _5;
    _u2 = storage_dead::<'static, '_x20, bool>(move _x20);
    _x21 = &mut y;
    _u2 = storage_dead::<'static, '_x21, i32>(move _x21);
    _x22 = &mut x;
    _u2 = storage_dead::<'static, '_x22, i32>(move _x22);
    @out = Result::<i32>::Ok(move _0);
    return;
  }

  fn drop_gen<'static, T: Move + Forget>(x: T) -> Result<()> {
    let _0: ();
    let _y_2: T;
    let _d0: &'_d0 mut T;
    let _r1: Result<()>;
    let _x2: &'_x2 mut T;
    let _u3: ();
    let _x4: &'_x4 mut T;
    let _x5: &'_x5 mut T;

    _0 = ();
    _y_2 = move x;
    _0 = ();
    _d0 = &mut _y_2;
    _r1 = drop_glue::<'static, '_d0, T>(move _d0);
    match _r1 {
      Result::Ok => {
      },
      Result::Panic => {
        _x2 = &mut x;
        _u3 = storage_dead::<'static, '_x2, T>(move _x2);
        @out = Result::<()>::Panic;
        return;
      },
    }
    _x4 = &mut _y_2;
    _u3 = storage_dead::<'static, '_x4, T>(move _x4);
    _x5 = &mut x;
    _u3 = storage_dead::<'static, '_x5, T>(move _x5);
    @out = Result::<()>::Ok(move _0);
    return;
  }

  fn use_s<'static, '_s0>(a: &'_s0 mut u32) -> Result<()> where '_s0 <= 'static {
    let _0: ();
    let _s_2: S<'_3>;
    let _3: &'_4 mut u32;
    let _x0: &'_x0 mut &'_4 mut u32;
    let _u1: ();
    let _d2: &'_d2 mut S<'_3>;
    let _r3: Result<()>;
    let _x4: &'_x4 mut &'_s0 mut u32;
    let _x5: &'_x5 mut S<'_3>;
    let _x6: &'_x6 mut &'_s0 mut u32;

    _0 = ();
    _3 = &mut *a;
    _s_2 = S::<'_5>(move _3);
    _x0 = &mut _3;
    _u1 = storage_dead::<'static, '_x0, &'_4 mut u32>(move _x0);
    _0 = ();
    _d2 = &mut _s_2;
    _r3 = drop_glue::<'static, '_d2, S<'_3>>(move _d2);
    match _r3 {
      Result::Ok => {
      },
      Result::Panic => {
        _x4 = &mut a;
        _u1 = storage_dead::<'static, '_x4, &'_s0 mut u32>(move _x4);
        @out = Result::<()>::Panic;
        return;
      },
    }
    _x5 = &mut _s_2;
    _u1 = storage_dead::<'static, '_x5, S<'_3>>(move _x5);
    _x6 = &mut a;
    _u1 = storage_dead::<'static, '_x6, &'_s0 mut u32>(move _x6);
    @out = Result::<()>::Ok(move _0);
    return;
  }

  fn copy_q<'static, '_s0>(q: &'_s0 Q) -> Result<Q> where '_s0 <= 'static {
    let _0: Q;
    let _x0: &'_x0 mut &'_s0 Q;
    let _u1: ();

    _0 = copy *q;
    _x0 = &mut q;
    _u1 = storage_dead::<'static, '_x0, &'_s0 Q>(move _x0);
    @out = Result::<Q>::Ok(move _0);
    return;
  }

  fn copy_t<'static, '_s0, T: Move + Forget + Copy>(t: &'_s0 T) -> Result<T> where '_s0 <= 'static {
    let _0: T;
    let _x0: &'_x0 mut &'_s0 T;
    let _u1: ();

    _0 = copy *t;
    _x0 = &mut t;
    _u1 = storage_dead::<'static, '_x0, &'_s0 T>(move _x0);
    @out = Result::<T>::Ok(move _0);
    return;
  }

  fn impl_Drop_for_S__drop<'static, 'a, '_s1>(self: &'_s1 mut S<'a>) -> Result<()> where '_s1 <= 'a, 'a <= 'static, '_s1 <= 'static {
    let _0: ();
    let _x0: &'_x0 mut &'_s1 mut S<'a>;
    let _u1: ();

    _0 = ();
    *(*self).0 = 0u32;
    _0 = ();
    _x0 = &mut self;
    _u1 = storage_dead::<'static, '_x0, &'_s1 mut S<'a>>(move _x0);
    @out = Result::<()>::Ok(move _0);
    return;
  }

  fn clone<'static, '_s0>(self: &'_s0 Q) -> Result<Q> where '_s0 <= 'static {
    let _0: Q;
    let _x0: &'_x0 mut &'_s0 Q;
    let _u1: ();

    _0 = copy *self;
    _x0 = &mut self;
    _u1 = storage_dead::<'static, '_x0, &'_s0 Q>(move _x0);
    @out = Result::<Q>::Ok(move _0);
    return;
  }

  -- Not extracted (Charon's drop glue, replaced by `drop_glue`): overflow_drop::S::{impl}::{DropGlue}
end
