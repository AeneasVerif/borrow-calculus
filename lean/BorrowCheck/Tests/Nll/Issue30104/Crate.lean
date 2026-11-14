/-
  Extracted by `bc-extract` from `issue-30104.rs` (Charon 0.1.299).
  Source: https://github.com/rust-lang/rust/blob/923c95cdf5ba65cea505aa2ea829f578e1506ed8/tests/ui/nll/issue-30104.rs
  rustc arguments: --edition=2015

  Rust source:

```rust
// Regression test for #30104

//@ check-pass

use std::ops::{Deref, DerefMut};

fn box_two_field(v: &mut Box<(i32, i32)>) {
    let _a = &mut v.0;
    let _b = &mut v.1;
}

fn box_destructure(v: &mut Box<(i32, i32)>) {
    let (ref mut _head, ref mut _tail) = **v;
}

struct Wrap<T>(T);

impl<T> Deref for Wrap<T> {
    type Target = T;
    fn deref(&self) -> &T {
        &self.0
    }
}

impl<T> DerefMut for Wrap<T> {
    fn deref_mut(&mut self) -> &mut T {
        &mut self.0
    }
}

fn smart_two_field(v: &mut Wrap<(i32, i32)>) {
    let _a = &mut v.0;
    let _b = &mut v.1;
}

fn smart_destructure(v: &mut Wrap<(i32, i32)>) {
    let (ref mut _head, ref mut _tail) = **v;
}

fn main() {}
```
-/
import BorrowCheck.BC.Syntax.Elab

crate BorrowCheck.Tests.Nll.Issue30104 begin
  -- The panic result of every function.
  enum Result<+T: Forget + Call> has Move if T: Move {
    Ok(T),
    Panic,
  }

  -- The end of the storage of a local (`StorageDead`), initialized or moved out.
  external fn storage_dead<'static, 'a, T>(x: &'a mut (⊥(T) | ⊥(T))) -> () where 'a <= 'static;

  struct Wrap<+T: Forget + Call>(T) has Move if T: Move;

  fn box_two_field<'static, '_s0>(v: &'_s0 mut Box<(i32, i32)>) -> Result<()> where '_s0 <= 'static {
    let _0: ();
    let _a_2: &'_3 mut i32;
    let _b_3: &'_4 mut i32;
    let _x0: &'_x0 mut &'_4 mut i32;
    let _u1: ();
    let _x2: &'_x2 mut &'_3 mut i32;
    let _x3: &'_x3 mut &'_s0 mut Box<(i32, i32)>;

    _0 = ();
    _a_2 = &mut (*(*v)).0;
    _b_3 = &mut (*(*v)).1;
    _0 = ();
    _x0 = &mut _b_3;
    _u1 = storage_dead::<'static, '_x0, &'_4 mut i32>(move _x0);
    _x2 = &mut _a_2;
    _u1 = storage_dead::<'static, '_x2, &'_3 mut i32>(move _x2);
    _x3 = &mut v;
    _u1 = storage_dead::<'static, '_x3, &'_s0 mut Box<(i32, i32)>>(move _x3);
    @out = Result::<()>::Ok(move _0);
    return;
  }

  fn box_destructure<'static, '_s0>(v: &'_s0 mut Box<(i32, i32)>) -> Result<()> where '_s0 <= 'static {
    let _0: ();
    let _head_2: &'_3 mut i32;
    let _tail_3: &'_4 mut i32;
    let _x0: &'_x0 mut &'_4 mut i32;
    let _u1: ();
    let _x2: &'_x2 mut &'_3 mut i32;
    let _x3: &'_x3 mut &'_s0 mut Box<(i32, i32)>;

    _0 = ();
    _head_2 = &mut (*(*v)).0;
    _tail_3 = &mut (*(*v)).1;
    _0 = ();
    _x0 = &mut _tail_3;
    _u1 = storage_dead::<'static, '_x0, &'_4 mut i32>(move _x0);
    _x2 = &mut _head_2;
    _u1 = storage_dead::<'static, '_x2, &'_3 mut i32>(move _x2);
    _x3 = &mut v;
    _u1 = storage_dead::<'static, '_x3, &'_s0 mut Box<(i32, i32)>>(move _x3);
    @out = Result::<()>::Ok(move _0);
    return;
  }

  fn smart_two_field<'static, '_s0>(v: &'_s0 mut Wrap<(i32, i32)>) -> Result<()> where '_s0 <= 'static {
    let _0: ();
    let _a_2: &'_3 mut (i32, i32);
    let _b_3: &'_5 mut i32;
    let _4: &'_6 mut (i32, i32);
    let _5: &'_7 mut Wrap<(i32, i32)>;
    let _r0: Result<&'_6 mut (i32, i32)>;
    let _x1: &'_x1 mut &'_s0 mut Wrap<(i32, i32)>;
    let _u2: ();
    let _x3: &'_x3 mut &'_7 mut Wrap<(i32, i32)>;
    let _x4: &'_x4 mut &'_6 mut (i32, i32);
    let _x5: &'_x5 mut &'_5 mut i32;
    let _x6: &'_x6 mut &'_3 mut (i32, i32);
    let _x7: &'_x7 mut &'_s0 mut Wrap<(i32, i32)>;

    _0 = ();
    _a_2 = &mut (*v as Wrap).0;
    _5 = &mut *v;
    _r0 = deref_mut::<'static, '_9, (i32, i32)>(move _5);
    match _r0 {
      Result::Ok => {
        _4 = move (_r0 as Result::Ok).0;
      },
      Result::Panic => {
        _x1 = &mut v;
        _u2 = storage_dead::<'static, '_x1, &'_s0 mut Wrap<(i32, i32)>>(move _x1);
        @out = Result::<()>::Panic;
        return;
      },
    }
    _x3 = &mut _5;
    _u2 = storage_dead::<'static, '_x3, &'_7 mut Wrap<(i32, i32)>>(move _x3);
    _b_3 = &mut (*_4).1;
    _0 = ();
    _x4 = &mut _4;
    _u2 = storage_dead::<'static, '_x4, &'_6 mut (i32, i32)>(move _x4);
    _x5 = &mut _b_3;
    _u2 = storage_dead::<'static, '_x5, &'_5 mut i32>(move _x5);
    _x6 = &mut _a_2;
    _u2 = storage_dead::<'static, '_x6, &'_3 mut (i32, i32)>(move _x6);
    _x7 = &mut v;
    _u2 = storage_dead::<'static, '_x7, &'_s0 mut Wrap<(i32, i32)>>(move _x7);
    @out = Result::<()>::Ok(move _0);
    return;
  }

  fn smart_destructure<'static, '_s0>(v: &'_s0 mut Wrap<(i32, i32)>) -> Result<()> where '_s0 <= 'static {
    let _0: ();
    let _head_2: &'_3 mut i32;
    let _tail_3: &'_4 mut i32;
    let _4: &'_6 mut (i32, i32);
    let _5: &'_7 mut Wrap<(i32, i32)>;
    let _r0: Result<&'_6 mut (i32, i32)>;
    let _x1: &'_x1 mut &'_s0 mut Wrap<(i32, i32)>;
    let _u2: ();
    let _x3: &'_x3 mut &'_7 mut Wrap<(i32, i32)>;
    let _x4: &'_x4 mut &'_4 mut i32;
    let _x5: &'_x5 mut &'_3 mut i32;
    let _x6: &'_x6 mut &'_6 mut (i32, i32);
    let _x7: &'_x7 mut &'_s0 mut Wrap<(i32, i32)>;

    _0 = ();
    _5 = &mut *v;
    _r0 = deref_mut::<'static, '_9, (i32, i32)>(move _5);
    match _r0 {
      Result::Ok => {
        _4 = move (_r0 as Result::Ok).0;
      },
      Result::Panic => {
        _x1 = &mut v;
        _u2 = storage_dead::<'static, '_x1, &'_s0 mut Wrap<(i32, i32)>>(move _x1);
        @out = Result::<()>::Panic;
        return;
      },
    }
    _x3 = &mut _5;
    _u2 = storage_dead::<'static, '_x3, &'_7 mut Wrap<(i32, i32)>>(move _x3);
    _head_2 = &mut (*_4).0;
    _tail_3 = &mut (*_4).1;
    _0 = ();
    _x4 = &mut _tail_3;
    _u2 = storage_dead::<'static, '_x4, &'_4 mut i32>(move _x4);
    _x5 = &mut _head_2;
    _u2 = storage_dead::<'static, '_x5, &'_3 mut i32>(move _x5);
    _x6 = &mut _4;
    _u2 = storage_dead::<'static, '_x6, &'_6 mut (i32, i32)>(move _x6);
    _x7 = &mut v;
    _u2 = storage_dead::<'static, '_x7, &'_s0 mut Wrap<(i32, i32)>>(move _x7);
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

  fn deref<'static, '_s0, T: Move + Forget>(self: &'_s0 Wrap<T>) -> Result<&'_s0 T> where '_s0 <= 'static {
    let _0: &'_1 T;
    let _2: &'_4 T;
    let _x0: &'_x0 mut &'_4 T;
    let _u1: ();
    let _x2: &'_x2 mut &'_s0 Wrap<T>;

    _2 = &(*self as Wrap).0;
    _0 = &*_2;
    _x0 = &mut _2;
    _u1 = storage_dead::<'static, '_x0, &'_4 T>(move _x0);
    _x2 = &mut self;
    _u1 = storage_dead::<'static, '_x2, &'_s0 Wrap<T>>(move _x2);
    @out = Result::<&'_s0 T>::Ok(move _0);
    return;
  }

  fn deref_mut<'static, '_s0, T: Move + Forget>(self: &'_s0 mut Wrap<T>) -> Result<&'_s0 mut T> where '_s0 <= 'static {
    let _0: &'_1 mut T;
    let _2: &'_4 mut T;
    let _3: &'_5 mut T;
    let _x0: &'_x0 mut &'_5 mut T;
    let _u1: ();
    let _x2: &'_x2 mut &'_4 mut T;
    let _x3: &'_x3 mut &'_s0 mut Wrap<T>;

    _3 = &mut (*self as Wrap).0;
    _2 = &mut *_3;
    _0 = &mut *_2;
    _x0 = &mut _3;
    _u1 = storage_dead::<'static, '_x0, &'_5 mut T>(move _x0);
    _x2 = &mut _2;
    _u1 = storage_dead::<'static, '_x2, &'_4 mut T>(move _x2);
    _x3 = &mut self;
    _u1 = storage_dead::<'static, '_x3, &'_s0 mut Wrap<T>>(move _x3);
    @out = Result::<&'_s0 mut T>::Ok(move _0);
    return;
  }

  -- Not extracted (Charon's drop glue, replaced by `drop_glue`): issue_30104::Wrap::{impl}::{DropGlue}
end
