/-
  Extracted by `bc-extract` from `list_nth.rs` (Charon 0.1.299).
  rustc arguments: --edition=2015

  Rust source:

```rust
pub enum List<T> { Nil, Cons(T, Box<List<T>>) }

pub fn identity<T>(x: T) -> T { core::convert::identity(x) }

pub fn nth<'a, T>(mut l: &'a mut List<T>, mut i: u32) -> Option<&'a mut T> {
    loop {
        match l {
            List::Nil => return None,
            List::Cons(x, tl) => {
                if i == 0 { return Some(x); }
                i -= 1;
                l = tl;
            }
        }
    }
}

pub fn drop_box<T>(b: Box<T>) { let _ = b; }

pub fn main() {
    let mut x = 0u32;
    let p = &mut x;
    *p = 1;
    assert!(x == 1);
    let b = Box::new(3u32);
    drop_box(b);
}
```
-/
import BorrowCheck.BC.Syntax.Elab

crate Golden.ListNth begin
  -- The panic result of every function.
  enum Result<+T: Forget + Call> has Move if T: Move {
    Ok(T),
    Panic,
  }

  -- The drop glue of a type.
  external fn drop_glue<'static, 'a, T>(x: &'a mut (⊥(T) | T)) -> Result<()> where 'a <= 'static;

  -- The end of the storage of a local (`StorageDead`), initialized or moved out.
  external fn storage_dead<'static, 'a, T>(x: &'a mut (⊥(T) | ⊥(T))) -> () where 'a <= 'static;

  -- `sub` on `u32`, with the overflow flag.
  external fn checked_sub_u32<'static>(x: u32, y: u32) -> (u32, bool);

  enum List<+T: Forget + Call> has Move if T: Move {
    Nil,
    Cons(T, Box<List<T>>),
  }

  enum Option<+T: Forget + Call> has Move if T: Move {
    None,
    Some(T),
  }

  fn identity<'static, T: Move + Forget>(x: T) -> Result<T> {
    let _0: T;
    let _2: T;
    let _r0: Result<T>;
    let _x1: &'_x1 mut T;
    let _u2: ();
    let _x3: &'_x3 mut T;
    let _x4: &'_x4 mut T;

    _2 = move x;
    _r0 = core__convert__identity::<'static, T>(move _2);
    match _r0 {
      Result::Ok => {
        _0 = move (_r0 as Result::Ok).0;
      },
      Result::Panic => {
        _x1 = &mut x;
        _u2 = storage_dead::<'static, '_x1, T>(move _x1);
        @out = Result::<T>::Panic;
        return;
      },
    }
    _x3 = &mut _2;
    _u2 = storage_dead::<'static, '_x3, T>(move _x3);
    _x4 = &mut x;
    _u2 = storage_dead::<'static, '_x4, T>(move _x4);
    @out = Result::<T>::Ok(move _0);
    return;
  }

  fn nth<'static, 'a, T: Move + Forget>(l: &'a mut List<T>, i: u32) -> Result<Option<&'a mut T>> where 'a <= 'static {
    let _0: Option<&'_4 mut T>;
    let x: &'_8 mut T;
    let tl: &'_10 mut Box<List<T>>;
    let _5: bool;
    let _6: u32;
    let _7: &'_11 mut T;
    let _8: (u32, bool);
    let _9: &'_12 mut List<T>;
    let _c0: bool;
    let _x1: &'_x1 mut u32;
    let _u2: ();
    let _x3: &'_x3 mut &'_11 mut T;
    let _x4: &'_x4 mut bool;
    let _x5: &'_x5 mut &'_10 mut Box<List<T>>;
    let _x6: &'_x6 mut &'_8 mut T;
    let _x7: &'_x7 mut (u32, bool);
    let _x8: &'_x8 mut u32;
    let _x9: &'_x9 mut &'a mut List<T>;
    let _x10: &'_x10 mut u32;
    let _x11: &'_x11 mut bool;
    let _c12: bool;
    let _x13: &'_x13 mut (u32, bool);
    let _x14: &'_x14 mut u32;
    let _x15: &'_x15 mut &'a mut List<T>;
    let _x16: &'_x16 mut &'_12 mut List<T>;
    let _x17: &'_x17 mut &'_10 mut Box<List<T>>;
    let _x18: &'_x18 mut &'_8 mut T;
    let _x19: &'_x19 mut (u32, bool);
    let _x20: &'_x20 mut u32;
    let _x21: &'_x21 mut &'a mut List<T>;

    loop {
      match *l {
        List::Nil => {
          break;
        },
        List::Cons => {
          x = &mut (*l as List::Cons).0;
          tl = &mut (*l as List::Cons).1;
          _6 = copy i;
          _5 = move _6 == 0u32;
          _c0 = move _5;
          if _c0 {
            _x1 = &mut _6;
            _u2 = storage_dead::<'static, '_x1, u32>(move _x1);
            _7 = &two_phase *x;
            _0 = Option::<&'_16 mut T>::Some(move _7);
            _x3 = &mut _7;
            _u2 = storage_dead::<'static, '_x3, &'_11 mut T>(move _x3);
            _x4 = &mut _5;
            _u2 = storage_dead::<'static, '_x4, bool>(move _x4);
            _x5 = &mut tl;
            _u2 = storage_dead::<'static, '_x5, &'_10 mut Box<List<T>>>(move _x5);
            _x6 = &mut x;
            _u2 = storage_dead::<'static, '_x6, &'_8 mut T>(move _x6);
            _x7 = &mut _8;
            _u2 = storage_dead::<'static, '_x7, (u32, bool)>(move _x7);
            _x8 = &mut i;
            _u2 = storage_dead::<'static, '_x8, u32>(move _x8);
            _x9 = &mut l;
            _u2 = storage_dead::<'static, '_x9, &'a mut List<T>>(move _x9);
            @out = Result::<Option<&'a mut T>>::Ok(move _0);
            return;
          } else {
          }
          _x10 = &mut _6;
          _u2 = storage_dead::<'static, '_x10, u32>(move _x10);
          _x11 = &mut _5;
          _u2 = storage_dead::<'static, '_x11, bool>(move _x11);
          _8 = checked_sub_u32::<'static>(copy i, 1u32);
          _c12 = move _8.1;
          if _c12 {
            _x13 = &mut _8;
            _u2 = storage_dead::<'static, '_x13, (u32, bool)>(move _x13);
            _x14 = &mut i;
            _u2 = storage_dead::<'static, '_x14, u32>(move _x14);
            _x15 = &mut l;
            _u2 = storage_dead::<'static, '_x15, &'a mut List<T>>(move _x15);
            @out = Result::<Option<&'a mut T>>::Panic;
            return;
          } else {
          }
          i = move _8.0;
          _9 = &mut *(*tl);
          l = move _9;
          _x16 = &mut _9;
          _u2 = storage_dead::<'static, '_x16, &'_12 mut List<T>>(move _x16);
          _x17 = &mut tl;
          _u2 = storage_dead::<'static, '_x17, &'_10 mut Box<List<T>>>(move _x17);
          _x18 = &mut x;
          _u2 = storage_dead::<'static, '_x18, &'_8 mut T>(move _x18);
          continue;
        },
      }
    }
    _0 = Option::<&'_13 mut T>::None;
    _x19 = &mut _8;
    _u2 = storage_dead::<'static, '_x19, (u32, bool)>(move _x19);
    _x20 = &mut i;
    _u2 = storage_dead::<'static, '_x20, u32>(move _x20);
    _x21 = &mut l;
    _u2 = storage_dead::<'static, '_x21, &'a mut List<T>>(move _x21);
    @out = Result::<Option<&'a mut T>>::Ok(move _0);
    return;
  }

  fn drop_box<'static, T: Move + Forget>(b: Box<T>) -> Result<()> {
    let _0: ();
    let _d0: &'_d0 mut Box<T>;
    let _r1: Result<()>;
    let _x2: &'_x2 mut Box<T>;
    let _u3: ();
    let _x4: &'_x4 mut Box<T>;

    _0 = ();
    _0 = ();
    _d0 = &mut b;
    _r1 = drop_glue::<'static, '_d0, Box<T>>(move _d0);
    match _r1 {
      Result::Ok => {
      },
      Result::Panic => {
        _x2 = &mut b;
        _u3 = storage_dead::<'static, '_x2, Box<T>>(move _x2);
        @out = Result::<()>::Panic;
        return;
      },
    }
    _x4 = &mut b;
    _u3 = storage_dead::<'static, '_x4, Box<T>>(move _x4);
    @out = Result::<()>::Ok(move _0);
    return;
  }

  fn main<'static>() -> Result<()> {
    let _0: ();
    let x: u32;
    let p: &'_1 mut u32;
    let _3: bool;
    let _4: u32;
    let b: Box<u32>;
    let _6: ();
    let _7: Box<u32>;
    let _c0: bool;
    let _x1: &'_x1 mut u32;
    let _u2: ();
    let _x3: &'_x3 mut bool;
    let _r4: Result<()>;
    let _x5: &'_x5 mut Box<u32>;
    let _x6: &'_x6 mut ();
    let _x7: &'_x7 mut Box<u32>;
    let _x8: &'_x8 mut &'_1 mut u32;
    let _x9: &'_x9 mut u32;

    _0 = ();
    x = 0u32;
    p = &mut x;
    *p = 1u32;
    _4 = copy x;
    _3 = move _4 == 1u32;
    _c0 = move _3;
    if _c0 {
    } else {
      @out = Result::<()>::Panic;
      return;
    }
    _x1 = &mut _4;
    _u2 = storage_dead::<'static, '_x1, u32>(move _x1);
    _x3 = &mut _3;
    _u2 = storage_dead::<'static, '_x3, bool>(move _x3);
    b = Box::new(3u32);
    _7 = move b;
    _r4 = drop_box::<'static, u32>(move _7);
    match _r4 {
      Result::Ok => {
        _6 = move (_r4 as Result::Ok).0;
      },
      Result::Panic => {
        @out = Result::<()>::Panic;
        return;
      },
    }
    _x5 = &mut _7;
    _u2 = storage_dead::<'static, '_x5, Box<u32>>(move _x5);
    _x6 = &mut _6;
    _u2 = storage_dead::<'static, '_x6, ()>(move _x6);
    _0 = ();
    _x7 = &mut b;
    _u2 = storage_dead::<'static, '_x7, Box<u32>>(move _x7);
    _x8 = &mut p;
    _u2 = storage_dead::<'static, '_x8, &'_1 mut u32>(move _x8);
    _x9 = &mut x;
    _u2 = storage_dead::<'static, '_x9, u32>(move _x9);
    @out = Result::<()>::Ok(move _0);
    return;
  }

  external fn core__convert__identity<'static, T: Move + Forget>(x0: T) -> Result<T>;

  -- Not extracted (Charon's drop glue, replaced by `drop_glue`): list_nth::List::{impl}::{DropGlue}
end
