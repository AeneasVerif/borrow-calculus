/-
  Extracted by `bc-extract` from `names.rs` (Charon 0.1.299).
  rustc arguments: --edition=2015

  Rust source:

```rust
pub fn shadow(a: u32) -> u32 {
    let x = a;
    let x = x;
    let x_2 = 5u32;
    x + x_2
}

pub fn prefix(include: u32) -> u32 {
    let this = include;
    this
}

pub fn unbox<T>(b: Box<T>) -> T {
    *b
}
```
-/
import BorrowCheck.BC.Syntax.Elab

crate Golden.Names begin
  -- The panic result of every function.
  enum Result<+T: Forget + Call> has Move if T: Move {
    Ok(T),
    Panic,
  }

  -- The end of the storage of a local (`StorageDead`), initialized or moved out.
  external fn storage_dead<'static, 'a, T>(x: &'a mut (⊥(T) | ⊥(T))) -> () where 'a <= 'static;

  -- `add` on `u32`, with the overflow flag.
  external fn checked_add_u32<'static>(x: u32, y: u32) -> (u32, bool);

  fn shadow<'static>(a: u32) -> Result<u32> {
    let _0: u32;
    let x_2_: u32;
    let x_3: u32;
    let x_2: u32;
    let _5: u32;
    let _6: u32;
    let _7: (u32, bool);
    let _c0: bool;
    let _x1: &'_x1 mut (u32, bool);
    let _u2: ();
    let _x3: &'_x3 mut u32;
    let _x4: &'_x4 mut u32;
    let _x5: &'_x5 mut u32;
    let _x6: &'_x6 mut u32;
    let _x7: &'_x7 mut u32;
    let _x8: &'_x8 mut u32;
    let _x9: &'_x9 mut (u32, bool);
    let _x10: &'_x10 mut u32;

    x_2_ = copy a;
    x_3 = copy x_2_;
    x_2 = 5u32;
    _5 = copy x_3;
    _6 = copy x_2;
    _7 = checked_add_u32::<'static>(copy _5, copy _6);
    _c0 = move _7.1;
    if _c0 {
      _x1 = &mut _7;
      _u2 = storage_dead::<'static, '_x1, (u32, bool)>(move _x1);
      _x3 = &mut a;
      _u2 = storage_dead::<'static, '_x3, u32>(move _x3);
      @out = Result::<u32>::Panic;
      return;
    } else {
    }
    _0 = move _7.0;
    _x4 = &mut _6;
    _u2 = storage_dead::<'static, '_x4, u32>(move _x4);
    _x5 = &mut _5;
    _u2 = storage_dead::<'static, '_x5, u32>(move _x5);
    _x6 = &mut x_2;
    _u2 = storage_dead::<'static, '_x6, u32>(move _x6);
    _x7 = &mut x_3;
    _u2 = storage_dead::<'static, '_x7, u32>(move _x7);
    _x8 = &mut x_2_;
    _u2 = storage_dead::<'static, '_x8, u32>(move _x8);
    _x9 = &mut _7;
    _u2 = storage_dead::<'static, '_x9, (u32, bool)>(move _x9);
    _x10 = &mut a;
    _u2 = storage_dead::<'static, '_x10, u32>(move _x10);
    @out = Result::<u32>::Ok(move _0);
    return;
  }

  fn prefix_<'static>(«include»: u32) -> Result<u32> {
    let _0: u32;
    let this: u32;
    let _x0: &'_x0 mut u32;
    let _u1: ();
    let _x2: &'_x2 mut u32;

    this = copy «include»;
    _0 = copy this;
    _x0 = &mut this;
    _u1 = storage_dead::<'static, '_x0, u32>(move _x0);
    _x2 = &mut «include»;
    _u1 = storage_dead::<'static, '_x2, u32>(move _x2);
    @out = Result::<u32>::Ok(move _0);
    return;
  }

  fn unbox<'static, T: Move + Forget>(b: Box<T>) -> Result<T> {
    let _0: T;
    let _2: &'_1 mut Box<T>;
    let _3: ();
    let _x0: &'_x0 mut ();
    let _u1: ();
    let _x2: &'_x2 mut &'_1 mut Box<T>;
    let _x3: &'_x3 mut Box<T>;

    _0 = move *b;
    _2 = &mut b;
    free *_2;
    _x0 = &mut _3;
    _u1 = storage_dead::<'static, '_x0, ()>(move _x0);
    _x2 = &mut _2;
    _u1 = storage_dead::<'static, '_x2, &'_1 mut Box<T>>(move _x2);
    _x3 = &mut b;
    _u1 = storage_dead::<'static, '_x3, Box<T>>(move _x3);
    @out = Result::<T>::Ok(move _0);
    return;
  }
end
