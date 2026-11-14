/-
  Extracted by `bc-extract` from `fn_ptr.rs` (Charon 0.1.299).
  rustc arguments: --edition=2015

  Rust source:

```rust
// Function items and pointers, and erased body lifetimes.

fn id<'a>(x: &'a u32) -> &'a u32 {
    x
}

pub fn apply(f: for<'a> fn(&'a u32) -> &'a u32, x: &u32) -> u32 {
    *f(x)
}

fn generic<T>(x: T) -> T {
    x
}

pub fn main() {
    let y = 3u32;
    // a function item coerced to a function pointer
    let f: for<'a> fn(&'a u32) -> &'a u32 = id;
    let z = f(&y);
    let w = apply(id, z);
    // a function item (zero-sized) called directly
    let g = generic::<u32>;
    let _ = g(w);
}
```
-/
import BorrowCheck.BC.Syntax.Elab

crate Golden.FnPtr begin
  -- The panic result of every function.
  enum Result<+T: Forget + Call> has Move if T: Move {
    Ok(T),
    Panic,
  }

  -- The end of the storage of a local (`StorageDead`), initialized or moved out.
  external fn storage_dead<'static, 'a, T>(x: &'a mut (⊥(T) | ⊥(T))) -> () where 'a <= 'static;

  fn id<'static, 'a>(x: &'a u32) -> Result<&'a u32> where 'a <= 'static {
    let _0: &'_1 u32;
    let _x0: &'_x0 mut &'a u32;
    let _u1: ();

    _0 = copy x;
    _x0 = &mut x;
    _u1 = storage_dead::<'static, '_x0, &'a u32>(move _x0);
    @out = Result::<&'a u32>::Ok(move _0);
    return;
  }

  fn apply<'static, '_s0>(f: (for<'_b0_0> fn(&'_b0_0 u32) -> Result<&'_b0_0 u32> where '_b0_0 <= 'static), x: &'_s0 u32) -> Result<u32> where '_s0 <= 'static {
    let _0: u32;
    let _3: &'_2 u32;
    let _4: (for<'_b0_0> fn(&'_b0_0 u32) -> Result<&'_b0_0 u32> where '_b0_0 <= 'static);
    let _5: &'_3 u32;
    let _r0: Result<&'_2 u32>;
    let _x1: &'_x1 mut &'_s0 u32;
    let _u2: ();
    let _x3: &'_x3 mut (for<'_b0_0> fn(&'_b0_0 u32) -> Result<&'_b0_0 u32> where '_b0_0 <= 'static);
    let _x4: &'_x4 mut &'_3 u32;
    let _x5: &'_x5 mut (for<'_b0_0> fn(&'_b0_0 u32) -> Result<&'_b0_0 u32> where '_b0_0 <= 'static);
    let _x6: &'_x6 mut &'_2 u32;
    let _x7: &'_x7 mut &'_s0 u32;
    let _x8: &'_x8 mut (for<'_b0_0> fn(&'_b0_0 u32) -> Result<&'_b0_0 u32> where '_b0_0 <= 'static);

    _4 = copy f;
    _5 = &*x;
    _r0 = (move _4)::<'_4>(move _5);
    match _r0 {
      Result::Ok => {
        _3 = move (_r0 as Result::Ok).0;
      },
      Result::Panic => {
        _x1 = &mut x;
        _u2 = storage_dead::<'static, '_x1, &'_s0 u32>(move _x1);
        _x3 = &mut f;
        _u2 = storage_dead::<'static, '_x3, (for<'_b0_0> fn(&'_b0_0 u32) -> Result<&'_b0_0 u32> where '_b0_0 <= 'static)>(move _x3);
        @out = Result::<u32>::Panic;
        return;
      },
    }
    _x4 = &mut _5;
    _u2 = storage_dead::<'static, '_x4, &'_3 u32>(move _x4);
    _x5 = &mut _4;
    _u2 = storage_dead::<'static, '_x5, (for<'_b0_0> fn(&'_b0_0 u32) -> Result<&'_b0_0 u32> where '_b0_0 <= 'static)>(move _x5);
    _0 = copy *_3;
    _x6 = &mut _3;
    _u2 = storage_dead::<'static, '_x6, &'_2 u32>(move _x6);
    _x7 = &mut x;
    _u2 = storage_dead::<'static, '_x7, &'_s0 u32>(move _x7);
    _x8 = &mut f;
    _u2 = storage_dead::<'static, '_x8, (for<'_b0_0> fn(&'_b0_0 u32) -> Result<&'_b0_0 u32> where '_b0_0 <= 'static)>(move _x8);
    @out = Result::<u32>::Ok(move _0);
    return;
  }

  fn generic<'static, T: Move + Forget>(x: T) -> Result<T> {
    let _0: T;
    let _x0: &'_x0 mut T;
    let _u1: ();

    _0 = move x;
    _x0 = &mut x;
    _u1 = storage_dead::<'static, '_x0, T>(move _x0);
    @out = Result::<T>::Ok(move _0);
    return;
  }

  fn main<'static>() -> Result<()> {
    let _0: ();
    let y: u32;
    let f: (for<'_b0_0> fn(&'_b0_0 u32) -> Result<&'_b0_0 u32> where '_b0_0 <= 'static);
    let z: &'_1 u32;
    let _4: (for<'_b0_0> fn(&'_b0_0 u32) -> Result<&'_b0_0 u32> where '_b0_0 <= 'static);
    let _5: &'_2 u32;
    let _6: &'_3 u32;
    let w: u32;
    let _8: (for<'_b0_0> fn(&'_b0_0 u32) -> Result<&'_b0_0 u32> where '_b0_0 <= 'static);
    let _9: &'_4 u32;
    let g: ();
    let _11: u32;
    let _12: ();
    let _13: u32;
    let _r0: Result<&'_1 u32>;
    let _x1: &'_x1 mut &'_2 u32;
    let _u2: ();
    let _x3: &'_x3 mut (for<'_b0_0> fn(&'_b0_0 u32) -> Result<&'_b0_0 u32> where '_b0_0 <= 'static);
    let _x4: &'_x4 mut &'_3 u32;
    let _r5: Result<u32>;
    let _x6: &'_x6 mut &'_4 u32;
    let _x7: &'_x7 mut (for<'_b0_0> fn(&'_b0_0 u32) -> Result<&'_b0_0 u32> where '_b0_0 <= 'static);
    let _r8: Result<u32>;
    let _x9: &'_x9 mut u32;
    let _x10: &'_x10 mut ();
    let _x11: &'_x11 mut u32;
    let _x12: &'_x12 mut ();
    let _x13: &'_x13 mut u32;
    let _x14: &'_x14 mut &'_1 u32;
    let _x15: &'_x15 mut (for<'_b0_0> fn(&'_b0_0 u32) -> Result<&'_b0_0 u32> where '_b0_0 <= 'static);
    let _x16: &'_x16 mut u32;

    _0 = ();
    y = 3u32;
    f = for<'_b0_0> id::<'static, '_b0_0>;
    _4 = copy f;
    _6 = &y;
    _5 = &*_6;
    _r0 = (move _4)::<'_8>(move _5);
    match _r0 {
      Result::Ok => {
        z = move (_r0 as Result::Ok).0;
      },
      Result::Panic => {
        @out = Result::<()>::Panic;
        return;
      },
    }
    _x1 = &mut _5;
    _u2 = storage_dead::<'static, '_x1, &'_2 u32>(move _x1);
    _x3 = &mut _4;
    _u2 = storage_dead::<'static, '_x3, (for<'_b0_0> fn(&'_b0_0 u32) -> Result<&'_b0_0 u32> where '_b0_0 <= 'static)>(move _x3);
    _x4 = &mut _6;
    _u2 = storage_dead::<'static, '_x4, &'_3 u32>(move _x4);
    _8 = for<'_b0_0> id::<'static, '_b0_0>;
    _9 = &*z;
    _r5 = apply::<'static, '_12>(move _8, move _9);
    match _r5 {
      Result::Ok => {
        w = move (_r5 as Result::Ok).0;
      },
      Result::Panic => {
        @out = Result::<()>::Panic;
        return;
      },
    }
    _x6 = &mut _9;
    _u2 = storage_dead::<'static, '_x6, &'_4 u32>(move _x6);
    _x7 = &mut _8;
    _u2 = storage_dead::<'static, '_x7, (for<'_b0_0> fn(&'_b0_0 u32) -> Result<&'_b0_0 u32> where '_b0_0 <= 'static)>(move _x7);
    g = ();
    _12 = copy g;
    _13 = copy w;
    _r8 = generic::<'static, u32>(move _13);
    match _r8 {
      Result::Ok => {
        _11 = move (_r8 as Result::Ok).0;
      },
      Result::Panic => {
        @out = Result::<()>::Panic;
        return;
      },
    }
    _x9 = &mut _13;
    _u2 = storage_dead::<'static, '_x9, u32>(move _x9);
    _x10 = &mut _12;
    _u2 = storage_dead::<'static, '_x10, ()>(move _x10);
    _x11 = &mut _11;
    _u2 = storage_dead::<'static, '_x11, u32>(move _x11);
    _0 = ();
    _x12 = &mut g;
    _u2 = storage_dead::<'static, '_x12, ()>(move _x12);
    _x13 = &mut w;
    _u2 = storage_dead::<'static, '_x13, u32>(move _x13);
    _x14 = &mut z;
    _u2 = storage_dead::<'static, '_x14, &'_1 u32>(move _x14);
    _x15 = &mut f;
    _u2 = storage_dead::<'static, '_x15, (for<'_b0_0> fn(&'_b0_0 u32) -> Result<&'_b0_0 u32> where '_b0_0 <= 'static)>(move _x15);
    _x16 = &mut y;
    _u2 = storage_dead::<'static, '_x16, u32>(move _x16);
    @out = Result::<()>::Ok(move _0);
    return;
  }
end
