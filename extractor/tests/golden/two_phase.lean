/-
  Extracted by `bc-extract` from `two_phase.rs` (Charon 0.1.299).
  rustc arguments: --edition=2015

  Rust source:

```rust
pub struct Counter {
    n: u32,
}

impl Counter {
    pub fn get(&self) -> u32 {
        self.n
    }
    pub fn set(&mut self, n: u32) {
        self.n = n;
    }
}

pub fn bump(c: &mut Counter) {
    c.set(c.get());
}

pub fn longest<'a, 'b: 'a>(x: &'a u32, y: &'b u32) -> &'a u32 {
    if *x > *y { x } else { y }
}

pub fn nested<'a, 'b>(x: &'a mut &'b mut u32) -> u32 {
    **x
}
```
-/
import BorrowCheck.BC.Syntax.Elab

crate Golden.TwoPhase begin
  -- The panic result of every function.
  enum Result<+T: Forget + Call> has Move if T: Move {
    Ok(T),
    Panic,
  }

  -- The end of the storage of a local (`StorageDead`), initialized or moved out.
  external fn storage_dead<'static, 'a, T>(x: &'a mut (⊥(T) | ⊥(T))) -> () where 'a <= 'static;

  struct Counter has Move { n: u32 }

  fn bump<'static, '_s0>(c: &'_s0 mut Counter) -> Result<()> where '_s0 <= 'static {
    let _0: ();
    let _2: ();
    let _3: &'_2 mut Counter;
    let _4: u32;
    let _5: &'_4 Counter;
    let _r0: Result<u32>;
    let _x1: &'_x1 mut &'_s0 mut Counter;
    let _u2: ();
    let _x3: &'_x3 mut &'_4 Counter;
    let _r4: Result<()>;
    let _x5: &'_x5 mut &'_s0 mut Counter;
    let _x6: &'_x6 mut u32;
    let _x7: &'_x7 mut &'_2 mut Counter;
    let _x8: &'_x8 mut ();
    let _x9: &'_x9 mut &'_s0 mut Counter;

    _0 = ();
    _3 = &two_phase *c;
    _5 = &*c;
    _r0 = impl_Counter__get::<'static, '_6>(move _5);
    match _r0 {
      Result::Ok => {
        _4 = move (_r0 as Result::Ok).0;
      },
      Result::Panic => {
        _x1 = &mut c;
        _u2 = storage_dead::<'static, '_x1, &'_s0 mut Counter>(move _x1);
        @out = Result::<()>::Panic;
        return;
      },
    }
    _x3 = &mut _5;
    _u2 = storage_dead::<'static, '_x3, &'_4 Counter>(move _x3);
    _r4 = set::<'static, '_8>(move _3, move _4);
    match _r4 {
      Result::Ok => {
        _2 = move (_r4 as Result::Ok).0;
      },
      Result::Panic => {
        _x5 = &mut c;
        _u2 = storage_dead::<'static, '_x5, &'_s0 mut Counter>(move _x5);
        @out = Result::<()>::Panic;
        return;
      },
    }
    _x6 = &mut _4;
    _u2 = storage_dead::<'static, '_x6, u32>(move _x6);
    _x7 = &mut _3;
    _u2 = storage_dead::<'static, '_x7, &'_2 mut Counter>(move _x7);
    _x8 = &mut _2;
    _u2 = storage_dead::<'static, '_x8, ()>(move _x8);
    _0 = ();
    _x9 = &mut c;
    _u2 = storage_dead::<'static, '_x9, &'_s0 mut Counter>(move _x9);
    @out = Result::<()>::Ok(move _0);
    return;
  }

  fn longest<'static, 'a, 'b>(x: &'a u32, y: &'b u32) -> Result<&'a u32> where 'a <= 'b, 'a <= 'static, 'b <= 'static {
    let _0: &'_1 u32;
    let _3: bool;
    let _4: u32;
    let _5: u32;
    let _c0: bool;
    let _x1: &'_x1 mut u32;
    let _u2: ();
    let _x3: &'_x3 mut u32;
    let _x4: &'_x4 mut bool;
    let _x5: &'_x5 mut &'b u32;
    let _x6: &'_x6 mut &'a u32;
    let _x7: &'_x7 mut u32;
    let _x8: &'_x8 mut u32;
    let _x9: &'_x9 mut bool;
    let _x10: &'_x10 mut &'b u32;
    let _x11: &'_x11 mut &'a u32;

    _4 = copy *x;
    _5 = copy *y;
    _3 = move _4 > move _5;
    _c0 = move _3;
    if _c0 {
    } else {
      _x1 = &mut _5;
      _u2 = storage_dead::<'static, '_x1, u32>(move _x1);
      _x3 = &mut _4;
      _u2 = storage_dead::<'static, '_x3, u32>(move _x3);
      _0 = &*y;
      _x4 = &mut _3;
      _u2 = storage_dead::<'static, '_x4, bool>(move _x4);
      _x5 = &mut y;
      _u2 = storage_dead::<'static, '_x5, &'b u32>(move _x5);
      _x6 = &mut x;
      _u2 = storage_dead::<'static, '_x6, &'a u32>(move _x6);
      @out = Result::<&'a u32>::Ok(move _0);
      return;
    }
    _x7 = &mut _5;
    _u2 = storage_dead::<'static, '_x7, u32>(move _x7);
    _x8 = &mut _4;
    _u2 = storage_dead::<'static, '_x8, u32>(move _x8);
    _0 = copy x;
    _x9 = &mut _3;
    _u2 = storage_dead::<'static, '_x9, bool>(move _x9);
    _x10 = &mut y;
    _u2 = storage_dead::<'static, '_x10, &'b u32>(move _x10);
    _x11 = &mut x;
    _u2 = storage_dead::<'static, '_x11, &'a u32>(move _x11);
    @out = Result::<&'a u32>::Ok(move _0);
    return;
  }

  fn nested<'static, 'a, 'b>(x: &'a mut &'b mut u32) -> Result<u32> where 'a <= 'b, 'a <= 'static, 'b <= 'static {
    let _0: u32;
    let _x0: &'_x0 mut &'a mut &'b mut u32;
    let _u1: ();

    _0 = copy *(*x);
    _x0 = &mut x;
    _u1 = storage_dead::<'static, '_x0, &'a mut &'b mut u32>(move _x0);
    @out = Result::<u32>::Ok(move _0);
    return;
  }

  fn impl_Counter__get<'static, '_s0>(self: &'_s0 Counter) -> Result<u32> where '_s0 <= 'static {
    let _0: u32;
    let _x0: &'_x0 mut &'_s0 Counter;
    let _u1: ();

    _0 = copy (*self as Counter).0;
    _x0 = &mut self;
    _u1 = storage_dead::<'static, '_x0, &'_s0 Counter>(move _x0);
    @out = Result::<u32>::Ok(move _0);
    return;
  }

  fn set<'static, '_s0>(self: &'_s0 mut Counter, n: u32) -> Result<()> where '_s0 <= 'static {
    let _0: ();
    let _3: u32;
    let _x0: &'_x0 mut u32;
    let _u1: ();
    let _x2: &'_x2 mut u32;
    let _x3: &'_x3 mut &'_s0 mut Counter;

    _0 = ();
    _3 = copy n;
    (*self as Counter).0 = move _3;
    _x0 = &mut _3;
    _u1 = storage_dead::<'static, '_x0, u32>(move _x0);
    _0 = ();
    _x2 = &mut n;
    _u1 = storage_dead::<'static, '_x2, u32>(move _x2);
    _x3 = &mut self;
    _u1 = storage_dead::<'static, '_x3, &'_s0 mut Counter>(move _x3);
    @out = Result::<()>::Ok(move _0);
    return;
  }
end
