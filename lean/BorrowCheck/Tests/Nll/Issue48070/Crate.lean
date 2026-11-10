/-
  Extracted by `bc-extract` from `issue-48070.rs` (Charon 0.1.299).
  Source: https://github.com/rust-lang/rust/blob/923c95cdf5ba65cea505aa2ea829f578e1506ed8/tests/ui/nll/issue-48070.rs
  rustc arguments: --edition=2015

  Rust source:

```rust
//@ run-pass

struct Foo {
    x: u32
}

impl Foo {
    fn twiddle(&mut self) -> &mut Self { self }
    fn twaddle(&mut self) -> &mut Self { self }
    fn emit(&mut self) {
        self.x += 1;
    }
}

fn main() {
    let mut foo = Foo { x: 0 };
    match 22 {
        22 => &mut foo,
        44 => foo.twiddle(),
        _ => foo.twaddle(),
    }.emit();
}
```
-/
import BorrowCheck.BC.Syntax.Elab

crate BorrowCheck.Tests.Nll.Issue48070 begin
  -- The panic result of every function.
  enum Result<+T: Forget + Call> has Move if T: Move {
    Ok(T),
    Panic,
  }

  -- The end of the storage of a local (`StorageDead`), initialized or moved out.
  external fn storage_dead<'static, 'a, T>(x: &'a mut (⊥(T) | ⊥(T))) -> () where 'a <= 'static;

  -- `add` on `u32`, with the overflow flag.
  external fn checked_add_u32<'static>(x: u32, y: u32) -> (u32, bool);

  struct Foo has Move { x: u32 }

  fn main<'static>() -> Result<()> {
    let _0: ();
    let foo: Foo;
    let _2: ();
    let _3: &'_1 mut Foo;
    let _4: &'_2 mut Foo;
    let _5: i32;
    let _6: &'_3 mut Foo;
    let _7: &'_4 mut Foo;
    let _8: &'_5 mut Foo;
    let _9: &'_6 mut Foo;
    let _c0: i32;
    let _r1: Result<&'_3 mut Foo>;
    let _x2: &'_x2 mut &'_4 mut Foo;
    let _u3: ();
    let _x4: &'_x4 mut &'_3 mut Foo;
    let _r5: Result<&'_5 mut Foo>;
    let _x6: &'_x6 mut &'_6 mut Foo;
    let _x7: &'_x7 mut &'_5 mut Foo;
    let _r8: Result<()>;
    let _x9: &'_x9 mut &'_1 mut Foo;
    let _x10: &'_x10 mut i32;
    let _x11: &'_x11 mut &'_2 mut Foo;
    let _x12: &'_x12 mut ();
    let _x13: &'_x13 mut Foo;

    _0 = ();
    foo = Foo(0u32);
    _5 = 22i32;
    _c0 = copy _5;
    switch _c0 {
      22i32 => {
        _4 = &mut foo;
      },
      44i32 => {
        _7 = &two_phase foo;
        _r1 = twiddle::<'static, '_8>(move _7);
        match _r1 {
          Result::Ok => {
            _6 = move (_r1 as Result::Ok).0;
          },
          Result::Panic => {
            @out = Result::<()>::Panic;
            return;
          },
        }
        _4 = &mut *_6;
        _x2 = &mut _7;
        _u3 = storage_dead::<'static, '_x2, &'_4 mut Foo>(move _x2);
        _x4 = &mut _6;
        _u3 = storage_dead::<'static, '_x4, &'_3 mut Foo>(move _x4);
      },
      _ => {
        _9 = &two_phase foo;
        _r5 = twaddle::<'static, '_10>(move _9);
        match _r5 {
          Result::Ok => {
            _8 = move (_r5 as Result::Ok).0;
          },
          Result::Panic => {
            @out = Result::<()>::Panic;
            return;
          },
        }
        _4 = &mut *_8;
        _x6 = &mut _9;
        _u3 = storage_dead::<'static, '_x6, &'_6 mut Foo>(move _x6);
        _x7 = &mut _8;
        _u3 = storage_dead::<'static, '_x7, &'_5 mut Foo>(move _x7);
      },
    }
    _3 = &two_phase *_4;
    _r8 = emit::<'static, '_12>(move _3);
    match _r8 {
      Result::Ok => {
        _2 = move (_r8 as Result::Ok).0;
      },
      Result::Panic => {
        @out = Result::<()>::Panic;
        return;
      },
    }
    _x9 = &mut _3;
    _u3 = storage_dead::<'static, '_x9, &'_1 mut Foo>(move _x9);
    _x10 = &mut _5;
    _u3 = storage_dead::<'static, '_x10, i32>(move _x10);
    _x11 = &mut _4;
    _u3 = storage_dead::<'static, '_x11, &'_2 mut Foo>(move _x11);
    _x12 = &mut _2;
    _u3 = storage_dead::<'static, '_x12, ()>(move _x12);
    _0 = ();
    _x13 = &mut foo;
    _u3 = storage_dead::<'static, '_x13, Foo>(move _x13);
    @out = Result::<()>::Ok(move _0);
    return;
  }

  fn twiddle<'static, '_s0>(self: &'_s0 mut Foo) -> Result<&'_s0 mut Foo> where '_s0 <= 'static {
    let _0: &'_1 mut Foo;
    let _2: &'_3 mut Foo;
    let _x0: &'_x0 mut &'_3 mut Foo;
    let _u1: ();
    let _x2: &'_x2 mut &'_s0 mut Foo;

    _2 = &mut *self;
    _0 = &mut *_2;
    _x0 = &mut _2;
    _u1 = storage_dead::<'static, '_x0, &'_3 mut Foo>(move _x0);
    _x2 = &mut self;
    _u1 = storage_dead::<'static, '_x2, &'_s0 mut Foo>(move _x2);
    @out = Result::<&'_s0 mut Foo>::Ok(move _0);
    return;
  }

  fn twaddle<'static, '_s0>(self: &'_s0 mut Foo) -> Result<&'_s0 mut Foo> where '_s0 <= 'static {
    let _0: &'_1 mut Foo;
    let _2: &'_3 mut Foo;
    let _x0: &'_x0 mut &'_3 mut Foo;
    let _u1: ();
    let _x2: &'_x2 mut &'_s0 mut Foo;

    _2 = &mut *self;
    _0 = &mut *_2;
    _x0 = &mut _2;
    _u1 = storage_dead::<'static, '_x0, &'_3 mut Foo>(move _x0);
    _x2 = &mut self;
    _u1 = storage_dead::<'static, '_x2, &'_s0 mut Foo>(move _x2);
    @out = Result::<&'_s0 mut Foo>::Ok(move _0);
    return;
  }

  fn emit<'static, '_s0>(self: &'_s0 mut Foo) -> Result<()> where '_s0 <= 'static {
    let _0: ();
    let _2: (u32, bool);
    let _c0: bool;
    let _x1: &'_x1 mut (u32, bool);
    let _u2: ();
    let _x3: &'_x3 mut &'_s0 mut Foo;
    let _x4: &'_x4 mut (u32, bool);
    let _x5: &'_x5 mut &'_s0 mut Foo;

    _0 = ();
    _2 = checked_add_u32::<'static>(copy (*self as Foo).0, 1u32);
    _c0 = move _2.1;
    if _c0 {
      _x1 = &mut _2;
      _u2 = storage_dead::<'static, '_x1, (u32, bool)>(move _x1);
      _x3 = &mut self;
      _u2 = storage_dead::<'static, '_x3, &'_s0 mut Foo>(move _x3);
      @out = Result::<()>::Panic;
      return;
    } else {
    }
    (*self as Foo).0 = move _2.0;
    _0 = ();
    _x4 = &mut _2;
    _u2 = storage_dead::<'static, '_x4, (u32, bool)>(move _x4);
    _x5 = &mut self;
    _u2 = storage_dead::<'static, '_x5, &'_s0 mut Foo>(move _x5);
    @out = Result::<()>::Ok(move _0);
    return;
  }
end
