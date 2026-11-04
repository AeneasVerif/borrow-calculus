/-
  Extracted by `bc-extract` from `two-phase-method-receivers.rs` (Charon 0.1.299).
  Source: https://github.com/rust-lang/rust/blob/923c95cdf5ba65cea505aa2ea829f578e1506ed8/tests/ui/borrowck/two-phase-method-receivers.rs
  rustc arguments: --edition=2015

  Rust source:

```rust
//@ run-pass

struct Foo<'a> {
    x: &'a i32
}

impl<'a> Foo<'a> {
    fn method(&mut self, _: &i32) {
    }
}

fn main() {
    let a = &mut Foo { x: &22 };
    Foo::method(a, a.x);
}
```
-/
import BorrowCheck.BC.Syntax.Elab

crate BorrowCheck.Tests.Borrowck.TwoPhaseMethodReceivers begin
  -- The panic result of every function.
  enum Result<+T: Forget + Call> has Move if T: Move {
    Ok(T),
    Panic,
  }

  -- The end of the storage of a local (`StorageDead`), initialized or moved out.
  external fn storage_dead<'static, 'a, T>(x: &'a mut (⊥(T) | ⊥(T))) -> () where 'a <= 'static;

  external fn main__PromotedConst<'static>() -> &'static i32;

  struct Foo<+'a> has Move { x: &'a i32 }

  fn main<'static>() -> Result<()> {
    let _0: ();
    let a: &'_3 mut Foo<'_4>;
    let _2: Foo<'_5>;
    let _3: &'_7 i32;
    let _4: &'_8 i32;
    let _5: ();
    let _6: &'_9 mut Foo<'_10>;
    let _7: &'_11 i32;
    let _8: &'_12 i32;
    let _g0: &'static i32;
    let _x1: &'_x1 mut &'_7 i32;
    let _u2: ();
    let _x3: &'_x3 mut &'_8 i32;
    let _r4: Result<()>;
    let _x5: &'_x5 mut &'_12 i32;
    let _x6: &'_x6 mut &'_11 i32;
    let _x7: &'_x7 mut &'_9 mut Foo<'_10>;
    let _x8: &'_x8 mut ();
    let _x9: &'_x9 mut Foo<'_5>;
    let _x10: &'_x10 mut &'_3 mut Foo<'_4>;
    let _x11: &'_x11 mut &'_12 i32;

    _0 = ();
    _g0 = main__PromotedConst::<'static>();
    _8 = copy _g0;
    _4 = &*_8;
    _3 = &*_4;
    _2 = Foo(move _3);
    _x1 = &mut _3;
    _u2 = storage_dead::<'static, '_x1, &'_7 i32>(move _x1);
    a = &mut _2;
    _x3 = &mut _4;
    _u2 = storage_dead::<'static, '_x3, &'_8 i32>(move _x3);
    _6 = &two_phase *a;
    _7 = &*(*a as Foo).0;
    _r4 = method::<'static, '_19, '_22, '_23>(move _6, move _7);
    match _r4 {
      Result::Ok => {
        _5 = move (_r4 as Result::Ok).0;
      },
      Result::Panic => {
        _x5 = &mut _8;
        _u2 = storage_dead::<'static, '_x5, &'_12 i32>(move _x5);
        @out = Result::<()>::Panic;
        return;
      },
    }
    _x6 = &mut _7;
    _u2 = storage_dead::<'static, '_x6, &'_11 i32>(move _x6);
    _x7 = &mut _6;
    _u2 = storage_dead::<'static, '_x7, &'_9 mut Foo<'_10>>(move _x7);
    _x8 = &mut _5;
    _u2 = storage_dead::<'static, '_x8, ()>(move _x8);
    _0 = ();
    _x9 = &mut _2;
    _u2 = storage_dead::<'static, '_x9, Foo<'_5>>(move _x9);
    _x10 = &mut a;
    _u2 = storage_dead::<'static, '_x10, &'_3 mut Foo<'_4>>(move _x10);
    _x11 = &mut _8;
    _u2 = storage_dead::<'static, '_x11, &'_12 i32>(move _x11);
    @out = Result::<()>::Ok(move _0);
    return;
  }

  fn method<'static, 'a, '_s1, '_s2>(self: &'_s1 mut Foo<'a>, _2: &'_s2 i32) -> Result<()> where '_s1 <= 'a, 'a <= 'static, '_s1 <= 'static, '_s2 <= 'static {
    let _0: ();
    let _x0: &'_x0 mut &'_s2 i32;
    let _u1: ();
    let _x2: &'_x2 mut &'_s1 mut Foo<'a>;

    _0 = ();
    _0 = ();
    _x0 = &mut _2;
    _u1 = storage_dead::<'static, '_x0, &'_s2 i32>(move _x0);
    _x2 = &mut self;
    _u1 = storage_dead::<'static, '_x2, &'_s1 mut Foo<'a>>(move _x2);
    @out = Result::<()>::Ok(move _0);
    return;
  }

  -- Not extracted nor checked (initializers of globals): two_phase_method_receivers::main::{PromotedConst}
end
