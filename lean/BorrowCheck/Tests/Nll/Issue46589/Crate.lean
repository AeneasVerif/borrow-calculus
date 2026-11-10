/-
  Extracted by `bc-extract` from `issue-46589.rs` (Charon 0.1.299).
  Source: https://github.com/rust-lang/rust/blob/923c95cdf5ba65cea505aa2ea829f578e1506ed8/tests/ui/nll/issue-46589.rs
  rustc arguments: -Zpolonius=legacy --cfg legacy --edition=2015

  Rust source:

```rust
//@ ignore-compare-mode-polonius (explicit revisions)
//@ revisions: nll polonius legacy
//@ [nll] known-bug: #46589
//@ [nll] compile-flags: -Zpolonius=off
//@ [polonius] known-bug: #46589
//@ [polonius] compile-flags: -Zpolonius=next
//@ [legacy] check-pass
//@ [legacy] compile-flags: -Zpolonius=legacy

struct Foo;

impl Foo {
    fn get_self(&mut self) -> Option<&mut Self> {
        Some(self)
    }

    fn new_self(&mut self) -> &mut Self {
        self
    }

    fn trigger_bug(&mut self) {
        let other = &mut (&mut *self);

        *other = match (*other).get_self() {
            Some(s) => s,
            None => (*other).new_self()
        };

        let c = other;
    }
}

fn main() {}
```
-/
import BorrowCheck.BC.Syntax.Elab

crate BorrowCheck.Tests.Nll.Issue46589 begin
  -- The panic result of every function.
  enum Result<+T: Forget + Call> has Move if T: Move {
    Ok(T),
    Panic,
  }

  -- The end of the storage of a local (`StorageDead`), initialized or moved out.
  external fn storage_dead<'static, 'a, T>(x: &'a mut (⊥(T) | ⊥(T))) -> () where 'a <= 'static;

  struct Foo has Move;

  enum Option<+T: Forget + Call> has Move if T: Move {
    None,
    Some(T),
  }

  fn main<'static>() -> Result<()> {
    let _0: ();

    _0 = ();
    _0 = ();
    @out = Result::<()>::Ok(move _0);
    return;
  }

  fn get_self<'static, '_s0>(self: &'_s0 mut Foo) -> Result<Option<&'_s0 mut Foo>> where '_s0 <= 'static {
    let _0: Option<&'_4 mut Foo>;
    let _2: &'_7 mut Foo;
    let _x0: &'_x0 mut &'_7 mut Foo;
    let _u1: ();
    let _x2: &'_x2 mut &'_s0 mut Foo;

    _2 = &two_phase *self;
    _0 = Option::<&'_8 mut Foo>::Some(move _2);
    _x0 = &mut _2;
    _u1 = storage_dead::<'static, '_x0, &'_7 mut Foo>(move _x0);
    _x2 = &mut self;
    _u1 = storage_dead::<'static, '_x2, &'_s0 mut Foo>(move _x2);
    @out = Result::<Option<&'_s0 mut Foo>>::Ok(move _0);
    return;
  }

  fn new_self<'static, '_s0>(self: &'_s0 mut Foo) -> Result<&'_s0 mut Foo> where '_s0 <= 'static {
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

  fn trigger_bug<'static, '_s0>(self: &'_s0 mut Foo) -> Result<()> where '_s0 <= 'static {
    let _0: ();
    let other: &'_4 mut &'_5 mut Foo;
    let _3: &'_6 mut Foo;
    let _4: &'_7 mut Foo;
    let _5: &'_8 mut Foo;
    let _6: Option<&'_12 mut Foo>;
    let _7: &'_14 mut Foo;
    let s: &'_15 mut Foo;
    let _9: &'_16 mut Foo;
    let _10: &'_17 mut Foo;
    let c: &'_18 mut &'_19 mut Foo;
    let _r0: Result<Option<&'_12 mut Foo>>;
    let _x1: &'_x1 mut &'_s0 mut Foo;
    let _u2: ();
    let _x3: &'_x3 mut &'_14 mut Foo;
    let _r4: Result<&'_16 mut Foo>;
    let _x5: &'_x5 mut &'_s0 mut Foo;
    let _x6: &'_x6 mut &'_17 mut Foo;
    let _x7: &'_x7 mut &'_16 mut Foo;
    let _x8: &'_x8 mut &'_15 mut Foo;
    let _x9: &'_x9 mut &'_7 mut Foo;
    let _x10: &'_x10 mut Option<&'_12 mut Foo>;
    let _x11: &'_x11 mut &'_8 mut Foo;
    let _x12: &'_x12 mut &'_18 mut &'_19 mut Foo;
    let _x13: &'_x13 mut &'_6 mut Foo;
    let _x14: &'_x14 mut &'_4 mut &'_5 mut Foo;
    let _x15: &'_x15 mut &'_s0 mut Foo;

    _0 = ();
    _3 = &mut *self;
    other = &mut _3;
    _7 = &two_phase *(*other);
    _r0 = get_self::<'static, '_24>(move _7);
    match _r0 {
      Result::Ok => {
        _6 = move (_r0 as Result::Ok).0;
      },
      Result::Panic => {
        _x1 = &mut self;
        _u2 = storage_dead::<'static, '_x1, &'_s0 mut Foo>(move _x1);
        @out = Result::<()>::Panic;
        return;
      },
    }
    _x3 = &mut _7;
    _u2 = storage_dead::<'static, '_x3, &'_14 mut Foo>(move _x3);
    match _6 {
      Option::None => {
        _10 = &two_phase *(*other);
        _r4 = new_self::<'static, '_27>(move _10);
        match _r4 {
          Result::Ok => {
            _9 = move (_r4 as Result::Ok).0;
          },
          Result::Panic => {
            _x5 = &mut self;
            _u2 = storage_dead::<'static, '_x5, &'_s0 mut Foo>(move _x5);
            @out = Result::<()>::Panic;
            return;
          },
        }
        _5 = &mut *_9;
        _x6 = &mut _10;
        _u2 = storage_dead::<'static, '_x6, &'_17 mut Foo>(move _x6);
        _x7 = &mut _9;
        _u2 = storage_dead::<'static, '_x7, &'_16 mut Foo>(move _x7);
      },
      Option::Some => {
        s = move (_6 as Option::Some).0;
        _5 = &mut *s;
        _x8 = &mut s;
        _u2 = storage_dead::<'static, '_x8, &'_15 mut Foo>(move _x8);
      },
    }
    _4 = &mut *_5;
    *other = move _4;
    _x9 = &mut _4;
    _u2 = storage_dead::<'static, '_x9, &'_7 mut Foo>(move _x9);
    _x10 = &mut _6;
    _u2 = storage_dead::<'static, '_x10, Option<&'_12 mut Foo>>(move _x10);
    _x11 = &mut _5;
    _u2 = storage_dead::<'static, '_x11, &'_8 mut Foo>(move _x11);
    c = move other;
    _0 = ();
    _x12 = &mut c;
    _u2 = storage_dead::<'static, '_x12, &'_18 mut &'_19 mut Foo>(move _x12);
    _x13 = &mut _3;
    _u2 = storage_dead::<'static, '_x13, &'_6 mut Foo>(move _x13);
    _x14 = &mut other;
    _u2 = storage_dead::<'static, '_x14, &'_4 mut &'_5 mut Foo>(move _x14);
    _x15 = &mut self;
    _u2 = storage_dead::<'static, '_x15, &'_s0 mut Foo>(move _x15);
    @out = Result::<()>::Ok(move _0);
    return;
  }
end
