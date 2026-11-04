/-
  Extracted by `bc-extract` from `issue-22323-temp-destruction.rs` (Charon 0.1.299).
  Source: https://github.com/rust-lang/rust/blob/923c95cdf5ba65cea505aa2ea829f578e1506ed8/tests/ui/nll/issue-22323-temp-destruction.rs
  rustc arguments: --edition=2015

  Rust source:

```rust
// rust-lang/rust#22323: regression test demonstrating that NLL
// precisely tracks temporary destruction order.

//@ check-pass

fn main() {
    let _s = construct().borrow().consume_borrowed();
}

fn construct() -> Value { Value }

pub struct Value;

impl Value {
    fn borrow<'a>(&'a self) -> Borrowed<'a> { unimplemented!() }
}

pub struct Borrowed<'a> {
    _inner: Guard<'a, Value>,
}

impl<'a> Borrowed<'a> {
    fn consume_borrowed(self) -> String { unimplemented!() }
}

pub struct Guard<'a, T: ?Sized + 'a> {
    _lock: &'a T,
}

impl<'a, T: ?Sized> Drop for Guard<'a, T> { fn drop(&mut self) {} }
```
-/
import BorrowCheck.BC.Syntax.Elab

crate BorrowCheck.Tests.Nll.Issue22323TempDestruction begin
  -- The panic result of every function.
  enum Result<+T: Forget + Call> has Move if T: Move {
    Ok(T),
    Panic,
  }

  -- The drop glue of a type.
  external fn drop_glue<'static, 'a, T>(x: &'a mut (⊥(T) | T)) -> Result<()> where 'a <= 'static;

  -- The end of the storage of a local (`StorageDead`), initialized or moved out.
  external fn storage_dead<'static, 'a, T>(x: &'a mut (⊥(T) | ⊥(T))) -> () where 'a <= 'static;

  struct Value has Move;

  struct Borrowed<+'a> has Move { _inner: Guard<'a, Value> }

  struct Guard<+'a, +T: Forget + Call> has Move if T: Move { _lock: &'a T }

  external type String has Move;

  fn main<'static>() -> Result<()> {
    let _0: ();
    let _s_1: String;
    let _2: Borrowed<'_1>;
    let _3: &'_3 Value;
    let _4: Value;
    let _r0: Result<Value>;
    let _r1: Result<Borrowed<'_1>>;
    let _x2: &'_x2 mut &'_3 Value;
    let _u3: ();
    let _r4: Result<String>;
    let _x5: &'_x5 mut Borrowed<'_1>;
    let _x6: &'_x6 mut Value;
    let _d7: &'_d7 mut String;
    let _r8: Result<()>;
    let _x9: &'_x9 mut String;

    _0 = ();
    _r0 = construct::<'static>();
    match _r0 {
      Result::Ok => {
        _4 = move (_r0 as Result::Ok).0;
      },
      Result::Panic => {
        @out = Result::<()>::Panic;
        return;
      },
    }
    _3 = &_4;
    _r1 = borrow::<'static, '_5>(move _3);
    match _r1 {
      Result::Ok => {
        _2 = move (_r1 as Result::Ok).0;
      },
      Result::Panic => {
        @out = Result::<()>::Panic;
        return;
      },
    }
    _x2 = &mut _3;
    _u3 = storage_dead::<'static, '_x2, &'_3 Value>(move _x2);
    _r4 = consume_borrowed::<'static, '_6>(move _2);
    match _r4 {
      Result::Ok => {
        _s_1 = move (_r4 as Result::Ok).0;
      },
      Result::Panic => {
        @out = Result::<()>::Panic;
        return;
      },
    }
    _x5 = &mut _2;
    _u3 = storage_dead::<'static, '_x5, Borrowed<'_1>>(move _x5);
    _x6 = &mut _4;
    _u3 = storage_dead::<'static, '_x6, Value>(move _x6);
    _0 = ();
    _d7 = &mut _s_1;
    _r8 = drop_glue::<'static, '_d7, String>(move _d7);
    match _r8 {
      Result::Ok => {
      },
      Result::Panic => {
        @out = Result::<()>::Panic;
        return;
      },
    }
    _x9 = &mut _s_1;
    _u3 = storage_dead::<'static, '_x9, String>(move _x9);
    @out = Result::<()>::Ok(move _0);
    return;
  }

  fn construct<'static>() -> Result<Value> {
    let _0: Value;

    _0 = Value;
    @out = Result::<Value>::Ok(move _0);
    return;
  }

  fn borrow<'static, 'a>(self: &'a Value) -> Result<Borrowed<'a>> where 'a <= 'static {
    let _0: Borrowed<'_1>;
    let _x0: &'_x0 mut &'a Value;
    let _u1: ();

    _x0 = &mut self;
    _u1 = storage_dead::<'static, '_x0, &'a Value>(move _x0);
    @out = Result::<Borrowed<'a>>::Panic;
    return;
  }

  fn consume_borrowed<'static, 'a>(self: Borrowed<'a>) -> Result<String> where 'a <= 'static {
    let _0: String;
    let _d0: &'_d0 mut Guard<'a, Value>;
    let _r1: Result<()>;
    let _x2: &'_x2 mut Borrowed<'a>;
    let _u3: ();
    let _x4: &'_x4 mut Borrowed<'a>;

    _d0 = &mut (self as Borrowed).0;
    _r1 = drop_glue::<'static, '_d0, Guard<'a, Value>>(move _d0);
    match _r1 {
      Result::Ok => {
      },
      Result::Panic => {
        _x2 = &mut self;
        _u3 = storage_dead::<'static, '_x2, Borrowed<'a>>(move _x2);
        abort;
      },
    }
    _x4 = &mut self;
    _u3 = storage_dead::<'static, '_x4, Borrowed<'a>>(move _x4);
    @out = Result::<String>::Panic;
    return;
  }

  fn impl_Drop_for_Guard__drop<'static, 'a, '_s1, T: Move + Forget>(self: &'_s1 mut Guard<'a, T>) -> Result<()> where '_s1 <= 'a, 'a <= 'static, '_s1 <= 'static {
    let _0: ();
    let _x0: &'_x0 mut &'_s1 mut Guard<'a, T>;
    let _u1: ();

    _0 = ();
    _0 = ();
    _x0 = &mut self;
    _u1 = storage_dead::<'static, '_x0, &'_s1 mut Guard<'a, T>>(move _x0);
    @out = Result::<()>::Ok(move _0);
    return;
  }

  -- Not extracted (Charon's drop glue, replaced by `drop_glue`): issue_22323_temp_destruction::Guard::{impl}::{DropGlue}, issue_22323_temp_destruction::Borrowed::{impl}::{DropGlue}
end
