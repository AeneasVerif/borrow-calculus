/-
  Extracted by `bc-extract` from `borrowck-pat-enum.rs` (Charon 0.1.299).
  Source: https://github.com/rust-lang/rust/blob/923c95cdf5ba65cea505aa2ea829f578e1506ed8/tests/ui/borrowck/borrowck-pat-enum.rs
  rustc arguments: --edition=2015

  Rust source:

```rust
//@ run-pass
#![allow(dead_code)]

fn match_ref(v: Option<isize>) -> isize {
    match v {
      Some(ref i) => {
        *i
      }
      None => {0}
    }
}

fn match_ref_unused(v: Option<isize>) {
    match v {
      Some(_) => {}
      None => {}
    }
}

fn impure(_i: isize) {
}

fn match_imm_reg(v: &Option<isize>) {
    match *v {
      Some(ref i) => {impure(*i)} // OK because immutable
      None => {}
    }
}

fn match_mut_reg(v: &mut Option<isize>) {
    match *v {
      Some(ref i) => {impure(*i)} // OK, frozen
      None => {}
    }
}

pub fn main() {
}
```
-/
import BorrowCheck.BC.Syntax.Elab

crate BorrowCheck.Tests.Borrowck.BorrowckPatEnum begin
  -- The panic result of every function.
  enum Result<+T: Forget + Call> has Move if T: Move {
    Ok(T),
    Panic,
  }

  -- The end of the storage of a local (`StorageDead`), initialized or moved out.
  external fn storage_dead<'static, 'a, T>(x: &'a mut (⊥(T) | ⊥(T))) -> () where 'a <= 'static;

  enum Option<+T: Forget + Call> has Move if T: Move {
    None,
    Some(T),
  }

  fn match_ref<'static>(v: Option<isize>) -> Result<isize> {
    let _0: isize;
    let i: &'_1 isize;
    let _x0: &'_x0 mut &'_1 isize;
    let _u1: ();
    let _x2: &'_x2 mut Option<isize>;
    let _x3: &'_x3 mut Option<isize>;

    match v {
      Option::None => {
      },
      Option::Some => {
        i = &(v as Option::Some).0;
        _0 = copy *i;
        _x0 = &mut i;
        _u1 = storage_dead::<'static, '_x0, &'_1 isize>(move _x0);
        _x2 = &mut v;
        _u1 = storage_dead::<'static, '_x2, Option<isize>>(move _x2);
        @out = Result::<isize>::Ok(move _0);
        return;
      },
    }
    _0 = 0isize;
    _x3 = &mut v;
    _u1 = storage_dead::<'static, '_x3, Option<isize>>(move _x3);
    @out = Result::<isize>::Ok(move _0);
    return;
  }

  fn match_ref_unused<'static>(v: Option<isize>) -> Result<()> {
    let _0: ();
    let _x0: &'_x0 mut Option<isize>;
    let _u1: ();
    let _x2: &'_x2 mut Option<isize>;

    _0 = ();
    match v {
      Option::None => {
      },
      Option::Some => {
        _0 = ();
        _x0 = &mut v;
        _u1 = storage_dead::<'static, '_x0, Option<isize>>(move _x0);
        @out = Result::<()>::Ok(move _0);
        return;
      },
    }
    _0 = ();
    _x2 = &mut v;
    _u1 = storage_dead::<'static, '_x2, Option<isize>>(move _x2);
    @out = Result::<()>::Ok(move _0);
    return;
  }

  fn impure<'static>(_i_1: isize) -> Result<()> {
    let _0: ();
    let _x0: &'_x0 mut isize;
    let _u1: ();

    _0 = ();
    _0 = ();
    _x0 = &mut _i_1;
    _u1 = storage_dead::<'static, '_x0, isize>(move _x0);
    @out = Result::<()>::Ok(move _0);
    return;
  }

  fn match_imm_reg<'static, '_s0>(v: &'_s0 Option<isize>) -> Result<()> where '_s0 <= 'static {
    let _0: ();
    let i: &'_3 isize;
    let _3: isize;
    let _r0: Result<()>;
    let _x1: &'_x1 mut &'_s0 Option<isize>;
    let _u2: ();
    let _x3: &'_x3 mut isize;
    let _x4: &'_x4 mut &'_3 isize;
    let _x5: &'_x5 mut &'_s0 Option<isize>;
    let _x6: &'_x6 mut &'_s0 Option<isize>;

    _0 = ();
    match *v {
      Option::None => {
      },
      Option::Some => {
        i = &(*v as Option::Some).0;
        _3 = copy *i;
        _r0 = impure::<'static>(move _3);
        match _r0 {
          Result::Ok => {
            _0 = move (_r0 as Result::Ok).0;
          },
          Result::Panic => {
            _x1 = &mut v;
            _u2 = storage_dead::<'static, '_x1, &'_s0 Option<isize>>(move _x1);
            @out = Result::<()>::Panic;
            return;
          },
        }
        _x3 = &mut _3;
        _u2 = storage_dead::<'static, '_x3, isize>(move _x3);
        _x4 = &mut i;
        _u2 = storage_dead::<'static, '_x4, &'_3 isize>(move _x4);
        _x5 = &mut v;
        _u2 = storage_dead::<'static, '_x5, &'_s0 Option<isize>>(move _x5);
        @out = Result::<()>::Ok(move _0);
        return;
      },
    }
    _0 = ();
    _x6 = &mut v;
    _u2 = storage_dead::<'static, '_x6, &'_s0 Option<isize>>(move _x6);
    @out = Result::<()>::Ok(move _0);
    return;
  }

  fn match_mut_reg<'static, '_s0>(v: &'_s0 mut Option<isize>) -> Result<()> where '_s0 <= 'static {
    let _0: ();
    let i: &'_3 isize;
    let _3: isize;
    let _r0: Result<()>;
    let _x1: &'_x1 mut &'_s0 mut Option<isize>;
    let _u2: ();
    let _x3: &'_x3 mut isize;
    let _x4: &'_x4 mut &'_3 isize;
    let _x5: &'_x5 mut &'_s0 mut Option<isize>;
    let _x6: &'_x6 mut &'_s0 mut Option<isize>;

    _0 = ();
    match *v {
      Option::None => {
      },
      Option::Some => {
        i = &(*v as Option::Some).0;
        _3 = copy *i;
        _r0 = impure::<'static>(move _3);
        match _r0 {
          Result::Ok => {
            _0 = move (_r0 as Result::Ok).0;
          },
          Result::Panic => {
            _x1 = &mut v;
            _u2 = storage_dead::<'static, '_x1, &'_s0 mut Option<isize>>(move _x1);
            @out = Result::<()>::Panic;
            return;
          },
        }
        _x3 = &mut _3;
        _u2 = storage_dead::<'static, '_x3, isize>(move _x3);
        _x4 = &mut i;
        _u2 = storage_dead::<'static, '_x4, &'_3 isize>(move _x4);
        _x5 = &mut v;
        _u2 = storage_dead::<'static, '_x5, &'_s0 mut Option<isize>>(move _x5);
        @out = Result::<()>::Ok(move _0);
        return;
      },
    }
    _0 = ();
    _x6 = &mut v;
    _u2 = storage_dead::<'static, '_x6, &'_s0 mut Option<isize>>(move _x6);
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
end
