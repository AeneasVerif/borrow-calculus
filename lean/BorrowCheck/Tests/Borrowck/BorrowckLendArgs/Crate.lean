/-
  Extracted by `bc-extract` from `borrowck-lend-args.rs` (Charon 0.1.299).
  Source: https://github.com/rust-lang/rust/blob/923c95cdf5ba65cea505aa2ea829f578e1506ed8/tests/ui/borrowck/borrowck-lend-args.rs
  rustc arguments: --edition=2015

  Rust source:

```rust
//@ run-pass
#![allow(dead_code)]


fn borrow(_v: &isize) {}

fn borrow_from_arg_imm_ref(v: Box<isize>) {
    borrow(&*v);
}

fn borrow_from_arg_mut_ref(v: &mut Box<isize>) {
    borrow(&**v);
}

fn borrow_from_arg_copy(v: Box<isize>) {
    borrow(&*v);
}

pub fn main() {
}
```
-/
import BorrowCheck.BC.Syntax.Elab

crate BorrowCheck.Tests.Borrowck.BorrowckLendArgs begin
  -- The panic result of every function.
  enum Result<+T: Forget + Call> has Move if T: Move {
    Ok(T),
    Panic,
  }

  -- The drop glue of a type.
  external fn drop_glue<'static, 'a, T>(x: &'a mut (⊥(T) | T)) -> Result<()> where 'a <= 'static;

  -- The end of the storage of a local (`StorageDead`), initialized or moved out.
  external fn storage_dead<'static, 'a, T>(x: &'a mut (⊥(T) | ⊥(T))) -> () where 'a <= 'static;

  fn borrow<'static, '_s0>(_v_1: &'_s0 isize) -> Result<()> where '_s0 <= 'static {
    let _0: ();
    let _x0: &'_x0 mut &'_s0 isize;
    let _u1: ();

    _0 = ();
    _0 = ();
    _x0 = &mut _v_1;
    _u1 = storage_dead::<'static, '_x0, &'_s0 isize>(move _x0);
    @out = Result::<()>::Ok(move _0);
    return;
  }

  fn borrow_from_arg_imm_ref<'static>(v: Box<isize>) -> Result<()> {
    let _0: ();
    let _2: ();
    let _3: &'_1 isize;
    let _4: &'_2 isize;
    let _r0: Result<()>;
    let _d1: &'_d1 mut Box<isize>;
    let _r2: Result<()>;
    let _x3: &'_x3 mut Box<isize>;
    let _u4: ();
    let _x5: &'_x5 mut Box<isize>;
    let _x6: &'_x6 mut &'_1 isize;
    let _x7: &'_x7 mut &'_2 isize;
    let _x8: &'_x8 mut ();
    let _d9: &'_d9 mut Box<isize>;
    let _r10: Result<()>;
    let _x11: &'_x11 mut Box<isize>;
    let _x12: &'_x12 mut Box<isize>;

    _0 = ();
    _4 = &*v;
    _3 = &*_4;
    _r0 = borrow::<'static, '_4>(move _3);
    match _r0 {
      Result::Ok => {
        _2 = move (_r0 as Result::Ok).0;
      },
      Result::Panic => {
        _d1 = &mut v;
        _r2 = drop_glue::<'static, '_d1, Box<isize>>(move _d1);
        match _r2 {
          Result::Ok => {
          },
          Result::Panic => {
            _x3 = &mut v;
            _u4 = storage_dead::<'static, '_x3, Box<isize>>(move _x3);
            abort;
          },
        }
        _x5 = &mut v;
        _u4 = storage_dead::<'static, '_x5, Box<isize>>(move _x5);
        @out = Result::<()>::Panic;
        return;
      },
    }
    _x6 = &mut _3;
    _u4 = storage_dead::<'static, '_x6, &'_1 isize>(move _x6);
    _x7 = &mut _4;
    _u4 = storage_dead::<'static, '_x7, &'_2 isize>(move _x7);
    _x8 = &mut _2;
    _u4 = storage_dead::<'static, '_x8, ()>(move _x8);
    _0 = ();
    _d9 = &mut v;
    _r10 = drop_glue::<'static, '_d9, Box<isize>>(move _d9);
    match _r10 {
      Result::Ok => {
      },
      Result::Panic => {
        _x11 = &mut v;
        _u4 = storage_dead::<'static, '_x11, Box<isize>>(move _x11);
        @out = Result::<()>::Panic;
        return;
      },
    }
    _x12 = &mut v;
    _u4 = storage_dead::<'static, '_x12, Box<isize>>(move _x12);
    @out = Result::<()>::Ok(move _0);
    return;
  }

  fn borrow_from_arg_mut_ref<'static, '_s0>(v: &'_s0 mut Box<isize>) -> Result<()> where '_s0 <= 'static {
    let _0: ();
    let _2: ();
    let _3: &'_3 isize;
    let _4: &'_4 isize;
    let _r0: Result<()>;
    let _x1: &'_x1 mut &'_s0 mut Box<isize>;
    let _u2: ();
    let _x3: &'_x3 mut &'_3 isize;
    let _x4: &'_x4 mut &'_4 isize;
    let _x5: &'_x5 mut ();
    let _x6: &'_x6 mut &'_s0 mut Box<isize>;

    _0 = ();
    _4 = &*(*v);
    _3 = &*_4;
    _r0 = borrow::<'static, '_6>(move _3);
    match _r0 {
      Result::Ok => {
        _2 = move (_r0 as Result::Ok).0;
      },
      Result::Panic => {
        _x1 = &mut v;
        _u2 = storage_dead::<'static, '_x1, &'_s0 mut Box<isize>>(move _x1);
        @out = Result::<()>::Panic;
        return;
      },
    }
    _x3 = &mut _3;
    _u2 = storage_dead::<'static, '_x3, &'_3 isize>(move _x3);
    _x4 = &mut _4;
    _u2 = storage_dead::<'static, '_x4, &'_4 isize>(move _x4);
    _x5 = &mut _2;
    _u2 = storage_dead::<'static, '_x5, ()>(move _x5);
    _0 = ();
    _x6 = &mut v;
    _u2 = storage_dead::<'static, '_x6, &'_s0 mut Box<isize>>(move _x6);
    @out = Result::<()>::Ok(move _0);
    return;
  }

  fn borrow_from_arg_copy<'static>(v: Box<isize>) -> Result<()> {
    let _0: ();
    let _2: ();
    let _3: &'_1 isize;
    let _4: &'_2 isize;
    let _r0: Result<()>;
    let _d1: &'_d1 mut Box<isize>;
    let _r2: Result<()>;
    let _x3: &'_x3 mut Box<isize>;
    let _u4: ();
    let _x5: &'_x5 mut Box<isize>;
    let _x6: &'_x6 mut &'_1 isize;
    let _x7: &'_x7 mut &'_2 isize;
    let _x8: &'_x8 mut ();
    let _d9: &'_d9 mut Box<isize>;
    let _r10: Result<()>;
    let _x11: &'_x11 mut Box<isize>;
    let _x12: &'_x12 mut Box<isize>;

    _0 = ();
    _4 = &*v;
    _3 = &*_4;
    _r0 = borrow::<'static, '_4>(move _3);
    match _r0 {
      Result::Ok => {
        _2 = move (_r0 as Result::Ok).0;
      },
      Result::Panic => {
        _d1 = &mut v;
        _r2 = drop_glue::<'static, '_d1, Box<isize>>(move _d1);
        match _r2 {
          Result::Ok => {
          },
          Result::Panic => {
            _x3 = &mut v;
            _u4 = storage_dead::<'static, '_x3, Box<isize>>(move _x3);
            abort;
          },
        }
        _x5 = &mut v;
        _u4 = storage_dead::<'static, '_x5, Box<isize>>(move _x5);
        @out = Result::<()>::Panic;
        return;
      },
    }
    _x6 = &mut _3;
    _u4 = storage_dead::<'static, '_x6, &'_1 isize>(move _x6);
    _x7 = &mut _4;
    _u4 = storage_dead::<'static, '_x7, &'_2 isize>(move _x7);
    _x8 = &mut _2;
    _u4 = storage_dead::<'static, '_x8, ()>(move _x8);
    _0 = ();
    _d9 = &mut v;
    _r10 = drop_glue::<'static, '_d9, Box<isize>>(move _d9);
    match _r10 {
      Result::Ok => {
      },
      Result::Panic => {
        _x11 = &mut v;
        _u4 = storage_dead::<'static, '_x11, Box<isize>>(move _x11);
        @out = Result::<()>::Panic;
        return;
      },
    }
    _x12 = &mut v;
    _u4 = storage_dead::<'static, '_x12, Box<isize>>(move _x12);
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
