/-
  Extracted by `bc-extract` from `borrowck-use-mut-borrow-rpass.rs` (Charon 0.1.299).
  Source: https://github.com/rust-lang/rust/blob/923c95cdf5ba65cea505aa2ea829f578e1506ed8/tests/ui/borrowck/borrowck-use-mut-borrow-rpass.rs
  rustc arguments: --edition=2015

  Rust source:

```rust
//@ run-pass

#![allow(dropping_copy_types)]

struct A { a: isize, b: Box<isize> }

fn field_copy_after_field_borrow() {
    let mut x = A { a: 1, b: Box::new(2) };
    let p = &mut x.b;
    drop(x.a);
    **p = 3;
}

fn fu_field_copy_after_field_borrow() {
    let mut x = A { a: 1, b: Box::new(2) };
    let p = &mut x.b;
    let y = A { b: Box::new(3), .. x };
    drop(y);
    **p = 4;
}

fn field_deref_after_field_borrow() {
    let mut x = A { a: 1, b: Box::new(2) };
    let p = &mut x.a;
    drop(*x.b);
    *p = 3;
}

fn field_move_after_field_borrow() {
    let mut x = A { a: 1, b: Box::new(2) };
    let p = &mut x.a;
    drop(x.b);
    *p = 3;
}

fn fu_field_move_after_field_borrow() {
    let mut x = A { a: 1, b: Box::new(2) };
    let p = &mut x.a;
    let y = A { a: 3, .. x };
    drop(y);
    *p = 4;
}

fn main() {
    field_copy_after_field_borrow();
    fu_field_copy_after_field_borrow();
    field_deref_after_field_borrow();
    field_move_after_field_borrow();
    fu_field_move_after_field_borrow();
}
```
-/
import BorrowCheck.BC.Syntax.Elab

crate BorrowCheck.Tests.Borrowck.BorrowckUseMutBorrowRpass begin
  -- The panic result of every function.
  enum Result<+T: Forget + Call> has Move if T: Move {
    Ok(T),
    Panic,
  }

  -- The drop glue of a type.
  external fn drop_glue<'static, 'a, T>(x: &'a mut (⊥(T) | T)) -> Result<()> where 'a <= 'static;

  -- The end of the storage of a local (`StorageDead`), initialized or moved out.
  external fn storage_dead<'static, 'a, T>(x: &'a mut (⊥(T) | ⊥(T))) -> () where 'a <= 'static;

  struct A has Move { a: isize, b: Box<isize> }

  fn field_copy_after_field_borrow<'static>() -> Result<()> {
    let _0: ();
    let x: A;
    let _2: Box<isize>;
    let p: &'_1 mut Box<isize>;
    let _4: ();
    let _5: isize;
    let _x0: &'_x0 mut Box<isize>;
    let _u1: ();
    let _r2: Result<()>;
    let _d3: &'_d3 mut Box<isize>;
    let _r4: Result<()>;
    let _x5: &'_x5 mut isize;
    let _x6: &'_x6 mut ();
    let _x7: &'_x7 mut &'_1 mut Box<isize>;
    let _d8: &'_d8 mut Box<isize>;
    let _r9: Result<()>;
    let _x10: &'_x10 mut A;

    _0 = ();
    _2 = Box::new(2isize);
    x = A(1isize, move _2);
    _x0 = &mut _2;
    _u1 = storage_dead::<'static, '_x0, Box<isize>>(move _x0);
    p = &mut (x as A).1;
    _5 = copy (x as A).0;
    _r2 = drop::<'static, isize>(move _5);
    match _r2 {
      Result::Ok => {
        _4 = move (_r2 as Result::Ok).0;
      },
      Result::Panic => {
        _d3 = &mut (x as A).1;
        _r4 = drop_glue::<'static, '_d3, Box<isize>>(move _d3);
        match _r4 {
          Result::Ok => {
          },
          Result::Panic => {
            abort;
          },
        }
        @out = Result::<()>::Panic;
        return;
      },
    }
    _x5 = &mut _5;
    _u1 = storage_dead::<'static, '_x5, isize>(move _x5);
    _x6 = &mut _4;
    _u1 = storage_dead::<'static, '_x6, ()>(move _x6);
    *(*p) = 3isize;
    _0 = ();
    _x7 = &mut p;
    _u1 = storage_dead::<'static, '_x7, &'_1 mut Box<isize>>(move _x7);
    _d8 = &mut (x as A).1;
    _r9 = drop_glue::<'static, '_d8, Box<isize>>(move _d8);
    match _r9 {
      Result::Ok => {
      },
      Result::Panic => {
        @out = Result::<()>::Panic;
        return;
      },
    }
    _x10 = &mut x;
    _u1 = storage_dead::<'static, '_x10, A>(move _x10);
    @out = Result::<()>::Ok(move _0);
    return;
  }

  fn fu_field_copy_after_field_borrow<'static>() -> Result<()> {
    let _0: ();
    let x: A;
    let _2: Box<isize>;
    let p: &'_1 mut Box<isize>;
    let y: A;
    let _5: Box<isize>;
    let _6: ();
    let _7: A;
    let _x0: &'_x0 mut Box<isize>;
    let _u1: ();
    let _x2: &'_x2 mut Box<isize>;
    let _r3: Result<()>;
    let _d4: &'_d4 mut Box<isize>;
    let _r5: Result<()>;
    let _x6: &'_x6 mut A;
    let _x7: &'_x7 mut ();
    let _x8: &'_x8 mut A;
    let _x9: &'_x9 mut &'_1 mut Box<isize>;
    let _d10: &'_d10 mut Box<isize>;
    let _r11: Result<()>;
    let _x12: &'_x12 mut A;

    _0 = ();
    _2 = Box::new(2isize);
    x = A(1isize, move _2);
    _x0 = &mut _2;
    _u1 = storage_dead::<'static, '_x0, Box<isize>>(move _x0);
    p = &mut (x as A).1;
    _5 = Box::new(3isize);
    y = A(copy (x as A).0, move _5);
    _x2 = &mut _5;
    _u1 = storage_dead::<'static, '_x2, Box<isize>>(move _x2);
    _7 = move y;
    _r3 = drop::<'static, A>(move _7);
    match _r3 {
      Result::Ok => {
        _6 = move (_r3 as Result::Ok).0;
      },
      Result::Panic => {
        _d4 = &mut (x as A).1;
        _r5 = drop_glue::<'static, '_d4, Box<isize>>(move _d4);
        match _r5 {
          Result::Ok => {
          },
          Result::Panic => {
            abort;
          },
        }
        @out = Result::<()>::Panic;
        return;
      },
    }
    _x6 = &mut _7;
    _u1 = storage_dead::<'static, '_x6, A>(move _x6);
    _x7 = &mut _6;
    _u1 = storage_dead::<'static, '_x7, ()>(move _x7);
    *(*p) = 4isize;
    _0 = ();
    _x8 = &mut y;
    _u1 = storage_dead::<'static, '_x8, A>(move _x8);
    _x9 = &mut p;
    _u1 = storage_dead::<'static, '_x9, &'_1 mut Box<isize>>(move _x9);
    _d10 = &mut (x as A).1;
    _r11 = drop_glue::<'static, '_d10, Box<isize>>(move _d10);
    match _r11 {
      Result::Ok => {
      },
      Result::Panic => {
        @out = Result::<()>::Panic;
        return;
      },
    }
    _x12 = &mut x;
    _u1 = storage_dead::<'static, '_x12, A>(move _x12);
    @out = Result::<()>::Ok(move _0);
    return;
  }

  fn field_deref_after_field_borrow<'static>() -> Result<()> {
    let _0: ();
    let x: A;
    let _2: Box<isize>;
    let p: &'_1 mut isize;
    let _4: ();
    let _5: isize;
    let _x0: &'_x0 mut Box<isize>;
    let _u1: ();
    let _r2: Result<()>;
    let _d3: &'_d3 mut Box<isize>;
    let _r4: Result<()>;
    let _x5: &'_x5 mut isize;
    let _x6: &'_x6 mut ();
    let _x7: &'_x7 mut &'_1 mut isize;
    let _d8: &'_d8 mut Box<isize>;
    let _r9: Result<()>;
    let _x10: &'_x10 mut A;

    _0 = ();
    _2 = Box::new(2isize);
    x = A(1isize, move _2);
    _x0 = &mut _2;
    _u1 = storage_dead::<'static, '_x0, Box<isize>>(move _x0);
    p = &mut (x as A).0;
    _5 = copy *(x as A).1;
    _r2 = drop::<'static, isize>(move _5);
    match _r2 {
      Result::Ok => {
        _4 = move (_r2 as Result::Ok).0;
      },
      Result::Panic => {
        _d3 = &mut (x as A).1;
        _r4 = drop_glue::<'static, '_d3, Box<isize>>(move _d3);
        match _r4 {
          Result::Ok => {
          },
          Result::Panic => {
            abort;
          },
        }
        @out = Result::<()>::Panic;
        return;
      },
    }
    _x5 = &mut _5;
    _u1 = storage_dead::<'static, '_x5, isize>(move _x5);
    _x6 = &mut _4;
    _u1 = storage_dead::<'static, '_x6, ()>(move _x6);
    *p = 3isize;
    _0 = ();
    _x7 = &mut p;
    _u1 = storage_dead::<'static, '_x7, &'_1 mut isize>(move _x7);
    _d8 = &mut (x as A).1;
    _r9 = drop_glue::<'static, '_d8, Box<isize>>(move _d8);
    match _r9 {
      Result::Ok => {
      },
      Result::Panic => {
        @out = Result::<()>::Panic;
        return;
      },
    }
    _x10 = &mut x;
    _u1 = storage_dead::<'static, '_x10, A>(move _x10);
    @out = Result::<()>::Ok(move _0);
    return;
  }

  fn field_move_after_field_borrow<'static>() -> Result<()> {
    let _0: ();
    let x: A;
    let _2: Box<isize>;
    let p: &'_1 mut isize;
    let _4: ();
    let _5: Box<isize>;
    let _x0: &'_x0 mut Box<isize>;
    let _u1: ();
    let _r2: Result<()>;
    let _x3: &'_x3 mut Box<isize>;
    let _x4: &'_x4 mut ();
    let _x5: &'_x5 mut &'_1 mut isize;
    let _x6: &'_x6 mut A;

    _0 = ();
    _2 = Box::new(2isize);
    x = A(1isize, move _2);
    _x0 = &mut _2;
    _u1 = storage_dead::<'static, '_x0, Box<isize>>(move _x0);
    p = &mut (x as A).0;
    _5 = move (x as A).1;
    _r2 = drop::<'static, Box<isize>>(move _5);
    match _r2 {
      Result::Ok => {
        _4 = move (_r2 as Result::Ok).0;
      },
      Result::Panic => {
        @out = Result::<()>::Panic;
        return;
      },
    }
    _x3 = &mut _5;
    _u1 = storage_dead::<'static, '_x3, Box<isize>>(move _x3);
    _x4 = &mut _4;
    _u1 = storage_dead::<'static, '_x4, ()>(move _x4);
    *p = 3isize;
    _0 = ();
    _x5 = &mut p;
    _u1 = storage_dead::<'static, '_x5, &'_1 mut isize>(move _x5);
    _x6 = &mut x;
    _u1 = storage_dead::<'static, '_x6, A>(move _x6);
    @out = Result::<()>::Ok(move _0);
    return;
  }

  fn fu_field_move_after_field_borrow<'static>() -> Result<()> {
    let _0: ();
    let x: A;
    let _2: Box<isize>;
    let p: &'_1 mut isize;
    let y: A;
    let _5: ();
    let _6: A;
    let _x0: &'_x0 mut Box<isize>;
    let _u1: ();
    let _r2: Result<()>;
    let _x3: &'_x3 mut A;
    let _x4: &'_x4 mut ();
    let _x5: &'_x5 mut A;
    let _x6: &'_x6 mut &'_1 mut isize;
    let _x7: &'_x7 mut A;

    _0 = ();
    _2 = Box::new(2isize);
    x = A(1isize, move _2);
    _x0 = &mut _2;
    _u1 = storage_dead::<'static, '_x0, Box<isize>>(move _x0);
    p = &mut (x as A).0;
    y = A(3isize, move (x as A).1);
    _6 = move y;
    _r2 = drop::<'static, A>(move _6);
    match _r2 {
      Result::Ok => {
        _5 = move (_r2 as Result::Ok).0;
      },
      Result::Panic => {
        @out = Result::<()>::Panic;
        return;
      },
    }
    _x3 = &mut _6;
    _u1 = storage_dead::<'static, '_x3, A>(move _x3);
    _x4 = &mut _5;
    _u1 = storage_dead::<'static, '_x4, ()>(move _x4);
    *p = 4isize;
    _0 = ();
    _x5 = &mut y;
    _u1 = storage_dead::<'static, '_x5, A>(move _x5);
    _x6 = &mut p;
    _u1 = storage_dead::<'static, '_x6, &'_1 mut isize>(move _x6);
    _x7 = &mut x;
    _u1 = storage_dead::<'static, '_x7, A>(move _x7);
    @out = Result::<()>::Ok(move _0);
    return;
  }

  fn main<'static>() -> Result<()> {
    let _0: ();
    let _1: ();
    let _2: ();
    let _3: ();
    let _4: ();
    let _5: ();
    let _r0: Result<()>;
    let _x1: &'_x1 mut ();
    let _u2: ();
    let _r3: Result<()>;
    let _x4: &'_x4 mut ();
    let _r5: Result<()>;
    let _x6: &'_x6 mut ();
    let _r7: Result<()>;
    let _x8: &'_x8 mut ();
    let _r9: Result<()>;
    let _x10: &'_x10 mut ();

    _0 = ();
    _r0 = field_copy_after_field_borrow::<'static>();
    match _r0 {
      Result::Ok => {
        _1 = move (_r0 as Result::Ok).0;
      },
      Result::Panic => {
        @out = Result::<()>::Panic;
        return;
      },
    }
    _x1 = &mut _1;
    _u2 = storage_dead::<'static, '_x1, ()>(move _x1);
    _r3 = fu_field_copy_after_field_borrow::<'static>();
    match _r3 {
      Result::Ok => {
        _2 = move (_r3 as Result::Ok).0;
      },
      Result::Panic => {
        @out = Result::<()>::Panic;
        return;
      },
    }
    _x4 = &mut _2;
    _u2 = storage_dead::<'static, '_x4, ()>(move _x4);
    _r5 = field_deref_after_field_borrow::<'static>();
    match _r5 {
      Result::Ok => {
        _3 = move (_r5 as Result::Ok).0;
      },
      Result::Panic => {
        @out = Result::<()>::Panic;
        return;
      },
    }
    _x6 = &mut _3;
    _u2 = storage_dead::<'static, '_x6, ()>(move _x6);
    _r7 = field_move_after_field_borrow::<'static>();
    match _r7 {
      Result::Ok => {
        _4 = move (_r7 as Result::Ok).0;
      },
      Result::Panic => {
        @out = Result::<()>::Panic;
        return;
      },
    }
    _x8 = &mut _4;
    _u2 = storage_dead::<'static, '_x8, ()>(move _x8);
    _r9 = fu_field_move_after_field_borrow::<'static>();
    match _r9 {
      Result::Ok => {
        _5 = move (_r9 as Result::Ok).0;
      },
      Result::Panic => {
        @out = Result::<()>::Panic;
        return;
      },
    }
    _x10 = &mut _5;
    _u2 = storage_dead::<'static, '_x10, ()>(move _x10);
    _0 = ();
    @out = Result::<()>::Ok(move _0);
    return;
  }

  external fn drop<'static, T: Move + Forget>(x0: T) -> Result<()>;

  -- Not extracted (Charon's drop glue, replaced by `drop_glue`): borrowck_use_mut_borrow_rpass::A::{impl}::{DropGlue}
end
