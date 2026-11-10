/-
  Extracted by `bc-extract` from `borrowck-field-sensitivity-rpass.rs` (Charon 0.1.299).
  Source: https://github.com/rust-lang/rust/blob/923c95cdf5ba65cea505aa2ea829f578e1506ed8/tests/ui/borrowck/borrowck-field-sensitivity-rpass.rs
  rustc arguments: --edition=2015

  Rust source:

```rust
//@ run-pass
#![allow(unused_mut)]
#![allow(unused_variables)]
#![allow(dropping_copy_types)]

struct A { a: isize, b: Box<isize> }
struct B { a: Box<isize>, b: Box<isize> }

fn move_after_copy() {
    let x = A { a: 1, b: Box::new(2) };
    drop(x.a);
    drop(x.b);
}

fn move_after_fu_copy() {
    let x = A { a: 1, b: Box::new(2) };
    let _y = A { b: Box::new(3), .. x };
    drop(x.b);
}

fn fu_move_after_copy() {
    let x = A { a: 1, b: Box::new(2) };
    drop(x.a);
    let _y = A { a: 3, .. x };
}

fn fu_move_after_fu_copy() {
    let x = A { a: 1, b: Box::new(2) };
    let _y = A { b: Box::new(3), .. x };
    let _z = A { a: 4, .. x };
}

fn copy_after_move() {
    let x = A { a: 1, b: Box::new(2) };
    drop(x.b);
    drop(x.a);
}

fn copy_after_fu_move() {
    let x = A { a: 1, b: Box::new(2) };
    let y = A { a: 3, .. x };
    drop(x.a);
}

fn fu_copy_after_move() {
    let x = A { a: 1, b: Box::new(2) };
    drop(x.b);
    let _y = A { b: Box::new(3), .. x };
}

fn fu_copy_after_fu_move() {
    let x = A { a: 1, b: Box::new(2) };
    let _y = A { a: 3, .. x };
    let _z = A { b: Box::new(3), .. x };
}

fn borrow_after_move() {
    let x = A { a: 1, b: Box::new(2) };
    drop(x.b);
    let p = &x.a;
    drop(*p);
}

fn borrow_after_fu_move() {
    let x = A { a: 1, b: Box::new(2) };
    let _y = A { a: 3, .. x };
    let p = &x.a;
    drop(*p);
}

fn move_after_borrow() {
    let x = A { a: 1, b: Box::new(2) };
    let p = &x.a;
    drop(x.b);
    drop(*p);
}

fn fu_move_after_borrow() {
    let x = A { a: 1, b: Box::new(2) };
    let p = &x.a;
    let _y = A { a: 3, .. x };
    drop(*p);
}

fn mut_borrow_after_mut_borrow() {
    let mut x = A { a: 1, b: Box::new(2) };
    let p = &mut x.a;
    let q = &mut x.b;
    drop(*p);
    drop(**q);
}

fn move_after_move() {
    let x = B { a: Box::new(1), b: Box::new(2) };
    drop(x.a);
    drop(x.b);
}

fn move_after_fu_move() {
    let x = B { a: Box::new(1), b: Box::new(2) };
    let y = B { a: Box::new(3), .. x };
    drop(x.a);
}

fn fu_move_after_move() {
    let x = B { a: Box::new(1), b: Box::new(2) };
    drop(x.a);
    let z = B { a: Box::new(3), .. x };
    drop(z.b);
}

fn fu_move_after_fu_move() {
    let x = B { a: Box::new(1), b: Box::new(2) };
    let _y = B { b: Box::new(3), .. x };
    let _z = B { a: Box::new(4), .. x };
}

fn copy_after_assign_after_move() {
    let mut x = A { a: 1, b: Box::new(2) };
    drop(x.b);
    x = A { a: 3, b: Box::new(4) };
    drop(*x.b);
}

fn copy_after_assign_after_fu_move() {
    let mut x = A { a: 1, b: Box::new(2) };
    let _y = A { a: 3, .. x };
    x = A { a: 3, b: Box::new(4) };
    drop(*x.b);
}

fn copy_after_field_assign_after_move() {
    let mut x = A { a: 1, b: Box::new(2) };
    drop(x.b);
    x.b = Box::new(3);
    drop(*x.b);
}

fn copy_after_field_assign_after_fu_move() {
    let mut x = A { a: 1, b: Box::new(2) };
    let _y = A { a: 3, .. x };
    x.b = Box::new(3);
    drop(*x.b);
}

fn borrow_after_assign_after_move() {
    let mut x = A { a: 1, b: Box::new(2) };
    drop(x.b);
    x = A { a: 3, b: Box::new(4) };
    let p = &x.b;
    drop(**p);
}

fn borrow_after_assign_after_fu_move() {
    let mut x = A { a: 1, b: Box::new(2) };
    let _y = A { a: 3, .. x };
    x = A { a: 3, b: Box::new(4) };
    let p = &x.b;
    drop(**p);
}

fn borrow_after_field_assign_after_move() {
    let mut x = A { a: 1, b: Box::new(2) };
    drop(x.b);
    x.b = Box::new(3);
    let p = &x.b;
    drop(**p);
}

fn borrow_after_field_assign_after_fu_move() {
    let mut x = A { a: 1, b: Box::new(2) };
    let _y = A { a: 3, .. x };
    x.b = Box::new(3);
    let p = &x.b;
    drop(**p);
}

fn move_after_assign_after_move() {
    let mut x = A { a: 1, b: Box::new(2) };
    let _y = x.b;
    x = A { a: 3, b: Box::new(4) };
    drop(x.b);
}

fn move_after_assign_after_fu_move() {
    let mut x = A { a: 1, b: Box::new(2) };
    let _y = A { a: 3, .. x };
    x = A { a: 3, b: Box::new(4) };
    drop(x.b);
}

fn move_after_field_assign_after_move() {
    let mut x = A { a: 1, b: Box::new(2) };
    drop(x.b);
    x.b = Box::new(3);
    drop(x.b);
}

fn move_after_field_assign_after_fu_move() {
    let mut x = A { a: 1, b: Box::new(2) };
    let _y = A { a: 3, .. x };
    x.b = Box::new(3);
    drop(x.b);
}

fn copy_after_assign_after_uninit() {
    let mut x: A;
    x = A { a: 1, b: Box::new(2) };
    drop(x.a);
}

fn borrow_after_assign_after_uninit() {
    let mut x: A;
    x = A { a: 1, b: Box::new(2) };
    let p = &x.a;
    drop(*p);
}

fn move_after_assign_after_uninit() {
    let mut x: A;
    x = A { a: 1, b: Box::new(2) };
    drop(x.b);
}

fn main() {
    move_after_copy();
    move_after_fu_copy();
    fu_move_after_copy();
    fu_move_after_fu_copy();
    copy_after_move();
    copy_after_fu_move();
    fu_copy_after_move();
    fu_copy_after_fu_move();

    borrow_after_move();
    borrow_after_fu_move();
    move_after_borrow();
    fu_move_after_borrow();
    mut_borrow_after_mut_borrow();

    move_after_move();
    move_after_fu_move();
    fu_move_after_move();
    fu_move_after_fu_move();

    copy_after_assign_after_move();
    copy_after_assign_after_fu_move();
    copy_after_field_assign_after_move();
    copy_after_field_assign_after_fu_move();

    borrow_after_assign_after_move();
    borrow_after_assign_after_fu_move();
    borrow_after_field_assign_after_move();
    borrow_after_field_assign_after_fu_move();

    move_after_assign_after_move();
    move_after_assign_after_fu_move();
    move_after_field_assign_after_move();
    move_after_field_assign_after_fu_move();

    copy_after_assign_after_uninit();
    borrow_after_assign_after_uninit();
    move_after_assign_after_uninit();
}
```
-/
import BorrowCheck.BC.Syntax.Elab

crate BorrowCheck.Tests.Borrowck.BorrowckFieldSensitivityRpass begin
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

  struct B has Move { a: Box<isize>, b: Box<isize> }

  fn move_after_copy<'static>() -> Result<()> {
    let _0: ();
    let x: A;
    let _2: Box<isize>;
    let _3: ();
    let _4: isize;
    let _5: ();
    let _6: Box<isize>;
    let _7: bool;
    let _x0: &'_x0 mut Box<isize>;
    let _u1: ();
    let _r2: Result<()>;
    let _c3: bool;
    let _x4: &'_x4 mut bool;
    let _d5: &'_d5 mut Box<isize>;
    let _r6: Result<()>;
    let _x7: &'_x7 mut bool;
    let _x8: &'_x8 mut bool;
    let _x9: &'_x9 mut isize;
    let _x10: &'_x10 mut ();
    let _r11: Result<()>;
    let _c12: bool;
    let _x13: &'_x13 mut bool;
    let _d14: &'_d14 mut Box<isize>;
    let _r15: Result<()>;
    let _x16: &'_x16 mut bool;
    let _x17: &'_x17 mut bool;
    let _x18: &'_x18 mut Box<isize>;
    let _x19: &'_x19 mut ();
    let _x20: &'_x20 mut A;
    let _x21: &'_x21 mut bool;

    _0 = ();
    _7 = false;
    _2 = Box::new(2isize);
    _7 = true;
    x = A(1isize, move _2);
    _x0 = &mut _2;
    _u1 = storage_dead::<'static, '_x0, Box<isize>>(move _x0);
    _4 = copy (x as A).0;
    _r2 = drop::<'static, isize>(move _4);
    match _r2 {
      Result::Ok => {
        _3 = move (_r2 as Result::Ok).0;
      },
      Result::Panic => {
        _c3 = copy _7;
        if _c3 {
        } else {
          _x4 = &mut _7;
          _u1 = storage_dead::<'static, '_x4, bool>(move _x4);
          @out = Result::<()>::Panic;
          return;
        }
        _d5 = &mut (x as A).1;
        _r6 = drop_glue::<'static, '_d5, Box<isize>>(move _d5);
        match _r6 {
          Result::Ok => {
          },
          Result::Panic => {
            _x7 = &mut _7;
            _u1 = storage_dead::<'static, '_x7, bool>(move _x7);
            abort;
          },
        }
        _x8 = &mut _7;
        _u1 = storage_dead::<'static, '_x8, bool>(move _x8);
        @out = Result::<()>::Panic;
        return;
      },
    }
    _x9 = &mut _4;
    _u1 = storage_dead::<'static, '_x9, isize>(move _x9);
    _x10 = &mut _3;
    _u1 = storage_dead::<'static, '_x10, ()>(move _x10);
    _7 = false;
    _6 = move (x as A).1;
    _r11 = drop::<'static, Box<isize>>(move _6);
    match _r11 {
      Result::Ok => {
        _5 = move (_r11 as Result::Ok).0;
      },
      Result::Panic => {
        _c12 = copy _7;
        if _c12 {
        } else {
          _x13 = &mut _7;
          _u1 = storage_dead::<'static, '_x13, bool>(move _x13);
          @out = Result::<()>::Panic;
          return;
        }
        _d14 = &mut (x as A).1;
        _r15 = drop_glue::<'static, '_d14, Box<isize>>(move _d14);
        match _r15 {
          Result::Ok => {
          },
          Result::Panic => {
            _x16 = &mut _7;
            _u1 = storage_dead::<'static, '_x16, bool>(move _x16);
            abort;
          },
        }
        _x17 = &mut _7;
        _u1 = storage_dead::<'static, '_x17, bool>(move _x17);
        @out = Result::<()>::Panic;
        return;
      },
    }
    _x18 = &mut _6;
    _u1 = storage_dead::<'static, '_x18, Box<isize>>(move _x18);
    _x19 = &mut _5;
    _u1 = storage_dead::<'static, '_x19, ()>(move _x19);
    _0 = ();
    _7 = false;
    _x20 = &mut x;
    _u1 = storage_dead::<'static, '_x20, A>(move _x20);
    _x21 = &mut _7;
    _u1 = storage_dead::<'static, '_x21, bool>(move _x21);
    @out = Result::<()>::Ok(move _0);
    return;
  }

  fn move_after_fu_copy<'static>() -> Result<()> {
    let _0: ();
    let x: A;
    let _2: Box<isize>;
    let _y_3: A;
    let _4: Box<isize>;
    let _5: ();
    let _6: Box<isize>;
    let _7: bool;
    let _x0: &'_x0 mut Box<isize>;
    let _u1: ();
    let _x2: &'_x2 mut Box<isize>;
    let _r3: Result<()>;
    let _d4: &'_d4 mut Box<isize>;
    let _r5: Result<()>;
    let _x6: &'_x6 mut bool;
    let _c7: bool;
    let _x8: &'_x8 mut bool;
    let _d9: &'_d9 mut Box<isize>;
    let _r10: Result<()>;
    let _x11: &'_x11 mut bool;
    let _x12: &'_x12 mut bool;
    let _x13: &'_x13 mut Box<isize>;
    let _x14: &'_x14 mut ();
    let _d15: &'_d15 mut Box<isize>;
    let _r16: Result<()>;
    let _c17: bool;
    let _x18: &'_x18 mut bool;
    let _d19: &'_d19 mut Box<isize>;
    let _r20: Result<()>;
    let _x21: &'_x21 mut bool;
    let _x22: &'_x22 mut bool;
    let _x23: &'_x23 mut A;
    let _x24: &'_x24 mut A;
    let _x25: &'_x25 mut bool;

    _0 = ();
    _7 = false;
    _2 = Box::new(2isize);
    _7 = true;
    x = A(1isize, move _2);
    _x0 = &mut _2;
    _u1 = storage_dead::<'static, '_x0, Box<isize>>(move _x0);
    _4 = Box::new(3isize);
    _y_3 = A(copy (x as A).0, move _4);
    _x2 = &mut _4;
    _u1 = storage_dead::<'static, '_x2, Box<isize>>(move _x2);
    _7 = false;
    _6 = move (x as A).1;
    _r3 = drop::<'static, Box<isize>>(move _6);
    match _r3 {
      Result::Ok => {
        _5 = move (_r3 as Result::Ok).0;
      },
      Result::Panic => {
        _d4 = &mut (_y_3 as A).1;
        _r5 = drop_glue::<'static, '_d4, Box<isize>>(move _d4);
        match _r5 {
          Result::Ok => {
          },
          Result::Panic => {
            _x6 = &mut _7;
            _u1 = storage_dead::<'static, '_x6, bool>(move _x6);
            abort;
          },
        }
        _c7 = copy _7;
        if _c7 {
        } else {
          _x8 = &mut _7;
          _u1 = storage_dead::<'static, '_x8, bool>(move _x8);
          @out = Result::<()>::Panic;
          return;
        }
        _d9 = &mut (x as A).1;
        _r10 = drop_glue::<'static, '_d9, Box<isize>>(move _d9);
        match _r10 {
          Result::Ok => {
          },
          Result::Panic => {
            _x11 = &mut _7;
            _u1 = storage_dead::<'static, '_x11, bool>(move _x11);
            abort;
          },
        }
        _x12 = &mut _7;
        _u1 = storage_dead::<'static, '_x12, bool>(move _x12);
        @out = Result::<()>::Panic;
        return;
      },
    }
    _x13 = &mut _6;
    _u1 = storage_dead::<'static, '_x13, Box<isize>>(move _x13);
    _x14 = &mut _5;
    _u1 = storage_dead::<'static, '_x14, ()>(move _x14);
    _0 = ();
    _d15 = &mut (_y_3 as A).1;
    _r16 = drop_glue::<'static, '_d15, Box<isize>>(move _d15);
    match _r16 {
      Result::Ok => {
      },
      Result::Panic => {
        _c17 = copy _7;
        if _c17 {
        } else {
          _x18 = &mut _7;
          _u1 = storage_dead::<'static, '_x18, bool>(move _x18);
          @out = Result::<()>::Panic;
          return;
        }
        _d19 = &mut (x as A).1;
        _r20 = drop_glue::<'static, '_d19, Box<isize>>(move _d19);
        match _r20 {
          Result::Ok => {
          },
          Result::Panic => {
            _x21 = &mut _7;
            _u1 = storage_dead::<'static, '_x21, bool>(move _x21);
            abort;
          },
        }
        _x22 = &mut _7;
        _u1 = storage_dead::<'static, '_x22, bool>(move _x22);
        @out = Result::<()>::Panic;
        return;
      },
    }
    _x23 = &mut _y_3;
    _u1 = storage_dead::<'static, '_x23, A>(move _x23);
    _7 = false;
    _x24 = &mut x;
    _u1 = storage_dead::<'static, '_x24, A>(move _x24);
    _x25 = &mut _7;
    _u1 = storage_dead::<'static, '_x25, bool>(move _x25);
    @out = Result::<()>::Ok(move _0);
    return;
  }

  fn fu_move_after_copy<'static>() -> Result<()> {
    let _0: ();
    let x: A;
    let _2: Box<isize>;
    let _3: ();
    let _4: isize;
    let _y_5: A;
    let _6: bool;
    let _x0: &'_x0 mut Box<isize>;
    let _u1: ();
    let _r2: Result<()>;
    let _c3: bool;
    let _x4: &'_x4 mut bool;
    let _d5: &'_d5 mut Box<isize>;
    let _r6: Result<()>;
    let _x7: &'_x7 mut bool;
    let _x8: &'_x8 mut bool;
    let _x9: &'_x9 mut isize;
    let _x10: &'_x10 mut ();
    let _d11: &'_d11 mut Box<isize>;
    let _r12: Result<()>;
    let _c13: bool;
    let _x14: &'_x14 mut bool;
    let _d15: &'_d15 mut Box<isize>;
    let _r16: Result<()>;
    let _x17: &'_x17 mut bool;
    let _x18: &'_x18 mut bool;
    let _x19: &'_x19 mut A;
    let _x20: &'_x20 mut A;
    let _x21: &'_x21 mut bool;

    _0 = ();
    _6 = false;
    _2 = Box::new(2isize);
    _6 = true;
    x = A(1isize, move _2);
    _x0 = &mut _2;
    _u1 = storage_dead::<'static, '_x0, Box<isize>>(move _x0);
    _4 = copy (x as A).0;
    _r2 = drop::<'static, isize>(move _4);
    match _r2 {
      Result::Ok => {
        _3 = move (_r2 as Result::Ok).0;
      },
      Result::Panic => {
        _c3 = copy _6;
        if _c3 {
        } else {
          _x4 = &mut _6;
          _u1 = storage_dead::<'static, '_x4, bool>(move _x4);
          @out = Result::<()>::Panic;
          return;
        }
        _d5 = &mut (x as A).1;
        _r6 = drop_glue::<'static, '_d5, Box<isize>>(move _d5);
        match _r6 {
          Result::Ok => {
          },
          Result::Panic => {
            _x7 = &mut _6;
            _u1 = storage_dead::<'static, '_x7, bool>(move _x7);
            abort;
          },
        }
        _x8 = &mut _6;
        _u1 = storage_dead::<'static, '_x8, bool>(move _x8);
        @out = Result::<()>::Panic;
        return;
      },
    }
    _x9 = &mut _4;
    _u1 = storage_dead::<'static, '_x9, isize>(move _x9);
    _x10 = &mut _3;
    _u1 = storage_dead::<'static, '_x10, ()>(move _x10);
    _6 = false;
    _y_5 = A(3isize, move (x as A).1);
    _0 = ();
    _d11 = &mut (_y_5 as A).1;
    _r12 = drop_glue::<'static, '_d11, Box<isize>>(move _d11);
    match _r12 {
      Result::Ok => {
      },
      Result::Panic => {
        _c13 = copy _6;
        if _c13 {
        } else {
          _x14 = &mut _6;
          _u1 = storage_dead::<'static, '_x14, bool>(move _x14);
          @out = Result::<()>::Panic;
          return;
        }
        _d15 = &mut (x as A).1;
        _r16 = drop_glue::<'static, '_d15, Box<isize>>(move _d15);
        match _r16 {
          Result::Ok => {
          },
          Result::Panic => {
            _x17 = &mut _6;
            _u1 = storage_dead::<'static, '_x17, bool>(move _x17);
            abort;
          },
        }
        _x18 = &mut _6;
        _u1 = storage_dead::<'static, '_x18, bool>(move _x18);
        @out = Result::<()>::Panic;
        return;
      },
    }
    _x19 = &mut _y_5;
    _u1 = storage_dead::<'static, '_x19, A>(move _x19);
    _6 = false;
    _x20 = &mut x;
    _u1 = storage_dead::<'static, '_x20, A>(move _x20);
    _x21 = &mut _6;
    _u1 = storage_dead::<'static, '_x21, bool>(move _x21);
    @out = Result::<()>::Ok(move _0);
    return;
  }

  fn fu_move_after_fu_copy<'static>() -> Result<()> {
    let _0: ();
    let x: A;
    let _2: Box<isize>;
    let _y_3: A;
    let _4: Box<isize>;
    let _z_5: A;
    let _6: bool;
    let _x0: &'_x0 mut Box<isize>;
    let _u1: ();
    let _x2: &'_x2 mut Box<isize>;
    let _d3: &'_d3 mut Box<isize>;
    let _r4: Result<()>;
    let _d5: &'_d5 mut Box<isize>;
    let _r6: Result<()>;
    let _x7: &'_x7 mut bool;
    let _c8: bool;
    let _x9: &'_x9 mut bool;
    let _d10: &'_d10 mut Box<isize>;
    let _r11: Result<()>;
    let _x12: &'_x12 mut bool;
    let _x13: &'_x13 mut bool;
    let _x14: &'_x14 mut A;
    let _d15: &'_d15 mut Box<isize>;
    let _r16: Result<()>;
    let _c17: bool;
    let _x18: &'_x18 mut bool;
    let _d19: &'_d19 mut Box<isize>;
    let _r20: Result<()>;
    let _x21: &'_x21 mut bool;
    let _x22: &'_x22 mut bool;
    let _x23: &'_x23 mut A;
    let _x24: &'_x24 mut A;
    let _x25: &'_x25 mut bool;

    _0 = ();
    _6 = false;
    _2 = Box::new(2isize);
    _6 = true;
    x = A(1isize, move _2);
    _x0 = &mut _2;
    _u1 = storage_dead::<'static, '_x0, Box<isize>>(move _x0);
    _4 = Box::new(3isize);
    _y_3 = A(copy (x as A).0, move _4);
    _x2 = &mut _4;
    _u1 = storage_dead::<'static, '_x2, Box<isize>>(move _x2);
    _6 = false;
    _z_5 = A(4isize, move (x as A).1);
    _0 = ();
    _d3 = &mut (_z_5 as A).1;
    _r4 = drop_glue::<'static, '_d3, Box<isize>>(move _d3);
    match _r4 {
      Result::Ok => {
      },
      Result::Panic => {
        _d5 = &mut (_y_3 as A).1;
        _r6 = drop_glue::<'static, '_d5, Box<isize>>(move _d5);
        match _r6 {
          Result::Ok => {
          },
          Result::Panic => {
            _x7 = &mut _6;
            _u1 = storage_dead::<'static, '_x7, bool>(move _x7);
            abort;
          },
        }
        _c8 = copy _6;
        if _c8 {
        } else {
          _x9 = &mut _6;
          _u1 = storage_dead::<'static, '_x9, bool>(move _x9);
          @out = Result::<()>::Panic;
          return;
        }
        _d10 = &mut (x as A).1;
        _r11 = drop_glue::<'static, '_d10, Box<isize>>(move _d10);
        match _r11 {
          Result::Ok => {
          },
          Result::Panic => {
            _x12 = &mut _6;
            _u1 = storage_dead::<'static, '_x12, bool>(move _x12);
            abort;
          },
        }
        _x13 = &mut _6;
        _u1 = storage_dead::<'static, '_x13, bool>(move _x13);
        @out = Result::<()>::Panic;
        return;
      },
    }
    _x14 = &mut _z_5;
    _u1 = storage_dead::<'static, '_x14, A>(move _x14);
    _d15 = &mut (_y_3 as A).1;
    _r16 = drop_glue::<'static, '_d15, Box<isize>>(move _d15);
    match _r16 {
      Result::Ok => {
      },
      Result::Panic => {
        _c17 = copy _6;
        if _c17 {
        } else {
          _x18 = &mut _6;
          _u1 = storage_dead::<'static, '_x18, bool>(move _x18);
          @out = Result::<()>::Panic;
          return;
        }
        _d19 = &mut (x as A).1;
        _r20 = drop_glue::<'static, '_d19, Box<isize>>(move _d19);
        match _r20 {
          Result::Ok => {
          },
          Result::Panic => {
            _x21 = &mut _6;
            _u1 = storage_dead::<'static, '_x21, bool>(move _x21);
            abort;
          },
        }
        _x22 = &mut _6;
        _u1 = storage_dead::<'static, '_x22, bool>(move _x22);
        @out = Result::<()>::Panic;
        return;
      },
    }
    _x23 = &mut _y_3;
    _u1 = storage_dead::<'static, '_x23, A>(move _x23);
    _6 = false;
    _x24 = &mut x;
    _u1 = storage_dead::<'static, '_x24, A>(move _x24);
    _x25 = &mut _6;
    _u1 = storage_dead::<'static, '_x25, bool>(move _x25);
    @out = Result::<()>::Ok(move _0);
    return;
  }

  fn copy_after_move<'static>() -> Result<()> {
    let _0: ();
    let x: A;
    let _2: Box<isize>;
    let _3: ();
    let _4: Box<isize>;
    let _5: ();
    let _6: isize;
    let _x0: &'_x0 mut Box<isize>;
    let _u1: ();
    let _r2: Result<()>;
    let _x3: &'_x3 mut Box<isize>;
    let _x4: &'_x4 mut ();
    let _r5: Result<()>;
    let _x6: &'_x6 mut isize;
    let _x7: &'_x7 mut ();
    let _x8: &'_x8 mut A;

    _0 = ();
    _2 = Box::new(2isize);
    x = A(1isize, move _2);
    _x0 = &mut _2;
    _u1 = storage_dead::<'static, '_x0, Box<isize>>(move _x0);
    _4 = move (x as A).1;
    _r2 = drop::<'static, Box<isize>>(move _4);
    match _r2 {
      Result::Ok => {
        _3 = move (_r2 as Result::Ok).0;
      },
      Result::Panic => {
        @out = Result::<()>::Panic;
        return;
      },
    }
    _x3 = &mut _4;
    _u1 = storage_dead::<'static, '_x3, Box<isize>>(move _x3);
    _x4 = &mut _3;
    _u1 = storage_dead::<'static, '_x4, ()>(move _x4);
    _6 = copy (x as A).0;
    _r5 = drop::<'static, isize>(move _6);
    match _r5 {
      Result::Ok => {
        _5 = move (_r5 as Result::Ok).0;
      },
      Result::Panic => {
        @out = Result::<()>::Panic;
        return;
      },
    }
    _x6 = &mut _6;
    _u1 = storage_dead::<'static, '_x6, isize>(move _x6);
    _x7 = &mut _5;
    _u1 = storage_dead::<'static, '_x7, ()>(move _x7);
    _0 = ();
    _x8 = &mut x;
    _u1 = storage_dead::<'static, '_x8, A>(move _x8);
    @out = Result::<()>::Ok(move _0);
    return;
  }

  fn copy_after_fu_move<'static>() -> Result<()> {
    let _0: ();
    let x: A;
    let _2: Box<isize>;
    let y: A;
    let _4: ();
    let _5: isize;
    let _x0: &'_x0 mut Box<isize>;
    let _u1: ();
    let _r2: Result<()>;
    let _d3: &'_d3 mut Box<isize>;
    let _r4: Result<()>;
    let _x5: &'_x5 mut isize;
    let _x6: &'_x6 mut ();
    let _d7: &'_d7 mut Box<isize>;
    let _r8: Result<()>;
    let _x9: &'_x9 mut A;
    let _x10: &'_x10 mut A;

    _0 = ();
    _2 = Box::new(2isize);
    x = A(1isize, move _2);
    _x0 = &mut _2;
    _u1 = storage_dead::<'static, '_x0, Box<isize>>(move _x0);
    y = A(3isize, move (x as A).1);
    _5 = copy (x as A).0;
    _r2 = drop::<'static, isize>(move _5);
    match _r2 {
      Result::Ok => {
        _4 = move (_r2 as Result::Ok).0;
      },
      Result::Panic => {
        _d3 = &mut (y as A).1;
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
    _0 = ();
    _d7 = &mut (y as A).1;
    _r8 = drop_glue::<'static, '_d7, Box<isize>>(move _d7);
    match _r8 {
      Result::Ok => {
      },
      Result::Panic => {
        @out = Result::<()>::Panic;
        return;
      },
    }
    _x9 = &mut y;
    _u1 = storage_dead::<'static, '_x9, A>(move _x9);
    _x10 = &mut x;
    _u1 = storage_dead::<'static, '_x10, A>(move _x10);
    @out = Result::<()>::Ok(move _0);
    return;
  }

  fn fu_copy_after_move<'static>() -> Result<()> {
    let _0: ();
    let x: A;
    let _2: Box<isize>;
    let _3: ();
    let _4: Box<isize>;
    let _y_5: A;
    let _6: Box<isize>;
    let _x0: &'_x0 mut Box<isize>;
    let _u1: ();
    let _r2: Result<()>;
    let _x3: &'_x3 mut Box<isize>;
    let _x4: &'_x4 mut ();
    let _x5: &'_x5 mut Box<isize>;
    let _d6: &'_d6 mut Box<isize>;
    let _r7: Result<()>;
    let _x8: &'_x8 mut A;
    let _x9: &'_x9 mut A;

    _0 = ();
    _2 = Box::new(2isize);
    x = A(1isize, move _2);
    _x0 = &mut _2;
    _u1 = storage_dead::<'static, '_x0, Box<isize>>(move _x0);
    _4 = move (x as A).1;
    _r2 = drop::<'static, Box<isize>>(move _4);
    match _r2 {
      Result::Ok => {
        _3 = move (_r2 as Result::Ok).0;
      },
      Result::Panic => {
        @out = Result::<()>::Panic;
        return;
      },
    }
    _x3 = &mut _4;
    _u1 = storage_dead::<'static, '_x3, Box<isize>>(move _x3);
    _x4 = &mut _3;
    _u1 = storage_dead::<'static, '_x4, ()>(move _x4);
    _6 = Box::new(3isize);
    _y_5 = A(copy (x as A).0, move _6);
    _x5 = &mut _6;
    _u1 = storage_dead::<'static, '_x5, Box<isize>>(move _x5);
    _0 = ();
    _d6 = &mut (_y_5 as A).1;
    _r7 = drop_glue::<'static, '_d6, Box<isize>>(move _d6);
    match _r7 {
      Result::Ok => {
      },
      Result::Panic => {
        @out = Result::<()>::Panic;
        return;
      },
    }
    _x8 = &mut _y_5;
    _u1 = storage_dead::<'static, '_x8, A>(move _x8);
    _x9 = &mut x;
    _u1 = storage_dead::<'static, '_x9, A>(move _x9);
    @out = Result::<()>::Ok(move _0);
    return;
  }

  fn fu_copy_after_fu_move<'static>() -> Result<()> {
    let _0: ();
    let x: A;
    let _2: Box<isize>;
    let _y_3: A;
    let _z_4: A;
    let _5: Box<isize>;
    let _x0: &'_x0 mut Box<isize>;
    let _u1: ();
    let _x2: &'_x2 mut Box<isize>;
    let _d3: &'_d3 mut Box<isize>;
    let _r4: Result<()>;
    let _d5: &'_d5 mut Box<isize>;
    let _r6: Result<()>;
    let _x7: &'_x7 mut A;
    let _d8: &'_d8 mut Box<isize>;
    let _r9: Result<()>;
    let _x10: &'_x10 mut A;
    let _x11: &'_x11 mut A;

    _0 = ();
    _2 = Box::new(2isize);
    x = A(1isize, move _2);
    _x0 = &mut _2;
    _u1 = storage_dead::<'static, '_x0, Box<isize>>(move _x0);
    _y_3 = A(3isize, move (x as A).1);
    _5 = Box::new(3isize);
    _z_4 = A(copy (x as A).0, move _5);
    _x2 = &mut _5;
    _u1 = storage_dead::<'static, '_x2, Box<isize>>(move _x2);
    _0 = ();
    _d3 = &mut (_z_4 as A).1;
    _r4 = drop_glue::<'static, '_d3, Box<isize>>(move _d3);
    match _r4 {
      Result::Ok => {
      },
      Result::Panic => {
        _d5 = &mut (_y_3 as A).1;
        _r6 = drop_glue::<'static, '_d5, Box<isize>>(move _d5);
        match _r6 {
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
    _x7 = &mut _z_4;
    _u1 = storage_dead::<'static, '_x7, A>(move _x7);
    _d8 = &mut (_y_3 as A).1;
    _r9 = drop_glue::<'static, '_d8, Box<isize>>(move _d8);
    match _r9 {
      Result::Ok => {
      },
      Result::Panic => {
        @out = Result::<()>::Panic;
        return;
      },
    }
    _x10 = &mut _y_3;
    _u1 = storage_dead::<'static, '_x10, A>(move _x10);
    _x11 = &mut x;
    _u1 = storage_dead::<'static, '_x11, A>(move _x11);
    @out = Result::<()>::Ok(move _0);
    return;
  }

  fn borrow_after_move<'static>() -> Result<()> {
    let _0: ();
    let x: A;
    let _2: Box<isize>;
    let _3: ();
    let _4: Box<isize>;
    let p: &'_1 isize;
    let _6: ();
    let _7: isize;
    let _x0: &'_x0 mut Box<isize>;
    let _u1: ();
    let _r2: Result<()>;
    let _x3: &'_x3 mut Box<isize>;
    let _x4: &'_x4 mut ();
    let _r5: Result<()>;
    let _x6: &'_x6 mut isize;
    let _x7: &'_x7 mut ();
    let _x8: &'_x8 mut &'_1 isize;
    let _x9: &'_x9 mut A;

    _0 = ();
    _2 = Box::new(2isize);
    x = A(1isize, move _2);
    _x0 = &mut _2;
    _u1 = storage_dead::<'static, '_x0, Box<isize>>(move _x0);
    _4 = move (x as A).1;
    _r2 = drop::<'static, Box<isize>>(move _4);
    match _r2 {
      Result::Ok => {
        _3 = move (_r2 as Result::Ok).0;
      },
      Result::Panic => {
        @out = Result::<()>::Panic;
        return;
      },
    }
    _x3 = &mut _4;
    _u1 = storage_dead::<'static, '_x3, Box<isize>>(move _x3);
    _x4 = &mut _3;
    _u1 = storage_dead::<'static, '_x4, ()>(move _x4);
    p = &(x as A).0;
    _7 = copy *p;
    _r5 = drop::<'static, isize>(move _7);
    match _r5 {
      Result::Ok => {
        _6 = move (_r5 as Result::Ok).0;
      },
      Result::Panic => {
        @out = Result::<()>::Panic;
        return;
      },
    }
    _x6 = &mut _7;
    _u1 = storage_dead::<'static, '_x6, isize>(move _x6);
    _x7 = &mut _6;
    _u1 = storage_dead::<'static, '_x7, ()>(move _x7);
    _0 = ();
    _x8 = &mut p;
    _u1 = storage_dead::<'static, '_x8, &'_1 isize>(move _x8);
    _x9 = &mut x;
    _u1 = storage_dead::<'static, '_x9, A>(move _x9);
    @out = Result::<()>::Ok(move _0);
    return;
  }

  fn borrow_after_fu_move<'static>() -> Result<()> {
    let _0: ();
    let x: A;
    let _2: Box<isize>;
    let _y_3: A;
    let p: &'_1 isize;
    let _5: ();
    let _6: isize;
    let _x0: &'_x0 mut Box<isize>;
    let _u1: ();
    let _r2: Result<()>;
    let _d3: &'_d3 mut Box<isize>;
    let _r4: Result<()>;
    let _x5: &'_x5 mut isize;
    let _x6: &'_x6 mut ();
    let _x7: &'_x7 mut &'_1 isize;
    let _d8: &'_d8 mut Box<isize>;
    let _r9: Result<()>;
    let _x10: &'_x10 mut A;
    let _x11: &'_x11 mut A;

    _0 = ();
    _2 = Box::new(2isize);
    x = A(1isize, move _2);
    _x0 = &mut _2;
    _u1 = storage_dead::<'static, '_x0, Box<isize>>(move _x0);
    _y_3 = A(3isize, move (x as A).1);
    p = &(x as A).0;
    _6 = copy *p;
    _r2 = drop::<'static, isize>(move _6);
    match _r2 {
      Result::Ok => {
        _5 = move (_r2 as Result::Ok).0;
      },
      Result::Panic => {
        _d3 = &mut (_y_3 as A).1;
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
    _x5 = &mut _6;
    _u1 = storage_dead::<'static, '_x5, isize>(move _x5);
    _x6 = &mut _5;
    _u1 = storage_dead::<'static, '_x6, ()>(move _x6);
    _0 = ();
    _x7 = &mut p;
    _u1 = storage_dead::<'static, '_x7, &'_1 isize>(move _x7);
    _d8 = &mut (_y_3 as A).1;
    _r9 = drop_glue::<'static, '_d8, Box<isize>>(move _d8);
    match _r9 {
      Result::Ok => {
      },
      Result::Panic => {
        @out = Result::<()>::Panic;
        return;
      },
    }
    _x10 = &mut _y_3;
    _u1 = storage_dead::<'static, '_x10, A>(move _x10);
    _x11 = &mut x;
    _u1 = storage_dead::<'static, '_x11, A>(move _x11);
    @out = Result::<()>::Ok(move _0);
    return;
  }

  fn move_after_borrow<'static>() -> Result<()> {
    let _0: ();
    let x: A;
    let _2: Box<isize>;
    let p: &'_1 isize;
    let _4: ();
    let _5: Box<isize>;
    let _6: ();
    let _7: isize;
    let _x0: &'_x0 mut Box<isize>;
    let _u1: ();
    let _r2: Result<()>;
    let _x3: &'_x3 mut Box<isize>;
    let _x4: &'_x4 mut ();
    let _r5: Result<()>;
    let _x6: &'_x6 mut isize;
    let _x7: &'_x7 mut ();
    let _x8: &'_x8 mut &'_1 isize;
    let _x9: &'_x9 mut A;

    _0 = ();
    _2 = Box::new(2isize);
    x = A(1isize, move _2);
    _x0 = &mut _2;
    _u1 = storage_dead::<'static, '_x0, Box<isize>>(move _x0);
    p = &(x as A).0;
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
    _7 = copy *p;
    _r5 = drop::<'static, isize>(move _7);
    match _r5 {
      Result::Ok => {
        _6 = move (_r5 as Result::Ok).0;
      },
      Result::Panic => {
        @out = Result::<()>::Panic;
        return;
      },
    }
    _x6 = &mut _7;
    _u1 = storage_dead::<'static, '_x6, isize>(move _x6);
    _x7 = &mut _6;
    _u1 = storage_dead::<'static, '_x7, ()>(move _x7);
    _0 = ();
    _x8 = &mut p;
    _u1 = storage_dead::<'static, '_x8, &'_1 isize>(move _x8);
    _x9 = &mut x;
    _u1 = storage_dead::<'static, '_x9, A>(move _x9);
    @out = Result::<()>::Ok(move _0);
    return;
  }

  fn fu_move_after_borrow<'static>() -> Result<()> {
    let _0: ();
    let x: A;
    let _2: Box<isize>;
    let p: &'_1 isize;
    let _y_4: A;
    let _5: ();
    let _6: isize;
    let _x0: &'_x0 mut Box<isize>;
    let _u1: ();
    let _r2: Result<()>;
    let _d3: &'_d3 mut Box<isize>;
    let _r4: Result<()>;
    let _x5: &'_x5 mut isize;
    let _x6: &'_x6 mut ();
    let _d7: &'_d7 mut Box<isize>;
    let _r8: Result<()>;
    let _x9: &'_x9 mut A;
    let _x10: &'_x10 mut &'_1 isize;
    let _x11: &'_x11 mut A;

    _0 = ();
    _2 = Box::new(2isize);
    x = A(1isize, move _2);
    _x0 = &mut _2;
    _u1 = storage_dead::<'static, '_x0, Box<isize>>(move _x0);
    p = &(x as A).0;
    _y_4 = A(3isize, move (x as A).1);
    _6 = copy *p;
    _r2 = drop::<'static, isize>(move _6);
    match _r2 {
      Result::Ok => {
        _5 = move (_r2 as Result::Ok).0;
      },
      Result::Panic => {
        _d3 = &mut (_y_4 as A).1;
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
    _x5 = &mut _6;
    _u1 = storage_dead::<'static, '_x5, isize>(move _x5);
    _x6 = &mut _5;
    _u1 = storage_dead::<'static, '_x6, ()>(move _x6);
    _0 = ();
    _d7 = &mut (_y_4 as A).1;
    _r8 = drop_glue::<'static, '_d7, Box<isize>>(move _d7);
    match _r8 {
      Result::Ok => {
      },
      Result::Panic => {
        @out = Result::<()>::Panic;
        return;
      },
    }
    _x9 = &mut _y_4;
    _u1 = storage_dead::<'static, '_x9, A>(move _x9);
    _x10 = &mut p;
    _u1 = storage_dead::<'static, '_x10, &'_1 isize>(move _x10);
    _x11 = &mut x;
    _u1 = storage_dead::<'static, '_x11, A>(move _x11);
    @out = Result::<()>::Ok(move _0);
    return;
  }

  fn mut_borrow_after_mut_borrow<'static>() -> Result<()> {
    let _0: ();
    let x: A;
    let _2: Box<isize>;
    let p: &'_1 mut isize;
    let q: &'_3 mut Box<isize>;
    let _5: ();
    let _6: isize;
    let _7: ();
    let _8: isize;
    let _x0: &'_x0 mut Box<isize>;
    let _u1: ();
    let _r2: Result<()>;
    let _d3: &'_d3 mut Box<isize>;
    let _r4: Result<()>;
    let _x5: &'_x5 mut isize;
    let _x6: &'_x6 mut ();
    let _r7: Result<()>;
    let _d8: &'_d8 mut Box<isize>;
    let _r9: Result<()>;
    let _x10: &'_x10 mut isize;
    let _x11: &'_x11 mut ();
    let _x12: &'_x12 mut &'_3 mut Box<isize>;
    let _x13: &'_x13 mut &'_1 mut isize;
    let _d14: &'_d14 mut Box<isize>;
    let _r15: Result<()>;
    let _x16: &'_x16 mut A;

    _0 = ();
    _2 = Box::new(2isize);
    x = A(1isize, move _2);
    _x0 = &mut _2;
    _u1 = storage_dead::<'static, '_x0, Box<isize>>(move _x0);
    p = &mut (x as A).0;
    q = &mut (x as A).1;
    _6 = copy *p;
    _r2 = drop::<'static, isize>(move _6);
    match _r2 {
      Result::Ok => {
        _5 = move (_r2 as Result::Ok).0;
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
    _x5 = &mut _6;
    _u1 = storage_dead::<'static, '_x5, isize>(move _x5);
    _x6 = &mut _5;
    _u1 = storage_dead::<'static, '_x6, ()>(move _x6);
    _8 = copy *(*q);
    _r7 = drop::<'static, isize>(move _8);
    match _r7 {
      Result::Ok => {
        _7 = move (_r7 as Result::Ok).0;
      },
      Result::Panic => {
        _d8 = &mut (x as A).1;
        _r9 = drop_glue::<'static, '_d8, Box<isize>>(move _d8);
        match _r9 {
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
    _x10 = &mut _8;
    _u1 = storage_dead::<'static, '_x10, isize>(move _x10);
    _x11 = &mut _7;
    _u1 = storage_dead::<'static, '_x11, ()>(move _x11);
    _0 = ();
    _x12 = &mut q;
    _u1 = storage_dead::<'static, '_x12, &'_3 mut Box<isize>>(move _x12);
    _x13 = &mut p;
    _u1 = storage_dead::<'static, '_x13, &'_1 mut isize>(move _x13);
    _d14 = &mut (x as A).1;
    _r15 = drop_glue::<'static, '_d14, Box<isize>>(move _d14);
    match _r15 {
      Result::Ok => {
      },
      Result::Panic => {
        @out = Result::<()>::Panic;
        return;
      },
    }
    _x16 = &mut x;
    _u1 = storage_dead::<'static, '_x16, A>(move _x16);
    @out = Result::<()>::Ok(move _0);
    return;
  }

  fn move_after_move<'static>() -> Result<()> {
    let _0: ();
    let x: B;
    let _2: Box<isize>;
    let _3: Box<isize>;
    let _4: ();
    let _5: Box<isize>;
    let _6: ();
    let _7: Box<isize>;
    let _8: bool;
    let _x0: &'_x0 mut Box<isize>;
    let _u1: ();
    let _x2: &'_x2 mut Box<isize>;
    let _r3: Result<()>;
    let _c4: bool;
    let _x5: &'_x5 mut bool;
    let _d6: &'_d6 mut Box<isize>;
    let _r7: Result<()>;
    let _x8: &'_x8 mut bool;
    let _x9: &'_x9 mut bool;
    let _x10: &'_x10 mut Box<isize>;
    let _x11: &'_x11 mut ();
    let _r12: Result<()>;
    let _c13: bool;
    let _x14: &'_x14 mut bool;
    let _d15: &'_d15 mut Box<isize>;
    let _r16: Result<()>;
    let _x17: &'_x17 mut bool;
    let _x18: &'_x18 mut bool;
    let _x19: &'_x19 mut Box<isize>;
    let _x20: &'_x20 mut ();
    let _x21: &'_x21 mut B;
    let _x22: &'_x22 mut bool;

    _0 = ();
    _8 = false;
    _2 = Box::new(1isize);
    _3 = Box::new(2isize);
    _8 = true;
    x = B(move _2, move _3);
    _x0 = &mut _3;
    _u1 = storage_dead::<'static, '_x0, Box<isize>>(move _x0);
    _x2 = &mut _2;
    _u1 = storage_dead::<'static, '_x2, Box<isize>>(move _x2);
    _5 = move (x as B).0;
    _r3 = drop::<'static, Box<isize>>(move _5);
    match _r3 {
      Result::Ok => {
        _4 = move (_r3 as Result::Ok).0;
      },
      Result::Panic => {
        _c4 = copy _8;
        if _c4 {
        } else {
          _x5 = &mut _8;
          _u1 = storage_dead::<'static, '_x5, bool>(move _x5);
          @out = Result::<()>::Panic;
          return;
        }
        _d6 = &mut (x as B).1;
        _r7 = drop_glue::<'static, '_d6, Box<isize>>(move _d6);
        match _r7 {
          Result::Ok => {
          },
          Result::Panic => {
            _x8 = &mut _8;
            _u1 = storage_dead::<'static, '_x8, bool>(move _x8);
            abort;
          },
        }
        _x9 = &mut _8;
        _u1 = storage_dead::<'static, '_x9, bool>(move _x9);
        @out = Result::<()>::Panic;
        return;
      },
    }
    _x10 = &mut _5;
    _u1 = storage_dead::<'static, '_x10, Box<isize>>(move _x10);
    _x11 = &mut _4;
    _u1 = storage_dead::<'static, '_x11, ()>(move _x11);
    _8 = false;
    _7 = move (x as B).1;
    _r12 = drop::<'static, Box<isize>>(move _7);
    match _r12 {
      Result::Ok => {
        _6 = move (_r12 as Result::Ok).0;
      },
      Result::Panic => {
        _c13 = copy _8;
        if _c13 {
        } else {
          _x14 = &mut _8;
          _u1 = storage_dead::<'static, '_x14, bool>(move _x14);
          @out = Result::<()>::Panic;
          return;
        }
        _d15 = &mut (x as B).1;
        _r16 = drop_glue::<'static, '_d15, Box<isize>>(move _d15);
        match _r16 {
          Result::Ok => {
          },
          Result::Panic => {
            _x17 = &mut _8;
            _u1 = storage_dead::<'static, '_x17, bool>(move _x17);
            abort;
          },
        }
        _x18 = &mut _8;
        _u1 = storage_dead::<'static, '_x18, bool>(move _x18);
        @out = Result::<()>::Panic;
        return;
      },
    }
    _x19 = &mut _7;
    _u1 = storage_dead::<'static, '_x19, Box<isize>>(move _x19);
    _x20 = &mut _6;
    _u1 = storage_dead::<'static, '_x20, ()>(move _x20);
    _0 = ();
    _8 = false;
    _x21 = &mut x;
    _u1 = storage_dead::<'static, '_x21, B>(move _x21);
    _x22 = &mut _8;
    _u1 = storage_dead::<'static, '_x22, bool>(move _x22);
    @out = Result::<()>::Ok(move _0);
    return;
  }

  fn move_after_fu_move<'static>() -> Result<()> {
    let _0: ();
    let x: B;
    let _2: Box<isize>;
    let _3: Box<isize>;
    let y: B;
    let _5: Box<isize>;
    let _6: ();
    let _7: Box<isize>;
    let _8: bool;
    let _9: bool;
    let _x0: &'_x0 mut Box<isize>;
    let _u1: ();
    let _x2: &'_x2 mut Box<isize>;
    let _x3: &'_x3 mut Box<isize>;
    let _r4: Result<()>;
    let _d5: &'_d5 mut Box<isize>;
    let _r6: Result<()>;
    let _x7: &'_x7 mut bool;
    let _x8: &'_x8 mut bool;
    let _d9: &'_d9 mut Box<isize>;
    let _r10: Result<()>;
    let _x11: &'_x11 mut bool;
    let _x12: &'_x12 mut bool;
    let _c13: bool;
    let _c14: bool;
    let _x15: &'_x15 mut bool;
    let _x16: &'_x16 mut bool;
    let _d17: &'_d17 mut Box<isize>;
    let _r18: Result<()>;
    let _x19: &'_x19 mut bool;
    let _x20: &'_x20 mut bool;
    let _x21: &'_x21 mut bool;
    let _x22: &'_x22 mut bool;
    let _d23: &'_d23 mut Box<isize>;
    let _r24: Result<()>;
    let _x25: &'_x25 mut bool;
    let _x26: &'_x26 mut bool;
    let _c27: bool;
    let _x28: &'_x28 mut bool;
    let _x29: &'_x29 mut bool;
    let _d30: &'_d30 mut Box<isize>;
    let _r31: Result<()>;
    let _x32: &'_x32 mut bool;
    let _x33: &'_x33 mut bool;
    let _x34: &'_x34 mut bool;
    let _x35: &'_x35 mut bool;
    let _x36: &'_x36 mut Box<isize>;
    let _x37: &'_x37 mut ();
    let _d38: &'_d38 mut Box<isize>;
    let _r39: Result<()>;
    let _c40: bool;
    let _c41: bool;
    let _x42: &'_x42 mut bool;
    let _x43: &'_x43 mut bool;
    let _d44: &'_d44 mut Box<isize>;
    let _r45: Result<()>;
    let _x46: &'_x46 mut bool;
    let _x47: &'_x47 mut bool;
    let _x48: &'_x48 mut bool;
    let _x49: &'_x49 mut bool;
    let _d50: &'_d50 mut Box<isize>;
    let _r51: Result<()>;
    let _x52: &'_x52 mut bool;
    let _x53: &'_x53 mut bool;
    let _c54: bool;
    let _x55: &'_x55 mut bool;
    let _x56: &'_x56 mut bool;
    let _d57: &'_d57 mut Box<isize>;
    let _r58: Result<()>;
    let _x59: &'_x59 mut bool;
    let _x60: &'_x60 mut bool;
    let _x61: &'_x61 mut bool;
    let _x62: &'_x62 mut bool;
    let _d63: &'_d63 mut Box<isize>;
    let _r64: Result<()>;
    let _c65: bool;
    let _c66: bool;
    let _x67: &'_x67 mut bool;
    let _x68: &'_x68 mut bool;
    let _d69: &'_d69 mut Box<isize>;
    let _r70: Result<()>;
    let _x71: &'_x71 mut bool;
    let _x72: &'_x72 mut bool;
    let _x73: &'_x73 mut bool;
    let _x74: &'_x74 mut bool;
    let _d75: &'_d75 mut Box<isize>;
    let _r76: Result<()>;
    let _x77: &'_x77 mut bool;
    let _x78: &'_x78 mut bool;
    let _c79: bool;
    let _x80: &'_x80 mut bool;
    let _x81: &'_x81 mut bool;
    let _d82: &'_d82 mut Box<isize>;
    let _r83: Result<()>;
    let _x84: &'_x84 mut bool;
    let _x85: &'_x85 mut bool;
    let _x86: &'_x86 mut bool;
    let _x87: &'_x87 mut bool;
    let _x88: &'_x88 mut B;
    let _x89: &'_x89 mut B;
    let _x90: &'_x90 mut bool;
    let _x91: &'_x91 mut bool;

    _0 = ();
    _9 = false;
    _8 = false;
    _2 = Box::new(1isize);
    _3 = Box::new(2isize);
    _8 = true;
    _9 = true;
    x = B(move _2, move _3);
    _x0 = &mut _3;
    _u1 = storage_dead::<'static, '_x0, Box<isize>>(move _x0);
    _x2 = &mut _2;
    _u1 = storage_dead::<'static, '_x2, Box<isize>>(move _x2);
    _5 = Box::new(3isize);
    _9 = false;
    y = B(move _5, move (x as B).1);
    _x3 = &mut _5;
    _u1 = storage_dead::<'static, '_x3, Box<isize>>(move _x3);
    _8 = false;
    _7 = move (x as B).0;
    _r4 = drop::<'static, Box<isize>>(move _7);
    match _r4 {
      Result::Ok => {
        _6 = move (_r4 as Result::Ok).0;
      },
      Result::Panic => {
        _d5 = &mut (y as B).0;
        _r6 = drop_glue::<'static, '_d5, Box<isize>>(move _d5);
        match _r6 {
          Result::Ok => {
          },
          Result::Panic => {
            _x7 = &mut _9;
            _u1 = storage_dead::<'static, '_x7, bool>(move _x7);
            _x8 = &mut _8;
            _u1 = storage_dead::<'static, '_x8, bool>(move _x8);
            abort;
          },
        }
        _d9 = &mut (y as B).1;
        _r10 = drop_glue::<'static, '_d9, Box<isize>>(move _d9);
        match _r10 {
          Result::Ok => {
          },
          Result::Panic => {
            _x11 = &mut _9;
            _u1 = storage_dead::<'static, '_x11, bool>(move _x11);
            _x12 = &mut _8;
            _u1 = storage_dead::<'static, '_x12, bool>(move _x12);
            abort;
          },
        }
        _c13 = copy _8;
        if _c13 {
        } else {
          _c14 = copy _9;
          if _c14 {
          } else {
            _x15 = &mut _9;
            _u1 = storage_dead::<'static, '_x15, bool>(move _x15);
            _x16 = &mut _8;
            _u1 = storage_dead::<'static, '_x16, bool>(move _x16);
            @out = Result::<()>::Panic;
            return;
          }
          _d17 = &mut (x as B).1;
          _r18 = drop_glue::<'static, '_d17, Box<isize>>(move _d17);
          match _r18 {
            Result::Ok => {
            },
            Result::Panic => {
              _x19 = &mut _9;
              _u1 = storage_dead::<'static, '_x19, bool>(move _x19);
              _x20 = &mut _8;
              _u1 = storage_dead::<'static, '_x20, bool>(move _x20);
              abort;
            },
          }
          _x21 = &mut _9;
          _u1 = storage_dead::<'static, '_x21, bool>(move _x21);
          _x22 = &mut _8;
          _u1 = storage_dead::<'static, '_x22, bool>(move _x22);
          @out = Result::<()>::Panic;
          return;
        }
        _d23 = &mut (x as B).0;
        _r24 = drop_glue::<'static, '_d23, Box<isize>>(move _d23);
        match _r24 {
          Result::Ok => {
          },
          Result::Panic => {
            _x25 = &mut _9;
            _u1 = storage_dead::<'static, '_x25, bool>(move _x25);
            _x26 = &mut _8;
            _u1 = storage_dead::<'static, '_x26, bool>(move _x26);
            abort;
          },
        }
        _c27 = copy _9;
        if _c27 {
        } else {
          _x28 = &mut _9;
          _u1 = storage_dead::<'static, '_x28, bool>(move _x28);
          _x29 = &mut _8;
          _u1 = storage_dead::<'static, '_x29, bool>(move _x29);
          @out = Result::<()>::Panic;
          return;
        }
        _d30 = &mut (x as B).1;
        _r31 = drop_glue::<'static, '_d30, Box<isize>>(move _d30);
        match _r31 {
          Result::Ok => {
          },
          Result::Panic => {
            _x32 = &mut _9;
            _u1 = storage_dead::<'static, '_x32, bool>(move _x32);
            _x33 = &mut _8;
            _u1 = storage_dead::<'static, '_x33, bool>(move _x33);
            abort;
          },
        }
        _x34 = &mut _9;
        _u1 = storage_dead::<'static, '_x34, bool>(move _x34);
        _x35 = &mut _8;
        _u1 = storage_dead::<'static, '_x35, bool>(move _x35);
        @out = Result::<()>::Panic;
        return;
      },
    }
    _x36 = &mut _7;
    _u1 = storage_dead::<'static, '_x36, Box<isize>>(move _x36);
    _x37 = &mut _6;
    _u1 = storage_dead::<'static, '_x37, ()>(move _x37);
    _0 = ();
    _d38 = &mut (y as B).0;
    _r39 = drop_glue::<'static, '_d38, Box<isize>>(move _d38);
    match _r39 {
      Result::Ok => {
      },
      Result::Panic => {
        _c40 = copy _8;
        if _c40 {
        } else {
          _c41 = copy _9;
          if _c41 {
          } else {
            _x42 = &mut _9;
            _u1 = storage_dead::<'static, '_x42, bool>(move _x42);
            _x43 = &mut _8;
            _u1 = storage_dead::<'static, '_x43, bool>(move _x43);
            @out = Result::<()>::Panic;
            return;
          }
          _d44 = &mut (x as B).1;
          _r45 = drop_glue::<'static, '_d44, Box<isize>>(move _d44);
          match _r45 {
            Result::Ok => {
            },
            Result::Panic => {
              _x46 = &mut _9;
              _u1 = storage_dead::<'static, '_x46, bool>(move _x46);
              _x47 = &mut _8;
              _u1 = storage_dead::<'static, '_x47, bool>(move _x47);
              abort;
            },
          }
          _x48 = &mut _9;
          _u1 = storage_dead::<'static, '_x48, bool>(move _x48);
          _x49 = &mut _8;
          _u1 = storage_dead::<'static, '_x49, bool>(move _x49);
          @out = Result::<()>::Panic;
          return;
        }
        _d50 = &mut (x as B).0;
        _r51 = drop_glue::<'static, '_d50, Box<isize>>(move _d50);
        match _r51 {
          Result::Ok => {
          },
          Result::Panic => {
            _x52 = &mut _9;
            _u1 = storage_dead::<'static, '_x52, bool>(move _x52);
            _x53 = &mut _8;
            _u1 = storage_dead::<'static, '_x53, bool>(move _x53);
            abort;
          },
        }
        _c54 = copy _9;
        if _c54 {
        } else {
          _x55 = &mut _9;
          _u1 = storage_dead::<'static, '_x55, bool>(move _x55);
          _x56 = &mut _8;
          _u1 = storage_dead::<'static, '_x56, bool>(move _x56);
          @out = Result::<()>::Panic;
          return;
        }
        _d57 = &mut (x as B).1;
        _r58 = drop_glue::<'static, '_d57, Box<isize>>(move _d57);
        match _r58 {
          Result::Ok => {
          },
          Result::Panic => {
            _x59 = &mut _9;
            _u1 = storage_dead::<'static, '_x59, bool>(move _x59);
            _x60 = &mut _8;
            _u1 = storage_dead::<'static, '_x60, bool>(move _x60);
            abort;
          },
        }
        _x61 = &mut _9;
        _u1 = storage_dead::<'static, '_x61, bool>(move _x61);
        _x62 = &mut _8;
        _u1 = storage_dead::<'static, '_x62, bool>(move _x62);
        @out = Result::<()>::Panic;
        return;
      },
    }
    _d63 = &mut (y as B).1;
    _r64 = drop_glue::<'static, '_d63, Box<isize>>(move _d63);
    match _r64 {
      Result::Ok => {
      },
      Result::Panic => {
        _c65 = copy _8;
        if _c65 {
        } else {
          _c66 = copy _9;
          if _c66 {
          } else {
            _x67 = &mut _9;
            _u1 = storage_dead::<'static, '_x67, bool>(move _x67);
            _x68 = &mut _8;
            _u1 = storage_dead::<'static, '_x68, bool>(move _x68);
            @out = Result::<()>::Panic;
            return;
          }
          _d69 = &mut (x as B).1;
          _r70 = drop_glue::<'static, '_d69, Box<isize>>(move _d69);
          match _r70 {
            Result::Ok => {
            },
            Result::Panic => {
              _x71 = &mut _9;
              _u1 = storage_dead::<'static, '_x71, bool>(move _x71);
              _x72 = &mut _8;
              _u1 = storage_dead::<'static, '_x72, bool>(move _x72);
              abort;
            },
          }
          _x73 = &mut _9;
          _u1 = storage_dead::<'static, '_x73, bool>(move _x73);
          _x74 = &mut _8;
          _u1 = storage_dead::<'static, '_x74, bool>(move _x74);
          @out = Result::<()>::Panic;
          return;
        }
        _d75 = &mut (x as B).0;
        _r76 = drop_glue::<'static, '_d75, Box<isize>>(move _d75);
        match _r76 {
          Result::Ok => {
          },
          Result::Panic => {
            _x77 = &mut _9;
            _u1 = storage_dead::<'static, '_x77, bool>(move _x77);
            _x78 = &mut _8;
            _u1 = storage_dead::<'static, '_x78, bool>(move _x78);
            abort;
          },
        }
        _c79 = copy _9;
        if _c79 {
        } else {
          _x80 = &mut _9;
          _u1 = storage_dead::<'static, '_x80, bool>(move _x80);
          _x81 = &mut _8;
          _u1 = storage_dead::<'static, '_x81, bool>(move _x81);
          @out = Result::<()>::Panic;
          return;
        }
        _d82 = &mut (x as B).1;
        _r83 = drop_glue::<'static, '_d82, Box<isize>>(move _d82);
        match _r83 {
          Result::Ok => {
          },
          Result::Panic => {
            _x84 = &mut _9;
            _u1 = storage_dead::<'static, '_x84, bool>(move _x84);
            _x85 = &mut _8;
            _u1 = storage_dead::<'static, '_x85, bool>(move _x85);
            abort;
          },
        }
        _x86 = &mut _9;
        _u1 = storage_dead::<'static, '_x86, bool>(move _x86);
        _x87 = &mut _8;
        _u1 = storage_dead::<'static, '_x87, bool>(move _x87);
        @out = Result::<()>::Panic;
        return;
      },
    }
    _x88 = &mut y;
    _u1 = storage_dead::<'static, '_x88, B>(move _x88);
    _8 = false;
    _9 = false;
    _x89 = &mut x;
    _u1 = storage_dead::<'static, '_x89, B>(move _x89);
    _x90 = &mut _9;
    _u1 = storage_dead::<'static, '_x90, bool>(move _x90);
    _x91 = &mut _8;
    _u1 = storage_dead::<'static, '_x91, bool>(move _x91);
    @out = Result::<()>::Ok(move _0);
    return;
  }

  fn fu_move_after_move<'static>() -> Result<()> {
    let _0: ();
    let x: B;
    let _2: Box<isize>;
    let _3: Box<isize>;
    let _4: ();
    let _5: Box<isize>;
    let z: B;
    let _7: Box<isize>;
    let _8: ();
    let _9: Box<isize>;
    let _10: bool;
    let _x0: &'_x0 mut Box<isize>;
    let _u1: ();
    let _x2: &'_x2 mut Box<isize>;
    let _r3: Result<()>;
    let _c4: bool;
    let _x5: &'_x5 mut bool;
    let _d6: &'_d6 mut Box<isize>;
    let _r7: Result<()>;
    let _x8: &'_x8 mut bool;
    let _x9: &'_x9 mut bool;
    let _x10: &'_x10 mut Box<isize>;
    let _x11: &'_x11 mut ();
    let _x12: &'_x12 mut Box<isize>;
    let _r13: Result<()>;
    let _d14: &'_d14 mut Box<isize>;
    let _r15: Result<()>;
    let _x16: &'_x16 mut bool;
    let _c17: bool;
    let _x18: &'_x18 mut bool;
    let _d19: &'_d19 mut Box<isize>;
    let _r20: Result<()>;
    let _x21: &'_x21 mut bool;
    let _x22: &'_x22 mut bool;
    let _x23: &'_x23 mut Box<isize>;
    let _x24: &'_x24 mut ();
    let _d25: &'_d25 mut Box<isize>;
    let _r26: Result<()>;
    let _c27: bool;
    let _x28: &'_x28 mut bool;
    let _d29: &'_d29 mut Box<isize>;
    let _r30: Result<()>;
    let _x31: &'_x31 mut bool;
    let _x32: &'_x32 mut bool;
    let _x33: &'_x33 mut B;
    let _x34: &'_x34 mut B;
    let _x35: &'_x35 mut bool;

    _0 = ();
    _10 = false;
    _2 = Box::new(1isize);
    _3 = Box::new(2isize);
    _10 = true;
    x = B(move _2, move _3);
    _x0 = &mut _3;
    _u1 = storage_dead::<'static, '_x0, Box<isize>>(move _x0);
    _x2 = &mut _2;
    _u1 = storage_dead::<'static, '_x2, Box<isize>>(move _x2);
    _5 = move (x as B).0;
    _r3 = drop::<'static, Box<isize>>(move _5);
    match _r3 {
      Result::Ok => {
        _4 = move (_r3 as Result::Ok).0;
      },
      Result::Panic => {
        _c4 = copy _10;
        if _c4 {
        } else {
          _x5 = &mut _10;
          _u1 = storage_dead::<'static, '_x5, bool>(move _x5);
          @out = Result::<()>::Panic;
          return;
        }
        _d6 = &mut (x as B).1;
        _r7 = drop_glue::<'static, '_d6, Box<isize>>(move _d6);
        match _r7 {
          Result::Ok => {
          },
          Result::Panic => {
            _x8 = &mut _10;
            _u1 = storage_dead::<'static, '_x8, bool>(move _x8);
            abort;
          },
        }
        _x9 = &mut _10;
        _u1 = storage_dead::<'static, '_x9, bool>(move _x9);
        @out = Result::<()>::Panic;
        return;
      },
    }
    _x10 = &mut _5;
    _u1 = storage_dead::<'static, '_x10, Box<isize>>(move _x10);
    _x11 = &mut _4;
    _u1 = storage_dead::<'static, '_x11, ()>(move _x11);
    _7 = Box::new(3isize);
    _10 = false;
    z = B(move _7, move (x as B).1);
    _x12 = &mut _7;
    _u1 = storage_dead::<'static, '_x12, Box<isize>>(move _x12);
    _9 = move (z as B).1;
    _r13 = drop::<'static, Box<isize>>(move _9);
    match _r13 {
      Result::Ok => {
        _8 = move (_r13 as Result::Ok).0;
      },
      Result::Panic => {
        _d14 = &mut (z as B).0;
        _r15 = drop_glue::<'static, '_d14, Box<isize>>(move _d14);
        match _r15 {
          Result::Ok => {
          },
          Result::Panic => {
            _x16 = &mut _10;
            _u1 = storage_dead::<'static, '_x16, bool>(move _x16);
            abort;
          },
        }
        _c17 = copy _10;
        if _c17 {
        } else {
          _x18 = &mut _10;
          _u1 = storage_dead::<'static, '_x18, bool>(move _x18);
          @out = Result::<()>::Panic;
          return;
        }
        _d19 = &mut (x as B).1;
        _r20 = drop_glue::<'static, '_d19, Box<isize>>(move _d19);
        match _r20 {
          Result::Ok => {
          },
          Result::Panic => {
            _x21 = &mut _10;
            _u1 = storage_dead::<'static, '_x21, bool>(move _x21);
            abort;
          },
        }
        _x22 = &mut _10;
        _u1 = storage_dead::<'static, '_x22, bool>(move _x22);
        @out = Result::<()>::Panic;
        return;
      },
    }
    _x23 = &mut _9;
    _u1 = storage_dead::<'static, '_x23, Box<isize>>(move _x23);
    _x24 = &mut _8;
    _u1 = storage_dead::<'static, '_x24, ()>(move _x24);
    _0 = ();
    _d25 = &mut (z as B).0;
    _r26 = drop_glue::<'static, '_d25, Box<isize>>(move _d25);
    match _r26 {
      Result::Ok => {
      },
      Result::Panic => {
        _c27 = copy _10;
        if _c27 {
        } else {
          _x28 = &mut _10;
          _u1 = storage_dead::<'static, '_x28, bool>(move _x28);
          @out = Result::<()>::Panic;
          return;
        }
        _d29 = &mut (x as B).1;
        _r30 = drop_glue::<'static, '_d29, Box<isize>>(move _d29);
        match _r30 {
          Result::Ok => {
          },
          Result::Panic => {
            _x31 = &mut _10;
            _u1 = storage_dead::<'static, '_x31, bool>(move _x31);
            abort;
          },
        }
        _x32 = &mut _10;
        _u1 = storage_dead::<'static, '_x32, bool>(move _x32);
        @out = Result::<()>::Panic;
        return;
      },
    }
    _x33 = &mut z;
    _u1 = storage_dead::<'static, '_x33, B>(move _x33);
    _10 = false;
    _x34 = &mut x;
    _u1 = storage_dead::<'static, '_x34, B>(move _x34);
    _x35 = &mut _10;
    _u1 = storage_dead::<'static, '_x35, bool>(move _x35);
    @out = Result::<()>::Ok(move _0);
    return;
  }

  fn fu_move_after_fu_move<'static>() -> Result<()> {
    let _0: ();
    let x: B;
    let _2: Box<isize>;
    let _3: Box<isize>;
    let _y_4: B;
    let _5: Box<isize>;
    let _z_6: B;
    let _7: Box<isize>;
    let _8: bool;
    let _9: bool;
    let _x0: &'_x0 mut Box<isize>;
    let _u1: ();
    let _x2: &'_x2 mut Box<isize>;
    let _x3: &'_x3 mut Box<isize>;
    let _x4: &'_x4 mut Box<isize>;
    let _d5: &'_d5 mut Box<isize>;
    let _r6: Result<()>;
    let _d7: &'_d7 mut Box<isize>;
    let _r8: Result<()>;
    let _x9: &'_x9 mut bool;
    let _x10: &'_x10 mut bool;
    let _d11: &'_d11 mut Box<isize>;
    let _r12: Result<()>;
    let _x13: &'_x13 mut bool;
    let _x14: &'_x14 mut bool;
    let _c15: bool;
    let _c16: bool;
    let _x17: &'_x17 mut bool;
    let _x18: &'_x18 mut bool;
    let _d19: &'_d19 mut Box<isize>;
    let _r20: Result<()>;
    let _x21: &'_x21 mut bool;
    let _x22: &'_x22 mut bool;
    let _x23: &'_x23 mut bool;
    let _x24: &'_x24 mut bool;
    let _d25: &'_d25 mut Box<isize>;
    let _r26: Result<()>;
    let _x27: &'_x27 mut bool;
    let _x28: &'_x28 mut bool;
    let _c29: bool;
    let _x30: &'_x30 mut bool;
    let _x31: &'_x31 mut bool;
    let _d32: &'_d32 mut Box<isize>;
    let _r33: Result<()>;
    let _x34: &'_x34 mut bool;
    let _x35: &'_x35 mut bool;
    let _x36: &'_x36 mut bool;
    let _x37: &'_x37 mut bool;
    let _d38: &'_d38 mut Box<isize>;
    let _r39: Result<()>;
    let _d40: &'_d40 mut Box<isize>;
    let _r41: Result<()>;
    let _x42: &'_x42 mut bool;
    let _x43: &'_x43 mut bool;
    let _d44: &'_d44 mut Box<isize>;
    let _r45: Result<()>;
    let _x46: &'_x46 mut bool;
    let _x47: &'_x47 mut bool;
    let _c48: bool;
    let _c49: bool;
    let _x50: &'_x50 mut bool;
    let _x51: &'_x51 mut bool;
    let _d52: &'_d52 mut Box<isize>;
    let _r53: Result<()>;
    let _x54: &'_x54 mut bool;
    let _x55: &'_x55 mut bool;
    let _x56: &'_x56 mut bool;
    let _x57: &'_x57 mut bool;
    let _d58: &'_d58 mut Box<isize>;
    let _r59: Result<()>;
    let _x60: &'_x60 mut bool;
    let _x61: &'_x61 mut bool;
    let _c62: bool;
    let _x63: &'_x63 mut bool;
    let _x64: &'_x64 mut bool;
    let _d65: &'_d65 mut Box<isize>;
    let _r66: Result<()>;
    let _x67: &'_x67 mut bool;
    let _x68: &'_x68 mut bool;
    let _x69: &'_x69 mut bool;
    let _x70: &'_x70 mut bool;
    let _x71: &'_x71 mut B;
    let _d72: &'_d72 mut Box<isize>;
    let _r73: Result<()>;
    let _c74: bool;
    let _c75: bool;
    let _x76: &'_x76 mut bool;
    let _x77: &'_x77 mut bool;
    let _d78: &'_d78 mut Box<isize>;
    let _r79: Result<()>;
    let _x80: &'_x80 mut bool;
    let _x81: &'_x81 mut bool;
    let _x82: &'_x82 mut bool;
    let _x83: &'_x83 mut bool;
    let _d84: &'_d84 mut Box<isize>;
    let _r85: Result<()>;
    let _x86: &'_x86 mut bool;
    let _x87: &'_x87 mut bool;
    let _c88: bool;
    let _x89: &'_x89 mut bool;
    let _x90: &'_x90 mut bool;
    let _d91: &'_d91 mut Box<isize>;
    let _r92: Result<()>;
    let _x93: &'_x93 mut bool;
    let _x94: &'_x94 mut bool;
    let _x95: &'_x95 mut bool;
    let _x96: &'_x96 mut bool;
    let _d97: &'_d97 mut Box<isize>;
    let _r98: Result<()>;
    let _c99: bool;
    let _c100: bool;
    let _x101: &'_x101 mut bool;
    let _x102: &'_x102 mut bool;
    let _d103: &'_d103 mut Box<isize>;
    let _r104: Result<()>;
    let _x105: &'_x105 mut bool;
    let _x106: &'_x106 mut bool;
    let _x107: &'_x107 mut bool;
    let _x108: &'_x108 mut bool;
    let _d109: &'_d109 mut Box<isize>;
    let _r110: Result<()>;
    let _x111: &'_x111 mut bool;
    let _x112: &'_x112 mut bool;
    let _c113: bool;
    let _x114: &'_x114 mut bool;
    let _x115: &'_x115 mut bool;
    let _d116: &'_d116 mut Box<isize>;
    let _r117: Result<()>;
    let _x118: &'_x118 mut bool;
    let _x119: &'_x119 mut bool;
    let _x120: &'_x120 mut bool;
    let _x121: &'_x121 mut bool;
    let _x122: &'_x122 mut B;
    let _x123: &'_x123 mut B;
    let _x124: &'_x124 mut bool;
    let _x125: &'_x125 mut bool;

    _0 = ();
    _9 = false;
    _8 = false;
    _2 = Box::new(1isize);
    _3 = Box::new(2isize);
    _8 = true;
    _9 = true;
    x = B(move _2, move _3);
    _x0 = &mut _3;
    _u1 = storage_dead::<'static, '_x0, Box<isize>>(move _x0);
    _x2 = &mut _2;
    _u1 = storage_dead::<'static, '_x2, Box<isize>>(move _x2);
    _5 = Box::new(3isize);
    _9 = false;
    _y_4 = B(move (x as B).0, move _5);
    _x3 = &mut _5;
    _u1 = storage_dead::<'static, '_x3, Box<isize>>(move _x3);
    _7 = Box::new(4isize);
    _8 = false;
    _z_6 = B(move _7, move (x as B).1);
    _x4 = &mut _7;
    _u1 = storage_dead::<'static, '_x4, Box<isize>>(move _x4);
    _0 = ();
    _d5 = &mut (_z_6 as B).0;
    _r6 = drop_glue::<'static, '_d5, Box<isize>>(move _d5);
    match _r6 {
      Result::Ok => {
      },
      Result::Panic => {
        _d7 = &mut (_y_4 as B).0;
        _r8 = drop_glue::<'static, '_d7, Box<isize>>(move _d7);
        match _r8 {
          Result::Ok => {
          },
          Result::Panic => {
            _x9 = &mut _9;
            _u1 = storage_dead::<'static, '_x9, bool>(move _x9);
            _x10 = &mut _8;
            _u1 = storage_dead::<'static, '_x10, bool>(move _x10);
            abort;
          },
        }
        _d11 = &mut (_y_4 as B).1;
        _r12 = drop_glue::<'static, '_d11, Box<isize>>(move _d11);
        match _r12 {
          Result::Ok => {
          },
          Result::Panic => {
            _x13 = &mut _9;
            _u1 = storage_dead::<'static, '_x13, bool>(move _x13);
            _x14 = &mut _8;
            _u1 = storage_dead::<'static, '_x14, bool>(move _x14);
            abort;
          },
        }
        _c15 = copy _9;
        if _c15 {
        } else {
          _c16 = copy _8;
          if _c16 {
          } else {
            _x17 = &mut _9;
            _u1 = storage_dead::<'static, '_x17, bool>(move _x17);
            _x18 = &mut _8;
            _u1 = storage_dead::<'static, '_x18, bool>(move _x18);
            @out = Result::<()>::Panic;
            return;
          }
          _d19 = &mut (x as B).1;
          _r20 = drop_glue::<'static, '_d19, Box<isize>>(move _d19);
          match _r20 {
            Result::Ok => {
            },
            Result::Panic => {
              _x21 = &mut _9;
              _u1 = storage_dead::<'static, '_x21, bool>(move _x21);
              _x22 = &mut _8;
              _u1 = storage_dead::<'static, '_x22, bool>(move _x22);
              abort;
            },
          }
          _x23 = &mut _9;
          _u1 = storage_dead::<'static, '_x23, bool>(move _x23);
          _x24 = &mut _8;
          _u1 = storage_dead::<'static, '_x24, bool>(move _x24);
          @out = Result::<()>::Panic;
          return;
        }
        _d25 = &mut (x as B).0;
        _r26 = drop_glue::<'static, '_d25, Box<isize>>(move _d25);
        match _r26 {
          Result::Ok => {
          },
          Result::Panic => {
            _x27 = &mut _9;
            _u1 = storage_dead::<'static, '_x27, bool>(move _x27);
            _x28 = &mut _8;
            _u1 = storage_dead::<'static, '_x28, bool>(move _x28);
            abort;
          },
        }
        _c29 = copy _8;
        if _c29 {
        } else {
          _x30 = &mut _9;
          _u1 = storage_dead::<'static, '_x30, bool>(move _x30);
          _x31 = &mut _8;
          _u1 = storage_dead::<'static, '_x31, bool>(move _x31);
          @out = Result::<()>::Panic;
          return;
        }
        _d32 = &mut (x as B).1;
        _r33 = drop_glue::<'static, '_d32, Box<isize>>(move _d32);
        match _r33 {
          Result::Ok => {
          },
          Result::Panic => {
            _x34 = &mut _9;
            _u1 = storage_dead::<'static, '_x34, bool>(move _x34);
            _x35 = &mut _8;
            _u1 = storage_dead::<'static, '_x35, bool>(move _x35);
            abort;
          },
        }
        _x36 = &mut _9;
        _u1 = storage_dead::<'static, '_x36, bool>(move _x36);
        _x37 = &mut _8;
        _u1 = storage_dead::<'static, '_x37, bool>(move _x37);
        @out = Result::<()>::Panic;
        return;
      },
    }
    _d38 = &mut (_z_6 as B).1;
    _r39 = drop_glue::<'static, '_d38, Box<isize>>(move _d38);
    match _r39 {
      Result::Ok => {
      },
      Result::Panic => {
        _d40 = &mut (_y_4 as B).0;
        _r41 = drop_glue::<'static, '_d40, Box<isize>>(move _d40);
        match _r41 {
          Result::Ok => {
          },
          Result::Panic => {
            _x42 = &mut _9;
            _u1 = storage_dead::<'static, '_x42, bool>(move _x42);
            _x43 = &mut _8;
            _u1 = storage_dead::<'static, '_x43, bool>(move _x43);
            abort;
          },
        }
        _d44 = &mut (_y_4 as B).1;
        _r45 = drop_glue::<'static, '_d44, Box<isize>>(move _d44);
        match _r45 {
          Result::Ok => {
          },
          Result::Panic => {
            _x46 = &mut _9;
            _u1 = storage_dead::<'static, '_x46, bool>(move _x46);
            _x47 = &mut _8;
            _u1 = storage_dead::<'static, '_x47, bool>(move _x47);
            abort;
          },
        }
        _c48 = copy _9;
        if _c48 {
        } else {
          _c49 = copy _8;
          if _c49 {
          } else {
            _x50 = &mut _9;
            _u1 = storage_dead::<'static, '_x50, bool>(move _x50);
            _x51 = &mut _8;
            _u1 = storage_dead::<'static, '_x51, bool>(move _x51);
            @out = Result::<()>::Panic;
            return;
          }
          _d52 = &mut (x as B).1;
          _r53 = drop_glue::<'static, '_d52, Box<isize>>(move _d52);
          match _r53 {
            Result::Ok => {
            },
            Result::Panic => {
              _x54 = &mut _9;
              _u1 = storage_dead::<'static, '_x54, bool>(move _x54);
              _x55 = &mut _8;
              _u1 = storage_dead::<'static, '_x55, bool>(move _x55);
              abort;
            },
          }
          _x56 = &mut _9;
          _u1 = storage_dead::<'static, '_x56, bool>(move _x56);
          _x57 = &mut _8;
          _u1 = storage_dead::<'static, '_x57, bool>(move _x57);
          @out = Result::<()>::Panic;
          return;
        }
        _d58 = &mut (x as B).0;
        _r59 = drop_glue::<'static, '_d58, Box<isize>>(move _d58);
        match _r59 {
          Result::Ok => {
          },
          Result::Panic => {
            _x60 = &mut _9;
            _u1 = storage_dead::<'static, '_x60, bool>(move _x60);
            _x61 = &mut _8;
            _u1 = storage_dead::<'static, '_x61, bool>(move _x61);
            abort;
          },
        }
        _c62 = copy _8;
        if _c62 {
        } else {
          _x63 = &mut _9;
          _u1 = storage_dead::<'static, '_x63, bool>(move _x63);
          _x64 = &mut _8;
          _u1 = storage_dead::<'static, '_x64, bool>(move _x64);
          @out = Result::<()>::Panic;
          return;
        }
        _d65 = &mut (x as B).1;
        _r66 = drop_glue::<'static, '_d65, Box<isize>>(move _d65);
        match _r66 {
          Result::Ok => {
          },
          Result::Panic => {
            _x67 = &mut _9;
            _u1 = storage_dead::<'static, '_x67, bool>(move _x67);
            _x68 = &mut _8;
            _u1 = storage_dead::<'static, '_x68, bool>(move _x68);
            abort;
          },
        }
        _x69 = &mut _9;
        _u1 = storage_dead::<'static, '_x69, bool>(move _x69);
        _x70 = &mut _8;
        _u1 = storage_dead::<'static, '_x70, bool>(move _x70);
        @out = Result::<()>::Panic;
        return;
      },
    }
    _x71 = &mut _z_6;
    _u1 = storage_dead::<'static, '_x71, B>(move _x71);
    _d72 = &mut (_y_4 as B).0;
    _r73 = drop_glue::<'static, '_d72, Box<isize>>(move _d72);
    match _r73 {
      Result::Ok => {
      },
      Result::Panic => {
        _c74 = copy _9;
        if _c74 {
        } else {
          _c75 = copy _8;
          if _c75 {
          } else {
            _x76 = &mut _9;
            _u1 = storage_dead::<'static, '_x76, bool>(move _x76);
            _x77 = &mut _8;
            _u1 = storage_dead::<'static, '_x77, bool>(move _x77);
            @out = Result::<()>::Panic;
            return;
          }
          _d78 = &mut (x as B).1;
          _r79 = drop_glue::<'static, '_d78, Box<isize>>(move _d78);
          match _r79 {
            Result::Ok => {
            },
            Result::Panic => {
              _x80 = &mut _9;
              _u1 = storage_dead::<'static, '_x80, bool>(move _x80);
              _x81 = &mut _8;
              _u1 = storage_dead::<'static, '_x81, bool>(move _x81);
              abort;
            },
          }
          _x82 = &mut _9;
          _u1 = storage_dead::<'static, '_x82, bool>(move _x82);
          _x83 = &mut _8;
          _u1 = storage_dead::<'static, '_x83, bool>(move _x83);
          @out = Result::<()>::Panic;
          return;
        }
        _d84 = &mut (x as B).0;
        _r85 = drop_glue::<'static, '_d84, Box<isize>>(move _d84);
        match _r85 {
          Result::Ok => {
          },
          Result::Panic => {
            _x86 = &mut _9;
            _u1 = storage_dead::<'static, '_x86, bool>(move _x86);
            _x87 = &mut _8;
            _u1 = storage_dead::<'static, '_x87, bool>(move _x87);
            abort;
          },
        }
        _c88 = copy _8;
        if _c88 {
        } else {
          _x89 = &mut _9;
          _u1 = storage_dead::<'static, '_x89, bool>(move _x89);
          _x90 = &mut _8;
          _u1 = storage_dead::<'static, '_x90, bool>(move _x90);
          @out = Result::<()>::Panic;
          return;
        }
        _d91 = &mut (x as B).1;
        _r92 = drop_glue::<'static, '_d91, Box<isize>>(move _d91);
        match _r92 {
          Result::Ok => {
          },
          Result::Panic => {
            _x93 = &mut _9;
            _u1 = storage_dead::<'static, '_x93, bool>(move _x93);
            _x94 = &mut _8;
            _u1 = storage_dead::<'static, '_x94, bool>(move _x94);
            abort;
          },
        }
        _x95 = &mut _9;
        _u1 = storage_dead::<'static, '_x95, bool>(move _x95);
        _x96 = &mut _8;
        _u1 = storage_dead::<'static, '_x96, bool>(move _x96);
        @out = Result::<()>::Panic;
        return;
      },
    }
    _d97 = &mut (_y_4 as B).1;
    _r98 = drop_glue::<'static, '_d97, Box<isize>>(move _d97);
    match _r98 {
      Result::Ok => {
      },
      Result::Panic => {
        _c99 = copy _9;
        if _c99 {
        } else {
          _c100 = copy _8;
          if _c100 {
          } else {
            _x101 = &mut _9;
            _u1 = storage_dead::<'static, '_x101, bool>(move _x101);
            _x102 = &mut _8;
            _u1 = storage_dead::<'static, '_x102, bool>(move _x102);
            @out = Result::<()>::Panic;
            return;
          }
          _d103 = &mut (x as B).1;
          _r104 = drop_glue::<'static, '_d103, Box<isize>>(move _d103);
          match _r104 {
            Result::Ok => {
            },
            Result::Panic => {
              _x105 = &mut _9;
              _u1 = storage_dead::<'static, '_x105, bool>(move _x105);
              _x106 = &mut _8;
              _u1 = storage_dead::<'static, '_x106, bool>(move _x106);
              abort;
            },
          }
          _x107 = &mut _9;
          _u1 = storage_dead::<'static, '_x107, bool>(move _x107);
          _x108 = &mut _8;
          _u1 = storage_dead::<'static, '_x108, bool>(move _x108);
          @out = Result::<()>::Panic;
          return;
        }
        _d109 = &mut (x as B).0;
        _r110 = drop_glue::<'static, '_d109, Box<isize>>(move _d109);
        match _r110 {
          Result::Ok => {
          },
          Result::Panic => {
            _x111 = &mut _9;
            _u1 = storage_dead::<'static, '_x111, bool>(move _x111);
            _x112 = &mut _8;
            _u1 = storage_dead::<'static, '_x112, bool>(move _x112);
            abort;
          },
        }
        _c113 = copy _8;
        if _c113 {
        } else {
          _x114 = &mut _9;
          _u1 = storage_dead::<'static, '_x114, bool>(move _x114);
          _x115 = &mut _8;
          _u1 = storage_dead::<'static, '_x115, bool>(move _x115);
          @out = Result::<()>::Panic;
          return;
        }
        _d116 = &mut (x as B).1;
        _r117 = drop_glue::<'static, '_d116, Box<isize>>(move _d116);
        match _r117 {
          Result::Ok => {
          },
          Result::Panic => {
            _x118 = &mut _9;
            _u1 = storage_dead::<'static, '_x118, bool>(move _x118);
            _x119 = &mut _8;
            _u1 = storage_dead::<'static, '_x119, bool>(move _x119);
            abort;
          },
        }
        _x120 = &mut _9;
        _u1 = storage_dead::<'static, '_x120, bool>(move _x120);
        _x121 = &mut _8;
        _u1 = storage_dead::<'static, '_x121, bool>(move _x121);
        @out = Result::<()>::Panic;
        return;
      },
    }
    _x122 = &mut _y_4;
    _u1 = storage_dead::<'static, '_x122, B>(move _x122);
    _8 = false;
    _9 = false;
    _x123 = &mut x;
    _u1 = storage_dead::<'static, '_x123, B>(move _x123);
    _x124 = &mut _9;
    _u1 = storage_dead::<'static, '_x124, bool>(move _x124);
    _x125 = &mut _8;
    _u1 = storage_dead::<'static, '_x125, bool>(move _x125);
    @out = Result::<()>::Ok(move _0);
    return;
  }

  fn copy_after_assign_after_move<'static>() -> Result<()> {
    let _0: ();
    let x: A;
    let _2: Box<isize>;
    let _3: ();
    let _4: Box<isize>;
    let _5: A;
    let _6: Box<isize>;
    let _7: ();
    let _8: isize;
    let _9: bool;
    let _x0: &'_x0 mut Box<isize>;
    let _u1: ();
    let _r2: Result<()>;
    let _c3: bool;
    let _x4: &'_x4 mut bool;
    let _d5: &'_d5 mut Box<isize>;
    let _r6: Result<()>;
    let _x7: &'_x7 mut bool;
    let _x8: &'_x8 mut bool;
    let _x9: &'_x9 mut Box<isize>;
    let _x10: &'_x10 mut ();
    let _x11: &'_x11 mut Box<isize>;
    let _x12: &'_x12 mut A;
    let _r13: Result<()>;
    let _c14: bool;
    let _x15: &'_x15 mut bool;
    let _d16: &'_d16 mut Box<isize>;
    let _r17: Result<()>;
    let _x18: &'_x18 mut bool;
    let _x19: &'_x19 mut bool;
    let _x20: &'_x20 mut isize;
    let _x21: &'_x21 mut ();
    let _d22: &'_d22 mut Box<isize>;
    let _r23: Result<()>;
    let _x24: &'_x24 mut bool;
    let _x25: &'_x25 mut A;
    let _x26: &'_x26 mut bool;

    _0 = ();
    _9 = false;
    _2 = Box::new(2isize);
    _9 = true;
    x = A(1isize, move _2);
    _x0 = &mut _2;
    _u1 = storage_dead::<'static, '_x0, Box<isize>>(move _x0);
    _9 = false;
    _4 = move (x as A).1;
    _r2 = drop::<'static, Box<isize>>(move _4);
    match _r2 {
      Result::Ok => {
        _3 = move (_r2 as Result::Ok).0;
      },
      Result::Panic => {
        _c3 = copy _9;
        if _c3 {
        } else {
          _x4 = &mut _9;
          _u1 = storage_dead::<'static, '_x4, bool>(move _x4);
          @out = Result::<()>::Panic;
          return;
        }
        _d5 = &mut (x as A).1;
        _r6 = drop_glue::<'static, '_d5, Box<isize>>(move _d5);
        match _r6 {
          Result::Ok => {
          },
          Result::Panic => {
            _x7 = &mut _9;
            _u1 = storage_dead::<'static, '_x7, bool>(move _x7);
            abort;
          },
        }
        _x8 = &mut _9;
        _u1 = storage_dead::<'static, '_x8, bool>(move _x8);
        @out = Result::<()>::Panic;
        return;
      },
    }
    _x9 = &mut _4;
    _u1 = storage_dead::<'static, '_x9, Box<isize>>(move _x9);
    _x10 = &mut _3;
    _u1 = storage_dead::<'static, '_x10, ()>(move _x10);
    _6 = Box::new(4isize);
    _5 = A(3isize, move _6);
    _x11 = &mut _6;
    _u1 = storage_dead::<'static, '_x11, Box<isize>>(move _x11);
    _9 = true;
    x = move _5;
    _x12 = &mut _5;
    _u1 = storage_dead::<'static, '_x12, A>(move _x12);
    _8 = copy *(x as A).1;
    _r13 = drop::<'static, isize>(move _8);
    match _r13 {
      Result::Ok => {
        _7 = move (_r13 as Result::Ok).0;
      },
      Result::Panic => {
        _c14 = copy _9;
        if _c14 {
        } else {
          _x15 = &mut _9;
          _u1 = storage_dead::<'static, '_x15, bool>(move _x15);
          @out = Result::<()>::Panic;
          return;
        }
        _d16 = &mut (x as A).1;
        _r17 = drop_glue::<'static, '_d16, Box<isize>>(move _d16);
        match _r17 {
          Result::Ok => {
          },
          Result::Panic => {
            _x18 = &mut _9;
            _u1 = storage_dead::<'static, '_x18, bool>(move _x18);
            abort;
          },
        }
        _x19 = &mut _9;
        _u1 = storage_dead::<'static, '_x19, bool>(move _x19);
        @out = Result::<()>::Panic;
        return;
      },
    }
    _x20 = &mut _8;
    _u1 = storage_dead::<'static, '_x20, isize>(move _x20);
    _x21 = &mut _7;
    _u1 = storage_dead::<'static, '_x21, ()>(move _x21);
    _0 = ();
    _d22 = &mut (x as A).1;
    _r23 = drop_glue::<'static, '_d22, Box<isize>>(move _d22);
    match _r23 {
      Result::Ok => {
      },
      Result::Panic => {
        _x24 = &mut _9;
        _u1 = storage_dead::<'static, '_x24, bool>(move _x24);
        @out = Result::<()>::Panic;
        return;
      },
    }
    _9 = false;
    _x25 = &mut x;
    _u1 = storage_dead::<'static, '_x25, A>(move _x25);
    _x26 = &mut _9;
    _u1 = storage_dead::<'static, '_x26, bool>(move _x26);
    @out = Result::<()>::Ok(move _0);
    return;
  }

  fn copy_after_assign_after_fu_move<'static>() -> Result<()> {
    let _0: ();
    let x: A;
    let _2: Box<isize>;
    let _y_3: A;
    let _4: A;
    let _5: Box<isize>;
    let _6: ();
    let _7: isize;
    let _8: bool;
    let _x0: &'_x0 mut Box<isize>;
    let _u1: ();
    let _x2: &'_x2 mut Box<isize>;
    let _x3: &'_x3 mut A;
    let _r4: Result<()>;
    let _d5: &'_d5 mut Box<isize>;
    let _r6: Result<()>;
    let _x7: &'_x7 mut bool;
    let _c8: bool;
    let _x9: &'_x9 mut bool;
    let _d10: &'_d10 mut Box<isize>;
    let _r11: Result<()>;
    let _x12: &'_x12 mut bool;
    let _x13: &'_x13 mut bool;
    let _x14: &'_x14 mut isize;
    let _x15: &'_x15 mut ();
    let _d16: &'_d16 mut Box<isize>;
    let _r17: Result<()>;
    let _c18: bool;
    let _x19: &'_x19 mut bool;
    let _d20: &'_d20 mut Box<isize>;
    let _r21: Result<()>;
    let _x22: &'_x22 mut bool;
    let _x23: &'_x23 mut bool;
    let _x24: &'_x24 mut A;
    let _d25: &'_d25 mut Box<isize>;
    let _r26: Result<()>;
    let _x27: &'_x27 mut bool;
    let _x28: &'_x28 mut A;
    let _x29: &'_x29 mut bool;

    _0 = ();
    _8 = false;
    _2 = Box::new(2isize);
    _8 = true;
    x = A(1isize, move _2);
    _x0 = &mut _2;
    _u1 = storage_dead::<'static, '_x0, Box<isize>>(move _x0);
    _8 = false;
    _y_3 = A(3isize, move (x as A).1);
    _5 = Box::new(4isize);
    _4 = A(3isize, move _5);
    _x2 = &mut _5;
    _u1 = storage_dead::<'static, '_x2, Box<isize>>(move _x2);
    _8 = true;
    x = move _4;
    _x3 = &mut _4;
    _u1 = storage_dead::<'static, '_x3, A>(move _x3);
    _7 = copy *(x as A).1;
    _r4 = drop::<'static, isize>(move _7);
    match _r4 {
      Result::Ok => {
        _6 = move (_r4 as Result::Ok).0;
      },
      Result::Panic => {
        _d5 = &mut (_y_3 as A).1;
        _r6 = drop_glue::<'static, '_d5, Box<isize>>(move _d5);
        match _r6 {
          Result::Ok => {
          },
          Result::Panic => {
            _x7 = &mut _8;
            _u1 = storage_dead::<'static, '_x7, bool>(move _x7);
            abort;
          },
        }
        _c8 = copy _8;
        if _c8 {
        } else {
          _x9 = &mut _8;
          _u1 = storage_dead::<'static, '_x9, bool>(move _x9);
          @out = Result::<()>::Panic;
          return;
        }
        _d10 = &mut (x as A).1;
        _r11 = drop_glue::<'static, '_d10, Box<isize>>(move _d10);
        match _r11 {
          Result::Ok => {
          },
          Result::Panic => {
            _x12 = &mut _8;
            _u1 = storage_dead::<'static, '_x12, bool>(move _x12);
            abort;
          },
        }
        _x13 = &mut _8;
        _u1 = storage_dead::<'static, '_x13, bool>(move _x13);
        @out = Result::<()>::Panic;
        return;
      },
    }
    _x14 = &mut _7;
    _u1 = storage_dead::<'static, '_x14, isize>(move _x14);
    _x15 = &mut _6;
    _u1 = storage_dead::<'static, '_x15, ()>(move _x15);
    _0 = ();
    _d16 = &mut (_y_3 as A).1;
    _r17 = drop_glue::<'static, '_d16, Box<isize>>(move _d16);
    match _r17 {
      Result::Ok => {
      },
      Result::Panic => {
        _c18 = copy _8;
        if _c18 {
        } else {
          _x19 = &mut _8;
          _u1 = storage_dead::<'static, '_x19, bool>(move _x19);
          @out = Result::<()>::Panic;
          return;
        }
        _d20 = &mut (x as A).1;
        _r21 = drop_glue::<'static, '_d20, Box<isize>>(move _d20);
        match _r21 {
          Result::Ok => {
          },
          Result::Panic => {
            _x22 = &mut _8;
            _u1 = storage_dead::<'static, '_x22, bool>(move _x22);
            abort;
          },
        }
        _x23 = &mut _8;
        _u1 = storage_dead::<'static, '_x23, bool>(move _x23);
        @out = Result::<()>::Panic;
        return;
      },
    }
    _x24 = &mut _y_3;
    _u1 = storage_dead::<'static, '_x24, A>(move _x24);
    _d25 = &mut (x as A).1;
    _r26 = drop_glue::<'static, '_d25, Box<isize>>(move _d25);
    match _r26 {
      Result::Ok => {
      },
      Result::Panic => {
        _x27 = &mut _8;
        _u1 = storage_dead::<'static, '_x27, bool>(move _x27);
        @out = Result::<()>::Panic;
        return;
      },
    }
    _8 = false;
    _x28 = &mut x;
    _u1 = storage_dead::<'static, '_x28, A>(move _x28);
    _x29 = &mut _8;
    _u1 = storage_dead::<'static, '_x29, bool>(move _x29);
    @out = Result::<()>::Ok(move _0);
    return;
  }

  fn copy_after_field_assign_after_move<'static>() -> Result<()> {
    let _0: ();
    let x: A;
    let _2: Box<isize>;
    let _3: ();
    let _4: Box<isize>;
    let _5: Box<isize>;
    let _6: ();
    let _7: isize;
    let _8: bool;
    let _x0: &'_x0 mut Box<isize>;
    let _u1: ();
    let _r2: Result<()>;
    let _c3: bool;
    let _x4: &'_x4 mut bool;
    let _d5: &'_d5 mut Box<isize>;
    let _r6: Result<()>;
    let _x7: &'_x7 mut bool;
    let _x8: &'_x8 mut bool;
    let _x9: &'_x9 mut Box<isize>;
    let _x10: &'_x10 mut ();
    let _x11: &'_x11 mut Box<isize>;
    let _r12: Result<()>;
    let _c13: bool;
    let _x14: &'_x14 mut bool;
    let _d15: &'_d15 mut Box<isize>;
    let _r16: Result<()>;
    let _x17: &'_x17 mut bool;
    let _x18: &'_x18 mut bool;
    let _x19: &'_x19 mut isize;
    let _x20: &'_x20 mut ();
    let _d21: &'_d21 mut Box<isize>;
    let _r22: Result<()>;
    let _x23: &'_x23 mut bool;
    let _x24: &'_x24 mut A;
    let _x25: &'_x25 mut bool;

    _0 = ();
    _8 = false;
    _2 = Box::new(2isize);
    _8 = true;
    x = A(1isize, move _2);
    _x0 = &mut _2;
    _u1 = storage_dead::<'static, '_x0, Box<isize>>(move _x0);
    _8 = false;
    _4 = move (x as A).1;
    _r2 = drop::<'static, Box<isize>>(move _4);
    match _r2 {
      Result::Ok => {
        _3 = move (_r2 as Result::Ok).0;
      },
      Result::Panic => {
        _c3 = copy _8;
        if _c3 {
        } else {
          _x4 = &mut _8;
          _u1 = storage_dead::<'static, '_x4, bool>(move _x4);
          @out = Result::<()>::Panic;
          return;
        }
        _d5 = &mut (x as A).1;
        _r6 = drop_glue::<'static, '_d5, Box<isize>>(move _d5);
        match _r6 {
          Result::Ok => {
          },
          Result::Panic => {
            _x7 = &mut _8;
            _u1 = storage_dead::<'static, '_x7, bool>(move _x7);
            abort;
          },
        }
        _x8 = &mut _8;
        _u1 = storage_dead::<'static, '_x8, bool>(move _x8);
        @out = Result::<()>::Panic;
        return;
      },
    }
    _x9 = &mut _4;
    _u1 = storage_dead::<'static, '_x9, Box<isize>>(move _x9);
    _x10 = &mut _3;
    _u1 = storage_dead::<'static, '_x10, ()>(move _x10);
    _5 = Box::new(3isize);
    _8 = true;
    (x as A).1 = move _5;
    _x11 = &mut _5;
    _u1 = storage_dead::<'static, '_x11, Box<isize>>(move _x11);
    _7 = copy *(x as A).1;
    _r12 = drop::<'static, isize>(move _7);
    match _r12 {
      Result::Ok => {
        _6 = move (_r12 as Result::Ok).0;
      },
      Result::Panic => {
        _c13 = copy _8;
        if _c13 {
        } else {
          _x14 = &mut _8;
          _u1 = storage_dead::<'static, '_x14, bool>(move _x14);
          @out = Result::<()>::Panic;
          return;
        }
        _d15 = &mut (x as A).1;
        _r16 = drop_glue::<'static, '_d15, Box<isize>>(move _d15);
        match _r16 {
          Result::Ok => {
          },
          Result::Panic => {
            _x17 = &mut _8;
            _u1 = storage_dead::<'static, '_x17, bool>(move _x17);
            abort;
          },
        }
        _x18 = &mut _8;
        _u1 = storage_dead::<'static, '_x18, bool>(move _x18);
        @out = Result::<()>::Panic;
        return;
      },
    }
    _x19 = &mut _7;
    _u1 = storage_dead::<'static, '_x19, isize>(move _x19);
    _x20 = &mut _6;
    _u1 = storage_dead::<'static, '_x20, ()>(move _x20);
    _0 = ();
    _d21 = &mut (x as A).1;
    _r22 = drop_glue::<'static, '_d21, Box<isize>>(move _d21);
    match _r22 {
      Result::Ok => {
      },
      Result::Panic => {
        _x23 = &mut _8;
        _u1 = storage_dead::<'static, '_x23, bool>(move _x23);
        @out = Result::<()>::Panic;
        return;
      },
    }
    _8 = false;
    _x24 = &mut x;
    _u1 = storage_dead::<'static, '_x24, A>(move _x24);
    _x25 = &mut _8;
    _u1 = storage_dead::<'static, '_x25, bool>(move _x25);
    @out = Result::<()>::Ok(move _0);
    return;
  }

  fn copy_after_field_assign_after_fu_move<'static>() -> Result<()> {
    let _0: ();
    let x: A;
    let _2: Box<isize>;
    let _y_3: A;
    let _4: Box<isize>;
    let _5: ();
    let _6: isize;
    let _7: bool;
    let _x0: &'_x0 mut Box<isize>;
    let _u1: ();
    let _x2: &'_x2 mut Box<isize>;
    let _r3: Result<()>;
    let _d4: &'_d4 mut Box<isize>;
    let _r5: Result<()>;
    let _x6: &'_x6 mut bool;
    let _c7: bool;
    let _x8: &'_x8 mut bool;
    let _d9: &'_d9 mut Box<isize>;
    let _r10: Result<()>;
    let _x11: &'_x11 mut bool;
    let _x12: &'_x12 mut bool;
    let _x13: &'_x13 mut isize;
    let _x14: &'_x14 mut ();
    let _d15: &'_d15 mut Box<isize>;
    let _r16: Result<()>;
    let _c17: bool;
    let _x18: &'_x18 mut bool;
    let _d19: &'_d19 mut Box<isize>;
    let _r20: Result<()>;
    let _x21: &'_x21 mut bool;
    let _x22: &'_x22 mut bool;
    let _x23: &'_x23 mut A;
    let _d24: &'_d24 mut Box<isize>;
    let _r25: Result<()>;
    let _x26: &'_x26 mut bool;
    let _x27: &'_x27 mut A;
    let _x28: &'_x28 mut bool;

    _0 = ();
    _7 = false;
    _2 = Box::new(2isize);
    _7 = true;
    x = A(1isize, move _2);
    _x0 = &mut _2;
    _u1 = storage_dead::<'static, '_x0, Box<isize>>(move _x0);
    _7 = false;
    _y_3 = A(3isize, move (x as A).1);
    _4 = Box::new(3isize);
    _7 = true;
    (x as A).1 = move _4;
    _x2 = &mut _4;
    _u1 = storage_dead::<'static, '_x2, Box<isize>>(move _x2);
    _6 = copy *(x as A).1;
    _r3 = drop::<'static, isize>(move _6);
    match _r3 {
      Result::Ok => {
        _5 = move (_r3 as Result::Ok).0;
      },
      Result::Panic => {
        _d4 = &mut (_y_3 as A).1;
        _r5 = drop_glue::<'static, '_d4, Box<isize>>(move _d4);
        match _r5 {
          Result::Ok => {
          },
          Result::Panic => {
            _x6 = &mut _7;
            _u1 = storage_dead::<'static, '_x6, bool>(move _x6);
            abort;
          },
        }
        _c7 = copy _7;
        if _c7 {
        } else {
          _x8 = &mut _7;
          _u1 = storage_dead::<'static, '_x8, bool>(move _x8);
          @out = Result::<()>::Panic;
          return;
        }
        _d9 = &mut (x as A).1;
        _r10 = drop_glue::<'static, '_d9, Box<isize>>(move _d9);
        match _r10 {
          Result::Ok => {
          },
          Result::Panic => {
            _x11 = &mut _7;
            _u1 = storage_dead::<'static, '_x11, bool>(move _x11);
            abort;
          },
        }
        _x12 = &mut _7;
        _u1 = storage_dead::<'static, '_x12, bool>(move _x12);
        @out = Result::<()>::Panic;
        return;
      },
    }
    _x13 = &mut _6;
    _u1 = storage_dead::<'static, '_x13, isize>(move _x13);
    _x14 = &mut _5;
    _u1 = storage_dead::<'static, '_x14, ()>(move _x14);
    _0 = ();
    _d15 = &mut (_y_3 as A).1;
    _r16 = drop_glue::<'static, '_d15, Box<isize>>(move _d15);
    match _r16 {
      Result::Ok => {
      },
      Result::Panic => {
        _c17 = copy _7;
        if _c17 {
        } else {
          _x18 = &mut _7;
          _u1 = storage_dead::<'static, '_x18, bool>(move _x18);
          @out = Result::<()>::Panic;
          return;
        }
        _d19 = &mut (x as A).1;
        _r20 = drop_glue::<'static, '_d19, Box<isize>>(move _d19);
        match _r20 {
          Result::Ok => {
          },
          Result::Panic => {
            _x21 = &mut _7;
            _u1 = storage_dead::<'static, '_x21, bool>(move _x21);
            abort;
          },
        }
        _x22 = &mut _7;
        _u1 = storage_dead::<'static, '_x22, bool>(move _x22);
        @out = Result::<()>::Panic;
        return;
      },
    }
    _x23 = &mut _y_3;
    _u1 = storage_dead::<'static, '_x23, A>(move _x23);
    _d24 = &mut (x as A).1;
    _r25 = drop_glue::<'static, '_d24, Box<isize>>(move _d24);
    match _r25 {
      Result::Ok => {
      },
      Result::Panic => {
        _x26 = &mut _7;
        _u1 = storage_dead::<'static, '_x26, bool>(move _x26);
        @out = Result::<()>::Panic;
        return;
      },
    }
    _7 = false;
    _x27 = &mut x;
    _u1 = storage_dead::<'static, '_x27, A>(move _x27);
    _x28 = &mut _7;
    _u1 = storage_dead::<'static, '_x28, bool>(move _x28);
    @out = Result::<()>::Ok(move _0);
    return;
  }

  fn borrow_after_assign_after_move<'static>() -> Result<()> {
    let _0: ();
    let x: A;
    let _2: Box<isize>;
    let _3: ();
    let _4: Box<isize>;
    let _5: A;
    let _6: Box<isize>;
    let p: &'_1 Box<isize>;
    let _8: ();
    let _9: isize;
    let _10: bool;
    let _x0: &'_x0 mut Box<isize>;
    let _u1: ();
    let _r2: Result<()>;
    let _c3: bool;
    let _x4: &'_x4 mut bool;
    let _d5: &'_d5 mut Box<isize>;
    let _r6: Result<()>;
    let _x7: &'_x7 mut bool;
    let _x8: &'_x8 mut bool;
    let _x9: &'_x9 mut Box<isize>;
    let _x10: &'_x10 mut ();
    let _x11: &'_x11 mut Box<isize>;
    let _x12: &'_x12 mut A;
    let _r13: Result<()>;
    let _c14: bool;
    let _x15: &'_x15 mut bool;
    let _d16: &'_d16 mut Box<isize>;
    let _r17: Result<()>;
    let _x18: &'_x18 mut bool;
    let _x19: &'_x19 mut bool;
    let _x20: &'_x20 mut isize;
    let _x21: &'_x21 mut ();
    let _x22: &'_x22 mut &'_1 Box<isize>;
    let _d23: &'_d23 mut Box<isize>;
    let _r24: Result<()>;
    let _x25: &'_x25 mut bool;
    let _x26: &'_x26 mut A;
    let _x27: &'_x27 mut bool;

    _0 = ();
    _10 = false;
    _2 = Box::new(2isize);
    _10 = true;
    x = A(1isize, move _2);
    _x0 = &mut _2;
    _u1 = storage_dead::<'static, '_x0, Box<isize>>(move _x0);
    _10 = false;
    _4 = move (x as A).1;
    _r2 = drop::<'static, Box<isize>>(move _4);
    match _r2 {
      Result::Ok => {
        _3 = move (_r2 as Result::Ok).0;
      },
      Result::Panic => {
        _c3 = copy _10;
        if _c3 {
        } else {
          _x4 = &mut _10;
          _u1 = storage_dead::<'static, '_x4, bool>(move _x4);
          @out = Result::<()>::Panic;
          return;
        }
        _d5 = &mut (x as A).1;
        _r6 = drop_glue::<'static, '_d5, Box<isize>>(move _d5);
        match _r6 {
          Result::Ok => {
          },
          Result::Panic => {
            _x7 = &mut _10;
            _u1 = storage_dead::<'static, '_x7, bool>(move _x7);
            abort;
          },
        }
        _x8 = &mut _10;
        _u1 = storage_dead::<'static, '_x8, bool>(move _x8);
        @out = Result::<()>::Panic;
        return;
      },
    }
    _x9 = &mut _4;
    _u1 = storage_dead::<'static, '_x9, Box<isize>>(move _x9);
    _x10 = &mut _3;
    _u1 = storage_dead::<'static, '_x10, ()>(move _x10);
    _6 = Box::new(4isize);
    _5 = A(3isize, move _6);
    _x11 = &mut _6;
    _u1 = storage_dead::<'static, '_x11, Box<isize>>(move _x11);
    _10 = true;
    x = move _5;
    _x12 = &mut _5;
    _u1 = storage_dead::<'static, '_x12, A>(move _x12);
    p = &(x as A).1;
    _9 = copy *(*p);
    _r13 = drop::<'static, isize>(move _9);
    match _r13 {
      Result::Ok => {
        _8 = move (_r13 as Result::Ok).0;
      },
      Result::Panic => {
        _c14 = copy _10;
        if _c14 {
        } else {
          _x15 = &mut _10;
          _u1 = storage_dead::<'static, '_x15, bool>(move _x15);
          @out = Result::<()>::Panic;
          return;
        }
        _d16 = &mut (x as A).1;
        _r17 = drop_glue::<'static, '_d16, Box<isize>>(move _d16);
        match _r17 {
          Result::Ok => {
          },
          Result::Panic => {
            _x18 = &mut _10;
            _u1 = storage_dead::<'static, '_x18, bool>(move _x18);
            abort;
          },
        }
        _x19 = &mut _10;
        _u1 = storage_dead::<'static, '_x19, bool>(move _x19);
        @out = Result::<()>::Panic;
        return;
      },
    }
    _x20 = &mut _9;
    _u1 = storage_dead::<'static, '_x20, isize>(move _x20);
    _x21 = &mut _8;
    _u1 = storage_dead::<'static, '_x21, ()>(move _x21);
    _0 = ();
    _x22 = &mut p;
    _u1 = storage_dead::<'static, '_x22, &'_1 Box<isize>>(move _x22);
    _d23 = &mut (x as A).1;
    _r24 = drop_glue::<'static, '_d23, Box<isize>>(move _d23);
    match _r24 {
      Result::Ok => {
      },
      Result::Panic => {
        _x25 = &mut _10;
        _u1 = storage_dead::<'static, '_x25, bool>(move _x25);
        @out = Result::<()>::Panic;
        return;
      },
    }
    _10 = false;
    _x26 = &mut x;
    _u1 = storage_dead::<'static, '_x26, A>(move _x26);
    _x27 = &mut _10;
    _u1 = storage_dead::<'static, '_x27, bool>(move _x27);
    @out = Result::<()>::Ok(move _0);
    return;
  }

  fn borrow_after_assign_after_fu_move<'static>() -> Result<()> {
    let _0: ();
    let x: A;
    let _2: Box<isize>;
    let _y_3: A;
    let _4: A;
    let _5: Box<isize>;
    let p: &'_1 Box<isize>;
    let _7: ();
    let _8: isize;
    let _9: bool;
    let _x0: &'_x0 mut Box<isize>;
    let _u1: ();
    let _x2: &'_x2 mut Box<isize>;
    let _x3: &'_x3 mut A;
    let _r4: Result<()>;
    let _d5: &'_d5 mut Box<isize>;
    let _r6: Result<()>;
    let _x7: &'_x7 mut bool;
    let _c8: bool;
    let _x9: &'_x9 mut bool;
    let _d10: &'_d10 mut Box<isize>;
    let _r11: Result<()>;
    let _x12: &'_x12 mut bool;
    let _x13: &'_x13 mut bool;
    let _x14: &'_x14 mut isize;
    let _x15: &'_x15 mut ();
    let _x16: &'_x16 mut &'_1 Box<isize>;
    let _d17: &'_d17 mut Box<isize>;
    let _r18: Result<()>;
    let _c19: bool;
    let _x20: &'_x20 mut bool;
    let _d21: &'_d21 mut Box<isize>;
    let _r22: Result<()>;
    let _x23: &'_x23 mut bool;
    let _x24: &'_x24 mut bool;
    let _x25: &'_x25 mut A;
    let _d26: &'_d26 mut Box<isize>;
    let _r27: Result<()>;
    let _x28: &'_x28 mut bool;
    let _x29: &'_x29 mut A;
    let _x30: &'_x30 mut bool;

    _0 = ();
    _9 = false;
    _2 = Box::new(2isize);
    _9 = true;
    x = A(1isize, move _2);
    _x0 = &mut _2;
    _u1 = storage_dead::<'static, '_x0, Box<isize>>(move _x0);
    _9 = false;
    _y_3 = A(3isize, move (x as A).1);
    _5 = Box::new(4isize);
    _4 = A(3isize, move _5);
    _x2 = &mut _5;
    _u1 = storage_dead::<'static, '_x2, Box<isize>>(move _x2);
    _9 = true;
    x = move _4;
    _x3 = &mut _4;
    _u1 = storage_dead::<'static, '_x3, A>(move _x3);
    p = &(x as A).1;
    _8 = copy *(*p);
    _r4 = drop::<'static, isize>(move _8);
    match _r4 {
      Result::Ok => {
        _7 = move (_r4 as Result::Ok).0;
      },
      Result::Panic => {
        _d5 = &mut (_y_3 as A).1;
        _r6 = drop_glue::<'static, '_d5, Box<isize>>(move _d5);
        match _r6 {
          Result::Ok => {
          },
          Result::Panic => {
            _x7 = &mut _9;
            _u1 = storage_dead::<'static, '_x7, bool>(move _x7);
            abort;
          },
        }
        _c8 = copy _9;
        if _c8 {
        } else {
          _x9 = &mut _9;
          _u1 = storage_dead::<'static, '_x9, bool>(move _x9);
          @out = Result::<()>::Panic;
          return;
        }
        _d10 = &mut (x as A).1;
        _r11 = drop_glue::<'static, '_d10, Box<isize>>(move _d10);
        match _r11 {
          Result::Ok => {
          },
          Result::Panic => {
            _x12 = &mut _9;
            _u1 = storage_dead::<'static, '_x12, bool>(move _x12);
            abort;
          },
        }
        _x13 = &mut _9;
        _u1 = storage_dead::<'static, '_x13, bool>(move _x13);
        @out = Result::<()>::Panic;
        return;
      },
    }
    _x14 = &mut _8;
    _u1 = storage_dead::<'static, '_x14, isize>(move _x14);
    _x15 = &mut _7;
    _u1 = storage_dead::<'static, '_x15, ()>(move _x15);
    _0 = ();
    _x16 = &mut p;
    _u1 = storage_dead::<'static, '_x16, &'_1 Box<isize>>(move _x16);
    _d17 = &mut (_y_3 as A).1;
    _r18 = drop_glue::<'static, '_d17, Box<isize>>(move _d17);
    match _r18 {
      Result::Ok => {
      },
      Result::Panic => {
        _c19 = copy _9;
        if _c19 {
        } else {
          _x20 = &mut _9;
          _u1 = storage_dead::<'static, '_x20, bool>(move _x20);
          @out = Result::<()>::Panic;
          return;
        }
        _d21 = &mut (x as A).1;
        _r22 = drop_glue::<'static, '_d21, Box<isize>>(move _d21);
        match _r22 {
          Result::Ok => {
          },
          Result::Panic => {
            _x23 = &mut _9;
            _u1 = storage_dead::<'static, '_x23, bool>(move _x23);
            abort;
          },
        }
        _x24 = &mut _9;
        _u1 = storage_dead::<'static, '_x24, bool>(move _x24);
        @out = Result::<()>::Panic;
        return;
      },
    }
    _x25 = &mut _y_3;
    _u1 = storage_dead::<'static, '_x25, A>(move _x25);
    _d26 = &mut (x as A).1;
    _r27 = drop_glue::<'static, '_d26, Box<isize>>(move _d26);
    match _r27 {
      Result::Ok => {
      },
      Result::Panic => {
        _x28 = &mut _9;
        _u1 = storage_dead::<'static, '_x28, bool>(move _x28);
        @out = Result::<()>::Panic;
        return;
      },
    }
    _9 = false;
    _x29 = &mut x;
    _u1 = storage_dead::<'static, '_x29, A>(move _x29);
    _x30 = &mut _9;
    _u1 = storage_dead::<'static, '_x30, bool>(move _x30);
    @out = Result::<()>::Ok(move _0);
    return;
  }

  fn borrow_after_field_assign_after_move<'static>() -> Result<()> {
    let _0: ();
    let x: A;
    let _2: Box<isize>;
    let _3: ();
    let _4: Box<isize>;
    let _5: Box<isize>;
    let p: &'_1 Box<isize>;
    let _7: ();
    let _8: isize;
    let _9: bool;
    let _x0: &'_x0 mut Box<isize>;
    let _u1: ();
    let _r2: Result<()>;
    let _c3: bool;
    let _x4: &'_x4 mut bool;
    let _d5: &'_d5 mut Box<isize>;
    let _r6: Result<()>;
    let _x7: &'_x7 mut bool;
    let _x8: &'_x8 mut bool;
    let _x9: &'_x9 mut Box<isize>;
    let _x10: &'_x10 mut ();
    let _x11: &'_x11 mut Box<isize>;
    let _r12: Result<()>;
    let _c13: bool;
    let _x14: &'_x14 mut bool;
    let _d15: &'_d15 mut Box<isize>;
    let _r16: Result<()>;
    let _x17: &'_x17 mut bool;
    let _x18: &'_x18 mut bool;
    let _x19: &'_x19 mut isize;
    let _x20: &'_x20 mut ();
    let _x21: &'_x21 mut &'_1 Box<isize>;
    let _d22: &'_d22 mut Box<isize>;
    let _r23: Result<()>;
    let _x24: &'_x24 mut bool;
    let _x25: &'_x25 mut A;
    let _x26: &'_x26 mut bool;

    _0 = ();
    _9 = false;
    _2 = Box::new(2isize);
    _9 = true;
    x = A(1isize, move _2);
    _x0 = &mut _2;
    _u1 = storage_dead::<'static, '_x0, Box<isize>>(move _x0);
    _9 = false;
    _4 = move (x as A).1;
    _r2 = drop::<'static, Box<isize>>(move _4);
    match _r2 {
      Result::Ok => {
        _3 = move (_r2 as Result::Ok).0;
      },
      Result::Panic => {
        _c3 = copy _9;
        if _c3 {
        } else {
          _x4 = &mut _9;
          _u1 = storage_dead::<'static, '_x4, bool>(move _x4);
          @out = Result::<()>::Panic;
          return;
        }
        _d5 = &mut (x as A).1;
        _r6 = drop_glue::<'static, '_d5, Box<isize>>(move _d5);
        match _r6 {
          Result::Ok => {
          },
          Result::Panic => {
            _x7 = &mut _9;
            _u1 = storage_dead::<'static, '_x7, bool>(move _x7);
            abort;
          },
        }
        _x8 = &mut _9;
        _u1 = storage_dead::<'static, '_x8, bool>(move _x8);
        @out = Result::<()>::Panic;
        return;
      },
    }
    _x9 = &mut _4;
    _u1 = storage_dead::<'static, '_x9, Box<isize>>(move _x9);
    _x10 = &mut _3;
    _u1 = storage_dead::<'static, '_x10, ()>(move _x10);
    _5 = Box::new(3isize);
    _9 = true;
    (x as A).1 = move _5;
    _x11 = &mut _5;
    _u1 = storage_dead::<'static, '_x11, Box<isize>>(move _x11);
    p = &(x as A).1;
    _8 = copy *(*p);
    _r12 = drop::<'static, isize>(move _8);
    match _r12 {
      Result::Ok => {
        _7 = move (_r12 as Result::Ok).0;
      },
      Result::Panic => {
        _c13 = copy _9;
        if _c13 {
        } else {
          _x14 = &mut _9;
          _u1 = storage_dead::<'static, '_x14, bool>(move _x14);
          @out = Result::<()>::Panic;
          return;
        }
        _d15 = &mut (x as A).1;
        _r16 = drop_glue::<'static, '_d15, Box<isize>>(move _d15);
        match _r16 {
          Result::Ok => {
          },
          Result::Panic => {
            _x17 = &mut _9;
            _u1 = storage_dead::<'static, '_x17, bool>(move _x17);
            abort;
          },
        }
        _x18 = &mut _9;
        _u1 = storage_dead::<'static, '_x18, bool>(move _x18);
        @out = Result::<()>::Panic;
        return;
      },
    }
    _x19 = &mut _8;
    _u1 = storage_dead::<'static, '_x19, isize>(move _x19);
    _x20 = &mut _7;
    _u1 = storage_dead::<'static, '_x20, ()>(move _x20);
    _0 = ();
    _x21 = &mut p;
    _u1 = storage_dead::<'static, '_x21, &'_1 Box<isize>>(move _x21);
    _d22 = &mut (x as A).1;
    _r23 = drop_glue::<'static, '_d22, Box<isize>>(move _d22);
    match _r23 {
      Result::Ok => {
      },
      Result::Panic => {
        _x24 = &mut _9;
        _u1 = storage_dead::<'static, '_x24, bool>(move _x24);
        @out = Result::<()>::Panic;
        return;
      },
    }
    _9 = false;
    _x25 = &mut x;
    _u1 = storage_dead::<'static, '_x25, A>(move _x25);
    _x26 = &mut _9;
    _u1 = storage_dead::<'static, '_x26, bool>(move _x26);
    @out = Result::<()>::Ok(move _0);
    return;
  }

  fn borrow_after_field_assign_after_fu_move<'static>() -> Result<()> {
    let _0: ();
    let x: A;
    let _2: Box<isize>;
    let _y_3: A;
    let _4: Box<isize>;
    let p: &'_1 Box<isize>;
    let _6: ();
    let _7: isize;
    let _8: bool;
    let _x0: &'_x0 mut Box<isize>;
    let _u1: ();
    let _x2: &'_x2 mut Box<isize>;
    let _r3: Result<()>;
    let _d4: &'_d4 mut Box<isize>;
    let _r5: Result<()>;
    let _x6: &'_x6 mut bool;
    let _c7: bool;
    let _x8: &'_x8 mut bool;
    let _d9: &'_d9 mut Box<isize>;
    let _r10: Result<()>;
    let _x11: &'_x11 mut bool;
    let _x12: &'_x12 mut bool;
    let _x13: &'_x13 mut isize;
    let _x14: &'_x14 mut ();
    let _x15: &'_x15 mut &'_1 Box<isize>;
    let _d16: &'_d16 mut Box<isize>;
    let _r17: Result<()>;
    let _c18: bool;
    let _x19: &'_x19 mut bool;
    let _d20: &'_d20 mut Box<isize>;
    let _r21: Result<()>;
    let _x22: &'_x22 mut bool;
    let _x23: &'_x23 mut bool;
    let _x24: &'_x24 mut A;
    let _d25: &'_d25 mut Box<isize>;
    let _r26: Result<()>;
    let _x27: &'_x27 mut bool;
    let _x28: &'_x28 mut A;
    let _x29: &'_x29 mut bool;

    _0 = ();
    _8 = false;
    _2 = Box::new(2isize);
    _8 = true;
    x = A(1isize, move _2);
    _x0 = &mut _2;
    _u1 = storage_dead::<'static, '_x0, Box<isize>>(move _x0);
    _8 = false;
    _y_3 = A(3isize, move (x as A).1);
    _4 = Box::new(3isize);
    _8 = true;
    (x as A).1 = move _4;
    _x2 = &mut _4;
    _u1 = storage_dead::<'static, '_x2, Box<isize>>(move _x2);
    p = &(x as A).1;
    _7 = copy *(*p);
    _r3 = drop::<'static, isize>(move _7);
    match _r3 {
      Result::Ok => {
        _6 = move (_r3 as Result::Ok).0;
      },
      Result::Panic => {
        _d4 = &mut (_y_3 as A).1;
        _r5 = drop_glue::<'static, '_d4, Box<isize>>(move _d4);
        match _r5 {
          Result::Ok => {
          },
          Result::Panic => {
            _x6 = &mut _8;
            _u1 = storage_dead::<'static, '_x6, bool>(move _x6);
            abort;
          },
        }
        _c7 = copy _8;
        if _c7 {
        } else {
          _x8 = &mut _8;
          _u1 = storage_dead::<'static, '_x8, bool>(move _x8);
          @out = Result::<()>::Panic;
          return;
        }
        _d9 = &mut (x as A).1;
        _r10 = drop_glue::<'static, '_d9, Box<isize>>(move _d9);
        match _r10 {
          Result::Ok => {
          },
          Result::Panic => {
            _x11 = &mut _8;
            _u1 = storage_dead::<'static, '_x11, bool>(move _x11);
            abort;
          },
        }
        _x12 = &mut _8;
        _u1 = storage_dead::<'static, '_x12, bool>(move _x12);
        @out = Result::<()>::Panic;
        return;
      },
    }
    _x13 = &mut _7;
    _u1 = storage_dead::<'static, '_x13, isize>(move _x13);
    _x14 = &mut _6;
    _u1 = storage_dead::<'static, '_x14, ()>(move _x14);
    _0 = ();
    _x15 = &mut p;
    _u1 = storage_dead::<'static, '_x15, &'_1 Box<isize>>(move _x15);
    _d16 = &mut (_y_3 as A).1;
    _r17 = drop_glue::<'static, '_d16, Box<isize>>(move _d16);
    match _r17 {
      Result::Ok => {
      },
      Result::Panic => {
        _c18 = copy _8;
        if _c18 {
        } else {
          _x19 = &mut _8;
          _u1 = storage_dead::<'static, '_x19, bool>(move _x19);
          @out = Result::<()>::Panic;
          return;
        }
        _d20 = &mut (x as A).1;
        _r21 = drop_glue::<'static, '_d20, Box<isize>>(move _d20);
        match _r21 {
          Result::Ok => {
          },
          Result::Panic => {
            _x22 = &mut _8;
            _u1 = storage_dead::<'static, '_x22, bool>(move _x22);
            abort;
          },
        }
        _x23 = &mut _8;
        _u1 = storage_dead::<'static, '_x23, bool>(move _x23);
        @out = Result::<()>::Panic;
        return;
      },
    }
    _x24 = &mut _y_3;
    _u1 = storage_dead::<'static, '_x24, A>(move _x24);
    _d25 = &mut (x as A).1;
    _r26 = drop_glue::<'static, '_d25, Box<isize>>(move _d25);
    match _r26 {
      Result::Ok => {
      },
      Result::Panic => {
        _x27 = &mut _8;
        _u1 = storage_dead::<'static, '_x27, bool>(move _x27);
        @out = Result::<()>::Panic;
        return;
      },
    }
    _8 = false;
    _x28 = &mut x;
    _u1 = storage_dead::<'static, '_x28, A>(move _x28);
    _x29 = &mut _8;
    _u1 = storage_dead::<'static, '_x29, bool>(move _x29);
    @out = Result::<()>::Ok(move _0);
    return;
  }

  fn move_after_assign_after_move<'static>() -> Result<()> {
    let _0: ();
    let x: A;
    let _2: Box<isize>;
    let _y_3: Box<isize>;
    let _4: A;
    let _5: Box<isize>;
    let _6: ();
    let _7: Box<isize>;
    let _8: bool;
    let _x0: &'_x0 mut Box<isize>;
    let _u1: ();
    let _x2: &'_x2 mut Box<isize>;
    let _x3: &'_x3 mut A;
    let _r4: Result<()>;
    let _d5: &'_d5 mut Box<isize>;
    let _r6: Result<()>;
    let _x7: &'_x7 mut bool;
    let _c8: bool;
    let _x9: &'_x9 mut bool;
    let _d10: &'_d10 mut Box<isize>;
    let _r11: Result<()>;
    let _x12: &'_x12 mut bool;
    let _x13: &'_x13 mut bool;
    let _x14: &'_x14 mut Box<isize>;
    let _x15: &'_x15 mut ();
    let _d16: &'_d16 mut Box<isize>;
    let _r17: Result<()>;
    let _c18: bool;
    let _x19: &'_x19 mut bool;
    let _d20: &'_d20 mut Box<isize>;
    let _r21: Result<()>;
    let _x22: &'_x22 mut bool;
    let _x23: &'_x23 mut bool;
    let _x24: &'_x24 mut Box<isize>;
    let _x25: &'_x25 mut A;
    let _x26: &'_x26 mut bool;

    _0 = ();
    _8 = false;
    _2 = Box::new(2isize);
    _8 = true;
    x = A(1isize, move _2);
    _x0 = &mut _2;
    _u1 = storage_dead::<'static, '_x0, Box<isize>>(move _x0);
    _8 = false;
    _y_3 = move (x as A).1;
    _5 = Box::new(4isize);
    _4 = A(3isize, move _5);
    _x2 = &mut _5;
    _u1 = storage_dead::<'static, '_x2, Box<isize>>(move _x2);
    _8 = true;
    x = move _4;
    _x3 = &mut _4;
    _u1 = storage_dead::<'static, '_x3, A>(move _x3);
    _8 = false;
    _7 = move (x as A).1;
    _r4 = drop::<'static, Box<isize>>(move _7);
    match _r4 {
      Result::Ok => {
        _6 = move (_r4 as Result::Ok).0;
      },
      Result::Panic => {
        _d5 = &mut _y_3;
        _r6 = drop_glue::<'static, '_d5, Box<isize>>(move _d5);
        match _r6 {
          Result::Ok => {
          },
          Result::Panic => {
            _x7 = &mut _8;
            _u1 = storage_dead::<'static, '_x7, bool>(move _x7);
            abort;
          },
        }
        _c8 = copy _8;
        if _c8 {
        } else {
          _x9 = &mut _8;
          _u1 = storage_dead::<'static, '_x9, bool>(move _x9);
          @out = Result::<()>::Panic;
          return;
        }
        _d10 = &mut (x as A).1;
        _r11 = drop_glue::<'static, '_d10, Box<isize>>(move _d10);
        match _r11 {
          Result::Ok => {
          },
          Result::Panic => {
            _x12 = &mut _8;
            _u1 = storage_dead::<'static, '_x12, bool>(move _x12);
            abort;
          },
        }
        _x13 = &mut _8;
        _u1 = storage_dead::<'static, '_x13, bool>(move _x13);
        @out = Result::<()>::Panic;
        return;
      },
    }
    _x14 = &mut _7;
    _u1 = storage_dead::<'static, '_x14, Box<isize>>(move _x14);
    _x15 = &mut _6;
    _u1 = storage_dead::<'static, '_x15, ()>(move _x15);
    _0 = ();
    _d16 = &mut _y_3;
    _r17 = drop_glue::<'static, '_d16, Box<isize>>(move _d16);
    match _r17 {
      Result::Ok => {
      },
      Result::Panic => {
        _c18 = copy _8;
        if _c18 {
        } else {
          _x19 = &mut _8;
          _u1 = storage_dead::<'static, '_x19, bool>(move _x19);
          @out = Result::<()>::Panic;
          return;
        }
        _d20 = &mut (x as A).1;
        _r21 = drop_glue::<'static, '_d20, Box<isize>>(move _d20);
        match _r21 {
          Result::Ok => {
          },
          Result::Panic => {
            _x22 = &mut _8;
            _u1 = storage_dead::<'static, '_x22, bool>(move _x22);
            abort;
          },
        }
        _x23 = &mut _8;
        _u1 = storage_dead::<'static, '_x23, bool>(move _x23);
        @out = Result::<()>::Panic;
        return;
      },
    }
    _x24 = &mut _y_3;
    _u1 = storage_dead::<'static, '_x24, Box<isize>>(move _x24);
    _8 = false;
    _x25 = &mut x;
    _u1 = storage_dead::<'static, '_x25, A>(move _x25);
    _x26 = &mut _8;
    _u1 = storage_dead::<'static, '_x26, bool>(move _x26);
    @out = Result::<()>::Ok(move _0);
    return;
  }

  fn move_after_assign_after_fu_move<'static>() -> Result<()> {
    let _0: ();
    let x: A;
    let _2: Box<isize>;
    let _y_3: A;
    let _4: A;
    let _5: Box<isize>;
    let _6: ();
    let _7: Box<isize>;
    let _8: bool;
    let _x0: &'_x0 mut Box<isize>;
    let _u1: ();
    let _x2: &'_x2 mut Box<isize>;
    let _x3: &'_x3 mut A;
    let _r4: Result<()>;
    let _d5: &'_d5 mut Box<isize>;
    let _r6: Result<()>;
    let _x7: &'_x7 mut bool;
    let _c8: bool;
    let _x9: &'_x9 mut bool;
    let _d10: &'_d10 mut Box<isize>;
    let _r11: Result<()>;
    let _x12: &'_x12 mut bool;
    let _x13: &'_x13 mut bool;
    let _x14: &'_x14 mut Box<isize>;
    let _x15: &'_x15 mut ();
    let _d16: &'_d16 mut Box<isize>;
    let _r17: Result<()>;
    let _c18: bool;
    let _x19: &'_x19 mut bool;
    let _d20: &'_d20 mut Box<isize>;
    let _r21: Result<()>;
    let _x22: &'_x22 mut bool;
    let _x23: &'_x23 mut bool;
    let _x24: &'_x24 mut A;
    let _x25: &'_x25 mut A;
    let _x26: &'_x26 mut bool;

    _0 = ();
    _8 = false;
    _2 = Box::new(2isize);
    _8 = true;
    x = A(1isize, move _2);
    _x0 = &mut _2;
    _u1 = storage_dead::<'static, '_x0, Box<isize>>(move _x0);
    _8 = false;
    _y_3 = A(3isize, move (x as A).1);
    _5 = Box::new(4isize);
    _4 = A(3isize, move _5);
    _x2 = &mut _5;
    _u1 = storage_dead::<'static, '_x2, Box<isize>>(move _x2);
    _8 = true;
    x = move _4;
    _x3 = &mut _4;
    _u1 = storage_dead::<'static, '_x3, A>(move _x3);
    _8 = false;
    _7 = move (x as A).1;
    _r4 = drop::<'static, Box<isize>>(move _7);
    match _r4 {
      Result::Ok => {
        _6 = move (_r4 as Result::Ok).0;
      },
      Result::Panic => {
        _d5 = &mut (_y_3 as A).1;
        _r6 = drop_glue::<'static, '_d5, Box<isize>>(move _d5);
        match _r6 {
          Result::Ok => {
          },
          Result::Panic => {
            _x7 = &mut _8;
            _u1 = storage_dead::<'static, '_x7, bool>(move _x7);
            abort;
          },
        }
        _c8 = copy _8;
        if _c8 {
        } else {
          _x9 = &mut _8;
          _u1 = storage_dead::<'static, '_x9, bool>(move _x9);
          @out = Result::<()>::Panic;
          return;
        }
        _d10 = &mut (x as A).1;
        _r11 = drop_glue::<'static, '_d10, Box<isize>>(move _d10);
        match _r11 {
          Result::Ok => {
          },
          Result::Panic => {
            _x12 = &mut _8;
            _u1 = storage_dead::<'static, '_x12, bool>(move _x12);
            abort;
          },
        }
        _x13 = &mut _8;
        _u1 = storage_dead::<'static, '_x13, bool>(move _x13);
        @out = Result::<()>::Panic;
        return;
      },
    }
    _x14 = &mut _7;
    _u1 = storage_dead::<'static, '_x14, Box<isize>>(move _x14);
    _x15 = &mut _6;
    _u1 = storage_dead::<'static, '_x15, ()>(move _x15);
    _0 = ();
    _d16 = &mut (_y_3 as A).1;
    _r17 = drop_glue::<'static, '_d16, Box<isize>>(move _d16);
    match _r17 {
      Result::Ok => {
      },
      Result::Panic => {
        _c18 = copy _8;
        if _c18 {
        } else {
          _x19 = &mut _8;
          _u1 = storage_dead::<'static, '_x19, bool>(move _x19);
          @out = Result::<()>::Panic;
          return;
        }
        _d20 = &mut (x as A).1;
        _r21 = drop_glue::<'static, '_d20, Box<isize>>(move _d20);
        match _r21 {
          Result::Ok => {
          },
          Result::Panic => {
            _x22 = &mut _8;
            _u1 = storage_dead::<'static, '_x22, bool>(move _x22);
            abort;
          },
        }
        _x23 = &mut _8;
        _u1 = storage_dead::<'static, '_x23, bool>(move _x23);
        @out = Result::<()>::Panic;
        return;
      },
    }
    _x24 = &mut _y_3;
    _u1 = storage_dead::<'static, '_x24, A>(move _x24);
    _8 = false;
    _x25 = &mut x;
    _u1 = storage_dead::<'static, '_x25, A>(move _x25);
    _x26 = &mut _8;
    _u1 = storage_dead::<'static, '_x26, bool>(move _x26);
    @out = Result::<()>::Ok(move _0);
    return;
  }

  fn move_after_field_assign_after_move<'static>() -> Result<()> {
    let _0: ();
    let x: A;
    let _2: Box<isize>;
    let _3: ();
    let _4: Box<isize>;
    let _5: Box<isize>;
    let _6: ();
    let _7: Box<isize>;
    let _x0: &'_x0 mut Box<isize>;
    let _u1: ();
    let _r2: Result<()>;
    let _x3: &'_x3 mut Box<isize>;
    let _x4: &'_x4 mut ();
    let _x5: &'_x5 mut Box<isize>;
    let _r6: Result<()>;
    let _x7: &'_x7 mut Box<isize>;
    let _x8: &'_x8 mut ();
    let _x9: &'_x9 mut A;

    _0 = ();
    _2 = Box::new(2isize);
    x = A(1isize, move _2);
    _x0 = &mut _2;
    _u1 = storage_dead::<'static, '_x0, Box<isize>>(move _x0);
    _4 = move (x as A).1;
    _r2 = drop::<'static, Box<isize>>(move _4);
    match _r2 {
      Result::Ok => {
        _3 = move (_r2 as Result::Ok).0;
      },
      Result::Panic => {
        @out = Result::<()>::Panic;
        return;
      },
    }
    _x3 = &mut _4;
    _u1 = storage_dead::<'static, '_x3, Box<isize>>(move _x3);
    _x4 = &mut _3;
    _u1 = storage_dead::<'static, '_x4, ()>(move _x4);
    _5 = Box::new(3isize);
    (x as A).1 = move _5;
    _x5 = &mut _5;
    _u1 = storage_dead::<'static, '_x5, Box<isize>>(move _x5);
    _7 = move (x as A).1;
    _r6 = drop::<'static, Box<isize>>(move _7);
    match _r6 {
      Result::Ok => {
        _6 = move (_r6 as Result::Ok).0;
      },
      Result::Panic => {
        @out = Result::<()>::Panic;
        return;
      },
    }
    _x7 = &mut _7;
    _u1 = storage_dead::<'static, '_x7, Box<isize>>(move _x7);
    _x8 = &mut _6;
    _u1 = storage_dead::<'static, '_x8, ()>(move _x8);
    _0 = ();
    _x9 = &mut x;
    _u1 = storage_dead::<'static, '_x9, A>(move _x9);
    @out = Result::<()>::Ok(move _0);
    return;
  }

  fn move_after_field_assign_after_fu_move<'static>() -> Result<()> {
    let _0: ();
    let x: A;
    let _2: Box<isize>;
    let _y_3: A;
    let _4: Box<isize>;
    let _5: ();
    let _6: Box<isize>;
    let _x0: &'_x0 mut Box<isize>;
    let _u1: ();
    let _x2: &'_x2 mut Box<isize>;
    let _r3: Result<()>;
    let _d4: &'_d4 mut Box<isize>;
    let _r5: Result<()>;
    let _x6: &'_x6 mut Box<isize>;
    let _x7: &'_x7 mut ();
    let _d8: &'_d8 mut Box<isize>;
    let _r9: Result<()>;
    let _x10: &'_x10 mut A;
    let _x11: &'_x11 mut A;

    _0 = ();
    _2 = Box::new(2isize);
    x = A(1isize, move _2);
    _x0 = &mut _2;
    _u1 = storage_dead::<'static, '_x0, Box<isize>>(move _x0);
    _y_3 = A(3isize, move (x as A).1);
    _4 = Box::new(3isize);
    (x as A).1 = move _4;
    _x2 = &mut _4;
    _u1 = storage_dead::<'static, '_x2, Box<isize>>(move _x2);
    _6 = move (x as A).1;
    _r3 = drop::<'static, Box<isize>>(move _6);
    match _r3 {
      Result::Ok => {
        _5 = move (_r3 as Result::Ok).0;
      },
      Result::Panic => {
        _d4 = &mut (_y_3 as A).1;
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
    _x6 = &mut _6;
    _u1 = storage_dead::<'static, '_x6, Box<isize>>(move _x6);
    _x7 = &mut _5;
    _u1 = storage_dead::<'static, '_x7, ()>(move _x7);
    _0 = ();
    _d8 = &mut (_y_3 as A).1;
    _r9 = drop_glue::<'static, '_d8, Box<isize>>(move _d8);
    match _r9 {
      Result::Ok => {
      },
      Result::Panic => {
        @out = Result::<()>::Panic;
        return;
      },
    }
    _x10 = &mut _y_3;
    _u1 = storage_dead::<'static, '_x10, A>(move _x10);
    _x11 = &mut x;
    _u1 = storage_dead::<'static, '_x11, A>(move _x11);
    @out = Result::<()>::Ok(move _0);
    return;
  }

  fn copy_after_assign_after_uninit<'static>() -> Result<()> {
    let _0: ();
    let x: A;
    let _2: A;
    let _3: Box<isize>;
    let _4: ();
    let _5: isize;
    let _6: bool;
    let _x0: &'_x0 mut Box<isize>;
    let _u1: ();
    let _x2: &'_x2 mut A;
    let _r3: Result<()>;
    let _c4: bool;
    let _x5: &'_x5 mut bool;
    let _d6: &'_d6 mut Box<isize>;
    let _r7: Result<()>;
    let _x8: &'_x8 mut bool;
    let _x9: &'_x9 mut bool;
    let _x10: &'_x10 mut isize;
    let _x11: &'_x11 mut ();
    let _d12: &'_d12 mut Box<isize>;
    let _r13: Result<()>;
    let _x14: &'_x14 mut bool;
    let _x15: &'_x15 mut A;
    let _x16: &'_x16 mut bool;

    _0 = ();
    _6 = false;
    _3 = Box::new(2isize);
    _2 = A(1isize, move _3);
    _x0 = &mut _3;
    _u1 = storage_dead::<'static, '_x0, Box<isize>>(move _x0);
    _6 = true;
    x = move _2;
    _x2 = &mut _2;
    _u1 = storage_dead::<'static, '_x2, A>(move _x2);
    _5 = copy (x as A).0;
    _r3 = drop::<'static, isize>(move _5);
    match _r3 {
      Result::Ok => {
        _4 = move (_r3 as Result::Ok).0;
      },
      Result::Panic => {
        _c4 = copy _6;
        if _c4 {
        } else {
          _x5 = &mut _6;
          _u1 = storage_dead::<'static, '_x5, bool>(move _x5);
          @out = Result::<()>::Panic;
          return;
        }
        _d6 = &mut (x as A).1;
        _r7 = drop_glue::<'static, '_d6, Box<isize>>(move _d6);
        match _r7 {
          Result::Ok => {
          },
          Result::Panic => {
            _x8 = &mut _6;
            _u1 = storage_dead::<'static, '_x8, bool>(move _x8);
            abort;
          },
        }
        _x9 = &mut _6;
        _u1 = storage_dead::<'static, '_x9, bool>(move _x9);
        @out = Result::<()>::Panic;
        return;
      },
    }
    _x10 = &mut _5;
    _u1 = storage_dead::<'static, '_x10, isize>(move _x10);
    _x11 = &mut _4;
    _u1 = storage_dead::<'static, '_x11, ()>(move _x11);
    _0 = ();
    _d12 = &mut (x as A).1;
    _r13 = drop_glue::<'static, '_d12, Box<isize>>(move _d12);
    match _r13 {
      Result::Ok => {
      },
      Result::Panic => {
        _x14 = &mut _6;
        _u1 = storage_dead::<'static, '_x14, bool>(move _x14);
        @out = Result::<()>::Panic;
        return;
      },
    }
    _6 = false;
    _x15 = &mut x;
    _u1 = storage_dead::<'static, '_x15, A>(move _x15);
    _x16 = &mut _6;
    _u1 = storage_dead::<'static, '_x16, bool>(move _x16);
    @out = Result::<()>::Ok(move _0);
    return;
  }

  fn borrow_after_assign_after_uninit<'static>() -> Result<()> {
    let _0: ();
    let x: A;
    let _2: A;
    let _3: Box<isize>;
    let p: &'_1 isize;
    let _5: ();
    let _6: isize;
    let _7: bool;
    let _x0: &'_x0 mut Box<isize>;
    let _u1: ();
    let _x2: &'_x2 mut A;
    let _r3: Result<()>;
    let _c4: bool;
    let _x5: &'_x5 mut bool;
    let _d6: &'_d6 mut Box<isize>;
    let _r7: Result<()>;
    let _x8: &'_x8 mut bool;
    let _x9: &'_x9 mut bool;
    let _x10: &'_x10 mut isize;
    let _x11: &'_x11 mut ();
    let _x12: &'_x12 mut &'_1 isize;
    let _d13: &'_d13 mut Box<isize>;
    let _r14: Result<()>;
    let _x15: &'_x15 mut bool;
    let _x16: &'_x16 mut A;
    let _x17: &'_x17 mut bool;

    _0 = ();
    _7 = false;
    _3 = Box::new(2isize);
    _2 = A(1isize, move _3);
    _x0 = &mut _3;
    _u1 = storage_dead::<'static, '_x0, Box<isize>>(move _x0);
    _7 = true;
    x = move _2;
    _x2 = &mut _2;
    _u1 = storage_dead::<'static, '_x2, A>(move _x2);
    p = &(x as A).0;
    _6 = copy *p;
    _r3 = drop::<'static, isize>(move _6);
    match _r3 {
      Result::Ok => {
        _5 = move (_r3 as Result::Ok).0;
      },
      Result::Panic => {
        _c4 = copy _7;
        if _c4 {
        } else {
          _x5 = &mut _7;
          _u1 = storage_dead::<'static, '_x5, bool>(move _x5);
          @out = Result::<()>::Panic;
          return;
        }
        _d6 = &mut (x as A).1;
        _r7 = drop_glue::<'static, '_d6, Box<isize>>(move _d6);
        match _r7 {
          Result::Ok => {
          },
          Result::Panic => {
            _x8 = &mut _7;
            _u1 = storage_dead::<'static, '_x8, bool>(move _x8);
            abort;
          },
        }
        _x9 = &mut _7;
        _u1 = storage_dead::<'static, '_x9, bool>(move _x9);
        @out = Result::<()>::Panic;
        return;
      },
    }
    _x10 = &mut _6;
    _u1 = storage_dead::<'static, '_x10, isize>(move _x10);
    _x11 = &mut _5;
    _u1 = storage_dead::<'static, '_x11, ()>(move _x11);
    _0 = ();
    _x12 = &mut p;
    _u1 = storage_dead::<'static, '_x12, &'_1 isize>(move _x12);
    _d13 = &mut (x as A).1;
    _r14 = drop_glue::<'static, '_d13, Box<isize>>(move _d13);
    match _r14 {
      Result::Ok => {
      },
      Result::Panic => {
        _x15 = &mut _7;
        _u1 = storage_dead::<'static, '_x15, bool>(move _x15);
        @out = Result::<()>::Panic;
        return;
      },
    }
    _7 = false;
    _x16 = &mut x;
    _u1 = storage_dead::<'static, '_x16, A>(move _x16);
    _x17 = &mut _7;
    _u1 = storage_dead::<'static, '_x17, bool>(move _x17);
    @out = Result::<()>::Ok(move _0);
    return;
  }

  fn move_after_assign_after_uninit<'static>() -> Result<()> {
    let _0: ();
    let x: A;
    let _2: A;
    let _3: Box<isize>;
    let _4: ();
    let _5: Box<isize>;
    let _6: bool;
    let _x0: &'_x0 mut Box<isize>;
    let _u1: ();
    let _x2: &'_x2 mut A;
    let _r3: Result<()>;
    let _x4: &'_x4 mut bool;
    let _x5: &'_x5 mut Box<isize>;
    let _x6: &'_x6 mut ();
    let _x7: &'_x7 mut A;
    let _x8: &'_x8 mut bool;

    _0 = ();
    _6 = false;
    _3 = Box::new(2isize);
    _2 = A(1isize, move _3);
    _x0 = &mut _3;
    _u1 = storage_dead::<'static, '_x0, Box<isize>>(move _x0);
    _6 = true;
    x = move _2;
    _x2 = &mut _2;
    _u1 = storage_dead::<'static, '_x2, A>(move _x2);
    _5 = move (x as A).1;
    _r3 = drop::<'static, Box<isize>>(move _5);
    match _r3 {
      Result::Ok => {
        _4 = move (_r3 as Result::Ok).0;
      },
      Result::Panic => {
        _x4 = &mut _6;
        _u1 = storage_dead::<'static, '_x4, bool>(move _x4);
        @out = Result::<()>::Panic;
        return;
      },
    }
    _x5 = &mut _5;
    _u1 = storage_dead::<'static, '_x5, Box<isize>>(move _x5);
    _x6 = &mut _4;
    _u1 = storage_dead::<'static, '_x6, ()>(move _x6);
    _0 = ();
    _6 = false;
    _6 = false;
    _x7 = &mut x;
    _u1 = storage_dead::<'static, '_x7, A>(move _x7);
    _x8 = &mut _6;
    _u1 = storage_dead::<'static, '_x8, bool>(move _x8);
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
    let _6: ();
    let _7: ();
    let _8: ();
    let _9: ();
    let _10: ();
    let _11: ();
    let _12: ();
    let _13: ();
    let _14: ();
    let _15: ();
    let _16: ();
    let _17: ();
    let _18: ();
    let _19: ();
    let _20: ();
    let _21: ();
    let _22: ();
    let _23: ();
    let _24: ();
    let _25: ();
    let _26: ();
    let _27: ();
    let _28: ();
    let _29: ();
    let _30: ();
    let _31: ();
    let _32: ();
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
    let _r11: Result<()>;
    let _x12: &'_x12 mut ();
    let _r13: Result<()>;
    let _x14: &'_x14 mut ();
    let _r15: Result<()>;
    let _x16: &'_x16 mut ();
    let _r17: Result<()>;
    let _x18: &'_x18 mut ();
    let _r19: Result<()>;
    let _x20: &'_x20 mut ();
    let _r21: Result<()>;
    let _x22: &'_x22 mut ();
    let _r23: Result<()>;
    let _x24: &'_x24 mut ();
    let _r25: Result<()>;
    let _x26: &'_x26 mut ();
    let _r27: Result<()>;
    let _x28: &'_x28 mut ();
    let _r29: Result<()>;
    let _x30: &'_x30 mut ();
    let _r31: Result<()>;
    let _x32: &'_x32 mut ();
    let _r33: Result<()>;
    let _x34: &'_x34 mut ();
    let _r35: Result<()>;
    let _x36: &'_x36 mut ();
    let _r37: Result<()>;
    let _x38: &'_x38 mut ();
    let _r39: Result<()>;
    let _x40: &'_x40 mut ();
    let _r41: Result<()>;
    let _x42: &'_x42 mut ();
    let _r43: Result<()>;
    let _x44: &'_x44 mut ();
    let _r45: Result<()>;
    let _x46: &'_x46 mut ();
    let _r47: Result<()>;
    let _x48: &'_x48 mut ();
    let _r49: Result<()>;
    let _x50: &'_x50 mut ();
    let _r51: Result<()>;
    let _x52: &'_x52 mut ();
    let _r53: Result<()>;
    let _x54: &'_x54 mut ();
    let _r55: Result<()>;
    let _x56: &'_x56 mut ();
    let _r57: Result<()>;
    let _x58: &'_x58 mut ();
    let _r59: Result<()>;
    let _x60: &'_x60 mut ();
    let _r61: Result<()>;
    let _x62: &'_x62 mut ();
    let _r63: Result<()>;
    let _x64: &'_x64 mut ();

    _0 = ();
    _r0 = move_after_copy::<'static>();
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
    _r3 = move_after_fu_copy::<'static>();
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
    _r5 = fu_move_after_copy::<'static>();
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
    _r7 = fu_move_after_fu_copy::<'static>();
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
    _r9 = copy_after_move::<'static>();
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
    _r11 = copy_after_fu_move::<'static>();
    match _r11 {
      Result::Ok => {
        _6 = move (_r11 as Result::Ok).0;
      },
      Result::Panic => {
        @out = Result::<()>::Panic;
        return;
      },
    }
    _x12 = &mut _6;
    _u2 = storage_dead::<'static, '_x12, ()>(move _x12);
    _r13 = fu_copy_after_move::<'static>();
    match _r13 {
      Result::Ok => {
        _7 = move (_r13 as Result::Ok).0;
      },
      Result::Panic => {
        @out = Result::<()>::Panic;
        return;
      },
    }
    _x14 = &mut _7;
    _u2 = storage_dead::<'static, '_x14, ()>(move _x14);
    _r15 = fu_copy_after_fu_move::<'static>();
    match _r15 {
      Result::Ok => {
        _8 = move (_r15 as Result::Ok).0;
      },
      Result::Panic => {
        @out = Result::<()>::Panic;
        return;
      },
    }
    _x16 = &mut _8;
    _u2 = storage_dead::<'static, '_x16, ()>(move _x16);
    _r17 = borrow_after_move::<'static>();
    match _r17 {
      Result::Ok => {
        _9 = move (_r17 as Result::Ok).0;
      },
      Result::Panic => {
        @out = Result::<()>::Panic;
        return;
      },
    }
    _x18 = &mut _9;
    _u2 = storage_dead::<'static, '_x18, ()>(move _x18);
    _r19 = borrow_after_fu_move::<'static>();
    match _r19 {
      Result::Ok => {
        _10 = move (_r19 as Result::Ok).0;
      },
      Result::Panic => {
        @out = Result::<()>::Panic;
        return;
      },
    }
    _x20 = &mut _10;
    _u2 = storage_dead::<'static, '_x20, ()>(move _x20);
    _r21 = move_after_borrow::<'static>();
    match _r21 {
      Result::Ok => {
        _11 = move (_r21 as Result::Ok).0;
      },
      Result::Panic => {
        @out = Result::<()>::Panic;
        return;
      },
    }
    _x22 = &mut _11;
    _u2 = storage_dead::<'static, '_x22, ()>(move _x22);
    _r23 = fu_move_after_borrow::<'static>();
    match _r23 {
      Result::Ok => {
        _12 = move (_r23 as Result::Ok).0;
      },
      Result::Panic => {
        @out = Result::<()>::Panic;
        return;
      },
    }
    _x24 = &mut _12;
    _u2 = storage_dead::<'static, '_x24, ()>(move _x24);
    _r25 = mut_borrow_after_mut_borrow::<'static>();
    match _r25 {
      Result::Ok => {
        _13 = move (_r25 as Result::Ok).0;
      },
      Result::Panic => {
        @out = Result::<()>::Panic;
        return;
      },
    }
    _x26 = &mut _13;
    _u2 = storage_dead::<'static, '_x26, ()>(move _x26);
    _r27 = move_after_move::<'static>();
    match _r27 {
      Result::Ok => {
        _14 = move (_r27 as Result::Ok).0;
      },
      Result::Panic => {
        @out = Result::<()>::Panic;
        return;
      },
    }
    _x28 = &mut _14;
    _u2 = storage_dead::<'static, '_x28, ()>(move _x28);
    _r29 = move_after_fu_move::<'static>();
    match _r29 {
      Result::Ok => {
        _15 = move (_r29 as Result::Ok).0;
      },
      Result::Panic => {
        @out = Result::<()>::Panic;
        return;
      },
    }
    _x30 = &mut _15;
    _u2 = storage_dead::<'static, '_x30, ()>(move _x30);
    _r31 = fu_move_after_move::<'static>();
    match _r31 {
      Result::Ok => {
        _16 = move (_r31 as Result::Ok).0;
      },
      Result::Panic => {
        @out = Result::<()>::Panic;
        return;
      },
    }
    _x32 = &mut _16;
    _u2 = storage_dead::<'static, '_x32, ()>(move _x32);
    _r33 = fu_move_after_fu_move::<'static>();
    match _r33 {
      Result::Ok => {
        _17 = move (_r33 as Result::Ok).0;
      },
      Result::Panic => {
        @out = Result::<()>::Panic;
        return;
      },
    }
    _x34 = &mut _17;
    _u2 = storage_dead::<'static, '_x34, ()>(move _x34);
    _r35 = copy_after_assign_after_move::<'static>();
    match _r35 {
      Result::Ok => {
        _18 = move (_r35 as Result::Ok).0;
      },
      Result::Panic => {
        @out = Result::<()>::Panic;
        return;
      },
    }
    _x36 = &mut _18;
    _u2 = storage_dead::<'static, '_x36, ()>(move _x36);
    _r37 = copy_after_assign_after_fu_move::<'static>();
    match _r37 {
      Result::Ok => {
        _19 = move (_r37 as Result::Ok).0;
      },
      Result::Panic => {
        @out = Result::<()>::Panic;
        return;
      },
    }
    _x38 = &mut _19;
    _u2 = storage_dead::<'static, '_x38, ()>(move _x38);
    _r39 = copy_after_field_assign_after_move::<'static>();
    match _r39 {
      Result::Ok => {
        _20 = move (_r39 as Result::Ok).0;
      },
      Result::Panic => {
        @out = Result::<()>::Panic;
        return;
      },
    }
    _x40 = &mut _20;
    _u2 = storage_dead::<'static, '_x40, ()>(move _x40);
    _r41 = copy_after_field_assign_after_fu_move::<'static>();
    match _r41 {
      Result::Ok => {
        _21 = move (_r41 as Result::Ok).0;
      },
      Result::Panic => {
        @out = Result::<()>::Panic;
        return;
      },
    }
    _x42 = &mut _21;
    _u2 = storage_dead::<'static, '_x42, ()>(move _x42);
    _r43 = borrow_after_assign_after_move::<'static>();
    match _r43 {
      Result::Ok => {
        _22 = move (_r43 as Result::Ok).0;
      },
      Result::Panic => {
        @out = Result::<()>::Panic;
        return;
      },
    }
    _x44 = &mut _22;
    _u2 = storage_dead::<'static, '_x44, ()>(move _x44);
    _r45 = borrow_after_assign_after_fu_move::<'static>();
    match _r45 {
      Result::Ok => {
        _23 = move (_r45 as Result::Ok).0;
      },
      Result::Panic => {
        @out = Result::<()>::Panic;
        return;
      },
    }
    _x46 = &mut _23;
    _u2 = storage_dead::<'static, '_x46, ()>(move _x46);
    _r47 = borrow_after_field_assign_after_move::<'static>();
    match _r47 {
      Result::Ok => {
        _24 = move (_r47 as Result::Ok).0;
      },
      Result::Panic => {
        @out = Result::<()>::Panic;
        return;
      },
    }
    _x48 = &mut _24;
    _u2 = storage_dead::<'static, '_x48, ()>(move _x48);
    _r49 = borrow_after_field_assign_after_fu_move::<'static>();
    match _r49 {
      Result::Ok => {
        _25 = move (_r49 as Result::Ok).0;
      },
      Result::Panic => {
        @out = Result::<()>::Panic;
        return;
      },
    }
    _x50 = &mut _25;
    _u2 = storage_dead::<'static, '_x50, ()>(move _x50);
    _r51 = move_after_assign_after_move::<'static>();
    match _r51 {
      Result::Ok => {
        _26 = move (_r51 as Result::Ok).0;
      },
      Result::Panic => {
        @out = Result::<()>::Panic;
        return;
      },
    }
    _x52 = &mut _26;
    _u2 = storage_dead::<'static, '_x52, ()>(move _x52);
    _r53 = move_after_assign_after_fu_move::<'static>();
    match _r53 {
      Result::Ok => {
        _27 = move (_r53 as Result::Ok).0;
      },
      Result::Panic => {
        @out = Result::<()>::Panic;
        return;
      },
    }
    _x54 = &mut _27;
    _u2 = storage_dead::<'static, '_x54, ()>(move _x54);
    _r55 = move_after_field_assign_after_move::<'static>();
    match _r55 {
      Result::Ok => {
        _28 = move (_r55 as Result::Ok).0;
      },
      Result::Panic => {
        @out = Result::<()>::Panic;
        return;
      },
    }
    _x56 = &mut _28;
    _u2 = storage_dead::<'static, '_x56, ()>(move _x56);
    _r57 = move_after_field_assign_after_fu_move::<'static>();
    match _r57 {
      Result::Ok => {
        _29 = move (_r57 as Result::Ok).0;
      },
      Result::Panic => {
        @out = Result::<()>::Panic;
        return;
      },
    }
    _x58 = &mut _29;
    _u2 = storage_dead::<'static, '_x58, ()>(move _x58);
    _r59 = copy_after_assign_after_uninit::<'static>();
    match _r59 {
      Result::Ok => {
        _30 = move (_r59 as Result::Ok).0;
      },
      Result::Panic => {
        @out = Result::<()>::Panic;
        return;
      },
    }
    _x60 = &mut _30;
    _u2 = storage_dead::<'static, '_x60, ()>(move _x60);
    _r61 = borrow_after_assign_after_uninit::<'static>();
    match _r61 {
      Result::Ok => {
        _31 = move (_r61 as Result::Ok).0;
      },
      Result::Panic => {
        @out = Result::<()>::Panic;
        return;
      },
    }
    _x62 = &mut _31;
    _u2 = storage_dead::<'static, '_x62, ()>(move _x62);
    _r63 = move_after_assign_after_uninit::<'static>();
    match _r63 {
      Result::Ok => {
        _32 = move (_r63 as Result::Ok).0;
      },
      Result::Panic => {
        @out = Result::<()>::Panic;
        return;
      },
    }
    _x64 = &mut _32;
    _u2 = storage_dead::<'static, '_x64, ()>(move _x64);
    _0 = ();
    @out = Result::<()>::Ok(move _0);
    return;
  }

  external fn drop<'static, T: Move + Forget>(x0: T) -> Result<()>;

  -- Not extracted (Charon's drop glue, replaced by `drop_glue`): borrowck_field_sensitivity_rpass::A::{impl}::{DropGlue}, borrowck_field_sensitivity_rpass::B::{impl}::{DropGlue}
end
