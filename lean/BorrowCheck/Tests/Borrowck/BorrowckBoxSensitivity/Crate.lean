/-
  Extracted by `bc-extract` from `borrowck-box-sensitivity.rs` (Charon 0.1.299).
  Source: https://github.com/rust-lang/rust/blob/923c95cdf5ba65cea505aa2ea829f578e1506ed8/tests/ui/borrowck/borrowck-box-sensitivity.rs
  rustc arguments: --edition=2015

  Rust source:

```rust
// Test that `Box<T>` is treated specially by borrow checking. This is the case
// because NLL reverted the deicision in rust-lang/rfcs#130.

//@ run-pass

struct A {
    x: Box<isize>,
    y: isize,
}

struct B {
    x: Box<isize>,
    y: Box<isize>,
}

struct C {
    x: Box<A>,
    y: isize,
}

struct D {
    x: Box<A>,
    y: Box<isize>,
}

fn copy_after_move() {
    let a: Box<_> = Box::new(A { x: Box::new(0), y: 1 });
    let _x = a.x;
    let _y = a.y;
}

fn move_after_move() {
    let a: Box<_> = Box::new(B { x: Box::new(0), y: Box::new(1) });
    let _x = a.x;
    let _y = a.y;
}

fn borrow_after_move() {
    let a: Box<_> = Box::new(A { x: Box::new(0), y: 1 });
    let _x = a.x;
    let _y = &a.y;
}

fn move_after_borrow() {
    let a: Box<_> = Box::new(B { x: Box::new(0), y: Box::new(1) });
    let _x = &a.x;
    let _y = a.y;
    use_imm(_x);
}
fn copy_after_mut_borrow() {
    let mut a: Box<_> = Box::new(A { x: Box::new(0), y: 1 });
    let _x = &mut a.x;
    let _y = a.y;
    use_mut(_x);
}
fn move_after_mut_borrow() {
    let mut a: Box<_> = Box::new(B { x: Box::new(0), y: Box::new(1) });
    let _x = &mut a.x;
    let _y = a.y;
    use_mut(_x);
}
fn borrow_after_mut_borrow() {
    let mut a: Box<_> = Box::new(A { x: Box::new(0), y: 1 });
    let _x = &mut a.x;
    let _y = &a.y;
    use_mut(_x);
}
fn mut_borrow_after_borrow() {
    let mut a: Box<_> = Box::new(A { x: Box::new(0), y: 1 });
    let _x = &a.x;
    let _y = &mut a.y;
    use_imm(_x);
}
fn copy_after_move_nested() {
    let a: Box<_> = Box::new(C { x: Box::new(A { x: Box::new(0), y: 1 }), y: 2 });
    let _x = a.x.x;
    let _y = a.y;
}

fn move_after_move_nested() {
    let a: Box<_> = Box::new(D { x: Box::new(A { x: Box::new(0), y: 1 }), y: Box::new(2) });
    let _x = a.x.x;
    let _y = a.y;
}

fn borrow_after_move_nested() {
    let a: Box<_> = Box::new(C { x: Box::new(A { x: Box::new(0), y: 1 }), y: 2 });
    let _x = a.x.x;
    let _y = &a.y;
}

fn move_after_borrow_nested() {
    let a: Box<_> = Box::new(D { x: Box::new(A { x: Box::new(0), y: 1 }), y: Box::new(2) });
    let _x = &a.x.x;
    let _y = a.y;
    use_imm(_x);
}
fn copy_after_mut_borrow_nested() {
    let mut a: Box<_> = Box::new(C { x: Box::new(A { x: Box::new(0), y: 1 }), y: 2 });
    let _x = &mut a.x.x;
    let _y = a.y;
    use_mut(_x);
}
fn move_after_mut_borrow_nested() {
    let mut a: Box<_> = Box::new(D { x: Box::new(A { x: Box::new(0), y: 1 }), y: Box::new(2) });
    let _x = &mut a.x.x;
    let _y = a.y;
    use_mut(_x);
}
fn borrow_after_mut_borrow_nested() {
    let mut a: Box<_> = Box::new(C { x: Box::new(A { x: Box::new(0), y: 1 }), y: 2 });
    let _x = &mut a.x.x;
    let _y = &a.y;
    use_mut(_x);
}
fn mut_borrow_after_borrow_nested() {
    let mut a: Box<_> = Box::new(C { x: Box::new(A { x: Box::new(0), y: 1 }), y: 2 });
    let _x = &a.x.x;
    let _y = &mut a.y;
    use_imm(_x);
}

fn main() {
    copy_after_move();
    move_after_move();
    borrow_after_move();

    move_after_borrow();

    copy_after_mut_borrow();
    move_after_mut_borrow();
    borrow_after_mut_borrow();
    mut_borrow_after_borrow();

    copy_after_move_nested();
    move_after_move_nested();
    borrow_after_move_nested();

    move_after_borrow_nested();

    copy_after_mut_borrow_nested();
    move_after_mut_borrow_nested();
    borrow_after_mut_borrow_nested();
    mut_borrow_after_borrow_nested();
}

fn use_mut<T>(_: &mut T) { }
fn use_imm<T>(_: &T) { }
```
-/
import BorrowCheck.BC.Syntax.Elab

crate BorrowCheck.Tests.Borrowck.BorrowckBoxSensitivity begin
  -- The panic result of every function.
  enum Result<+T: Forget + Call> has Move if T: Move {
    Ok(T),
    Panic,
  }

  -- The drop glue of a type.
  external fn drop_glue<'static, 'a, T>(x: &'a mut (⊥(T) | T)) -> Result<()> where 'a <= 'static;

  -- The end of the storage of a local (`StorageDead`), initialized or moved out.
  external fn storage_dead<'static, 'a, T>(x: &'a mut (⊥(T) | ⊥(T))) -> () where 'a <= 'static;

  struct A has Move { x: Box<isize>, y: isize }

  struct B has Move { x: Box<isize>, y: Box<isize> }

  struct C has Move { x: Box<A>, y: isize }

  struct D has Move { x: Box<A>, y: Box<isize> }

  fn copy_after_move<'static>() -> Result<()> {
    let _0: ();
    let a: Box<A>;
    let _2: A;
    let _3: Box<isize>;
    let _x_4: Box<isize>;
    let _y_5: isize;
    let _6: &'_1 mut Box<A>;
    let _7: ();
    let _8: &'_3 mut Box<A>;
    let _9: ();
    let _x0: &'_x0 mut Box<isize>;
    let _u1: ();
    let _x2: &'_x2 mut A;
    let _x3: &'_x3 mut isize;
    let _d4: &'_d4 mut Box<isize>;
    let _r5: Result<()>;
    let _x6: &'_x6 mut ();
    let _x7: &'_x7 mut &'_3 mut Box<A>;
    let _x8: &'_x8 mut ();
    let _x9: &'_x9 mut &'_1 mut Box<A>;
    let _x10: &'_x10 mut Box<isize>;
    let _x11: &'_x11 mut Box<A>;
    let _x12: &'_x12 mut ();
    let _x13: &'_x13 mut &'_3 mut Box<A>;
    let _x14: &'_x14 mut ();
    let _x15: &'_x15 mut &'_1 mut Box<A>;

    _0 = ();
    _3 = Box::new(0isize);
    _2 = A(move _3, 1isize);
    _x0 = &mut _3;
    _u1 = storage_dead::<'static, '_x0, Box<isize>>(move _x0);
    a = Box::new(move _2);
    _x2 = &mut _2;
    _u1 = storage_dead::<'static, '_x2, A>(move _x2);
    _x_4 = move (*a as A).0;
    _y_5 = copy (*a as A).1;
    _0 = ();
    _x3 = &mut _y_5;
    _u1 = storage_dead::<'static, '_x3, isize>(move _x3);
    _d4 = &mut _x_4;
    _r5 = drop_glue::<'static, '_d4, Box<isize>>(move _d4);
    match _r5 {
      Result::Ok => {
      },
      Result::Panic => {
        _8 = &mut a;
        free *_8;
        _x6 = &mut _9;
        _u1 = storage_dead::<'static, '_x6, ()>(move _x6);
        _x7 = &mut _8;
        _u1 = storage_dead::<'static, '_x7, &'_3 mut Box<A>>(move _x7);
        _x8 = &mut _7;
        _u1 = storage_dead::<'static, '_x8, ()>(move _x8);
        _x9 = &mut _6;
        _u1 = storage_dead::<'static, '_x9, &'_1 mut Box<A>>(move _x9);
        @out = Result::<()>::Panic;
        return;
      },
    }
    _x10 = &mut _x_4;
    _u1 = storage_dead::<'static, '_x10, Box<isize>>(move _x10);
    _6 = &mut a;
    free *_6;
    _x11 = &mut a;
    _u1 = storage_dead::<'static, '_x11, Box<A>>(move _x11);
    _x12 = &mut _9;
    _u1 = storage_dead::<'static, '_x12, ()>(move _x12);
    _x13 = &mut _8;
    _u1 = storage_dead::<'static, '_x13, &'_3 mut Box<A>>(move _x13);
    _x14 = &mut _7;
    _u1 = storage_dead::<'static, '_x14, ()>(move _x14);
    _x15 = &mut _6;
    _u1 = storage_dead::<'static, '_x15, &'_1 mut Box<A>>(move _x15);
    @out = Result::<()>::Ok(move _0);
    return;
  }

  fn move_after_move<'static>() -> Result<()> {
    let _0: ();
    let a: Box<B>;
    let _2: B;
    let _3: Box<isize>;
    let _4: Box<isize>;
    let _x_5: Box<isize>;
    let _y_6: Box<isize>;
    let _7: &'_1 mut Box<B>;
    let _8: ();
    let _9: &'_3 mut Box<B>;
    let _10: ();
    let _x0: &'_x0 mut Box<isize>;
    let _u1: ();
    let _x2: &'_x2 mut Box<isize>;
    let _x3: &'_x3 mut B;
    let _d4: &'_d4 mut Box<isize>;
    let _r5: Result<()>;
    let _d6: &'_d6 mut Box<isize>;
    let _r7: Result<()>;
    let _x8: &'_x8 mut ();
    let _x9: &'_x9 mut &'_3 mut Box<B>;
    let _x10: &'_x10 mut ();
    let _x11: &'_x11 mut &'_1 mut Box<B>;
    let _x12: &'_x12 mut ();
    let _x13: &'_x13 mut &'_3 mut Box<B>;
    let _x14: &'_x14 mut ();
    let _x15: &'_x15 mut &'_1 mut Box<B>;
    let _x16: &'_x16 mut Box<isize>;
    let _d17: &'_d17 mut Box<isize>;
    let _r18: Result<()>;
    let _x19: &'_x19 mut ();
    let _x20: &'_x20 mut &'_3 mut Box<B>;
    let _x21: &'_x21 mut ();
    let _x22: &'_x22 mut &'_1 mut Box<B>;
    let _x23: &'_x23 mut Box<isize>;
    let _x24: &'_x24 mut Box<B>;
    let _x25: &'_x25 mut ();
    let _x26: &'_x26 mut &'_3 mut Box<B>;
    let _x27: &'_x27 mut ();
    let _x28: &'_x28 mut &'_1 mut Box<B>;

    _0 = ();
    _3 = Box::new(0isize);
    _4 = Box::new(1isize);
    _2 = B(move _3, move _4);
    _x0 = &mut _4;
    _u1 = storage_dead::<'static, '_x0, Box<isize>>(move _x0);
    _x2 = &mut _3;
    _u1 = storage_dead::<'static, '_x2, Box<isize>>(move _x2);
    a = Box::new(move _2);
    _x3 = &mut _2;
    _u1 = storage_dead::<'static, '_x3, B>(move _x3);
    _x_5 = move (*a as B).0;
    _y_6 = move (*a as B).1;
    _0 = ();
    _d4 = &mut _y_6;
    _r5 = drop_glue::<'static, '_d4, Box<isize>>(move _d4);
    match _r5 {
      Result::Ok => {
      },
      Result::Panic => {
        _d6 = &mut _x_5;
        _r7 = drop_glue::<'static, '_d6, Box<isize>>(move _d6);
        match _r7 {
          Result::Ok => {
          },
          Result::Panic => {
            _x8 = &mut _10;
            _u1 = storage_dead::<'static, '_x8, ()>(move _x8);
            _x9 = &mut _9;
            _u1 = storage_dead::<'static, '_x9, &'_3 mut Box<B>>(move _x9);
            _x10 = &mut _8;
            _u1 = storage_dead::<'static, '_x10, ()>(move _x10);
            _x11 = &mut _7;
            _u1 = storage_dead::<'static, '_x11, &'_1 mut Box<B>>(move _x11);
            abort;
          },
        }
        _9 = &mut a;
        free *_9;
        _x12 = &mut _10;
        _u1 = storage_dead::<'static, '_x12, ()>(move _x12);
        _x13 = &mut _9;
        _u1 = storage_dead::<'static, '_x13, &'_3 mut Box<B>>(move _x13);
        _x14 = &mut _8;
        _u1 = storage_dead::<'static, '_x14, ()>(move _x14);
        _x15 = &mut _7;
        _u1 = storage_dead::<'static, '_x15, &'_1 mut Box<B>>(move _x15);
        @out = Result::<()>::Panic;
        return;
      },
    }
    _x16 = &mut _y_6;
    _u1 = storage_dead::<'static, '_x16, Box<isize>>(move _x16);
    _d17 = &mut _x_5;
    _r18 = drop_glue::<'static, '_d17, Box<isize>>(move _d17);
    match _r18 {
      Result::Ok => {
      },
      Result::Panic => {
        _9 = &mut a;
        free *_9;
        _x19 = &mut _10;
        _u1 = storage_dead::<'static, '_x19, ()>(move _x19);
        _x20 = &mut _9;
        _u1 = storage_dead::<'static, '_x20, &'_3 mut Box<B>>(move _x20);
        _x21 = &mut _8;
        _u1 = storage_dead::<'static, '_x21, ()>(move _x21);
        _x22 = &mut _7;
        _u1 = storage_dead::<'static, '_x22, &'_1 mut Box<B>>(move _x22);
        @out = Result::<()>::Panic;
        return;
      },
    }
    _x23 = &mut _x_5;
    _u1 = storage_dead::<'static, '_x23, Box<isize>>(move _x23);
    _7 = &mut a;
    free *_7;
    _x24 = &mut a;
    _u1 = storage_dead::<'static, '_x24, Box<B>>(move _x24);
    _x25 = &mut _10;
    _u1 = storage_dead::<'static, '_x25, ()>(move _x25);
    _x26 = &mut _9;
    _u1 = storage_dead::<'static, '_x26, &'_3 mut Box<B>>(move _x26);
    _x27 = &mut _8;
    _u1 = storage_dead::<'static, '_x27, ()>(move _x27);
    _x28 = &mut _7;
    _u1 = storage_dead::<'static, '_x28, &'_1 mut Box<B>>(move _x28);
    @out = Result::<()>::Ok(move _0);
    return;
  }

  fn borrow_after_move<'static>() -> Result<()> {
    let _0: ();
    let a: Box<A>;
    let _2: A;
    let _3: Box<isize>;
    let _x_4: Box<isize>;
    let _y_5: &'_1 isize;
    let _6: &'_3 mut Box<A>;
    let _7: ();
    let _8: &'_5 mut Box<A>;
    let _9: ();
    let _x0: &'_x0 mut Box<isize>;
    let _u1: ();
    let _x2: &'_x2 mut A;
    let _x3: &'_x3 mut &'_1 isize;
    let _d4: &'_d4 mut Box<isize>;
    let _r5: Result<()>;
    let _x6: &'_x6 mut ();
    let _x7: &'_x7 mut &'_5 mut Box<A>;
    let _x8: &'_x8 mut ();
    let _x9: &'_x9 mut &'_3 mut Box<A>;
    let _x10: &'_x10 mut Box<isize>;
    let _x11: &'_x11 mut Box<A>;
    let _x12: &'_x12 mut ();
    let _x13: &'_x13 mut &'_5 mut Box<A>;
    let _x14: &'_x14 mut ();
    let _x15: &'_x15 mut &'_3 mut Box<A>;

    _0 = ();
    _3 = Box::new(0isize);
    _2 = A(move _3, 1isize);
    _x0 = &mut _3;
    _u1 = storage_dead::<'static, '_x0, Box<isize>>(move _x0);
    a = Box::new(move _2);
    _x2 = &mut _2;
    _u1 = storage_dead::<'static, '_x2, A>(move _x2);
    _x_4 = move (*a as A).0;
    _y_5 = &(*a as A).1;
    _0 = ();
    _x3 = &mut _y_5;
    _u1 = storage_dead::<'static, '_x3, &'_1 isize>(move _x3);
    _d4 = &mut _x_4;
    _r5 = drop_glue::<'static, '_d4, Box<isize>>(move _d4);
    match _r5 {
      Result::Ok => {
      },
      Result::Panic => {
        _8 = &mut a;
        free *_8;
        _x6 = &mut _9;
        _u1 = storage_dead::<'static, '_x6, ()>(move _x6);
        _x7 = &mut _8;
        _u1 = storage_dead::<'static, '_x7, &'_5 mut Box<A>>(move _x7);
        _x8 = &mut _7;
        _u1 = storage_dead::<'static, '_x8, ()>(move _x8);
        _x9 = &mut _6;
        _u1 = storage_dead::<'static, '_x9, &'_3 mut Box<A>>(move _x9);
        @out = Result::<()>::Panic;
        return;
      },
    }
    _x10 = &mut _x_4;
    _u1 = storage_dead::<'static, '_x10, Box<isize>>(move _x10);
    _6 = &mut a;
    free *_6;
    _x11 = &mut a;
    _u1 = storage_dead::<'static, '_x11, Box<A>>(move _x11);
    _x12 = &mut _9;
    _u1 = storage_dead::<'static, '_x12, ()>(move _x12);
    _x13 = &mut _8;
    _u1 = storage_dead::<'static, '_x13, &'_5 mut Box<A>>(move _x13);
    _x14 = &mut _7;
    _u1 = storage_dead::<'static, '_x14, ()>(move _x14);
    _x15 = &mut _6;
    _u1 = storage_dead::<'static, '_x15, &'_3 mut Box<A>>(move _x15);
    @out = Result::<()>::Ok(move _0);
    return;
  }

  fn move_after_borrow<'static>() -> Result<()> {
    let _0: ();
    let a: Box<B>;
    let _2: B;
    let _3: Box<isize>;
    let _4: Box<isize>;
    let _x_5: &'_1 Box<isize>;
    let _y_6: Box<isize>;
    let _7: ();
    let _8: &'_2 Box<isize>;
    let _9: &'_4 mut Box<B>;
    let _10: ();
    let _11: &'_5 mut Box<B>;
    let _12: ();
    let _13: &'_6 mut Box<B>;
    let _14: ();
    let _x0: &'_x0 mut Box<isize>;
    let _u1: ();
    let _x2: &'_x2 mut Box<isize>;
    let _x3: &'_x3 mut B;
    let _r4: Result<()>;
    let _d5: &'_d5 mut Box<isize>;
    let _r6: Result<()>;
    let _x7: &'_x7 mut ();
    let _x8: &'_x8 mut &'_6 mut Box<B>;
    let _x9: &'_x9 mut ();
    let _x10: &'_x10 mut &'_5 mut Box<B>;
    let _x11: &'_x11 mut ();
    let _x12: &'_x12 mut &'_4 mut Box<B>;
    let _d13: &'_d13 mut Box<isize>;
    let _r14: Result<()>;
    let _x15: &'_x15 mut ();
    let _x16: &'_x16 mut &'_6 mut Box<B>;
    let _x17: &'_x17 mut ();
    let _x18: &'_x18 mut &'_5 mut Box<B>;
    let _x19: &'_x19 mut ();
    let _x20: &'_x20 mut &'_4 mut Box<B>;
    let _x21: &'_x21 mut ();
    let _x22: &'_x22 mut &'_6 mut Box<B>;
    let _x23: &'_x23 mut ();
    let _x24: &'_x24 mut &'_5 mut Box<B>;
    let _x25: &'_x25 mut ();
    let _x26: &'_x26 mut &'_4 mut Box<B>;
    let _x27: &'_x27 mut &'_2 Box<isize>;
    let _x28: &'_x28 mut ();
    let _d29: &'_d29 mut Box<isize>;
    let _r30: Result<()>;
    let _d31: &'_d31 mut Box<isize>;
    let _r32: Result<()>;
    let _x33: &'_x33 mut ();
    let _x34: &'_x34 mut &'_6 mut Box<B>;
    let _x35: &'_x35 mut ();
    let _x36: &'_x36 mut &'_5 mut Box<B>;
    let _x37: &'_x37 mut ();
    let _x38: &'_x38 mut &'_4 mut Box<B>;
    let _x39: &'_x39 mut ();
    let _x40: &'_x40 mut &'_6 mut Box<B>;
    let _x41: &'_x41 mut ();
    let _x42: &'_x42 mut &'_5 mut Box<B>;
    let _x43: &'_x43 mut ();
    let _x44: &'_x44 mut &'_4 mut Box<B>;
    let _x45: &'_x45 mut Box<isize>;
    let _x46: &'_x46 mut &'_1 Box<isize>;
    let _d47: &'_d47 mut Box<isize>;
    let _r48: Result<()>;
    let _x49: &'_x49 mut ();
    let _x50: &'_x50 mut &'_6 mut Box<B>;
    let _x51: &'_x51 mut ();
    let _x52: &'_x52 mut &'_5 mut Box<B>;
    let _x53: &'_x53 mut ();
    let _x54: &'_x54 mut &'_4 mut Box<B>;
    let _x55: &'_x55 mut Box<B>;
    let _x56: &'_x56 mut ();
    let _x57: &'_x57 mut &'_6 mut Box<B>;
    let _x58: &'_x58 mut ();
    let _x59: &'_x59 mut &'_5 mut Box<B>;
    let _x60: &'_x60 mut ();
    let _x61: &'_x61 mut &'_4 mut Box<B>;

    _0 = ();
    _3 = Box::new(0isize);
    _4 = Box::new(1isize);
    _2 = B(move _3, move _4);
    _x0 = &mut _4;
    _u1 = storage_dead::<'static, '_x0, Box<isize>>(move _x0);
    _x2 = &mut _3;
    _u1 = storage_dead::<'static, '_x2, Box<isize>>(move _x2);
    a = Box::new(move _2);
    _x3 = &mut _2;
    _u1 = storage_dead::<'static, '_x3, B>(move _x3);
    _x_5 = &(*a as B).0;
    _y_6 = move (*a as B).1;
    _8 = &*_x_5;
    _r4 = use_imm::<'static, '_9, Box<isize>>(move _8);
    match _r4 {
      Result::Ok => {
        _7 = move (_r4 as Result::Ok).0;
      },
      Result::Panic => {
        _d5 = &mut _y_6;
        _r6 = drop_glue::<'static, '_d5, Box<isize>>(move _d5);
        match _r6 {
          Result::Ok => {
          },
          Result::Panic => {
            _x7 = &mut _14;
            _u1 = storage_dead::<'static, '_x7, ()>(move _x7);
            _x8 = &mut _13;
            _u1 = storage_dead::<'static, '_x8, &'_6 mut Box<B>>(move _x8);
            _x9 = &mut _12;
            _u1 = storage_dead::<'static, '_x9, ()>(move _x9);
            _x10 = &mut _11;
            _u1 = storage_dead::<'static, '_x10, &'_5 mut Box<B>>(move _x10);
            _x11 = &mut _10;
            _u1 = storage_dead::<'static, '_x11, ()>(move _x11);
            _x12 = &mut _9;
            _u1 = storage_dead::<'static, '_x12, &'_4 mut Box<B>>(move _x12);
            abort;
          },
        }
        _d13 = &mut (*a as B).0;
        _r14 = drop_glue::<'static, '_d13, Box<isize>>(move _d13);
        match _r14 {
          Result::Ok => {
          },
          Result::Panic => {
            _x15 = &mut _14;
            _u1 = storage_dead::<'static, '_x15, ()>(move _x15);
            _x16 = &mut _13;
            _u1 = storage_dead::<'static, '_x16, &'_6 mut Box<B>>(move _x16);
            _x17 = &mut _12;
            _u1 = storage_dead::<'static, '_x17, ()>(move _x17);
            _x18 = &mut _11;
            _u1 = storage_dead::<'static, '_x18, &'_5 mut Box<B>>(move _x18);
            _x19 = &mut _10;
            _u1 = storage_dead::<'static, '_x19, ()>(move _x19);
            _x20 = &mut _9;
            _u1 = storage_dead::<'static, '_x20, &'_4 mut Box<B>>(move _x20);
            abort;
          },
        }
        _13 = &mut a;
        free *_13;
        _x21 = &mut _14;
        _u1 = storage_dead::<'static, '_x21, ()>(move _x21);
        _x22 = &mut _13;
        _u1 = storage_dead::<'static, '_x22, &'_6 mut Box<B>>(move _x22);
        _x23 = &mut _12;
        _u1 = storage_dead::<'static, '_x23, ()>(move _x23);
        _x24 = &mut _11;
        _u1 = storage_dead::<'static, '_x24, &'_5 mut Box<B>>(move _x24);
        _x25 = &mut _10;
        _u1 = storage_dead::<'static, '_x25, ()>(move _x25);
        _x26 = &mut _9;
        _u1 = storage_dead::<'static, '_x26, &'_4 mut Box<B>>(move _x26);
        @out = Result::<()>::Panic;
        return;
      },
    }
    _x27 = &mut _8;
    _u1 = storage_dead::<'static, '_x27, &'_2 Box<isize>>(move _x27);
    _x28 = &mut _7;
    _u1 = storage_dead::<'static, '_x28, ()>(move _x28);
    _0 = ();
    _d29 = &mut _y_6;
    _r30 = drop_glue::<'static, '_d29, Box<isize>>(move _d29);
    match _r30 {
      Result::Ok => {
      },
      Result::Panic => {
        _d31 = &mut (*a as B).0;
        _r32 = drop_glue::<'static, '_d31, Box<isize>>(move _d31);
        match _r32 {
          Result::Ok => {
          },
          Result::Panic => {
            _x33 = &mut _14;
            _u1 = storage_dead::<'static, '_x33, ()>(move _x33);
            _x34 = &mut _13;
            _u1 = storage_dead::<'static, '_x34, &'_6 mut Box<B>>(move _x34);
            _x35 = &mut _12;
            _u1 = storage_dead::<'static, '_x35, ()>(move _x35);
            _x36 = &mut _11;
            _u1 = storage_dead::<'static, '_x36, &'_5 mut Box<B>>(move _x36);
            _x37 = &mut _10;
            _u1 = storage_dead::<'static, '_x37, ()>(move _x37);
            _x38 = &mut _9;
            _u1 = storage_dead::<'static, '_x38, &'_4 mut Box<B>>(move _x38);
            abort;
          },
        }
        _13 = &mut a;
        free *_13;
        _x39 = &mut _14;
        _u1 = storage_dead::<'static, '_x39, ()>(move _x39);
        _x40 = &mut _13;
        _u1 = storage_dead::<'static, '_x40, &'_6 mut Box<B>>(move _x40);
        _x41 = &mut _12;
        _u1 = storage_dead::<'static, '_x41, ()>(move _x41);
        _x42 = &mut _11;
        _u1 = storage_dead::<'static, '_x42, &'_5 mut Box<B>>(move _x42);
        _x43 = &mut _10;
        _u1 = storage_dead::<'static, '_x43, ()>(move _x43);
        _x44 = &mut _9;
        _u1 = storage_dead::<'static, '_x44, &'_4 mut Box<B>>(move _x44);
        @out = Result::<()>::Panic;
        return;
      },
    }
    _x45 = &mut _y_6;
    _u1 = storage_dead::<'static, '_x45, Box<isize>>(move _x45);
    _x46 = &mut _x_5;
    _u1 = storage_dead::<'static, '_x46, &'_1 Box<isize>>(move _x46);
    _d47 = &mut (*a as B).0;
    _r48 = drop_glue::<'static, '_d47, Box<isize>>(move _d47);
    match _r48 {
      Result::Ok => {
      },
      Result::Panic => {
        _11 = &mut a;
        free *_11;
        _x49 = &mut _14;
        _u1 = storage_dead::<'static, '_x49, ()>(move _x49);
        _x50 = &mut _13;
        _u1 = storage_dead::<'static, '_x50, &'_6 mut Box<B>>(move _x50);
        _x51 = &mut _12;
        _u1 = storage_dead::<'static, '_x51, ()>(move _x51);
        _x52 = &mut _11;
        _u1 = storage_dead::<'static, '_x52, &'_5 mut Box<B>>(move _x52);
        _x53 = &mut _10;
        _u1 = storage_dead::<'static, '_x53, ()>(move _x53);
        _x54 = &mut _9;
        _u1 = storage_dead::<'static, '_x54, &'_4 mut Box<B>>(move _x54);
        @out = Result::<()>::Panic;
        return;
      },
    }
    _9 = &mut a;
    free *_9;
    _x55 = &mut a;
    _u1 = storage_dead::<'static, '_x55, Box<B>>(move _x55);
    _x56 = &mut _14;
    _u1 = storage_dead::<'static, '_x56, ()>(move _x56);
    _x57 = &mut _13;
    _u1 = storage_dead::<'static, '_x57, &'_6 mut Box<B>>(move _x57);
    _x58 = &mut _12;
    _u1 = storage_dead::<'static, '_x58, ()>(move _x58);
    _x59 = &mut _11;
    _u1 = storage_dead::<'static, '_x59, &'_5 mut Box<B>>(move _x59);
    _x60 = &mut _10;
    _u1 = storage_dead::<'static, '_x60, ()>(move _x60);
    _x61 = &mut _9;
    _u1 = storage_dead::<'static, '_x61, &'_4 mut Box<B>>(move _x61);
    @out = Result::<()>::Ok(move _0);
    return;
  }

  fn copy_after_mut_borrow<'static>() -> Result<()> {
    let _0: ();
    let a: Box<A>;
    let _2: A;
    let _3: Box<isize>;
    let _x_4: &'_1 mut Box<isize>;
    let _y_5: isize;
    let _6: ();
    let _7: &'_2 mut Box<isize>;
    let _x0: &'_x0 mut Box<isize>;
    let _u1: ();
    let _x2: &'_x2 mut A;
    let _r3: Result<()>;
    let _d4: &'_d4 mut Box<A>;
    let _r5: Result<()>;
    let _x6: &'_x6 mut &'_2 mut Box<isize>;
    let _x7: &'_x7 mut ();
    let _x8: &'_x8 mut isize;
    let _x9: &'_x9 mut &'_1 mut Box<isize>;
    let _d10: &'_d10 mut Box<A>;
    let _r11: Result<()>;
    let _x12: &'_x12 mut Box<A>;

    _0 = ();
    _3 = Box::new(0isize);
    _2 = A(move _3, 1isize);
    _x0 = &mut _3;
    _u1 = storage_dead::<'static, '_x0, Box<isize>>(move _x0);
    a = Box::new(move _2);
    _x2 = &mut _2;
    _u1 = storage_dead::<'static, '_x2, A>(move _x2);
    _x_4 = &mut (*a as A).0;
    _y_5 = copy (*a as A).1;
    _7 = &two_phase *_x_4;
    _r3 = use_mut::<'static, '_4, Box<isize>>(move _7);
    match _r3 {
      Result::Ok => {
        _6 = move (_r3 as Result::Ok).0;
      },
      Result::Panic => {
        _d4 = &mut a;
        _r5 = drop_glue::<'static, '_d4, Box<A>>(move _d4);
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
    _u1 = storage_dead::<'static, '_x6, &'_2 mut Box<isize>>(move _x6);
    _x7 = &mut _6;
    _u1 = storage_dead::<'static, '_x7, ()>(move _x7);
    _0 = ();
    _x8 = &mut _y_5;
    _u1 = storage_dead::<'static, '_x8, isize>(move _x8);
    _x9 = &mut _x_4;
    _u1 = storage_dead::<'static, '_x9, &'_1 mut Box<isize>>(move _x9);
    _d10 = &mut a;
    _r11 = drop_glue::<'static, '_d10, Box<A>>(move _d10);
    match _r11 {
      Result::Ok => {
      },
      Result::Panic => {
        @out = Result::<()>::Panic;
        return;
      },
    }
    _x12 = &mut a;
    _u1 = storage_dead::<'static, '_x12, Box<A>>(move _x12);
    @out = Result::<()>::Ok(move _0);
    return;
  }

  fn move_after_mut_borrow<'static>() -> Result<()> {
    let _0: ();
    let a: Box<B>;
    let _2: B;
    let _3: Box<isize>;
    let _4: Box<isize>;
    let _x_5: &'_1 mut Box<isize>;
    let _y_6: Box<isize>;
    let _7: ();
    let _8: &'_2 mut Box<isize>;
    let _9: &'_4 mut Box<B>;
    let _10: ();
    let _11: &'_5 mut Box<B>;
    let _12: ();
    let _13: &'_6 mut Box<B>;
    let _14: ();
    let _x0: &'_x0 mut Box<isize>;
    let _u1: ();
    let _x2: &'_x2 mut Box<isize>;
    let _x3: &'_x3 mut B;
    let _r4: Result<()>;
    let _d5: &'_d5 mut Box<isize>;
    let _r6: Result<()>;
    let _x7: &'_x7 mut ();
    let _x8: &'_x8 mut &'_6 mut Box<B>;
    let _x9: &'_x9 mut ();
    let _x10: &'_x10 mut &'_5 mut Box<B>;
    let _x11: &'_x11 mut ();
    let _x12: &'_x12 mut &'_4 mut Box<B>;
    let _d13: &'_d13 mut Box<isize>;
    let _r14: Result<()>;
    let _x15: &'_x15 mut ();
    let _x16: &'_x16 mut &'_6 mut Box<B>;
    let _x17: &'_x17 mut ();
    let _x18: &'_x18 mut &'_5 mut Box<B>;
    let _x19: &'_x19 mut ();
    let _x20: &'_x20 mut &'_4 mut Box<B>;
    let _x21: &'_x21 mut ();
    let _x22: &'_x22 mut &'_6 mut Box<B>;
    let _x23: &'_x23 mut ();
    let _x24: &'_x24 mut &'_5 mut Box<B>;
    let _x25: &'_x25 mut ();
    let _x26: &'_x26 mut &'_4 mut Box<B>;
    let _x27: &'_x27 mut &'_2 mut Box<isize>;
    let _x28: &'_x28 mut ();
    let _d29: &'_d29 mut Box<isize>;
    let _r30: Result<()>;
    let _d31: &'_d31 mut Box<isize>;
    let _r32: Result<()>;
    let _x33: &'_x33 mut ();
    let _x34: &'_x34 mut &'_6 mut Box<B>;
    let _x35: &'_x35 mut ();
    let _x36: &'_x36 mut &'_5 mut Box<B>;
    let _x37: &'_x37 mut ();
    let _x38: &'_x38 mut &'_4 mut Box<B>;
    let _x39: &'_x39 mut ();
    let _x40: &'_x40 mut &'_6 mut Box<B>;
    let _x41: &'_x41 mut ();
    let _x42: &'_x42 mut &'_5 mut Box<B>;
    let _x43: &'_x43 mut ();
    let _x44: &'_x44 mut &'_4 mut Box<B>;
    let _x45: &'_x45 mut Box<isize>;
    let _x46: &'_x46 mut &'_1 mut Box<isize>;
    let _d47: &'_d47 mut Box<isize>;
    let _r48: Result<()>;
    let _x49: &'_x49 mut ();
    let _x50: &'_x50 mut &'_6 mut Box<B>;
    let _x51: &'_x51 mut ();
    let _x52: &'_x52 mut &'_5 mut Box<B>;
    let _x53: &'_x53 mut ();
    let _x54: &'_x54 mut &'_4 mut Box<B>;
    let _x55: &'_x55 mut Box<B>;
    let _x56: &'_x56 mut ();
    let _x57: &'_x57 mut &'_6 mut Box<B>;
    let _x58: &'_x58 mut ();
    let _x59: &'_x59 mut &'_5 mut Box<B>;
    let _x60: &'_x60 mut ();
    let _x61: &'_x61 mut &'_4 mut Box<B>;

    _0 = ();
    _3 = Box::new(0isize);
    _4 = Box::new(1isize);
    _2 = B(move _3, move _4);
    _x0 = &mut _4;
    _u1 = storage_dead::<'static, '_x0, Box<isize>>(move _x0);
    _x2 = &mut _3;
    _u1 = storage_dead::<'static, '_x2, Box<isize>>(move _x2);
    a = Box::new(move _2);
    _x3 = &mut _2;
    _u1 = storage_dead::<'static, '_x3, B>(move _x3);
    _x_5 = &mut (*a as B).0;
    _y_6 = move (*a as B).1;
    _8 = &two_phase *_x_5;
    _r4 = use_mut::<'static, '_9, Box<isize>>(move _8);
    match _r4 {
      Result::Ok => {
        _7 = move (_r4 as Result::Ok).0;
      },
      Result::Panic => {
        _d5 = &mut _y_6;
        _r6 = drop_glue::<'static, '_d5, Box<isize>>(move _d5);
        match _r6 {
          Result::Ok => {
          },
          Result::Panic => {
            _x7 = &mut _14;
            _u1 = storage_dead::<'static, '_x7, ()>(move _x7);
            _x8 = &mut _13;
            _u1 = storage_dead::<'static, '_x8, &'_6 mut Box<B>>(move _x8);
            _x9 = &mut _12;
            _u1 = storage_dead::<'static, '_x9, ()>(move _x9);
            _x10 = &mut _11;
            _u1 = storage_dead::<'static, '_x10, &'_5 mut Box<B>>(move _x10);
            _x11 = &mut _10;
            _u1 = storage_dead::<'static, '_x11, ()>(move _x11);
            _x12 = &mut _9;
            _u1 = storage_dead::<'static, '_x12, &'_4 mut Box<B>>(move _x12);
            abort;
          },
        }
        _d13 = &mut (*a as B).0;
        _r14 = drop_glue::<'static, '_d13, Box<isize>>(move _d13);
        match _r14 {
          Result::Ok => {
          },
          Result::Panic => {
            _x15 = &mut _14;
            _u1 = storage_dead::<'static, '_x15, ()>(move _x15);
            _x16 = &mut _13;
            _u1 = storage_dead::<'static, '_x16, &'_6 mut Box<B>>(move _x16);
            _x17 = &mut _12;
            _u1 = storage_dead::<'static, '_x17, ()>(move _x17);
            _x18 = &mut _11;
            _u1 = storage_dead::<'static, '_x18, &'_5 mut Box<B>>(move _x18);
            _x19 = &mut _10;
            _u1 = storage_dead::<'static, '_x19, ()>(move _x19);
            _x20 = &mut _9;
            _u1 = storage_dead::<'static, '_x20, &'_4 mut Box<B>>(move _x20);
            abort;
          },
        }
        _13 = &mut a;
        free *_13;
        _x21 = &mut _14;
        _u1 = storage_dead::<'static, '_x21, ()>(move _x21);
        _x22 = &mut _13;
        _u1 = storage_dead::<'static, '_x22, &'_6 mut Box<B>>(move _x22);
        _x23 = &mut _12;
        _u1 = storage_dead::<'static, '_x23, ()>(move _x23);
        _x24 = &mut _11;
        _u1 = storage_dead::<'static, '_x24, &'_5 mut Box<B>>(move _x24);
        _x25 = &mut _10;
        _u1 = storage_dead::<'static, '_x25, ()>(move _x25);
        _x26 = &mut _9;
        _u1 = storage_dead::<'static, '_x26, &'_4 mut Box<B>>(move _x26);
        @out = Result::<()>::Panic;
        return;
      },
    }
    _x27 = &mut _8;
    _u1 = storage_dead::<'static, '_x27, &'_2 mut Box<isize>>(move _x27);
    _x28 = &mut _7;
    _u1 = storage_dead::<'static, '_x28, ()>(move _x28);
    _0 = ();
    _d29 = &mut _y_6;
    _r30 = drop_glue::<'static, '_d29, Box<isize>>(move _d29);
    match _r30 {
      Result::Ok => {
      },
      Result::Panic => {
        _d31 = &mut (*a as B).0;
        _r32 = drop_glue::<'static, '_d31, Box<isize>>(move _d31);
        match _r32 {
          Result::Ok => {
          },
          Result::Panic => {
            _x33 = &mut _14;
            _u1 = storage_dead::<'static, '_x33, ()>(move _x33);
            _x34 = &mut _13;
            _u1 = storage_dead::<'static, '_x34, &'_6 mut Box<B>>(move _x34);
            _x35 = &mut _12;
            _u1 = storage_dead::<'static, '_x35, ()>(move _x35);
            _x36 = &mut _11;
            _u1 = storage_dead::<'static, '_x36, &'_5 mut Box<B>>(move _x36);
            _x37 = &mut _10;
            _u1 = storage_dead::<'static, '_x37, ()>(move _x37);
            _x38 = &mut _9;
            _u1 = storage_dead::<'static, '_x38, &'_4 mut Box<B>>(move _x38);
            abort;
          },
        }
        _13 = &mut a;
        free *_13;
        _x39 = &mut _14;
        _u1 = storage_dead::<'static, '_x39, ()>(move _x39);
        _x40 = &mut _13;
        _u1 = storage_dead::<'static, '_x40, &'_6 mut Box<B>>(move _x40);
        _x41 = &mut _12;
        _u1 = storage_dead::<'static, '_x41, ()>(move _x41);
        _x42 = &mut _11;
        _u1 = storage_dead::<'static, '_x42, &'_5 mut Box<B>>(move _x42);
        _x43 = &mut _10;
        _u1 = storage_dead::<'static, '_x43, ()>(move _x43);
        _x44 = &mut _9;
        _u1 = storage_dead::<'static, '_x44, &'_4 mut Box<B>>(move _x44);
        @out = Result::<()>::Panic;
        return;
      },
    }
    _x45 = &mut _y_6;
    _u1 = storage_dead::<'static, '_x45, Box<isize>>(move _x45);
    _x46 = &mut _x_5;
    _u1 = storage_dead::<'static, '_x46, &'_1 mut Box<isize>>(move _x46);
    _d47 = &mut (*a as B).0;
    _r48 = drop_glue::<'static, '_d47, Box<isize>>(move _d47);
    match _r48 {
      Result::Ok => {
      },
      Result::Panic => {
        _11 = &mut a;
        free *_11;
        _x49 = &mut _14;
        _u1 = storage_dead::<'static, '_x49, ()>(move _x49);
        _x50 = &mut _13;
        _u1 = storage_dead::<'static, '_x50, &'_6 mut Box<B>>(move _x50);
        _x51 = &mut _12;
        _u1 = storage_dead::<'static, '_x51, ()>(move _x51);
        _x52 = &mut _11;
        _u1 = storage_dead::<'static, '_x52, &'_5 mut Box<B>>(move _x52);
        _x53 = &mut _10;
        _u1 = storage_dead::<'static, '_x53, ()>(move _x53);
        _x54 = &mut _9;
        _u1 = storage_dead::<'static, '_x54, &'_4 mut Box<B>>(move _x54);
        @out = Result::<()>::Panic;
        return;
      },
    }
    _9 = &mut a;
    free *_9;
    _x55 = &mut a;
    _u1 = storage_dead::<'static, '_x55, Box<B>>(move _x55);
    _x56 = &mut _14;
    _u1 = storage_dead::<'static, '_x56, ()>(move _x56);
    _x57 = &mut _13;
    _u1 = storage_dead::<'static, '_x57, &'_6 mut Box<B>>(move _x57);
    _x58 = &mut _12;
    _u1 = storage_dead::<'static, '_x58, ()>(move _x58);
    _x59 = &mut _11;
    _u1 = storage_dead::<'static, '_x59, &'_5 mut Box<B>>(move _x59);
    _x60 = &mut _10;
    _u1 = storage_dead::<'static, '_x60, ()>(move _x60);
    _x61 = &mut _9;
    _u1 = storage_dead::<'static, '_x61, &'_4 mut Box<B>>(move _x61);
    @out = Result::<()>::Ok(move _0);
    return;
  }

  fn borrow_after_mut_borrow<'static>() -> Result<()> {
    let _0: ();
    let a: Box<A>;
    let _2: A;
    let _3: Box<isize>;
    let _x_4: &'_1 mut Box<isize>;
    let _y_5: &'_3 isize;
    let _6: ();
    let _7: &'_4 mut Box<isize>;
    let _x0: &'_x0 mut Box<isize>;
    let _u1: ();
    let _x2: &'_x2 mut A;
    let _r3: Result<()>;
    let _d4: &'_d4 mut Box<A>;
    let _r5: Result<()>;
    let _x6: &'_x6 mut &'_4 mut Box<isize>;
    let _x7: &'_x7 mut ();
    let _x8: &'_x8 mut &'_3 isize;
    let _x9: &'_x9 mut &'_1 mut Box<isize>;
    let _d10: &'_d10 mut Box<A>;
    let _r11: Result<()>;
    let _x12: &'_x12 mut Box<A>;

    _0 = ();
    _3 = Box::new(0isize);
    _2 = A(move _3, 1isize);
    _x0 = &mut _3;
    _u1 = storage_dead::<'static, '_x0, Box<isize>>(move _x0);
    a = Box::new(move _2);
    _x2 = &mut _2;
    _u1 = storage_dead::<'static, '_x2, A>(move _x2);
    _x_4 = &mut (*a as A).0;
    _y_5 = &(*a as A).1;
    _7 = &two_phase *_x_4;
    _r3 = use_mut::<'static, '_6, Box<isize>>(move _7);
    match _r3 {
      Result::Ok => {
        _6 = move (_r3 as Result::Ok).0;
      },
      Result::Panic => {
        _d4 = &mut a;
        _r5 = drop_glue::<'static, '_d4, Box<A>>(move _d4);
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
    _u1 = storage_dead::<'static, '_x6, &'_4 mut Box<isize>>(move _x6);
    _x7 = &mut _6;
    _u1 = storage_dead::<'static, '_x7, ()>(move _x7);
    _0 = ();
    _x8 = &mut _y_5;
    _u1 = storage_dead::<'static, '_x8, &'_3 isize>(move _x8);
    _x9 = &mut _x_4;
    _u1 = storage_dead::<'static, '_x9, &'_1 mut Box<isize>>(move _x9);
    _d10 = &mut a;
    _r11 = drop_glue::<'static, '_d10, Box<A>>(move _d10);
    match _r11 {
      Result::Ok => {
      },
      Result::Panic => {
        @out = Result::<()>::Panic;
        return;
      },
    }
    _x12 = &mut a;
    _u1 = storage_dead::<'static, '_x12, Box<A>>(move _x12);
    @out = Result::<()>::Ok(move _0);
    return;
  }

  fn mut_borrow_after_borrow<'static>() -> Result<()> {
    let _0: ();
    let a: Box<A>;
    let _2: A;
    let _3: Box<isize>;
    let _x_4: &'_1 Box<isize>;
    let _y_5: &'_3 mut isize;
    let _6: ();
    let _7: &'_4 Box<isize>;
    let _x0: &'_x0 mut Box<isize>;
    let _u1: ();
    let _x2: &'_x2 mut A;
    let _r3: Result<()>;
    let _d4: &'_d4 mut Box<A>;
    let _r5: Result<()>;
    let _x6: &'_x6 mut &'_4 Box<isize>;
    let _x7: &'_x7 mut ();
    let _x8: &'_x8 mut &'_3 mut isize;
    let _x9: &'_x9 mut &'_1 Box<isize>;
    let _d10: &'_d10 mut Box<A>;
    let _r11: Result<()>;
    let _x12: &'_x12 mut Box<A>;

    _0 = ();
    _3 = Box::new(0isize);
    _2 = A(move _3, 1isize);
    _x0 = &mut _3;
    _u1 = storage_dead::<'static, '_x0, Box<isize>>(move _x0);
    a = Box::new(move _2);
    _x2 = &mut _2;
    _u1 = storage_dead::<'static, '_x2, A>(move _x2);
    _x_4 = &(*a as A).0;
    _y_5 = &mut (*a as A).1;
    _7 = &*_x_4;
    _r3 = use_imm::<'static, '_6, Box<isize>>(move _7);
    match _r3 {
      Result::Ok => {
        _6 = move (_r3 as Result::Ok).0;
      },
      Result::Panic => {
        _d4 = &mut a;
        _r5 = drop_glue::<'static, '_d4, Box<A>>(move _d4);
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
    _u1 = storage_dead::<'static, '_x6, &'_4 Box<isize>>(move _x6);
    _x7 = &mut _6;
    _u1 = storage_dead::<'static, '_x7, ()>(move _x7);
    _0 = ();
    _x8 = &mut _y_5;
    _u1 = storage_dead::<'static, '_x8, &'_3 mut isize>(move _x8);
    _x9 = &mut _x_4;
    _u1 = storage_dead::<'static, '_x9, &'_1 Box<isize>>(move _x9);
    _d10 = &mut a;
    _r11 = drop_glue::<'static, '_d10, Box<A>>(move _d10);
    match _r11 {
      Result::Ok => {
      },
      Result::Panic => {
        @out = Result::<()>::Panic;
        return;
      },
    }
    _x12 = &mut a;
    _u1 = storage_dead::<'static, '_x12, Box<A>>(move _x12);
    @out = Result::<()>::Ok(move _0);
    return;
  }

  fn copy_after_move_nested<'static>() -> Result<()> {
    let _0: ();
    let a: Box<C>;
    let _2: C;
    let _3: Box<A>;
    let _4: A;
    let _5: Box<isize>;
    let _x_6: Box<isize>;
    let _y_7: isize;
    let _8: &'_1 mut Box<C>;
    let _9: ();
    let _10: &'_2 mut Box<C>;
    let _11: ();
    let _12: &'_5 mut Box<A>;
    let _13: ();
    let _14: &'_7 mut Box<C>;
    let _15: ();
    let _16: &'_8 mut Box<A>;
    let _17: ();
    let _x0: &'_x0 mut Box<isize>;
    let _u1: ();
    let _x2: &'_x2 mut A;
    let _x3: &'_x3 mut Box<A>;
    let _x4: &'_x4 mut C;
    let _x5: &'_x5 mut isize;
    let _d6: &'_d6 mut Box<isize>;
    let _r7: Result<()>;
    let _x8: &'_x8 mut ();
    let _x9: &'_x9 mut &'_8 mut Box<A>;
    let _x10: &'_x10 mut ();
    let _x11: &'_x11 mut &'_7 mut Box<C>;
    let _x12: &'_x12 mut ();
    let _x13: &'_x13 mut &'_5 mut Box<A>;
    let _x14: &'_x14 mut ();
    let _x15: &'_x15 mut &'_2 mut Box<C>;
    let _x16: &'_x16 mut ();
    let _x17: &'_x17 mut &'_1 mut Box<C>;
    let _x18: &'_x18 mut Box<isize>;
    let _x19: &'_x19 mut Box<C>;
    let _x20: &'_x20 mut ();
    let _x21: &'_x21 mut &'_8 mut Box<A>;
    let _x22: &'_x22 mut ();
    let _x23: &'_x23 mut &'_7 mut Box<C>;
    let _x24: &'_x24 mut ();
    let _x25: &'_x25 mut &'_5 mut Box<A>;
    let _x26: &'_x26 mut ();
    let _x27: &'_x27 mut &'_2 mut Box<C>;
    let _x28: &'_x28 mut ();
    let _x29: &'_x29 mut &'_1 mut Box<C>;

    _0 = ();
    _5 = Box::new(0isize);
    _4 = A(move _5, 1isize);
    _x0 = &mut _5;
    _u1 = storage_dead::<'static, '_x0, Box<isize>>(move _x0);
    _3 = Box::new(move _4);
    _x2 = &mut _4;
    _u1 = storage_dead::<'static, '_x2, A>(move _x2);
    _2 = C(move _3, 2isize);
    _x3 = &mut _3;
    _u1 = storage_dead::<'static, '_x3, Box<A>>(move _x3);
    a = Box::new(move _2);
    _x4 = &mut _2;
    _u1 = storage_dead::<'static, '_x4, C>(move _x4);
    _x_6 = move (*(*a as C).0 as A).0;
    _y_7 = copy (*a as C).1;
    _0 = ();
    _x5 = &mut _y_7;
    _u1 = storage_dead::<'static, '_x5, isize>(move _x5);
    _d6 = &mut _x_6;
    _r7 = drop_glue::<'static, '_d6, Box<isize>>(move _d6);
    match _r7 {
      Result::Ok => {
      },
      Result::Panic => {
        _16 = &mut (*a as C).0;
        free *_16;
        _14 = &mut a;
        free *_14;
        _x8 = &mut _17;
        _u1 = storage_dead::<'static, '_x8, ()>(move _x8);
        _x9 = &mut _16;
        _u1 = storage_dead::<'static, '_x9, &'_8 mut Box<A>>(move _x9);
        _x10 = &mut _15;
        _u1 = storage_dead::<'static, '_x10, ()>(move _x10);
        _x11 = &mut _14;
        _u1 = storage_dead::<'static, '_x11, &'_7 mut Box<C>>(move _x11);
        _x12 = &mut _13;
        _u1 = storage_dead::<'static, '_x12, ()>(move _x12);
        _x13 = &mut _12;
        _u1 = storage_dead::<'static, '_x13, &'_5 mut Box<A>>(move _x13);
        _x14 = &mut _11;
        _u1 = storage_dead::<'static, '_x14, ()>(move _x14);
        _x15 = &mut _10;
        _u1 = storage_dead::<'static, '_x15, &'_2 mut Box<C>>(move _x15);
        _x16 = &mut _9;
        _u1 = storage_dead::<'static, '_x16, ()>(move _x16);
        _x17 = &mut _8;
        _u1 = storage_dead::<'static, '_x17, &'_1 mut Box<C>>(move _x17);
        @out = Result::<()>::Panic;
        return;
      },
    }
    _x18 = &mut _x_6;
    _u1 = storage_dead::<'static, '_x18, Box<isize>>(move _x18);
    _12 = &mut (*a as C).0;
    free *_12;
    _8 = &mut a;
    free *_8;
    _x19 = &mut a;
    _u1 = storage_dead::<'static, '_x19, Box<C>>(move _x19);
    _x20 = &mut _17;
    _u1 = storage_dead::<'static, '_x20, ()>(move _x20);
    _x21 = &mut _16;
    _u1 = storage_dead::<'static, '_x21, &'_8 mut Box<A>>(move _x21);
    _x22 = &mut _15;
    _u1 = storage_dead::<'static, '_x22, ()>(move _x22);
    _x23 = &mut _14;
    _u1 = storage_dead::<'static, '_x23, &'_7 mut Box<C>>(move _x23);
    _x24 = &mut _13;
    _u1 = storage_dead::<'static, '_x24, ()>(move _x24);
    _x25 = &mut _12;
    _u1 = storage_dead::<'static, '_x25, &'_5 mut Box<A>>(move _x25);
    _x26 = &mut _11;
    _u1 = storage_dead::<'static, '_x26, ()>(move _x26);
    _x27 = &mut _10;
    _u1 = storage_dead::<'static, '_x27, &'_2 mut Box<C>>(move _x27);
    _x28 = &mut _9;
    _u1 = storage_dead::<'static, '_x28, ()>(move _x28);
    _x29 = &mut _8;
    _u1 = storage_dead::<'static, '_x29, &'_1 mut Box<C>>(move _x29);
    @out = Result::<()>::Ok(move _0);
    return;
  }

  fn move_after_move_nested<'static>() -> Result<()> {
    let _0: ();
    let a: Box<D>;
    let _2: D;
    let _3: Box<A>;
    let _4: A;
    let _5: Box<isize>;
    let _6: Box<isize>;
    let _x_7: Box<isize>;
    let _y_8: Box<isize>;
    let _9: &'_1 mut Box<D>;
    let _10: ();
    let _11: &'_2 mut Box<D>;
    let _12: ();
    let _13: &'_5 mut Box<A>;
    let _14: ();
    let _15: &'_7 mut Box<D>;
    let _16: ();
    let _17: &'_8 mut Box<A>;
    let _18: ();
    let _x0: &'_x0 mut Box<isize>;
    let _u1: ();
    let _x2: &'_x2 mut A;
    let _x3: &'_x3 mut Box<isize>;
    let _x4: &'_x4 mut Box<A>;
    let _x5: &'_x5 mut D;
    let _d6: &'_d6 mut Box<isize>;
    let _r7: Result<()>;
    let _d8: &'_d8 mut Box<isize>;
    let _r9: Result<()>;
    let _x10: &'_x10 mut ();
    let _x11: &'_x11 mut &'_8 mut Box<A>;
    let _x12: &'_x12 mut ();
    let _x13: &'_x13 mut &'_7 mut Box<D>;
    let _x14: &'_x14 mut ();
    let _x15: &'_x15 mut &'_5 mut Box<A>;
    let _x16: &'_x16 mut ();
    let _x17: &'_x17 mut &'_2 mut Box<D>;
    let _x18: &'_x18 mut ();
    let _x19: &'_x19 mut &'_1 mut Box<D>;
    let _x20: &'_x20 mut ();
    let _x21: &'_x21 mut &'_8 mut Box<A>;
    let _x22: &'_x22 mut ();
    let _x23: &'_x23 mut &'_7 mut Box<D>;
    let _x24: &'_x24 mut ();
    let _x25: &'_x25 mut &'_5 mut Box<A>;
    let _x26: &'_x26 mut ();
    let _x27: &'_x27 mut &'_2 mut Box<D>;
    let _x28: &'_x28 mut ();
    let _x29: &'_x29 mut &'_1 mut Box<D>;
    let _x30: &'_x30 mut Box<isize>;
    let _d31: &'_d31 mut Box<isize>;
    let _r32: Result<()>;
    let _x33: &'_x33 mut ();
    let _x34: &'_x34 mut &'_8 mut Box<A>;
    let _x35: &'_x35 mut ();
    let _x36: &'_x36 mut &'_7 mut Box<D>;
    let _x37: &'_x37 mut ();
    let _x38: &'_x38 mut &'_5 mut Box<A>;
    let _x39: &'_x39 mut ();
    let _x40: &'_x40 mut &'_2 mut Box<D>;
    let _x41: &'_x41 mut ();
    let _x42: &'_x42 mut &'_1 mut Box<D>;
    let _x43: &'_x43 mut Box<isize>;
    let _x44: &'_x44 mut Box<D>;
    let _x45: &'_x45 mut ();
    let _x46: &'_x46 mut &'_8 mut Box<A>;
    let _x47: &'_x47 mut ();
    let _x48: &'_x48 mut &'_7 mut Box<D>;
    let _x49: &'_x49 mut ();
    let _x50: &'_x50 mut &'_5 mut Box<A>;
    let _x51: &'_x51 mut ();
    let _x52: &'_x52 mut &'_2 mut Box<D>;
    let _x53: &'_x53 mut ();
    let _x54: &'_x54 mut &'_1 mut Box<D>;

    _0 = ();
    _5 = Box::new(0isize);
    _4 = A(move _5, 1isize);
    _x0 = &mut _5;
    _u1 = storage_dead::<'static, '_x0, Box<isize>>(move _x0);
    _3 = Box::new(move _4);
    _x2 = &mut _4;
    _u1 = storage_dead::<'static, '_x2, A>(move _x2);
    _6 = Box::new(2isize);
    _2 = D(move _3, move _6);
    _x3 = &mut _6;
    _u1 = storage_dead::<'static, '_x3, Box<isize>>(move _x3);
    _x4 = &mut _3;
    _u1 = storage_dead::<'static, '_x4, Box<A>>(move _x4);
    a = Box::new(move _2);
    _x5 = &mut _2;
    _u1 = storage_dead::<'static, '_x5, D>(move _x5);
    _x_7 = move (*(*a as D).0 as A).0;
    _y_8 = move (*a as D).1;
    _0 = ();
    _d6 = &mut _y_8;
    _r7 = drop_glue::<'static, '_d6, Box<isize>>(move _d6);
    match _r7 {
      Result::Ok => {
      },
      Result::Panic => {
        _d8 = &mut _x_7;
        _r9 = drop_glue::<'static, '_d8, Box<isize>>(move _d8);
        match _r9 {
          Result::Ok => {
          },
          Result::Panic => {
            _x10 = &mut _18;
            _u1 = storage_dead::<'static, '_x10, ()>(move _x10);
            _x11 = &mut _17;
            _u1 = storage_dead::<'static, '_x11, &'_8 mut Box<A>>(move _x11);
            _x12 = &mut _16;
            _u1 = storage_dead::<'static, '_x12, ()>(move _x12);
            _x13 = &mut _15;
            _u1 = storage_dead::<'static, '_x13, &'_7 mut Box<D>>(move _x13);
            _x14 = &mut _14;
            _u1 = storage_dead::<'static, '_x14, ()>(move _x14);
            _x15 = &mut _13;
            _u1 = storage_dead::<'static, '_x15, &'_5 mut Box<A>>(move _x15);
            _x16 = &mut _12;
            _u1 = storage_dead::<'static, '_x16, ()>(move _x16);
            _x17 = &mut _11;
            _u1 = storage_dead::<'static, '_x17, &'_2 mut Box<D>>(move _x17);
            _x18 = &mut _10;
            _u1 = storage_dead::<'static, '_x18, ()>(move _x18);
            _x19 = &mut _9;
            _u1 = storage_dead::<'static, '_x19, &'_1 mut Box<D>>(move _x19);
            abort;
          },
        }
        _17 = &mut (*a as D).0;
        free *_17;
        _15 = &mut a;
        free *_15;
        _x20 = &mut _18;
        _u1 = storage_dead::<'static, '_x20, ()>(move _x20);
        _x21 = &mut _17;
        _u1 = storage_dead::<'static, '_x21, &'_8 mut Box<A>>(move _x21);
        _x22 = &mut _16;
        _u1 = storage_dead::<'static, '_x22, ()>(move _x22);
        _x23 = &mut _15;
        _u1 = storage_dead::<'static, '_x23, &'_7 mut Box<D>>(move _x23);
        _x24 = &mut _14;
        _u1 = storage_dead::<'static, '_x24, ()>(move _x24);
        _x25 = &mut _13;
        _u1 = storage_dead::<'static, '_x25, &'_5 mut Box<A>>(move _x25);
        _x26 = &mut _12;
        _u1 = storage_dead::<'static, '_x26, ()>(move _x26);
        _x27 = &mut _11;
        _u1 = storage_dead::<'static, '_x27, &'_2 mut Box<D>>(move _x27);
        _x28 = &mut _10;
        _u1 = storage_dead::<'static, '_x28, ()>(move _x28);
        _x29 = &mut _9;
        _u1 = storage_dead::<'static, '_x29, &'_1 mut Box<D>>(move _x29);
        @out = Result::<()>::Panic;
        return;
      },
    }
    _x30 = &mut _y_8;
    _u1 = storage_dead::<'static, '_x30, Box<isize>>(move _x30);
    _d31 = &mut _x_7;
    _r32 = drop_glue::<'static, '_d31, Box<isize>>(move _d31);
    match _r32 {
      Result::Ok => {
      },
      Result::Panic => {
        _17 = &mut (*a as D).0;
        free *_17;
        _15 = &mut a;
        free *_15;
        _x33 = &mut _18;
        _u1 = storage_dead::<'static, '_x33, ()>(move _x33);
        _x34 = &mut _17;
        _u1 = storage_dead::<'static, '_x34, &'_8 mut Box<A>>(move _x34);
        _x35 = &mut _16;
        _u1 = storage_dead::<'static, '_x35, ()>(move _x35);
        _x36 = &mut _15;
        _u1 = storage_dead::<'static, '_x36, &'_7 mut Box<D>>(move _x36);
        _x37 = &mut _14;
        _u1 = storage_dead::<'static, '_x37, ()>(move _x37);
        _x38 = &mut _13;
        _u1 = storage_dead::<'static, '_x38, &'_5 mut Box<A>>(move _x38);
        _x39 = &mut _12;
        _u1 = storage_dead::<'static, '_x39, ()>(move _x39);
        _x40 = &mut _11;
        _u1 = storage_dead::<'static, '_x40, &'_2 mut Box<D>>(move _x40);
        _x41 = &mut _10;
        _u1 = storage_dead::<'static, '_x41, ()>(move _x41);
        _x42 = &mut _9;
        _u1 = storage_dead::<'static, '_x42, &'_1 mut Box<D>>(move _x42);
        @out = Result::<()>::Panic;
        return;
      },
    }
    _x43 = &mut _x_7;
    _u1 = storage_dead::<'static, '_x43, Box<isize>>(move _x43);
    _13 = &mut (*a as D).0;
    free *_13;
    _9 = &mut a;
    free *_9;
    _x44 = &mut a;
    _u1 = storage_dead::<'static, '_x44, Box<D>>(move _x44);
    _x45 = &mut _18;
    _u1 = storage_dead::<'static, '_x45, ()>(move _x45);
    _x46 = &mut _17;
    _u1 = storage_dead::<'static, '_x46, &'_8 mut Box<A>>(move _x46);
    _x47 = &mut _16;
    _u1 = storage_dead::<'static, '_x47, ()>(move _x47);
    _x48 = &mut _15;
    _u1 = storage_dead::<'static, '_x48, &'_7 mut Box<D>>(move _x48);
    _x49 = &mut _14;
    _u1 = storage_dead::<'static, '_x49, ()>(move _x49);
    _x50 = &mut _13;
    _u1 = storage_dead::<'static, '_x50, &'_5 mut Box<A>>(move _x50);
    _x51 = &mut _12;
    _u1 = storage_dead::<'static, '_x51, ()>(move _x51);
    _x52 = &mut _11;
    _u1 = storage_dead::<'static, '_x52, &'_2 mut Box<D>>(move _x52);
    _x53 = &mut _10;
    _u1 = storage_dead::<'static, '_x53, ()>(move _x53);
    _x54 = &mut _9;
    _u1 = storage_dead::<'static, '_x54, &'_1 mut Box<D>>(move _x54);
    @out = Result::<()>::Ok(move _0);
    return;
  }

  fn borrow_after_move_nested<'static>() -> Result<()> {
    let _0: ();
    let a: Box<C>;
    let _2: C;
    let _3: Box<A>;
    let _4: A;
    let _5: Box<isize>;
    let _x_6: Box<isize>;
    let _y_7: &'_1 isize;
    let _8: &'_3 mut Box<C>;
    let _9: ();
    let _10: &'_4 mut Box<C>;
    let _11: ();
    let _12: &'_7 mut Box<A>;
    let _13: ();
    let _14: &'_9 mut Box<C>;
    let _15: ();
    let _16: &'_10 mut Box<A>;
    let _17: ();
    let _x0: &'_x0 mut Box<isize>;
    let _u1: ();
    let _x2: &'_x2 mut A;
    let _x3: &'_x3 mut Box<A>;
    let _x4: &'_x4 mut C;
    let _x5: &'_x5 mut &'_1 isize;
    let _d6: &'_d6 mut Box<isize>;
    let _r7: Result<()>;
    let _x8: &'_x8 mut ();
    let _x9: &'_x9 mut &'_10 mut Box<A>;
    let _x10: &'_x10 mut ();
    let _x11: &'_x11 mut &'_9 mut Box<C>;
    let _x12: &'_x12 mut ();
    let _x13: &'_x13 mut &'_7 mut Box<A>;
    let _x14: &'_x14 mut ();
    let _x15: &'_x15 mut &'_4 mut Box<C>;
    let _x16: &'_x16 mut ();
    let _x17: &'_x17 mut &'_3 mut Box<C>;
    let _x18: &'_x18 mut Box<isize>;
    let _x19: &'_x19 mut Box<C>;
    let _x20: &'_x20 mut ();
    let _x21: &'_x21 mut &'_10 mut Box<A>;
    let _x22: &'_x22 mut ();
    let _x23: &'_x23 mut &'_9 mut Box<C>;
    let _x24: &'_x24 mut ();
    let _x25: &'_x25 mut &'_7 mut Box<A>;
    let _x26: &'_x26 mut ();
    let _x27: &'_x27 mut &'_4 mut Box<C>;
    let _x28: &'_x28 mut ();
    let _x29: &'_x29 mut &'_3 mut Box<C>;

    _0 = ();
    _5 = Box::new(0isize);
    _4 = A(move _5, 1isize);
    _x0 = &mut _5;
    _u1 = storage_dead::<'static, '_x0, Box<isize>>(move _x0);
    _3 = Box::new(move _4);
    _x2 = &mut _4;
    _u1 = storage_dead::<'static, '_x2, A>(move _x2);
    _2 = C(move _3, 2isize);
    _x3 = &mut _3;
    _u1 = storage_dead::<'static, '_x3, Box<A>>(move _x3);
    a = Box::new(move _2);
    _x4 = &mut _2;
    _u1 = storage_dead::<'static, '_x4, C>(move _x4);
    _x_6 = move (*(*a as C).0 as A).0;
    _y_7 = &(*a as C).1;
    _0 = ();
    _x5 = &mut _y_7;
    _u1 = storage_dead::<'static, '_x5, &'_1 isize>(move _x5);
    _d6 = &mut _x_6;
    _r7 = drop_glue::<'static, '_d6, Box<isize>>(move _d6);
    match _r7 {
      Result::Ok => {
      },
      Result::Panic => {
        _16 = &mut (*a as C).0;
        free *_16;
        _14 = &mut a;
        free *_14;
        _x8 = &mut _17;
        _u1 = storage_dead::<'static, '_x8, ()>(move _x8);
        _x9 = &mut _16;
        _u1 = storage_dead::<'static, '_x9, &'_10 mut Box<A>>(move _x9);
        _x10 = &mut _15;
        _u1 = storage_dead::<'static, '_x10, ()>(move _x10);
        _x11 = &mut _14;
        _u1 = storage_dead::<'static, '_x11, &'_9 mut Box<C>>(move _x11);
        _x12 = &mut _13;
        _u1 = storage_dead::<'static, '_x12, ()>(move _x12);
        _x13 = &mut _12;
        _u1 = storage_dead::<'static, '_x13, &'_7 mut Box<A>>(move _x13);
        _x14 = &mut _11;
        _u1 = storage_dead::<'static, '_x14, ()>(move _x14);
        _x15 = &mut _10;
        _u1 = storage_dead::<'static, '_x15, &'_4 mut Box<C>>(move _x15);
        _x16 = &mut _9;
        _u1 = storage_dead::<'static, '_x16, ()>(move _x16);
        _x17 = &mut _8;
        _u1 = storage_dead::<'static, '_x17, &'_3 mut Box<C>>(move _x17);
        @out = Result::<()>::Panic;
        return;
      },
    }
    _x18 = &mut _x_6;
    _u1 = storage_dead::<'static, '_x18, Box<isize>>(move _x18);
    _12 = &mut (*a as C).0;
    free *_12;
    _8 = &mut a;
    free *_8;
    _x19 = &mut a;
    _u1 = storage_dead::<'static, '_x19, Box<C>>(move _x19);
    _x20 = &mut _17;
    _u1 = storage_dead::<'static, '_x20, ()>(move _x20);
    _x21 = &mut _16;
    _u1 = storage_dead::<'static, '_x21, &'_10 mut Box<A>>(move _x21);
    _x22 = &mut _15;
    _u1 = storage_dead::<'static, '_x22, ()>(move _x22);
    _x23 = &mut _14;
    _u1 = storage_dead::<'static, '_x23, &'_9 mut Box<C>>(move _x23);
    _x24 = &mut _13;
    _u1 = storage_dead::<'static, '_x24, ()>(move _x24);
    _x25 = &mut _12;
    _u1 = storage_dead::<'static, '_x25, &'_7 mut Box<A>>(move _x25);
    _x26 = &mut _11;
    _u1 = storage_dead::<'static, '_x26, ()>(move _x26);
    _x27 = &mut _10;
    _u1 = storage_dead::<'static, '_x27, &'_4 mut Box<C>>(move _x27);
    _x28 = &mut _9;
    _u1 = storage_dead::<'static, '_x28, ()>(move _x28);
    _x29 = &mut _8;
    _u1 = storage_dead::<'static, '_x29, &'_3 mut Box<C>>(move _x29);
    @out = Result::<()>::Ok(move _0);
    return;
  }

  fn move_after_borrow_nested<'static>() -> Result<()> {
    let _0: ();
    let a: Box<D>;
    let _2: D;
    let _3: Box<A>;
    let _4: A;
    let _5: Box<isize>;
    let _6: Box<isize>;
    let _x_7: &'_1 Box<isize>;
    let _y_8: Box<isize>;
    let _9: ();
    let _10: &'_2 Box<isize>;
    let _11: &'_4 mut Box<D>;
    let _12: ();
    let _13: &'_5 mut Box<D>;
    let _14: ();
    let _15: &'_6 mut Box<D>;
    let _16: ();
    let _x0: &'_x0 mut Box<isize>;
    let _u1: ();
    let _x2: &'_x2 mut A;
    let _x3: &'_x3 mut Box<isize>;
    let _x4: &'_x4 mut Box<A>;
    let _x5: &'_x5 mut D;
    let _r6: Result<()>;
    let _d7: &'_d7 mut Box<isize>;
    let _r8: Result<()>;
    let _x9: &'_x9 mut ();
    let _x10: &'_x10 mut &'_6 mut Box<D>;
    let _x11: &'_x11 mut ();
    let _x12: &'_x12 mut &'_5 mut Box<D>;
    let _x13: &'_x13 mut ();
    let _x14: &'_x14 mut &'_4 mut Box<D>;
    let _d15: &'_d15 mut Box<A>;
    let _r16: Result<()>;
    let _x17: &'_x17 mut ();
    let _x18: &'_x18 mut &'_6 mut Box<D>;
    let _x19: &'_x19 mut ();
    let _x20: &'_x20 mut &'_5 mut Box<D>;
    let _x21: &'_x21 mut ();
    let _x22: &'_x22 mut &'_4 mut Box<D>;
    let _x23: &'_x23 mut ();
    let _x24: &'_x24 mut &'_6 mut Box<D>;
    let _x25: &'_x25 mut ();
    let _x26: &'_x26 mut &'_5 mut Box<D>;
    let _x27: &'_x27 mut ();
    let _x28: &'_x28 mut &'_4 mut Box<D>;
    let _x29: &'_x29 mut &'_2 Box<isize>;
    let _x30: &'_x30 mut ();
    let _d31: &'_d31 mut Box<isize>;
    let _r32: Result<()>;
    let _d33: &'_d33 mut Box<A>;
    let _r34: Result<()>;
    let _x35: &'_x35 mut ();
    let _x36: &'_x36 mut &'_6 mut Box<D>;
    let _x37: &'_x37 mut ();
    let _x38: &'_x38 mut &'_5 mut Box<D>;
    let _x39: &'_x39 mut ();
    let _x40: &'_x40 mut &'_4 mut Box<D>;
    let _x41: &'_x41 mut ();
    let _x42: &'_x42 mut &'_6 mut Box<D>;
    let _x43: &'_x43 mut ();
    let _x44: &'_x44 mut &'_5 mut Box<D>;
    let _x45: &'_x45 mut ();
    let _x46: &'_x46 mut &'_4 mut Box<D>;
    let _x47: &'_x47 mut Box<isize>;
    let _x48: &'_x48 mut &'_1 Box<isize>;
    let _d49: &'_d49 mut Box<A>;
    let _r50: Result<()>;
    let _x51: &'_x51 mut ();
    let _x52: &'_x52 mut &'_6 mut Box<D>;
    let _x53: &'_x53 mut ();
    let _x54: &'_x54 mut &'_5 mut Box<D>;
    let _x55: &'_x55 mut ();
    let _x56: &'_x56 mut &'_4 mut Box<D>;
    let _x57: &'_x57 mut Box<D>;
    let _x58: &'_x58 mut ();
    let _x59: &'_x59 mut &'_6 mut Box<D>;
    let _x60: &'_x60 mut ();
    let _x61: &'_x61 mut &'_5 mut Box<D>;
    let _x62: &'_x62 mut ();
    let _x63: &'_x63 mut &'_4 mut Box<D>;

    _0 = ();
    _5 = Box::new(0isize);
    _4 = A(move _5, 1isize);
    _x0 = &mut _5;
    _u1 = storage_dead::<'static, '_x0, Box<isize>>(move _x0);
    _3 = Box::new(move _4);
    _x2 = &mut _4;
    _u1 = storage_dead::<'static, '_x2, A>(move _x2);
    _6 = Box::new(2isize);
    _2 = D(move _3, move _6);
    _x3 = &mut _6;
    _u1 = storage_dead::<'static, '_x3, Box<isize>>(move _x3);
    _x4 = &mut _3;
    _u1 = storage_dead::<'static, '_x4, Box<A>>(move _x4);
    a = Box::new(move _2);
    _x5 = &mut _2;
    _u1 = storage_dead::<'static, '_x5, D>(move _x5);
    _x_7 = &(*(*a as D).0 as A).0;
    _y_8 = move (*a as D).1;
    _10 = &*_x_7;
    _r6 = use_imm::<'static, '_9, Box<isize>>(move _10);
    match _r6 {
      Result::Ok => {
        _9 = move (_r6 as Result::Ok).0;
      },
      Result::Panic => {
        _d7 = &mut _y_8;
        _r8 = drop_glue::<'static, '_d7, Box<isize>>(move _d7);
        match _r8 {
          Result::Ok => {
          },
          Result::Panic => {
            _x9 = &mut _16;
            _u1 = storage_dead::<'static, '_x9, ()>(move _x9);
            _x10 = &mut _15;
            _u1 = storage_dead::<'static, '_x10, &'_6 mut Box<D>>(move _x10);
            _x11 = &mut _14;
            _u1 = storage_dead::<'static, '_x11, ()>(move _x11);
            _x12 = &mut _13;
            _u1 = storage_dead::<'static, '_x12, &'_5 mut Box<D>>(move _x12);
            _x13 = &mut _12;
            _u1 = storage_dead::<'static, '_x13, ()>(move _x13);
            _x14 = &mut _11;
            _u1 = storage_dead::<'static, '_x14, &'_4 mut Box<D>>(move _x14);
            abort;
          },
        }
        _d15 = &mut (*a as D).0;
        _r16 = drop_glue::<'static, '_d15, Box<A>>(move _d15);
        match _r16 {
          Result::Ok => {
          },
          Result::Panic => {
            _x17 = &mut _16;
            _u1 = storage_dead::<'static, '_x17, ()>(move _x17);
            _x18 = &mut _15;
            _u1 = storage_dead::<'static, '_x18, &'_6 mut Box<D>>(move _x18);
            _x19 = &mut _14;
            _u1 = storage_dead::<'static, '_x19, ()>(move _x19);
            _x20 = &mut _13;
            _u1 = storage_dead::<'static, '_x20, &'_5 mut Box<D>>(move _x20);
            _x21 = &mut _12;
            _u1 = storage_dead::<'static, '_x21, ()>(move _x21);
            _x22 = &mut _11;
            _u1 = storage_dead::<'static, '_x22, &'_4 mut Box<D>>(move _x22);
            abort;
          },
        }
        _15 = &mut a;
        free *_15;
        _x23 = &mut _16;
        _u1 = storage_dead::<'static, '_x23, ()>(move _x23);
        _x24 = &mut _15;
        _u1 = storage_dead::<'static, '_x24, &'_6 mut Box<D>>(move _x24);
        _x25 = &mut _14;
        _u1 = storage_dead::<'static, '_x25, ()>(move _x25);
        _x26 = &mut _13;
        _u1 = storage_dead::<'static, '_x26, &'_5 mut Box<D>>(move _x26);
        _x27 = &mut _12;
        _u1 = storage_dead::<'static, '_x27, ()>(move _x27);
        _x28 = &mut _11;
        _u1 = storage_dead::<'static, '_x28, &'_4 mut Box<D>>(move _x28);
        @out = Result::<()>::Panic;
        return;
      },
    }
    _x29 = &mut _10;
    _u1 = storage_dead::<'static, '_x29, &'_2 Box<isize>>(move _x29);
    _x30 = &mut _9;
    _u1 = storage_dead::<'static, '_x30, ()>(move _x30);
    _0 = ();
    _d31 = &mut _y_8;
    _r32 = drop_glue::<'static, '_d31, Box<isize>>(move _d31);
    match _r32 {
      Result::Ok => {
      },
      Result::Panic => {
        _d33 = &mut (*a as D).0;
        _r34 = drop_glue::<'static, '_d33, Box<A>>(move _d33);
        match _r34 {
          Result::Ok => {
          },
          Result::Panic => {
            _x35 = &mut _16;
            _u1 = storage_dead::<'static, '_x35, ()>(move _x35);
            _x36 = &mut _15;
            _u1 = storage_dead::<'static, '_x36, &'_6 mut Box<D>>(move _x36);
            _x37 = &mut _14;
            _u1 = storage_dead::<'static, '_x37, ()>(move _x37);
            _x38 = &mut _13;
            _u1 = storage_dead::<'static, '_x38, &'_5 mut Box<D>>(move _x38);
            _x39 = &mut _12;
            _u1 = storage_dead::<'static, '_x39, ()>(move _x39);
            _x40 = &mut _11;
            _u1 = storage_dead::<'static, '_x40, &'_4 mut Box<D>>(move _x40);
            abort;
          },
        }
        _15 = &mut a;
        free *_15;
        _x41 = &mut _16;
        _u1 = storage_dead::<'static, '_x41, ()>(move _x41);
        _x42 = &mut _15;
        _u1 = storage_dead::<'static, '_x42, &'_6 mut Box<D>>(move _x42);
        _x43 = &mut _14;
        _u1 = storage_dead::<'static, '_x43, ()>(move _x43);
        _x44 = &mut _13;
        _u1 = storage_dead::<'static, '_x44, &'_5 mut Box<D>>(move _x44);
        _x45 = &mut _12;
        _u1 = storage_dead::<'static, '_x45, ()>(move _x45);
        _x46 = &mut _11;
        _u1 = storage_dead::<'static, '_x46, &'_4 mut Box<D>>(move _x46);
        @out = Result::<()>::Panic;
        return;
      },
    }
    _x47 = &mut _y_8;
    _u1 = storage_dead::<'static, '_x47, Box<isize>>(move _x47);
    _x48 = &mut _x_7;
    _u1 = storage_dead::<'static, '_x48, &'_1 Box<isize>>(move _x48);
    _d49 = &mut (*a as D).0;
    _r50 = drop_glue::<'static, '_d49, Box<A>>(move _d49);
    match _r50 {
      Result::Ok => {
      },
      Result::Panic => {
        _13 = &mut a;
        free *_13;
        _x51 = &mut _16;
        _u1 = storage_dead::<'static, '_x51, ()>(move _x51);
        _x52 = &mut _15;
        _u1 = storage_dead::<'static, '_x52, &'_6 mut Box<D>>(move _x52);
        _x53 = &mut _14;
        _u1 = storage_dead::<'static, '_x53, ()>(move _x53);
        _x54 = &mut _13;
        _u1 = storage_dead::<'static, '_x54, &'_5 mut Box<D>>(move _x54);
        _x55 = &mut _12;
        _u1 = storage_dead::<'static, '_x55, ()>(move _x55);
        _x56 = &mut _11;
        _u1 = storage_dead::<'static, '_x56, &'_4 mut Box<D>>(move _x56);
        @out = Result::<()>::Panic;
        return;
      },
    }
    _11 = &mut a;
    free *_11;
    _x57 = &mut a;
    _u1 = storage_dead::<'static, '_x57, Box<D>>(move _x57);
    _x58 = &mut _16;
    _u1 = storage_dead::<'static, '_x58, ()>(move _x58);
    _x59 = &mut _15;
    _u1 = storage_dead::<'static, '_x59, &'_6 mut Box<D>>(move _x59);
    _x60 = &mut _14;
    _u1 = storage_dead::<'static, '_x60, ()>(move _x60);
    _x61 = &mut _13;
    _u1 = storage_dead::<'static, '_x61, &'_5 mut Box<D>>(move _x61);
    _x62 = &mut _12;
    _u1 = storage_dead::<'static, '_x62, ()>(move _x62);
    _x63 = &mut _11;
    _u1 = storage_dead::<'static, '_x63, &'_4 mut Box<D>>(move _x63);
    @out = Result::<()>::Ok(move _0);
    return;
  }

  fn copy_after_mut_borrow_nested<'static>() -> Result<()> {
    let _0: ();
    let a: Box<C>;
    let _2: C;
    let _3: Box<A>;
    let _4: A;
    let _5: Box<isize>;
    let _x_6: &'_1 mut Box<isize>;
    let _y_7: isize;
    let _8: ();
    let _9: &'_2 mut Box<isize>;
    let _x0: &'_x0 mut Box<isize>;
    let _u1: ();
    let _x2: &'_x2 mut A;
    let _x3: &'_x3 mut Box<A>;
    let _x4: &'_x4 mut C;
    let _r5: Result<()>;
    let _d6: &'_d6 mut Box<C>;
    let _r7: Result<()>;
    let _x8: &'_x8 mut &'_2 mut Box<isize>;
    let _x9: &'_x9 mut ();
    let _x10: &'_x10 mut isize;
    let _x11: &'_x11 mut &'_1 mut Box<isize>;
    let _d12: &'_d12 mut Box<C>;
    let _r13: Result<()>;
    let _x14: &'_x14 mut Box<C>;

    _0 = ();
    _5 = Box::new(0isize);
    _4 = A(move _5, 1isize);
    _x0 = &mut _5;
    _u1 = storage_dead::<'static, '_x0, Box<isize>>(move _x0);
    _3 = Box::new(move _4);
    _x2 = &mut _4;
    _u1 = storage_dead::<'static, '_x2, A>(move _x2);
    _2 = C(move _3, 2isize);
    _x3 = &mut _3;
    _u1 = storage_dead::<'static, '_x3, Box<A>>(move _x3);
    a = Box::new(move _2);
    _x4 = &mut _2;
    _u1 = storage_dead::<'static, '_x4, C>(move _x4);
    _x_6 = &mut (*(*a as C).0 as A).0;
    _y_7 = copy (*a as C).1;
    _9 = &two_phase *_x_6;
    _r5 = use_mut::<'static, '_4, Box<isize>>(move _9);
    match _r5 {
      Result::Ok => {
        _8 = move (_r5 as Result::Ok).0;
      },
      Result::Panic => {
        _d6 = &mut a;
        _r7 = drop_glue::<'static, '_d6, Box<C>>(move _d6);
        match _r7 {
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
    _x8 = &mut _9;
    _u1 = storage_dead::<'static, '_x8, &'_2 mut Box<isize>>(move _x8);
    _x9 = &mut _8;
    _u1 = storage_dead::<'static, '_x9, ()>(move _x9);
    _0 = ();
    _x10 = &mut _y_7;
    _u1 = storage_dead::<'static, '_x10, isize>(move _x10);
    _x11 = &mut _x_6;
    _u1 = storage_dead::<'static, '_x11, &'_1 mut Box<isize>>(move _x11);
    _d12 = &mut a;
    _r13 = drop_glue::<'static, '_d12, Box<C>>(move _d12);
    match _r13 {
      Result::Ok => {
      },
      Result::Panic => {
        @out = Result::<()>::Panic;
        return;
      },
    }
    _x14 = &mut a;
    _u1 = storage_dead::<'static, '_x14, Box<C>>(move _x14);
    @out = Result::<()>::Ok(move _0);
    return;
  }

  fn move_after_mut_borrow_nested<'static>() -> Result<()> {
    let _0: ();
    let a: Box<D>;
    let _2: D;
    let _3: Box<A>;
    let _4: A;
    let _5: Box<isize>;
    let _6: Box<isize>;
    let _x_7: &'_1 mut Box<isize>;
    let _y_8: Box<isize>;
    let _9: ();
    let _10: &'_2 mut Box<isize>;
    let _11: &'_4 mut Box<D>;
    let _12: ();
    let _13: &'_5 mut Box<D>;
    let _14: ();
    let _15: &'_6 mut Box<D>;
    let _16: ();
    let _x0: &'_x0 mut Box<isize>;
    let _u1: ();
    let _x2: &'_x2 mut A;
    let _x3: &'_x3 mut Box<isize>;
    let _x4: &'_x4 mut Box<A>;
    let _x5: &'_x5 mut D;
    let _r6: Result<()>;
    let _d7: &'_d7 mut Box<isize>;
    let _r8: Result<()>;
    let _x9: &'_x9 mut ();
    let _x10: &'_x10 mut &'_6 mut Box<D>;
    let _x11: &'_x11 mut ();
    let _x12: &'_x12 mut &'_5 mut Box<D>;
    let _x13: &'_x13 mut ();
    let _x14: &'_x14 mut &'_4 mut Box<D>;
    let _d15: &'_d15 mut Box<A>;
    let _r16: Result<()>;
    let _x17: &'_x17 mut ();
    let _x18: &'_x18 mut &'_6 mut Box<D>;
    let _x19: &'_x19 mut ();
    let _x20: &'_x20 mut &'_5 mut Box<D>;
    let _x21: &'_x21 mut ();
    let _x22: &'_x22 mut &'_4 mut Box<D>;
    let _x23: &'_x23 mut ();
    let _x24: &'_x24 mut &'_6 mut Box<D>;
    let _x25: &'_x25 mut ();
    let _x26: &'_x26 mut &'_5 mut Box<D>;
    let _x27: &'_x27 mut ();
    let _x28: &'_x28 mut &'_4 mut Box<D>;
    let _x29: &'_x29 mut &'_2 mut Box<isize>;
    let _x30: &'_x30 mut ();
    let _d31: &'_d31 mut Box<isize>;
    let _r32: Result<()>;
    let _d33: &'_d33 mut Box<A>;
    let _r34: Result<()>;
    let _x35: &'_x35 mut ();
    let _x36: &'_x36 mut &'_6 mut Box<D>;
    let _x37: &'_x37 mut ();
    let _x38: &'_x38 mut &'_5 mut Box<D>;
    let _x39: &'_x39 mut ();
    let _x40: &'_x40 mut &'_4 mut Box<D>;
    let _x41: &'_x41 mut ();
    let _x42: &'_x42 mut &'_6 mut Box<D>;
    let _x43: &'_x43 mut ();
    let _x44: &'_x44 mut &'_5 mut Box<D>;
    let _x45: &'_x45 mut ();
    let _x46: &'_x46 mut &'_4 mut Box<D>;
    let _x47: &'_x47 mut Box<isize>;
    let _x48: &'_x48 mut &'_1 mut Box<isize>;
    let _d49: &'_d49 mut Box<A>;
    let _r50: Result<()>;
    let _x51: &'_x51 mut ();
    let _x52: &'_x52 mut &'_6 mut Box<D>;
    let _x53: &'_x53 mut ();
    let _x54: &'_x54 mut &'_5 mut Box<D>;
    let _x55: &'_x55 mut ();
    let _x56: &'_x56 mut &'_4 mut Box<D>;
    let _x57: &'_x57 mut Box<D>;
    let _x58: &'_x58 mut ();
    let _x59: &'_x59 mut &'_6 mut Box<D>;
    let _x60: &'_x60 mut ();
    let _x61: &'_x61 mut &'_5 mut Box<D>;
    let _x62: &'_x62 mut ();
    let _x63: &'_x63 mut &'_4 mut Box<D>;

    _0 = ();
    _5 = Box::new(0isize);
    _4 = A(move _5, 1isize);
    _x0 = &mut _5;
    _u1 = storage_dead::<'static, '_x0, Box<isize>>(move _x0);
    _3 = Box::new(move _4);
    _x2 = &mut _4;
    _u1 = storage_dead::<'static, '_x2, A>(move _x2);
    _6 = Box::new(2isize);
    _2 = D(move _3, move _6);
    _x3 = &mut _6;
    _u1 = storage_dead::<'static, '_x3, Box<isize>>(move _x3);
    _x4 = &mut _3;
    _u1 = storage_dead::<'static, '_x4, Box<A>>(move _x4);
    a = Box::new(move _2);
    _x5 = &mut _2;
    _u1 = storage_dead::<'static, '_x5, D>(move _x5);
    _x_7 = &mut (*(*a as D).0 as A).0;
    _y_8 = move (*a as D).1;
    _10 = &two_phase *_x_7;
    _r6 = use_mut::<'static, '_9, Box<isize>>(move _10);
    match _r6 {
      Result::Ok => {
        _9 = move (_r6 as Result::Ok).0;
      },
      Result::Panic => {
        _d7 = &mut _y_8;
        _r8 = drop_glue::<'static, '_d7, Box<isize>>(move _d7);
        match _r8 {
          Result::Ok => {
          },
          Result::Panic => {
            _x9 = &mut _16;
            _u1 = storage_dead::<'static, '_x9, ()>(move _x9);
            _x10 = &mut _15;
            _u1 = storage_dead::<'static, '_x10, &'_6 mut Box<D>>(move _x10);
            _x11 = &mut _14;
            _u1 = storage_dead::<'static, '_x11, ()>(move _x11);
            _x12 = &mut _13;
            _u1 = storage_dead::<'static, '_x12, &'_5 mut Box<D>>(move _x12);
            _x13 = &mut _12;
            _u1 = storage_dead::<'static, '_x13, ()>(move _x13);
            _x14 = &mut _11;
            _u1 = storage_dead::<'static, '_x14, &'_4 mut Box<D>>(move _x14);
            abort;
          },
        }
        _d15 = &mut (*a as D).0;
        _r16 = drop_glue::<'static, '_d15, Box<A>>(move _d15);
        match _r16 {
          Result::Ok => {
          },
          Result::Panic => {
            _x17 = &mut _16;
            _u1 = storage_dead::<'static, '_x17, ()>(move _x17);
            _x18 = &mut _15;
            _u1 = storage_dead::<'static, '_x18, &'_6 mut Box<D>>(move _x18);
            _x19 = &mut _14;
            _u1 = storage_dead::<'static, '_x19, ()>(move _x19);
            _x20 = &mut _13;
            _u1 = storage_dead::<'static, '_x20, &'_5 mut Box<D>>(move _x20);
            _x21 = &mut _12;
            _u1 = storage_dead::<'static, '_x21, ()>(move _x21);
            _x22 = &mut _11;
            _u1 = storage_dead::<'static, '_x22, &'_4 mut Box<D>>(move _x22);
            abort;
          },
        }
        _15 = &mut a;
        free *_15;
        _x23 = &mut _16;
        _u1 = storage_dead::<'static, '_x23, ()>(move _x23);
        _x24 = &mut _15;
        _u1 = storage_dead::<'static, '_x24, &'_6 mut Box<D>>(move _x24);
        _x25 = &mut _14;
        _u1 = storage_dead::<'static, '_x25, ()>(move _x25);
        _x26 = &mut _13;
        _u1 = storage_dead::<'static, '_x26, &'_5 mut Box<D>>(move _x26);
        _x27 = &mut _12;
        _u1 = storage_dead::<'static, '_x27, ()>(move _x27);
        _x28 = &mut _11;
        _u1 = storage_dead::<'static, '_x28, &'_4 mut Box<D>>(move _x28);
        @out = Result::<()>::Panic;
        return;
      },
    }
    _x29 = &mut _10;
    _u1 = storage_dead::<'static, '_x29, &'_2 mut Box<isize>>(move _x29);
    _x30 = &mut _9;
    _u1 = storage_dead::<'static, '_x30, ()>(move _x30);
    _0 = ();
    _d31 = &mut _y_8;
    _r32 = drop_glue::<'static, '_d31, Box<isize>>(move _d31);
    match _r32 {
      Result::Ok => {
      },
      Result::Panic => {
        _d33 = &mut (*a as D).0;
        _r34 = drop_glue::<'static, '_d33, Box<A>>(move _d33);
        match _r34 {
          Result::Ok => {
          },
          Result::Panic => {
            _x35 = &mut _16;
            _u1 = storage_dead::<'static, '_x35, ()>(move _x35);
            _x36 = &mut _15;
            _u1 = storage_dead::<'static, '_x36, &'_6 mut Box<D>>(move _x36);
            _x37 = &mut _14;
            _u1 = storage_dead::<'static, '_x37, ()>(move _x37);
            _x38 = &mut _13;
            _u1 = storage_dead::<'static, '_x38, &'_5 mut Box<D>>(move _x38);
            _x39 = &mut _12;
            _u1 = storage_dead::<'static, '_x39, ()>(move _x39);
            _x40 = &mut _11;
            _u1 = storage_dead::<'static, '_x40, &'_4 mut Box<D>>(move _x40);
            abort;
          },
        }
        _15 = &mut a;
        free *_15;
        _x41 = &mut _16;
        _u1 = storage_dead::<'static, '_x41, ()>(move _x41);
        _x42 = &mut _15;
        _u1 = storage_dead::<'static, '_x42, &'_6 mut Box<D>>(move _x42);
        _x43 = &mut _14;
        _u1 = storage_dead::<'static, '_x43, ()>(move _x43);
        _x44 = &mut _13;
        _u1 = storage_dead::<'static, '_x44, &'_5 mut Box<D>>(move _x44);
        _x45 = &mut _12;
        _u1 = storage_dead::<'static, '_x45, ()>(move _x45);
        _x46 = &mut _11;
        _u1 = storage_dead::<'static, '_x46, &'_4 mut Box<D>>(move _x46);
        @out = Result::<()>::Panic;
        return;
      },
    }
    _x47 = &mut _y_8;
    _u1 = storage_dead::<'static, '_x47, Box<isize>>(move _x47);
    _x48 = &mut _x_7;
    _u1 = storage_dead::<'static, '_x48, &'_1 mut Box<isize>>(move _x48);
    _d49 = &mut (*a as D).0;
    _r50 = drop_glue::<'static, '_d49, Box<A>>(move _d49);
    match _r50 {
      Result::Ok => {
      },
      Result::Panic => {
        _13 = &mut a;
        free *_13;
        _x51 = &mut _16;
        _u1 = storage_dead::<'static, '_x51, ()>(move _x51);
        _x52 = &mut _15;
        _u1 = storage_dead::<'static, '_x52, &'_6 mut Box<D>>(move _x52);
        _x53 = &mut _14;
        _u1 = storage_dead::<'static, '_x53, ()>(move _x53);
        _x54 = &mut _13;
        _u1 = storage_dead::<'static, '_x54, &'_5 mut Box<D>>(move _x54);
        _x55 = &mut _12;
        _u1 = storage_dead::<'static, '_x55, ()>(move _x55);
        _x56 = &mut _11;
        _u1 = storage_dead::<'static, '_x56, &'_4 mut Box<D>>(move _x56);
        @out = Result::<()>::Panic;
        return;
      },
    }
    _11 = &mut a;
    free *_11;
    _x57 = &mut a;
    _u1 = storage_dead::<'static, '_x57, Box<D>>(move _x57);
    _x58 = &mut _16;
    _u1 = storage_dead::<'static, '_x58, ()>(move _x58);
    _x59 = &mut _15;
    _u1 = storage_dead::<'static, '_x59, &'_6 mut Box<D>>(move _x59);
    _x60 = &mut _14;
    _u1 = storage_dead::<'static, '_x60, ()>(move _x60);
    _x61 = &mut _13;
    _u1 = storage_dead::<'static, '_x61, &'_5 mut Box<D>>(move _x61);
    _x62 = &mut _12;
    _u1 = storage_dead::<'static, '_x62, ()>(move _x62);
    _x63 = &mut _11;
    _u1 = storage_dead::<'static, '_x63, &'_4 mut Box<D>>(move _x63);
    @out = Result::<()>::Ok(move _0);
    return;
  }

  fn borrow_after_mut_borrow_nested<'static>() -> Result<()> {
    let _0: ();
    let a: Box<C>;
    let _2: C;
    let _3: Box<A>;
    let _4: A;
    let _5: Box<isize>;
    let _x_6: &'_1 mut Box<isize>;
    let _y_7: &'_3 isize;
    let _8: ();
    let _9: &'_4 mut Box<isize>;
    let _x0: &'_x0 mut Box<isize>;
    let _u1: ();
    let _x2: &'_x2 mut A;
    let _x3: &'_x3 mut Box<A>;
    let _x4: &'_x4 mut C;
    let _r5: Result<()>;
    let _d6: &'_d6 mut Box<C>;
    let _r7: Result<()>;
    let _x8: &'_x8 mut &'_4 mut Box<isize>;
    let _x9: &'_x9 mut ();
    let _x10: &'_x10 mut &'_3 isize;
    let _x11: &'_x11 mut &'_1 mut Box<isize>;
    let _d12: &'_d12 mut Box<C>;
    let _r13: Result<()>;
    let _x14: &'_x14 mut Box<C>;

    _0 = ();
    _5 = Box::new(0isize);
    _4 = A(move _5, 1isize);
    _x0 = &mut _5;
    _u1 = storage_dead::<'static, '_x0, Box<isize>>(move _x0);
    _3 = Box::new(move _4);
    _x2 = &mut _4;
    _u1 = storage_dead::<'static, '_x2, A>(move _x2);
    _2 = C(move _3, 2isize);
    _x3 = &mut _3;
    _u1 = storage_dead::<'static, '_x3, Box<A>>(move _x3);
    a = Box::new(move _2);
    _x4 = &mut _2;
    _u1 = storage_dead::<'static, '_x4, C>(move _x4);
    _x_6 = &mut (*(*a as C).0 as A).0;
    _y_7 = &(*a as C).1;
    _9 = &two_phase *_x_6;
    _r5 = use_mut::<'static, '_6, Box<isize>>(move _9);
    match _r5 {
      Result::Ok => {
        _8 = move (_r5 as Result::Ok).0;
      },
      Result::Panic => {
        _d6 = &mut a;
        _r7 = drop_glue::<'static, '_d6, Box<C>>(move _d6);
        match _r7 {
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
    _x8 = &mut _9;
    _u1 = storage_dead::<'static, '_x8, &'_4 mut Box<isize>>(move _x8);
    _x9 = &mut _8;
    _u1 = storage_dead::<'static, '_x9, ()>(move _x9);
    _0 = ();
    _x10 = &mut _y_7;
    _u1 = storage_dead::<'static, '_x10, &'_3 isize>(move _x10);
    _x11 = &mut _x_6;
    _u1 = storage_dead::<'static, '_x11, &'_1 mut Box<isize>>(move _x11);
    _d12 = &mut a;
    _r13 = drop_glue::<'static, '_d12, Box<C>>(move _d12);
    match _r13 {
      Result::Ok => {
      },
      Result::Panic => {
        @out = Result::<()>::Panic;
        return;
      },
    }
    _x14 = &mut a;
    _u1 = storage_dead::<'static, '_x14, Box<C>>(move _x14);
    @out = Result::<()>::Ok(move _0);
    return;
  }

  fn mut_borrow_after_borrow_nested<'static>() -> Result<()> {
    let _0: ();
    let a: Box<C>;
    let _2: C;
    let _3: Box<A>;
    let _4: A;
    let _5: Box<isize>;
    let _x_6: &'_1 Box<isize>;
    let _y_7: &'_3 mut isize;
    let _8: ();
    let _9: &'_4 Box<isize>;
    let _x0: &'_x0 mut Box<isize>;
    let _u1: ();
    let _x2: &'_x2 mut A;
    let _x3: &'_x3 mut Box<A>;
    let _x4: &'_x4 mut C;
    let _r5: Result<()>;
    let _d6: &'_d6 mut Box<C>;
    let _r7: Result<()>;
    let _x8: &'_x8 mut &'_4 Box<isize>;
    let _x9: &'_x9 mut ();
    let _x10: &'_x10 mut &'_3 mut isize;
    let _x11: &'_x11 mut &'_1 Box<isize>;
    let _d12: &'_d12 mut Box<C>;
    let _r13: Result<()>;
    let _x14: &'_x14 mut Box<C>;

    _0 = ();
    _5 = Box::new(0isize);
    _4 = A(move _5, 1isize);
    _x0 = &mut _5;
    _u1 = storage_dead::<'static, '_x0, Box<isize>>(move _x0);
    _3 = Box::new(move _4);
    _x2 = &mut _4;
    _u1 = storage_dead::<'static, '_x2, A>(move _x2);
    _2 = C(move _3, 2isize);
    _x3 = &mut _3;
    _u1 = storage_dead::<'static, '_x3, Box<A>>(move _x3);
    a = Box::new(move _2);
    _x4 = &mut _2;
    _u1 = storage_dead::<'static, '_x4, C>(move _x4);
    _x_6 = &(*(*a as C).0 as A).0;
    _y_7 = &mut (*a as C).1;
    _9 = &*_x_6;
    _r5 = use_imm::<'static, '_6, Box<isize>>(move _9);
    match _r5 {
      Result::Ok => {
        _8 = move (_r5 as Result::Ok).0;
      },
      Result::Panic => {
        _d6 = &mut a;
        _r7 = drop_glue::<'static, '_d6, Box<C>>(move _d6);
        match _r7 {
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
    _x8 = &mut _9;
    _u1 = storage_dead::<'static, '_x8, &'_4 Box<isize>>(move _x8);
    _x9 = &mut _8;
    _u1 = storage_dead::<'static, '_x9, ()>(move _x9);
    _0 = ();
    _x10 = &mut _y_7;
    _u1 = storage_dead::<'static, '_x10, &'_3 mut isize>(move _x10);
    _x11 = &mut _x_6;
    _u1 = storage_dead::<'static, '_x11, &'_1 Box<isize>>(move _x11);
    _d12 = &mut a;
    _r13 = drop_glue::<'static, '_d12, Box<C>>(move _d12);
    match _r13 {
      Result::Ok => {
      },
      Result::Panic => {
        @out = Result::<()>::Panic;
        return;
      },
    }
    _x14 = &mut a;
    _u1 = storage_dead::<'static, '_x14, Box<C>>(move _x14);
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

    _0 = ();
    _r0 = copy_after_move::<'static>();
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
    _r3 = move_after_move::<'static>();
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
    _r5 = borrow_after_move::<'static>();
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
    _r7 = move_after_borrow::<'static>();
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
    _r9 = copy_after_mut_borrow::<'static>();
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
    _r11 = move_after_mut_borrow::<'static>();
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
    _r13 = borrow_after_mut_borrow::<'static>();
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
    _r15 = mut_borrow_after_borrow::<'static>();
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
    _r17 = copy_after_move_nested::<'static>();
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
    _r19 = move_after_move_nested::<'static>();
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
    _r21 = borrow_after_move_nested::<'static>();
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
    _r23 = move_after_borrow_nested::<'static>();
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
    _r25 = copy_after_mut_borrow_nested::<'static>();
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
    _r27 = move_after_mut_borrow_nested::<'static>();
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
    _r29 = borrow_after_mut_borrow_nested::<'static>();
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
    _r31 = mut_borrow_after_borrow_nested::<'static>();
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
    _0 = ();
    @out = Result::<()>::Ok(move _0);
    return;
  }

  fn use_mut<'static, '_s0, T: Move + Forget>(_1: &'_s0 mut T) -> Result<()> where '_s0 <= 'static {
    let _0: ();
    let _x0: &'_x0 mut &'_s0 mut T;
    let _u1: ();

    _0 = ();
    _0 = ();
    _x0 = &mut _1;
    _u1 = storage_dead::<'static, '_x0, &'_s0 mut T>(move _x0);
    @out = Result::<()>::Ok(move _0);
    return;
  }

  fn use_imm<'static, '_s0, T: Move + Forget>(_1: &'_s0 T) -> Result<()> where '_s0 <= 'static {
    let _0: ();
    let _x0: &'_x0 mut &'_s0 T;
    let _u1: ();

    _0 = ();
    _0 = ();
    _x0 = &mut _1;
    _u1 = storage_dead::<'static, '_x0, &'_s0 T>(move _x0);
    @out = Result::<()>::Ok(move _0);
    return;
  }

  -- Not extracted (Charon's drop glue, replaced by `drop_glue`): borrowck_box_sensitivity::A::{impl}::{DropGlue}, borrowck_box_sensitivity::B::{impl}::{DropGlue}, borrowck_box_sensitivity::C::{impl}::{DropGlue}, borrowck_box_sensitivity::D::{impl}::{DropGlue}
end
