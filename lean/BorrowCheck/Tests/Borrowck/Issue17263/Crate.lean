/-
  Extracted by `bc-extract` from `issue-17263.rs` (Charon 0.1.299).
  Source: https://github.com/rust-lang/rust/blob/923c95cdf5ba65cea505aa2ea829f578e1506ed8/tests/ui/borrowck/issue-17263.rs
  rustc arguments: --edition=2015

  Rust source:

```rust
//@ check-pass

struct Foo { a: isize, b: isize }

fn main() {
    let mut x: Box<_> = Box::new(Foo { a: 1, b: 2 });
    let (a, b) = (&mut x.a, &mut x.b);

    let mut foo: Box<_> = Box::new(Foo { a: 1, b: 2 });
    let (c, d) = (&mut foo.a, &foo.b);

    // We explicitly use the references created above to illustrate that the
    // borrow checker is accepting this code *not* because of artificially
    // short lifetimes, but rather because it understands that all the
    // references are of disjoint parts of memory.
    use_imm(d);
    use_mut(c);
    use_mut(b);
    use_mut(a);
}

fn use_mut<T>(_: &mut T) { }
fn use_imm<T>(_: &T) { }
```
-/
import BorrowCheck.BC.Syntax.Elab

crate BorrowCheck.Tests.Borrowck.Issue17263 begin
  -- The panic result of every function.
  enum Result<+T: Forget + Call> has Move if T: Move {
    Ok(T),
    Panic,
  }

  -- The drop glue of a type.
  external fn drop_glue<'static, 'a, T>(x: &'a mut (⊥(T) | T)) -> Result<()> where 'a <= 'static;

  -- The end of the storage of a local (`StorageDead`), initialized or moved out.
  external fn storage_dead<'static, 'a, T>(x: &'a mut (⊥(T) | ⊥(T))) -> () where 'a <= 'static;

  struct Foo has Move { a: isize, b: isize }

  fn main<'static>() -> Result<()> {
    let _0: ();
    let x: Box<Foo>;
    let _2: Foo;
    let a: &'_1 mut isize;
    let b: &'_2 mut isize;
    let _5: (&'_5 mut isize, &'_6 mut isize);
    let _6: &'_7 mut isize;
    let _7: &'_8 mut isize;
    let foo: Box<Foo>;
    let _9: Foo;
    let c: &'_9 mut isize;
    let d: &'_11 isize;
    let _12: (&'_14 mut isize, &'_15 isize);
    let _13: &'_16 mut isize;
    let _14: &'_17 isize;
    let _15: ();
    let _16: &'_18 isize;
    let _17: ();
    let _18: &'_19 mut isize;
    let _19: ();
    let _20: &'_20 mut isize;
    let _21: ();
    let _22: &'_21 mut isize;
    let _x0: &'_x0 mut Foo;
    let _u1: ();
    let _x2: &'_x2 mut &'_8 mut isize;
    let _x3: &'_x3 mut &'_7 mut isize;
    let _x4: &'_x4 mut (&'_5 mut isize, &'_6 mut isize);
    let _x5: &'_x5 mut Foo;
    let _x6: &'_x6 mut &'_17 isize;
    let _x7: &'_x7 mut &'_16 mut isize;
    let _x8: &'_x8 mut (&'_14 mut isize, &'_15 isize);
    let _r9: Result<()>;
    let _d10: &'_d10 mut Box<Foo>;
    let _r11: Result<()>;
    let _d12: &'_d12 mut Box<Foo>;
    let _r13: Result<()>;
    let _x14: &'_x14 mut &'_18 isize;
    let _x15: &'_x15 mut ();
    let _r16: Result<()>;
    let _d17: &'_d17 mut Box<Foo>;
    let _r18: Result<()>;
    let _d19: &'_d19 mut Box<Foo>;
    let _r20: Result<()>;
    let _x21: &'_x21 mut &'_19 mut isize;
    let _x22: &'_x22 mut ();
    let _r23: Result<()>;
    let _d24: &'_d24 mut Box<Foo>;
    let _r25: Result<()>;
    let _d26: &'_d26 mut Box<Foo>;
    let _r27: Result<()>;
    let _x28: &'_x28 mut &'_20 mut isize;
    let _x29: &'_x29 mut ();
    let _r30: Result<()>;
    let _d31: &'_d31 mut Box<Foo>;
    let _r32: Result<()>;
    let _d33: &'_d33 mut Box<Foo>;
    let _r34: Result<()>;
    let _x35: &'_x35 mut &'_21 mut isize;
    let _x36: &'_x36 mut ();
    let _x37: &'_x37 mut &'_11 isize;
    let _x38: &'_x38 mut &'_9 mut isize;
    let _d39: &'_d39 mut Box<Foo>;
    let _r40: Result<()>;
    let _d41: &'_d41 mut Box<Foo>;
    let _r42: Result<()>;
    let _x43: &'_x43 mut Box<Foo>;
    let _x44: &'_x44 mut &'_2 mut isize;
    let _x45: &'_x45 mut &'_1 mut isize;
    let _d46: &'_d46 mut Box<Foo>;
    let _r47: Result<()>;
    let _x48: &'_x48 mut Box<Foo>;

    _0 = ();
    _2 = Foo(1isize, 2isize);
    x = Box::new(move _2);
    _x0 = &mut _2;
    _u1 = storage_dead::<'static, '_x0, Foo>(move _x0);
    _6 = &mut (*x as Foo).0;
    _7 = &mut (*x as Foo).1;
    _5 = (move _6, move _7);
    _x2 = &mut _7;
    _u1 = storage_dead::<'static, '_x2, &'_8 mut isize>(move _x2);
    _x3 = &mut _6;
    _u1 = storage_dead::<'static, '_x3, &'_7 mut isize>(move _x3);
    a = move _5.0;
    b = move _5.1;
    _x4 = &mut _5;
    _u1 = storage_dead::<'static, '_x4, (&'_5 mut isize, &'_6 mut isize)>(move _x4);
    _9 = Foo(1isize, 2isize);
    foo = Box::new(move _9);
    _x5 = &mut _9;
    _u1 = storage_dead::<'static, '_x5, Foo>(move _x5);
    _13 = &mut (*foo as Foo).0;
    _14 = &(*foo as Foo).1;
    _12 = (move _13, move _14);
    _x6 = &mut _14;
    _u1 = storage_dead::<'static, '_x6, &'_17 isize>(move _x6);
    _x7 = &mut _13;
    _u1 = storage_dead::<'static, '_x7, &'_16 mut isize>(move _x7);
    c = move _12.0;
    d = copy _12.1;
    _x8 = &mut _12;
    _u1 = storage_dead::<'static, '_x8, (&'_14 mut isize, &'_15 isize)>(move _x8);
    _16 = &*d;
    _r9 = use_imm::<'static, '_32, isize>(move _16);
    match _r9 {
      Result::Ok => {
        _15 = move (_r9 as Result::Ok).0;
      },
      Result::Panic => {
        _d10 = &mut foo;
        _r11 = drop_glue::<'static, '_d10, Box<Foo>>(move _d10);
        match _r11 {
          Result::Ok => {
          },
          Result::Panic => {
            abort;
          },
        }
        _d12 = &mut x;
        _r13 = drop_glue::<'static, '_d12, Box<Foo>>(move _d12);
        match _r13 {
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
    _x14 = &mut _16;
    _u1 = storage_dead::<'static, '_x14, &'_18 isize>(move _x14);
    _x15 = &mut _15;
    _u1 = storage_dead::<'static, '_x15, ()>(move _x15);
    _18 = &two_phase *c;
    _r16 = use_mut::<'static, '_35, isize>(move _18);
    match _r16 {
      Result::Ok => {
        _17 = move (_r16 as Result::Ok).0;
      },
      Result::Panic => {
        _d17 = &mut foo;
        _r18 = drop_glue::<'static, '_d17, Box<Foo>>(move _d17);
        match _r18 {
          Result::Ok => {
          },
          Result::Panic => {
            abort;
          },
        }
        _d19 = &mut x;
        _r20 = drop_glue::<'static, '_d19, Box<Foo>>(move _d19);
        match _r20 {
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
    _x21 = &mut _18;
    _u1 = storage_dead::<'static, '_x21, &'_19 mut isize>(move _x21);
    _x22 = &mut _17;
    _u1 = storage_dead::<'static, '_x22, ()>(move _x22);
    _20 = &two_phase *b;
    _r23 = use_mut::<'static, '_37, isize>(move _20);
    match _r23 {
      Result::Ok => {
        _19 = move (_r23 as Result::Ok).0;
      },
      Result::Panic => {
        _d24 = &mut foo;
        _r25 = drop_glue::<'static, '_d24, Box<Foo>>(move _d24);
        match _r25 {
          Result::Ok => {
          },
          Result::Panic => {
            abort;
          },
        }
        _d26 = &mut x;
        _r27 = drop_glue::<'static, '_d26, Box<Foo>>(move _d26);
        match _r27 {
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
    _x28 = &mut _20;
    _u1 = storage_dead::<'static, '_x28, &'_20 mut isize>(move _x28);
    _x29 = &mut _19;
    _u1 = storage_dead::<'static, '_x29, ()>(move _x29);
    _22 = &two_phase *a;
    _r30 = use_mut::<'static, '_39, isize>(move _22);
    match _r30 {
      Result::Ok => {
        _21 = move (_r30 as Result::Ok).0;
      },
      Result::Panic => {
        _d31 = &mut foo;
        _r32 = drop_glue::<'static, '_d31, Box<Foo>>(move _d31);
        match _r32 {
          Result::Ok => {
          },
          Result::Panic => {
            abort;
          },
        }
        _d33 = &mut x;
        _r34 = drop_glue::<'static, '_d33, Box<Foo>>(move _d33);
        match _r34 {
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
    _x35 = &mut _22;
    _u1 = storage_dead::<'static, '_x35, &'_21 mut isize>(move _x35);
    _x36 = &mut _21;
    _u1 = storage_dead::<'static, '_x36, ()>(move _x36);
    _0 = ();
    _x37 = &mut d;
    _u1 = storage_dead::<'static, '_x37, &'_11 isize>(move _x37);
    _x38 = &mut c;
    _u1 = storage_dead::<'static, '_x38, &'_9 mut isize>(move _x38);
    _d39 = &mut foo;
    _r40 = drop_glue::<'static, '_d39, Box<Foo>>(move _d39);
    match _r40 {
      Result::Ok => {
      },
      Result::Panic => {
        _d41 = &mut x;
        _r42 = drop_glue::<'static, '_d41, Box<Foo>>(move _d41);
        match _r42 {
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
    _x43 = &mut foo;
    _u1 = storage_dead::<'static, '_x43, Box<Foo>>(move _x43);
    _x44 = &mut b;
    _u1 = storage_dead::<'static, '_x44, &'_2 mut isize>(move _x44);
    _x45 = &mut a;
    _u1 = storage_dead::<'static, '_x45, &'_1 mut isize>(move _x45);
    _d46 = &mut x;
    _r47 = drop_glue::<'static, '_d46, Box<Foo>>(move _d46);
    match _r47 {
      Result::Ok => {
      },
      Result::Panic => {
        @out = Result::<()>::Panic;
        return;
      },
    }
    _x48 = &mut x;
    _u1 = storage_dead::<'static, '_x48, Box<Foo>>(move _x48);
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
end
