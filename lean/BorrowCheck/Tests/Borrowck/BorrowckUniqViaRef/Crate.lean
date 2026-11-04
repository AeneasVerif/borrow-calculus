/-
  Extracted by `bc-extract` from `borrowck-uniq-via-ref.rs` (Charon 0.1.299).
  Source: https://github.com/rust-lang/rust/blob/923c95cdf5ba65cea505aa2ea829f578e1506ed8/tests/ui/borrowck/borrowck-uniq-via-ref.rs
  rustc arguments: --edition=2015

  Rust source:

```rust
//@ run-pass
#![allow(dead_code)]


struct Rec {
    f: Box<isize>,
}

struct Outer {
    f: Inner
}

struct Inner {
    g: Innermost
}

struct Innermost {
    h: Box<isize>,
}

fn borrow(_v: &isize) {}

fn box_mut(v: &mut Box<isize>) {
    borrow(&**v); // OK: &mut -> &imm
}

fn box_mut_rec(v: &mut Rec) {
    borrow(&*v.f); // OK: &mut -> &imm
}

fn box_mut_recs(v: &mut Outer) {
    borrow(&*v.f.g.h); // OK: &mut -> &imm
}

fn box_imm(v: &Box<isize>) {
    borrow(&**v); // OK
}

fn box_imm_rec(v: &Rec) {
    borrow(&*v.f); // OK
}

fn box_imm_recs(v: &Outer) {
    borrow(&*v.f.g.h); // OK
}

pub fn main() {
}
```
-/
import BorrowCheck.BC.Syntax.Elab

crate BorrowCheck.Tests.Borrowck.BorrowckUniqViaRef begin
  -- The panic result of every function.
  enum Result<+T: Forget + Call> has Move if T: Move {
    Ok(T),
    Panic,
  }

  -- The end of the storage of a local (`StorageDead`), initialized or moved out.
  external fn storage_dead<'static, 'a, T>(x: &'a mut (⊥(T) | ⊥(T))) -> () where 'a <= 'static;

  struct Rec has Move { f: Box<isize> }

  struct Outer has Move { f: Inner }

  struct Inner has Move { g: Innermost }

  struct Innermost has Move { h: Box<isize> }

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

  fn box_mut<'static, '_s0>(v: &'_s0 mut Box<isize>) -> Result<()> where '_s0 <= 'static {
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

  fn box_mut_rec<'static, '_s0>(v: &'_s0 mut Rec) -> Result<()> where '_s0 <= 'static {
    let _0: ();
    let _2: ();
    let _3: &'_3 isize;
    let _4: &'_4 isize;
    let _r0: Result<()>;
    let _x1: &'_x1 mut &'_s0 mut Rec;
    let _u2: ();
    let _x3: &'_x3 mut &'_3 isize;
    let _x4: &'_x4 mut &'_4 isize;
    let _x5: &'_x5 mut ();
    let _x6: &'_x6 mut &'_s0 mut Rec;

    _0 = ();
    _4 = &*(*v as Rec).0;
    _3 = &*_4;
    _r0 = borrow::<'static, '_6>(move _3);
    match _r0 {
      Result::Ok => {
        _2 = move (_r0 as Result::Ok).0;
      },
      Result::Panic => {
        _x1 = &mut v;
        _u2 = storage_dead::<'static, '_x1, &'_s0 mut Rec>(move _x1);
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
    _u2 = storage_dead::<'static, '_x6, &'_s0 mut Rec>(move _x6);
    @out = Result::<()>::Ok(move _0);
    return;
  }

  fn box_mut_recs<'static, '_s0>(v: &'_s0 mut Outer) -> Result<()> where '_s0 <= 'static {
    let _0: ();
    let _2: ();
    let _3: &'_3 isize;
    let _4: &'_4 isize;
    let _r0: Result<()>;
    let _x1: &'_x1 mut &'_s0 mut Outer;
    let _u2: ();
    let _x3: &'_x3 mut &'_3 isize;
    let _x4: &'_x4 mut &'_4 isize;
    let _x5: &'_x5 mut ();
    let _x6: &'_x6 mut &'_s0 mut Outer;

    _0 = ();
    _4 = &*(((*v as Outer).0 as Inner).0 as Innermost).0;
    _3 = &*_4;
    _r0 = borrow::<'static, '_6>(move _3);
    match _r0 {
      Result::Ok => {
        _2 = move (_r0 as Result::Ok).0;
      },
      Result::Panic => {
        _x1 = &mut v;
        _u2 = storage_dead::<'static, '_x1, &'_s0 mut Outer>(move _x1);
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
    _u2 = storage_dead::<'static, '_x6, &'_s0 mut Outer>(move _x6);
    @out = Result::<()>::Ok(move _0);
    return;
  }

  fn box_imm<'static, '_s0>(v: &'_s0 Box<isize>) -> Result<()> where '_s0 <= 'static {
    let _0: ();
    let _2: ();
    let _3: &'_3 isize;
    let _4: &'_4 isize;
    let _r0: Result<()>;
    let _x1: &'_x1 mut &'_s0 Box<isize>;
    let _u2: ();
    let _x3: &'_x3 mut &'_3 isize;
    let _x4: &'_x4 mut &'_4 isize;
    let _x5: &'_x5 mut ();
    let _x6: &'_x6 mut &'_s0 Box<isize>;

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
        _u2 = storage_dead::<'static, '_x1, &'_s0 Box<isize>>(move _x1);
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
    _u2 = storage_dead::<'static, '_x6, &'_s0 Box<isize>>(move _x6);
    @out = Result::<()>::Ok(move _0);
    return;
  }

  fn box_imm_rec<'static, '_s0>(v: &'_s0 Rec) -> Result<()> where '_s0 <= 'static {
    let _0: ();
    let _2: ();
    let _3: &'_3 isize;
    let _4: &'_4 isize;
    let _r0: Result<()>;
    let _x1: &'_x1 mut &'_s0 Rec;
    let _u2: ();
    let _x3: &'_x3 mut &'_3 isize;
    let _x4: &'_x4 mut &'_4 isize;
    let _x5: &'_x5 mut ();
    let _x6: &'_x6 mut &'_s0 Rec;

    _0 = ();
    _4 = &*(*v as Rec).0;
    _3 = &*_4;
    _r0 = borrow::<'static, '_6>(move _3);
    match _r0 {
      Result::Ok => {
        _2 = move (_r0 as Result::Ok).0;
      },
      Result::Panic => {
        _x1 = &mut v;
        _u2 = storage_dead::<'static, '_x1, &'_s0 Rec>(move _x1);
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
    _u2 = storage_dead::<'static, '_x6, &'_s0 Rec>(move _x6);
    @out = Result::<()>::Ok(move _0);
    return;
  }

  fn box_imm_recs<'static, '_s0>(v: &'_s0 Outer) -> Result<()> where '_s0 <= 'static {
    let _0: ();
    let _2: ();
    let _3: &'_3 isize;
    let _4: &'_4 isize;
    let _r0: Result<()>;
    let _x1: &'_x1 mut &'_s0 Outer;
    let _u2: ();
    let _x3: &'_x3 mut &'_3 isize;
    let _x4: &'_x4 mut &'_4 isize;
    let _x5: &'_x5 mut ();
    let _x6: &'_x6 mut &'_s0 Outer;

    _0 = ();
    _4 = &*(((*v as Outer).0 as Inner).0 as Innermost).0;
    _3 = &*_4;
    _r0 = borrow::<'static, '_6>(move _3);
    match _r0 {
      Result::Ok => {
        _2 = move (_r0 as Result::Ok).0;
      },
      Result::Panic => {
        _x1 = &mut v;
        _u2 = storage_dead::<'static, '_x1, &'_s0 Outer>(move _x1);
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
    _u2 = storage_dead::<'static, '_x6, &'_s0 Outer>(move _x6);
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
