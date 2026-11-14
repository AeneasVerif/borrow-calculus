/-
  Extracted by `bc-extract` from `two-phase-bin-ops.rs` (Charon 0.1.299).
  Source: https://github.com/rust-lang/rust/blob/923c95cdf5ba65cea505aa2ea829f578e1506ed8/tests/ui/borrowck/two-phase-bin-ops.rs
  rustc arguments: --edition=2015

  Rust source:

```rust
//@ run-pass
use std::ops::{AddAssign, SubAssign, MulAssign, DivAssign, RemAssign};
use std::ops::{BitAndAssign, BitOrAssign, BitXorAssign, ShlAssign, ShrAssign};

struct A(i32);

macro_rules! trivial_binop {
    ($Trait:ident, $m:ident) => {
        impl $Trait<i32> for A { fn $m(&mut self, rhs: i32) { self.0 = rhs; } }
    }
}

trivial_binop!(AddAssign, add_assign);
trivial_binop!(SubAssign, sub_assign);
trivial_binop!(MulAssign, mul_assign);
trivial_binop!(DivAssign, div_assign);
trivial_binop!(RemAssign, rem_assign);
trivial_binop!(BitAndAssign, bitand_assign);
trivial_binop!(BitOrAssign, bitor_assign);
trivial_binop!(BitXorAssign, bitxor_assign);
trivial_binop!(ShlAssign, shl_assign);
trivial_binop!(ShrAssign, shr_assign);

fn main() {
    let mut a = A(10);
    a += a.0;
    a -= a.0;
    a *= a.0;
    a /= a.0;
    a &= a.0;
    a |= a.0;
    a ^= a.0;
    a <<= a.0;
    a >>= a.0;
}
```
-/
import BorrowCheck.BC.Syntax.Elab

crate BorrowCheck.Tests.Borrowck.TwoPhaseBinOps begin
  -- The panic result of every function.
  enum Result<+T: Forget + Call> has Move if T: Move {
    Ok(T),
    Panic,
  }

  -- The end of the storage of a local (`StorageDead`), initialized or moved out.
  external fn storage_dead<'static, 'a, T>(x: &'a mut (⊥(T) | ⊥(T))) -> () where 'a <= 'static;

  struct A(i32) has Move;

  fn main<'static>() -> Result<()> {
    let _0: ();
    let a: A;
    let _2: ();
    let _3: &'_1 mut A;
    let _4: i32;
    let _5: ();
    let _6: &'_2 mut A;
    let _7: i32;
    let _8: ();
    let _9: &'_3 mut A;
    let _10: i32;
    let _11: ();
    let _12: &'_4 mut A;
    let _13: i32;
    let _14: ();
    let _15: &'_5 mut A;
    let _16: i32;
    let _17: ();
    let _18: &'_6 mut A;
    let _19: i32;
    let _20: ();
    let _21: &'_7 mut A;
    let _22: i32;
    let _23: ();
    let _24: &'_8 mut A;
    let _25: i32;
    let _26: ();
    let _27: &'_9 mut A;
    let _28: i32;
    let _r0: Result<()>;
    let _x1: &'_x1 mut i32;
    let _u2: ();
    let _x3: &'_x3 mut &'_1 mut A;
    let _x4: &'_x4 mut ();
    let _r5: Result<()>;
    let _x6: &'_x6 mut i32;
    let _x7: &'_x7 mut &'_2 mut A;
    let _x8: &'_x8 mut ();
    let _r9: Result<()>;
    let _x10: &'_x10 mut i32;
    let _x11: &'_x11 mut &'_3 mut A;
    let _x12: &'_x12 mut ();
    let _r13: Result<()>;
    let _x14: &'_x14 mut i32;
    let _x15: &'_x15 mut &'_4 mut A;
    let _x16: &'_x16 mut ();
    let _r17: Result<()>;
    let _x18: &'_x18 mut i32;
    let _x19: &'_x19 mut &'_5 mut A;
    let _x20: &'_x20 mut ();
    let _r21: Result<()>;
    let _x22: &'_x22 mut i32;
    let _x23: &'_x23 mut &'_6 mut A;
    let _x24: &'_x24 mut ();
    let _r25: Result<()>;
    let _x26: &'_x26 mut i32;
    let _x27: &'_x27 mut &'_7 mut A;
    let _x28: &'_x28 mut ();
    let _r29: Result<()>;
    let _x30: &'_x30 mut i32;
    let _x31: &'_x31 mut &'_8 mut A;
    let _x32: &'_x32 mut ();
    let _r33: Result<()>;
    let _x34: &'_x34 mut i32;
    let _x35: &'_x35 mut &'_9 mut A;
    let _x36: &'_x36 mut ();
    let _x37: &'_x37 mut A;

    _0 = ();
    a = A(10i32);
    _3 = &two_phase a;
    _4 = copy (a as A).0;
    _r0 = add_assign::<'static, '_11>(move _3, move _4);
    match _r0 {
      Result::Ok => {
        _2 = move (_r0 as Result::Ok).0;
      },
      Result::Panic => {
        @out = Result::<()>::Panic;
        return;
      },
    }
    _x1 = &mut _4;
    _u2 = storage_dead::<'static, '_x1, i32>(move _x1);
    _x3 = &mut _3;
    _u2 = storage_dead::<'static, '_x3, &'_1 mut A>(move _x3);
    _x4 = &mut _2;
    _u2 = storage_dead::<'static, '_x4, ()>(move _x4);
    _6 = &two_phase a;
    _7 = copy (a as A).0;
    _r5 = sub_assign::<'static, '_13>(move _6, move _7);
    match _r5 {
      Result::Ok => {
        _5 = move (_r5 as Result::Ok).0;
      },
      Result::Panic => {
        @out = Result::<()>::Panic;
        return;
      },
    }
    _x6 = &mut _7;
    _u2 = storage_dead::<'static, '_x6, i32>(move _x6);
    _x7 = &mut _6;
    _u2 = storage_dead::<'static, '_x7, &'_2 mut A>(move _x7);
    _x8 = &mut _5;
    _u2 = storage_dead::<'static, '_x8, ()>(move _x8);
    _9 = &two_phase a;
    _10 = copy (a as A).0;
    _r9 = mul_assign::<'static, '_15>(move _9, move _10);
    match _r9 {
      Result::Ok => {
        _8 = move (_r9 as Result::Ok).0;
      },
      Result::Panic => {
        @out = Result::<()>::Panic;
        return;
      },
    }
    _x10 = &mut _10;
    _u2 = storage_dead::<'static, '_x10, i32>(move _x10);
    _x11 = &mut _9;
    _u2 = storage_dead::<'static, '_x11, &'_3 mut A>(move _x11);
    _x12 = &mut _8;
    _u2 = storage_dead::<'static, '_x12, ()>(move _x12);
    _12 = &two_phase a;
    _13 = copy (a as A).0;
    _r13 = div_assign::<'static, '_17>(move _12, move _13);
    match _r13 {
      Result::Ok => {
        _11 = move (_r13 as Result::Ok).0;
      },
      Result::Panic => {
        @out = Result::<()>::Panic;
        return;
      },
    }
    _x14 = &mut _13;
    _u2 = storage_dead::<'static, '_x14, i32>(move _x14);
    _x15 = &mut _12;
    _u2 = storage_dead::<'static, '_x15, &'_4 mut A>(move _x15);
    _x16 = &mut _11;
    _u2 = storage_dead::<'static, '_x16, ()>(move _x16);
    _15 = &two_phase a;
    _16 = copy (a as A).0;
    _r17 = bitand_assign::<'static, '_19>(move _15, move _16);
    match _r17 {
      Result::Ok => {
        _14 = move (_r17 as Result::Ok).0;
      },
      Result::Panic => {
        @out = Result::<()>::Panic;
        return;
      },
    }
    _x18 = &mut _16;
    _u2 = storage_dead::<'static, '_x18, i32>(move _x18);
    _x19 = &mut _15;
    _u2 = storage_dead::<'static, '_x19, &'_5 mut A>(move _x19);
    _x20 = &mut _14;
    _u2 = storage_dead::<'static, '_x20, ()>(move _x20);
    _18 = &two_phase a;
    _19 = copy (a as A).0;
    _r21 = bitor_assign::<'static, '_21>(move _18, move _19);
    match _r21 {
      Result::Ok => {
        _17 = move (_r21 as Result::Ok).0;
      },
      Result::Panic => {
        @out = Result::<()>::Panic;
        return;
      },
    }
    _x22 = &mut _19;
    _u2 = storage_dead::<'static, '_x22, i32>(move _x22);
    _x23 = &mut _18;
    _u2 = storage_dead::<'static, '_x23, &'_6 mut A>(move _x23);
    _x24 = &mut _17;
    _u2 = storage_dead::<'static, '_x24, ()>(move _x24);
    _21 = &two_phase a;
    _22 = copy (a as A).0;
    _r25 = bitxor_assign::<'static, '_23>(move _21, move _22);
    match _r25 {
      Result::Ok => {
        _20 = move (_r25 as Result::Ok).0;
      },
      Result::Panic => {
        @out = Result::<()>::Panic;
        return;
      },
    }
    _x26 = &mut _22;
    _u2 = storage_dead::<'static, '_x26, i32>(move _x26);
    _x27 = &mut _21;
    _u2 = storage_dead::<'static, '_x27, &'_7 mut A>(move _x27);
    _x28 = &mut _20;
    _u2 = storage_dead::<'static, '_x28, ()>(move _x28);
    _24 = &two_phase a;
    _25 = copy (a as A).0;
    _r29 = shl_assign::<'static, '_25>(move _24, move _25);
    match _r29 {
      Result::Ok => {
        _23 = move (_r29 as Result::Ok).0;
      },
      Result::Panic => {
        @out = Result::<()>::Panic;
        return;
      },
    }
    _x30 = &mut _25;
    _u2 = storage_dead::<'static, '_x30, i32>(move _x30);
    _x31 = &mut _24;
    _u2 = storage_dead::<'static, '_x31, &'_8 mut A>(move _x31);
    _x32 = &mut _23;
    _u2 = storage_dead::<'static, '_x32, ()>(move _x32);
    _27 = &two_phase a;
    _28 = copy (a as A).0;
    _r33 = shr_assign::<'static, '_27>(move _27, move _28);
    match _r33 {
      Result::Ok => {
        _26 = move (_r33 as Result::Ok).0;
      },
      Result::Panic => {
        @out = Result::<()>::Panic;
        return;
      },
    }
    _x34 = &mut _28;
    _u2 = storage_dead::<'static, '_x34, i32>(move _x34);
    _x35 = &mut _27;
    _u2 = storage_dead::<'static, '_x35, &'_9 mut A>(move _x35);
    _x36 = &mut _26;
    _u2 = storage_dead::<'static, '_x36, ()>(move _x36);
    _0 = ();
    _x37 = &mut a;
    _u2 = storage_dead::<'static, '_x37, A>(move _x37);
    @out = Result::<()>::Ok(move _0);
    return;
  }

  fn add_assign<'static, '_s0>(self: &'_s0 mut A, rhs: i32) -> Result<()> where '_s0 <= 'static {
    let _0: ();
    let _3: i32;
    let _x0: &'_x0 mut i32;
    let _u1: ();
    let _x2: &'_x2 mut i32;
    let _x3: &'_x3 mut &'_s0 mut A;

    _0 = ();
    _3 = copy rhs;
    (*self as A).0 = move _3;
    _x0 = &mut _3;
    _u1 = storage_dead::<'static, '_x0, i32>(move _x0);
    _0 = ();
    _x2 = &mut rhs;
    _u1 = storage_dead::<'static, '_x2, i32>(move _x2);
    _x3 = &mut self;
    _u1 = storage_dead::<'static, '_x3, &'_s0 mut A>(move _x3);
    @out = Result::<()>::Ok(move _0);
    return;
  }

  fn sub_assign<'static, '_s0>(self: &'_s0 mut A, rhs: i32) -> Result<()> where '_s0 <= 'static {
    let _0: ();
    let _3: i32;
    let _x0: &'_x0 mut i32;
    let _u1: ();
    let _x2: &'_x2 mut i32;
    let _x3: &'_x3 mut &'_s0 mut A;

    _0 = ();
    _3 = copy rhs;
    (*self as A).0 = move _3;
    _x0 = &mut _3;
    _u1 = storage_dead::<'static, '_x0, i32>(move _x0);
    _0 = ();
    _x2 = &mut rhs;
    _u1 = storage_dead::<'static, '_x2, i32>(move _x2);
    _x3 = &mut self;
    _u1 = storage_dead::<'static, '_x3, &'_s0 mut A>(move _x3);
    @out = Result::<()>::Ok(move _0);
    return;
  }

  fn mul_assign<'static, '_s0>(self: &'_s0 mut A, rhs: i32) -> Result<()> where '_s0 <= 'static {
    let _0: ();
    let _3: i32;
    let _x0: &'_x0 mut i32;
    let _u1: ();
    let _x2: &'_x2 mut i32;
    let _x3: &'_x3 mut &'_s0 mut A;

    _0 = ();
    _3 = copy rhs;
    (*self as A).0 = move _3;
    _x0 = &mut _3;
    _u1 = storage_dead::<'static, '_x0, i32>(move _x0);
    _0 = ();
    _x2 = &mut rhs;
    _u1 = storage_dead::<'static, '_x2, i32>(move _x2);
    _x3 = &mut self;
    _u1 = storage_dead::<'static, '_x3, &'_s0 mut A>(move _x3);
    @out = Result::<()>::Ok(move _0);
    return;
  }

  fn div_assign<'static, '_s0>(self: &'_s0 mut A, rhs: i32) -> Result<()> where '_s0 <= 'static {
    let _0: ();
    let _3: i32;
    let _x0: &'_x0 mut i32;
    let _u1: ();
    let _x2: &'_x2 mut i32;
    let _x3: &'_x3 mut &'_s0 mut A;

    _0 = ();
    _3 = copy rhs;
    (*self as A).0 = move _3;
    _x0 = &mut _3;
    _u1 = storage_dead::<'static, '_x0, i32>(move _x0);
    _0 = ();
    _x2 = &mut rhs;
    _u1 = storage_dead::<'static, '_x2, i32>(move _x2);
    _x3 = &mut self;
    _u1 = storage_dead::<'static, '_x3, &'_s0 mut A>(move _x3);
    @out = Result::<()>::Ok(move _0);
    return;
  }

  fn rem_assign<'static, '_s0>(self: &'_s0 mut A, rhs: i32) -> Result<()> where '_s0 <= 'static {
    let _0: ();
    let _3: i32;
    let _x0: &'_x0 mut i32;
    let _u1: ();
    let _x2: &'_x2 mut i32;
    let _x3: &'_x3 mut &'_s0 mut A;

    _0 = ();
    _3 = copy rhs;
    (*self as A).0 = move _3;
    _x0 = &mut _3;
    _u1 = storage_dead::<'static, '_x0, i32>(move _x0);
    _0 = ();
    _x2 = &mut rhs;
    _u1 = storage_dead::<'static, '_x2, i32>(move _x2);
    _x3 = &mut self;
    _u1 = storage_dead::<'static, '_x3, &'_s0 mut A>(move _x3);
    @out = Result::<()>::Ok(move _0);
    return;
  }

  fn bitand_assign<'static, '_s0>(self: &'_s0 mut A, rhs: i32) -> Result<()> where '_s0 <= 'static {
    let _0: ();
    let _3: i32;
    let _x0: &'_x0 mut i32;
    let _u1: ();
    let _x2: &'_x2 mut i32;
    let _x3: &'_x3 mut &'_s0 mut A;

    _0 = ();
    _3 = copy rhs;
    (*self as A).0 = move _3;
    _x0 = &mut _3;
    _u1 = storage_dead::<'static, '_x0, i32>(move _x0);
    _0 = ();
    _x2 = &mut rhs;
    _u1 = storage_dead::<'static, '_x2, i32>(move _x2);
    _x3 = &mut self;
    _u1 = storage_dead::<'static, '_x3, &'_s0 mut A>(move _x3);
    @out = Result::<()>::Ok(move _0);
    return;
  }

  fn bitor_assign<'static, '_s0>(self: &'_s0 mut A, rhs: i32) -> Result<()> where '_s0 <= 'static {
    let _0: ();
    let _3: i32;
    let _x0: &'_x0 mut i32;
    let _u1: ();
    let _x2: &'_x2 mut i32;
    let _x3: &'_x3 mut &'_s0 mut A;

    _0 = ();
    _3 = copy rhs;
    (*self as A).0 = move _3;
    _x0 = &mut _3;
    _u1 = storage_dead::<'static, '_x0, i32>(move _x0);
    _0 = ();
    _x2 = &mut rhs;
    _u1 = storage_dead::<'static, '_x2, i32>(move _x2);
    _x3 = &mut self;
    _u1 = storage_dead::<'static, '_x3, &'_s0 mut A>(move _x3);
    @out = Result::<()>::Ok(move _0);
    return;
  }

  fn bitxor_assign<'static, '_s0>(self: &'_s0 mut A, rhs: i32) -> Result<()> where '_s0 <= 'static {
    let _0: ();
    let _3: i32;
    let _x0: &'_x0 mut i32;
    let _u1: ();
    let _x2: &'_x2 mut i32;
    let _x3: &'_x3 mut &'_s0 mut A;

    _0 = ();
    _3 = copy rhs;
    (*self as A).0 = move _3;
    _x0 = &mut _3;
    _u1 = storage_dead::<'static, '_x0, i32>(move _x0);
    _0 = ();
    _x2 = &mut rhs;
    _u1 = storage_dead::<'static, '_x2, i32>(move _x2);
    _x3 = &mut self;
    _u1 = storage_dead::<'static, '_x3, &'_s0 mut A>(move _x3);
    @out = Result::<()>::Ok(move _0);
    return;
  }

  fn shl_assign<'static, '_s0>(self: &'_s0 mut A, rhs: i32) -> Result<()> where '_s0 <= 'static {
    let _0: ();
    let _3: i32;
    let _x0: &'_x0 mut i32;
    let _u1: ();
    let _x2: &'_x2 mut i32;
    let _x3: &'_x3 mut &'_s0 mut A;

    _0 = ();
    _3 = copy rhs;
    (*self as A).0 = move _3;
    _x0 = &mut _3;
    _u1 = storage_dead::<'static, '_x0, i32>(move _x0);
    _0 = ();
    _x2 = &mut rhs;
    _u1 = storage_dead::<'static, '_x2, i32>(move _x2);
    _x3 = &mut self;
    _u1 = storage_dead::<'static, '_x3, &'_s0 mut A>(move _x3);
    @out = Result::<()>::Ok(move _0);
    return;
  }

  fn shr_assign<'static, '_s0>(self: &'_s0 mut A, rhs: i32) -> Result<()> where '_s0 <= 'static {
    let _0: ();
    let _3: i32;
    let _x0: &'_x0 mut i32;
    let _u1: ();
    let _x2: &'_x2 mut i32;
    let _x3: &'_x3 mut &'_s0 mut A;

    _0 = ();
    _3 = copy rhs;
    (*self as A).0 = move _3;
    _x0 = &mut _3;
    _u1 = storage_dead::<'static, '_x0, i32>(move _x0);
    _0 = ();
    _x2 = &mut rhs;
    _u1 = storage_dead::<'static, '_x2, i32>(move _x2);
    _x3 = &mut self;
    _u1 = storage_dead::<'static, '_x3, &'_s0 mut A>(move _x3);
    @out = Result::<()>::Ok(move _0);
    return;
  }
end
