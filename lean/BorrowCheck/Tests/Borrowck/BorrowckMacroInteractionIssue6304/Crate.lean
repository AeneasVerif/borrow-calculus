/-
  Extracted by `bc-extract` from `borrowck-macro-interaction-issue-6304.rs` (Charon 0.1.299).
  Source: https://github.com/rust-lang/rust/blob/923c95cdf5ba65cea505aa2ea829f578e1506ed8/tests/ui/borrowck/borrowck-macro-interaction-issue-6304.rs
  rustc arguments: --edition=2015

  Rust source:

```rust
//@ run-pass
#![allow(dead_code)]
#![allow(unused_variables)]
#![allow(unconditional_recursion)]

// Check that we do not ICE when compiling this
// macro, which reuses the expression `$id`

#![feature(deref_patterns)]

struct Foo {
  a: isize
}

pub enum Bar {
  Bar1, Bar2(isize, Box<Bar>),
}

impl Foo {
  fn elaborate_stm(&mut self, s: Box<Bar>) -> Box<Bar> {
    macro_rules! declare {
      ($id:expr, $rest:expr) => ({
        self.check_id($id);
        Box::new(Bar::Bar2($id, $rest))
      })
    }
    match s {
      Bar::Bar2(id, rest) => declare!(id, self.elaborate_stm(rest)),
      _ => panic!()
    }
  }

  fn check_id(&mut self, s: isize) { panic!() }
}

pub fn main() { }
```
-/
import BorrowCheck.BC.Syntax.Elab

crate BorrowCheck.Tests.Borrowck.BorrowckMacroInteractionIssue6304 begin
  -- The panic result of every function.
  enum Result<+T: Forget + Call> has Move if T: Move {
    Ok(T),
    Panic,
  }

  -- The drop glue of a type.
  external fn drop_glue<'static, 'a, T>(x: &'a mut (⊥(T) | T)) -> Result<()> where 'a <= 'static;

  -- The end of the storage of a local (`StorageDead`), initialized or moved out.
  external fn storage_dead<'static, 'a, T>(x: &'a mut (⊥(T) | ⊥(T))) -> () where 'a <= 'static;

  struct Foo has Move { a: isize }

  enum Bar has Move {
    Bar1,
    Bar2(isize, Box<Bar>),
  }

  fn main<'static>() -> Result<()> {
    let _0: ();

    _0 = ();
    _0 = ();
    @out = Result::<()>::Ok(move _0);
    return;
  }

  fn elaborate_stm<'static, '_s0>(self: &'_s0 mut Foo, s: Box<Bar>) -> Result<Box<Bar>> where '_s0 <= 'static {
    let _0: Box<Bar>;
    let id: isize;
    let rest: Box<Bar>;
    let _5: ();
    let _6: &'_2 mut Foo;
    let _7: isize;
    let _8: Bar;
    let _9: isize;
    let _10: Box<Bar>;
    let _11: &'_3 mut Foo;
    let _12: Box<Bar>;
    let _13: bool;
    let _14: bool;
    let _15: &'_5 mut Box<Bar>;
    let _16: ();
    let _17: &'_7 mut Box<Bar>;
    let _18: ();
    let _x0: &'_x0 mut ();
    let _u1: ();
    let _x2: &'_x2 mut &'_7 mut Box<Bar>;
    let _x3: &'_x3 mut ();
    let _x4: &'_x4 mut &'_5 mut Box<Bar>;
    let _x5: &'_x5 mut bool;
    let _x6: &'_x6 mut bool;
    let _x7: &'_x7 mut Box<Bar>;
    let _x8: &'_x8 mut &'_s0 mut Foo;
    let _r9: Result<()>;
    let _c10: bool;
    let _x11: &'_x11 mut ();
    let _x12: &'_x12 mut &'_7 mut Box<Bar>;
    let _x13: &'_x13 mut ();
    let _x14: &'_x14 mut &'_5 mut Box<Bar>;
    let _x15: &'_x15 mut bool;
    let _x16: &'_x16 mut bool;
    let _x17: &'_x17 mut Box<Bar>;
    let _x18: &'_x18 mut &'_s0 mut Foo;
    let _d19: &'_d19 mut Box<Bar>;
    let _r20: Result<()>;
    let _x21: &'_x21 mut ();
    let _x22: &'_x22 mut &'_7 mut Box<Bar>;
    let _x23: &'_x23 mut ();
    let _x24: &'_x24 mut &'_5 mut Box<Bar>;
    let _x25: &'_x25 mut bool;
    let _x26: &'_x26 mut bool;
    let _x27: &'_x27 mut Box<Bar>;
    let _x28: &'_x28 mut &'_s0 mut Foo;
    let _x29: &'_x29 mut ();
    let _x30: &'_x30 mut &'_7 mut Box<Bar>;
    let _x31: &'_x31 mut ();
    let _x32: &'_x32 mut &'_5 mut Box<Bar>;
    let _x33: &'_x33 mut bool;
    let _x34: &'_x34 mut bool;
    let _x35: &'_x35 mut Box<Bar>;
    let _x36: &'_x36 mut &'_s0 mut Foo;
    let _x37: &'_x37 mut isize;
    let _x38: &'_x38 mut &'_2 mut Foo;
    let _x39: &'_x39 mut ();
    let _r40: Result<Box<Bar>>;
    let _c41: bool;
    let _x42: &'_x42 mut ();
    let _x43: &'_x43 mut &'_7 mut Box<Bar>;
    let _x44: &'_x44 mut ();
    let _x45: &'_x45 mut &'_5 mut Box<Bar>;
    let _x46: &'_x46 mut bool;
    let _x47: &'_x47 mut bool;
    let _x48: &'_x48 mut Box<Bar>;
    let _x49: &'_x49 mut &'_s0 mut Foo;
    let _d50: &'_d50 mut Box<Bar>;
    let _r51: Result<()>;
    let _x52: &'_x52 mut ();
    let _x53: &'_x53 mut &'_7 mut Box<Bar>;
    let _x54: &'_x54 mut ();
    let _x55: &'_x55 mut &'_5 mut Box<Bar>;
    let _x56: &'_x56 mut bool;
    let _x57: &'_x57 mut bool;
    let _x58: &'_x58 mut Box<Bar>;
    let _x59: &'_x59 mut &'_s0 mut Foo;
    let _x60: &'_x60 mut ();
    let _x61: &'_x61 mut &'_7 mut Box<Bar>;
    let _x62: &'_x62 mut ();
    let _x63: &'_x63 mut &'_5 mut Box<Bar>;
    let _x64: &'_x64 mut bool;
    let _x65: &'_x65 mut bool;
    let _x66: &'_x66 mut Box<Bar>;
    let _x67: &'_x67 mut &'_s0 mut Foo;
    let _x68: &'_x68 mut Box<Bar>;
    let _x69: &'_x69 mut &'_3 mut Foo;
    let _x70: &'_x70 mut Box<Bar>;
    let _x71: &'_x71 mut isize;
    let _x72: &'_x72 mut Bar;
    let _x73: &'_x73 mut Box<Bar>;
    let _x74: &'_x74 mut isize;
    let _x75: &'_x75 mut ();
    let _x76: &'_x76 mut &'_7 mut Box<Bar>;
    let _x77: &'_x77 mut ();
    let _x78: &'_x78 mut &'_5 mut Box<Bar>;
    let _x79: &'_x79 mut bool;
    let _x80: &'_x80 mut bool;
    let _x81: &'_x81 mut Box<Bar>;
    let _x82: &'_x82 mut &'_s0 mut Foo;

    _13 = false;
    _14 = false;
    _14 = true;
    match *s {
      Bar::Bar1 => {
        _17 = &mut s;
        free *_17;
        _x0 = &mut _18;
        _u1 = storage_dead::<'static, '_x0, ()>(move _x0);
        _x2 = &mut _17;
        _u1 = storage_dead::<'static, '_x2, &'_7 mut Box<Bar>>(move _x2);
        _x3 = &mut _16;
        _u1 = storage_dead::<'static, '_x3, ()>(move _x3);
        _x4 = &mut _15;
        _u1 = storage_dead::<'static, '_x4, &'_5 mut Box<Bar>>(move _x4);
        _x5 = &mut _14;
        _u1 = storage_dead::<'static, '_x5, bool>(move _x5);
        _x6 = &mut _13;
        _u1 = storage_dead::<'static, '_x6, bool>(move _x6);
        _x7 = &mut s;
        _u1 = storage_dead::<'static, '_x7, Box<Bar>>(move _x7);
        _x8 = &mut self;
        _u1 = storage_dead::<'static, '_x8, &'_s0 mut Foo>(move _x8);
        @out = Result::<Box<Bar>>::Panic;
        return;
      },
      Bar::Bar2 => {
      },
    }
    id = copy (*s as Bar::Bar2).0;
    _13 = true;
    rest = move (*s as Bar::Bar2).1;
    _6 = &two_phase *self;
    _7 = copy id;
    _r9 = check_id::<'static, '_9>(move _6, move _7);
    match _r9 {
      Result::Ok => {
        _5 = move (_r9 as Result::Ok).0;
      },
      Result::Panic => {
        _c10 = copy _13;
        if _c10 {
        } else {
          _17 = &mut s;
          free *_17;
          _x11 = &mut _18;
          _u1 = storage_dead::<'static, '_x11, ()>(move _x11);
          _x12 = &mut _17;
          _u1 = storage_dead::<'static, '_x12, &'_7 mut Box<Bar>>(move _x12);
          _x13 = &mut _16;
          _u1 = storage_dead::<'static, '_x13, ()>(move _x13);
          _x14 = &mut _15;
          _u1 = storage_dead::<'static, '_x14, &'_5 mut Box<Bar>>(move _x14);
          _x15 = &mut _14;
          _u1 = storage_dead::<'static, '_x15, bool>(move _x15);
          _x16 = &mut _13;
          _u1 = storage_dead::<'static, '_x16, bool>(move _x16);
          _x17 = &mut s;
          _u1 = storage_dead::<'static, '_x17, Box<Bar>>(move _x17);
          _x18 = &mut self;
          _u1 = storage_dead::<'static, '_x18, &'_s0 mut Foo>(move _x18);
          @out = Result::<Box<Bar>>::Panic;
          return;
        }
        _d19 = &mut rest;
        _r20 = drop_glue::<'static, '_d19, Box<Bar>>(move _d19);
        match _r20 {
          Result::Ok => {
          },
          Result::Panic => {
            _x21 = &mut _18;
            _u1 = storage_dead::<'static, '_x21, ()>(move _x21);
            _x22 = &mut _17;
            _u1 = storage_dead::<'static, '_x22, &'_7 mut Box<Bar>>(move _x22);
            _x23 = &mut _16;
            _u1 = storage_dead::<'static, '_x23, ()>(move _x23);
            _x24 = &mut _15;
            _u1 = storage_dead::<'static, '_x24, &'_5 mut Box<Bar>>(move _x24);
            _x25 = &mut _14;
            _u1 = storage_dead::<'static, '_x25, bool>(move _x25);
            _x26 = &mut _13;
            _u1 = storage_dead::<'static, '_x26, bool>(move _x26);
            _x27 = &mut s;
            _u1 = storage_dead::<'static, '_x27, Box<Bar>>(move _x27);
            _x28 = &mut self;
            _u1 = storage_dead::<'static, '_x28, &'_s0 mut Foo>(move _x28);
            abort;
          },
        }
        _17 = &mut s;
        free *_17;
        _x29 = &mut _18;
        _u1 = storage_dead::<'static, '_x29, ()>(move _x29);
        _x30 = &mut _17;
        _u1 = storage_dead::<'static, '_x30, &'_7 mut Box<Bar>>(move _x30);
        _x31 = &mut _16;
        _u1 = storage_dead::<'static, '_x31, ()>(move _x31);
        _x32 = &mut _15;
        _u1 = storage_dead::<'static, '_x32, &'_5 mut Box<Bar>>(move _x32);
        _x33 = &mut _14;
        _u1 = storage_dead::<'static, '_x33, bool>(move _x33);
        _x34 = &mut _13;
        _u1 = storage_dead::<'static, '_x34, bool>(move _x34);
        _x35 = &mut s;
        _u1 = storage_dead::<'static, '_x35, Box<Bar>>(move _x35);
        _x36 = &mut self;
        _u1 = storage_dead::<'static, '_x36, &'_s0 mut Foo>(move _x36);
        @out = Result::<Box<Bar>>::Panic;
        return;
      },
    }
    _x37 = &mut _7;
    _u1 = storage_dead::<'static, '_x37, isize>(move _x37);
    _x38 = &mut _6;
    _u1 = storage_dead::<'static, '_x38, &'_2 mut Foo>(move _x38);
    _x39 = &mut _5;
    _u1 = storage_dead::<'static, '_x39, ()>(move _x39);
    _9 = copy id;
    _11 = &two_phase *self;
    _13 = false;
    _12 = move rest;
    _r40 = elaborate_stm::<'static, '_25>(move _11, move _12);
    match _r40 {
      Result::Ok => {
        _10 = move (_r40 as Result::Ok).0;
      },
      Result::Panic => {
        _c41 = copy _13;
        if _c41 {
        } else {
          _17 = &mut s;
          free *_17;
          _x42 = &mut _18;
          _u1 = storage_dead::<'static, '_x42, ()>(move _x42);
          _x43 = &mut _17;
          _u1 = storage_dead::<'static, '_x43, &'_7 mut Box<Bar>>(move _x43);
          _x44 = &mut _16;
          _u1 = storage_dead::<'static, '_x44, ()>(move _x44);
          _x45 = &mut _15;
          _u1 = storage_dead::<'static, '_x45, &'_5 mut Box<Bar>>(move _x45);
          _x46 = &mut _14;
          _u1 = storage_dead::<'static, '_x46, bool>(move _x46);
          _x47 = &mut _13;
          _u1 = storage_dead::<'static, '_x47, bool>(move _x47);
          _x48 = &mut s;
          _u1 = storage_dead::<'static, '_x48, Box<Bar>>(move _x48);
          _x49 = &mut self;
          _u1 = storage_dead::<'static, '_x49, &'_s0 mut Foo>(move _x49);
          @out = Result::<Box<Bar>>::Panic;
          return;
        }
        _d50 = &mut rest;
        _r51 = drop_glue::<'static, '_d50, Box<Bar>>(move _d50);
        match _r51 {
          Result::Ok => {
          },
          Result::Panic => {
            _x52 = &mut _18;
            _u1 = storage_dead::<'static, '_x52, ()>(move _x52);
            _x53 = &mut _17;
            _u1 = storage_dead::<'static, '_x53, &'_7 mut Box<Bar>>(move _x53);
            _x54 = &mut _16;
            _u1 = storage_dead::<'static, '_x54, ()>(move _x54);
            _x55 = &mut _15;
            _u1 = storage_dead::<'static, '_x55, &'_5 mut Box<Bar>>(move _x55);
            _x56 = &mut _14;
            _u1 = storage_dead::<'static, '_x56, bool>(move _x56);
            _x57 = &mut _13;
            _u1 = storage_dead::<'static, '_x57, bool>(move _x57);
            _x58 = &mut s;
            _u1 = storage_dead::<'static, '_x58, Box<Bar>>(move _x58);
            _x59 = &mut self;
            _u1 = storage_dead::<'static, '_x59, &'_s0 mut Foo>(move _x59);
            abort;
          },
        }
        _17 = &mut s;
        free *_17;
        _x60 = &mut _18;
        _u1 = storage_dead::<'static, '_x60, ()>(move _x60);
        _x61 = &mut _17;
        _u1 = storage_dead::<'static, '_x61, &'_7 mut Box<Bar>>(move _x61);
        _x62 = &mut _16;
        _u1 = storage_dead::<'static, '_x62, ()>(move _x62);
        _x63 = &mut _15;
        _u1 = storage_dead::<'static, '_x63, &'_5 mut Box<Bar>>(move _x63);
        _x64 = &mut _14;
        _u1 = storage_dead::<'static, '_x64, bool>(move _x64);
        _x65 = &mut _13;
        _u1 = storage_dead::<'static, '_x65, bool>(move _x65);
        _x66 = &mut s;
        _u1 = storage_dead::<'static, '_x66, Box<Bar>>(move _x66);
        _x67 = &mut self;
        _u1 = storage_dead::<'static, '_x67, &'_s0 mut Foo>(move _x67);
        @out = Result::<Box<Bar>>::Panic;
        return;
      },
    }
    _x68 = &mut _12;
    _u1 = storage_dead::<'static, '_x68, Box<Bar>>(move _x68);
    _x69 = &mut _11;
    _u1 = storage_dead::<'static, '_x69, &'_3 mut Foo>(move _x69);
    _8 = Bar::Bar2(move _9, move _10);
    _x70 = &mut _10;
    _u1 = storage_dead::<'static, '_x70, Box<Bar>>(move _x70);
    _x71 = &mut _9;
    _u1 = storage_dead::<'static, '_x71, isize>(move _x71);
    _0 = Box::new(move _8);
    _x72 = &mut _8;
    _u1 = storage_dead::<'static, '_x72, Bar>(move _x72);
    _13 = false;
    _x73 = &mut rest;
    _u1 = storage_dead::<'static, '_x73, Box<Bar>>(move _x73);
    _x74 = &mut id;
    _u1 = storage_dead::<'static, '_x74, isize>(move _x74);
    _15 = &mut s;
    free *_15;
    _x75 = &mut _18;
    _u1 = storage_dead::<'static, '_x75, ()>(move _x75);
    _x76 = &mut _17;
    _u1 = storage_dead::<'static, '_x76, &'_7 mut Box<Bar>>(move _x76);
    _x77 = &mut _16;
    _u1 = storage_dead::<'static, '_x77, ()>(move _x77);
    _x78 = &mut _15;
    _u1 = storage_dead::<'static, '_x78, &'_5 mut Box<Bar>>(move _x78);
    _x79 = &mut _14;
    _u1 = storage_dead::<'static, '_x79, bool>(move _x79);
    _x80 = &mut _13;
    _u1 = storage_dead::<'static, '_x80, bool>(move _x80);
    _x81 = &mut s;
    _u1 = storage_dead::<'static, '_x81, Box<Bar>>(move _x81);
    _x82 = &mut self;
    _u1 = storage_dead::<'static, '_x82, &'_s0 mut Foo>(move _x82);
    @out = Result::<Box<Bar>>::Ok(move _0);
    return;
  }

  fn check_id<'static, '_s0>(self: &'_s0 mut Foo, s: isize) -> Result<()> where '_s0 <= 'static {
    let _0: ();
    let _x0: &'_x0 mut isize;
    let _u1: ();
    let _x2: &'_x2 mut &'_s0 mut Foo;

    _0 = ();
    _x0 = &mut s;
    _u1 = storage_dead::<'static, '_x0, isize>(move _x0);
    _x2 = &mut self;
    _u1 = storage_dead::<'static, '_x2, &'_s0 mut Foo>(move _x2);
    @out = Result::<()>::Panic;
    return;
  }

  -- Not extracted (Charon's drop glue, replaced by `drop_glue`): borrowck_macro_interaction_issue_6304::Bar::{impl}::{DropGlue}
end
