/-
  Extracted by `bc-extract` from `issue-45696-no-variant-box-recur.rs` (Charon 0.1.299).
  Source: https://github.com/rust-lang/rust/blob/923c95cdf5ba65cea505aa2ea829f578e1506ed8/tests/ui/nll/issue-45696-no-variant-box-recur.rs
  rustc arguments: --edition=2015

  Rust source:

```rust
// rust-lang/rust#45696: This test checks the compiler won't infinite loop when
// you declare a variable of type `struct A(Box<A>, ...);` (which is impossible
// to construct but *is* possible to declare; see also issues #4287, #44933,
// and #52852).

//@ run-pass

// This test has structs and functions that are by definition unusable
// all over the place, so just go ahead and allow dead_code
#![allow(dead_code)]

// direct regular recursion with indirect ownership via box
struct C { field: Box<C> }

// direct non-regular recursion with indirect ownership via box
struct D { field: Box<(D, D)> }

// indirect regular recursion with indirect ownership via box.
struct E { field: F }
struct F { field: Box<E> }

// indirect non-regular recursion with indirect ownership via box.
struct G { field: (H, H) }
struct H { field: Box<G> }

// These enums are cases that are not currently hit by the
// `visit_terminator_drop` recursion down a type's structural
// definition.
//
// But it seems prudent to include them in this test as variants on
// the above, in that they are similarly non-constructable data types
// with destructors that would diverge.
enum I { One(Box<I>) }
enum J { One(Box<J>), Two(Box<J>) }

fn impossible_to_call_c(_c: C) { }
fn impossible_to_call_d(_d: D) { }
fn impossible_to_call_e(_e: E) { }
fn impossible_to_call_f(_f: F) { }
fn impossible_to_call_g(_g: G) { }
fn impossible_to_call_h(_h: H) { }
fn impossible_to_call_i(_i: I) { }
fn impossible_to_call_j(_j: J) { }

fn main() {

}
```
-/
import BorrowCheck.BC.Syntax.Elab

crate BorrowCheck.Tests.Nll.Issue45696NoVariantBoxRecur begin
  -- The panic result of every function.
  enum Result<+T: Forget + Call> has Move if T: Move {
    Ok(T),
    Panic,
  }

  -- The drop glue of a type.
  external fn drop_glue<'static, 'a, T>(x: &'a mut (⊥(T) | T)) -> Result<()> where 'a <= 'static;

  -- The end of the storage of a local (`StorageDead`), initialized or moved out.
  external fn storage_dead<'static, 'a, T>(x: &'a mut (⊥(T) | ⊥(T))) -> () where 'a <= 'static;

  struct C has Move { field: Box<C> }

  struct D has Move { field: Box<(D, D)> }

  struct E has Move { field: F }

  struct F has Move { field: Box<E> }

  struct G has Move { field: (H, H) }

  struct H has Move { field: Box<G> }

  enum I has Move {
    One(Box<I>),
  }

  enum J has Move {
    One(Box<J>),
    Two(Box<J>),
  }

  fn impossible_to_call_c<'static>(_c_1: C) -> Result<()> {
    let _0: ();
    let _d0: &'_d0 mut Box<C>;
    let _r1: Result<()>;
    let _x2: &'_x2 mut C;
    let _u3: ();
    let _x4: &'_x4 mut C;

    _0 = ();
    _0 = ();
    _d0 = &mut (_c_1 as C).0;
    _r1 = drop_glue::<'static, '_d0, Box<C>>(move _d0);
    match _r1 {
      Result::Ok => {
      },
      Result::Panic => {
        _x2 = &mut _c_1;
        _u3 = storage_dead::<'static, '_x2, C>(move _x2);
        @out = Result::<()>::Panic;
        return;
      },
    }
    _x4 = &mut _c_1;
    _u3 = storage_dead::<'static, '_x4, C>(move _x4);
    @out = Result::<()>::Ok(move _0);
    return;
  }

  fn impossible_to_call_d<'static>(_d_1: D) -> Result<()> {
    let _0: ();
    let _d0: &'_d0 mut Box<(D, D)>;
    let _r1: Result<()>;
    let _x2: &'_x2 mut D;
    let _u3: ();
    let _x4: &'_x4 mut D;

    _0 = ();
    _0 = ();
    _d0 = &mut (_d_1 as D).0;
    _r1 = drop_glue::<'static, '_d0, Box<(D, D)>>(move _d0);
    match _r1 {
      Result::Ok => {
      },
      Result::Panic => {
        _x2 = &mut _d_1;
        _u3 = storage_dead::<'static, '_x2, D>(move _x2);
        @out = Result::<()>::Panic;
        return;
      },
    }
    _x4 = &mut _d_1;
    _u3 = storage_dead::<'static, '_x4, D>(move _x4);
    @out = Result::<()>::Ok(move _0);
    return;
  }

  fn impossible_to_call_e<'static>(_e_1: E) -> Result<()> {
    let _0: ();
    let _d0: &'_d0 mut Box<E>;
    let _r1: Result<()>;
    let _x2: &'_x2 mut E;
    let _u3: ();
    let _x4: &'_x4 mut E;

    _0 = ();
    _0 = ();
    _d0 = &mut ((_e_1 as E).0 as F).0;
    _r1 = drop_glue::<'static, '_d0, Box<E>>(move _d0);
    match _r1 {
      Result::Ok => {
      },
      Result::Panic => {
        _x2 = &mut _e_1;
        _u3 = storage_dead::<'static, '_x2, E>(move _x2);
        @out = Result::<()>::Panic;
        return;
      },
    }
    _x4 = &mut _e_1;
    _u3 = storage_dead::<'static, '_x4, E>(move _x4);
    @out = Result::<()>::Ok(move _0);
    return;
  }

  fn impossible_to_call_f<'static>(_f_1: F) -> Result<()> {
    let _0: ();
    let _d0: &'_d0 mut Box<E>;
    let _r1: Result<()>;
    let _x2: &'_x2 mut F;
    let _u3: ();
    let _x4: &'_x4 mut F;

    _0 = ();
    _0 = ();
    _d0 = &mut (_f_1 as F).0;
    _r1 = drop_glue::<'static, '_d0, Box<E>>(move _d0);
    match _r1 {
      Result::Ok => {
      },
      Result::Panic => {
        _x2 = &mut _f_1;
        _u3 = storage_dead::<'static, '_x2, F>(move _x2);
        @out = Result::<()>::Panic;
        return;
      },
    }
    _x4 = &mut _f_1;
    _u3 = storage_dead::<'static, '_x4, F>(move _x4);
    @out = Result::<()>::Ok(move _0);
    return;
  }

  fn impossible_to_call_g<'static>(_g_1: G) -> Result<()> {
    let _0: ();
    let _d0: &'_d0 mut Box<G>;
    let _r1: Result<()>;
    let _x2: &'_x2 mut G;
    let _u3: ();
    let _d4: &'_d4 mut Box<G>;
    let _r5: Result<()>;
    let _x6: &'_x6 mut G;
    let _x7: &'_x7 mut G;

    _0 = ();
    _0 = ();
    _d0 = &mut ((_g_1 as G).0.0 as H).0;
    _r1 = drop_glue::<'static, '_d0, Box<G>>(move _d0);
    match _r1 {
      Result::Ok => {
      },
      Result::Panic => {
        _x2 = &mut _g_1;
        _u3 = storage_dead::<'static, '_x2, G>(move _x2);
        @out = Result::<()>::Panic;
        return;
      },
    }
    _d4 = &mut ((_g_1 as G).0.1 as H).0;
    _r5 = drop_glue::<'static, '_d4, Box<G>>(move _d4);
    match _r5 {
      Result::Ok => {
      },
      Result::Panic => {
        _x6 = &mut _g_1;
        _u3 = storage_dead::<'static, '_x6, G>(move _x6);
        @out = Result::<()>::Panic;
        return;
      },
    }
    _x7 = &mut _g_1;
    _u3 = storage_dead::<'static, '_x7, G>(move _x7);
    @out = Result::<()>::Ok(move _0);
    return;
  }

  fn impossible_to_call_h<'static>(_h_1: H) -> Result<()> {
    let _0: ();
    let _d0: &'_d0 mut Box<G>;
    let _r1: Result<()>;
    let _x2: &'_x2 mut H;
    let _u3: ();
    let _x4: &'_x4 mut H;

    _0 = ();
    _0 = ();
    _d0 = &mut (_h_1 as H).0;
    _r1 = drop_glue::<'static, '_d0, Box<G>>(move _d0);
    match _r1 {
      Result::Ok => {
      },
      Result::Panic => {
        _x2 = &mut _h_1;
        _u3 = storage_dead::<'static, '_x2, H>(move _x2);
        @out = Result::<()>::Panic;
        return;
      },
    }
    _x4 = &mut _h_1;
    _u3 = storage_dead::<'static, '_x4, H>(move _x4);
    @out = Result::<()>::Ok(move _0);
    return;
  }

  fn impossible_to_call_i<'static>(_i_1: I) -> Result<()> {
    let _0: ();
    let _d0: &'_d0 mut I;
    let _r1: Result<()>;
    let _x2: &'_x2 mut I;
    let _u3: ();
    let _x4: &'_x4 mut I;

    _0 = ();
    _0 = ();
    _d0 = &mut _i_1;
    _r1 = drop_glue::<'static, '_d0, I>(move _d0);
    match _r1 {
      Result::Ok => {
      },
      Result::Panic => {
        _x2 = &mut _i_1;
        _u3 = storage_dead::<'static, '_x2, I>(move _x2);
        @out = Result::<()>::Panic;
        return;
      },
    }
    _x4 = &mut _i_1;
    _u3 = storage_dead::<'static, '_x4, I>(move _x4);
    @out = Result::<()>::Ok(move _0);
    return;
  }

  fn impossible_to_call_j<'static>(_j_1: J) -> Result<()> {
    let _0: ();
    let _d0: &'_d0 mut J;
    let _r1: Result<()>;
    let _x2: &'_x2 mut J;
    let _u3: ();
    let _x4: &'_x4 mut J;

    _0 = ();
    _0 = ();
    _d0 = &mut _j_1;
    _r1 = drop_glue::<'static, '_d0, J>(move _d0);
    match _r1 {
      Result::Ok => {
      },
      Result::Panic => {
        _x2 = &mut _j_1;
        _u3 = storage_dead::<'static, '_x2, J>(move _x2);
        @out = Result::<()>::Panic;
        return;
      },
    }
    _x4 = &mut _j_1;
    _u3 = storage_dead::<'static, '_x4, J>(move _x4);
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

  -- Not extracted (Charon's drop glue, replaced by `drop_glue`): issue_45696_no_variant_box_recur::C::{impl}::{DropGlue}, issue_45696_no_variant_box_recur::D::{impl}::{DropGlue}, issue_45696_no_variant_box_recur::E::{impl}::{DropGlue}, issue_45696_no_variant_box_recur::G::{impl}::{DropGlue}, issue_45696_no_variant_box_recur::I::{impl}::{DropGlue}, issue_45696_no_variant_box_recur::J::{impl}::{DropGlue}, issue_45696_no_variant_box_recur::F::{impl}::{DropGlue}, issue_45696_no_variant_box_recur::H::{impl}::{DropGlue}
end
