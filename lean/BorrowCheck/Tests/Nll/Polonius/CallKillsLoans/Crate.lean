/-
  Extracted by `bc-extract` from `call-kills-loans.rs` (Charon 0.1.299).
  Source: https://github.com/rust-lang/rust/blob/923c95cdf5ba65cea505aa2ea829f578e1506ed8/tests/ui/nll/polonius/call-kills-loans.rs
  rustc arguments: -Z polonius=next --cfg polonius_next --edition=2015

  Rust source:

```rust
// `Call` terminators can write to a local which has existing loans
// and those need to be killed like a regular assignment to a local.
// This is a simplified version of issue 47680, is correctly accepted
// by NLL but was incorrectly rejected by Polonius because of these
// missing `killed` facts.

//@ ignore-compare-mode-polonius (explicit revisions)
//@ revisions: polonius_next polonius
//@ check-pass
//@ [polonius_next] compile-flags: -Z polonius=next
//@ [polonius] compile-flags: -Z polonius

struct Thing;

impl Thing {
    fn next(&mut self) -> &mut Self { unimplemented!() }
}

fn main() {
    let mut temp = &mut Thing;

    loop {
        let v = temp.next();
        temp = v; // accepted by NLL, was incorrectly rejected by Polonius
    }
}
```
-/
import BorrowCheck.BC.Syntax.Elab

crate BorrowCheck.Tests.Nll.Polonius.CallKillsLoans begin
  -- The panic result of every function.
  enum Result<+T: Forget + Call> has Move if T: Move {
    Ok(T),
    Panic,
  }

  -- The end of the storage of a local (`StorageDead`), initialized or moved out.
  external fn storage_dead<'static, 'a, T>(x: &'a mut (⊥(T) | ⊥(T))) -> () where 'a <= 'static;

  struct Thing has Move;

  fn main<'static>() -> Result<()> {
    let _0: ();
    let temp: &'_1 mut Thing;
    let _2: Thing;
    let v: &'_2 mut Thing;
    let _4: &'_3 mut Thing;
    let _5: &'_4 mut Thing;
    let _r0: Result<&'_2 mut Thing>;
    let _x1: &'_x1 mut Thing;
    let _u2: ();
    let _x3: &'_x3 mut &'_1 mut Thing;
    let _x4: &'_x4 mut &'_3 mut Thing;
    let _x5: &'_x5 mut &'_4 mut Thing;
    let _x6: &'_x6 mut &'_2 mut Thing;
    let _x7: &'_x7 mut Thing;
    let _x8: &'_x8 mut &'_1 mut Thing;

    _0 = ();
    _2 = Thing;
    temp = &mut _2;
    loop {
      _4 = &two_phase *temp;
      _r0 = next::<'static, '_6>(move _4);
      match _r0 {
        Result::Ok => {
          v = move (_r0 as Result::Ok).0;
        },
        Result::Panic => {
          _x1 = &mut _2;
          _u2 = storage_dead::<'static, '_x1, Thing>(move _x1);
          _x3 = &mut temp;
          _u2 = storage_dead::<'static, '_x3, &'_1 mut Thing>(move _x3);
          @out = Result::<()>::Panic;
          return;
        },
      }
      _x4 = &mut _4;
      _u2 = storage_dead::<'static, '_x4, &'_3 mut Thing>(move _x4);
      _5 = &mut *v;
      temp = move _5;
      _x5 = &mut _5;
      _u2 = storage_dead::<'static, '_x5, &'_4 mut Thing>(move _x5);
      _x6 = &mut v;
      _u2 = storage_dead::<'static, '_x6, &'_2 mut Thing>(move _x6);
      continue;
    }
    _x7 = &mut _2;
    _u2 = storage_dead::<'static, '_x7, Thing>(move _x7);
    _x8 = &mut temp;
    _u2 = storage_dead::<'static, '_x8, &'_1 mut Thing>(move _x8);
    @out = Result::<()>::Panic;
    return;
  }

  fn next<'static, '_s0>(self: &'_s0 mut Thing) -> Result<&'_s0 mut Thing> where '_s0 <= 'static {
    let _0: &'_1 mut Thing;
    let _x0: &'_x0 mut &'_s0 mut Thing;
    let _u1: ();

    _x0 = &mut self;
    _u1 = storage_dead::<'static, '_x0, &'_s0 mut Thing>(move _x0);
    @out = Result::<&'_s0 mut Thing>::Panic;
    return;
  }
end
