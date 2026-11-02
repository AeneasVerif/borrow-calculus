/-
  Regression tests of the features of the borrow-checking tactics used by the
  examples (`BorrowCheck/Examples`): reborrows through shared borrows, tuples
  and constructors, `bc_forget`, assertions, reserved borrows, matches on ADTs,
  generic calls, Reorg-CollapseLifetimes (`bc_collapse`), loops, and
  single-lifetime borrows (`bc_step with 'a`).
-/
import BorrowCheck.BC
import BorrowCheck.BC.Syntax.Elab
import BorrowCheck.BC.Tactics.WellFormed

open BorrowCheck.BC.Tactics

namespace TacticFeatureTests

/-! ### A reborrow through a shared borrow (the place `*p` is split as `p ++ *`) -/

crate ShrReborrow begin
  fn ex() -> u32 {
    let x: u32;
    let p: &'a u32;
    let q: &'a u32;

    x = 0u32;
    p = &x;
    q = &*p;
    @out = copy *q;
    return;
  }
end

example : ShrReborrow.decls.BorrowChecks := by
  bc_borrow_checks
  bc_step
  bc_fresh 'a
  bc_step with 'a 'a
  bc_fresh 'b
  bc_constraint 'b 'a
  bc_step with 'a 'b
  bc_step
  bc_end 'b
  bc_clean
  bc_end 'a
  bc_clean
  bc_run

/-! ### Overwriting a reborrowed borrow (forgettability under `kill(Γ, α)`) -/

crate SelfReborrow begin
  fn ex() -> u32 {
    let x: u32;
    let p: &'a mut u32;

    x = 0u32;
    p = &mut x;
    p = &mut *p;
    @out = move x;
    return;
  }
end

example : SelfReborrow.decls.BorrowChecks := by
  bc_borrow_checks
  bc_step
  bc_fresh 'a
  bc_step with 'a 'a
  bc_fresh 'b
  bc_constraint 'b 'a
  bc_step with 'b 'b
  bc_end 'a 'b
  bc_clean
  bc_run

/-! ### Tuples, constructors, fields of constructors, and `bc_forget` -/

crate Cons begin
  struct Wrapper<+T: Forget + Call>(T) has Move if T: Move;

  fn ex() {
    let x: (u32, u32);
    let w: Wrapper<(u32, u32)>;

    x = (0u32, 1u32);
    w = Wrapper::<(u32, u32)>((1u32, 2u32));
    w.0.1 = move x.0;
    @out = ();
    return;
  }
end

example : Cons.decls.WellFormed := by bc_wf

example : Cons.decls.BorrowChecks := by
  bc_borrow_checks
  bc_step
  bc_step
  bc_step
  bc_forget w x
  bc_run

/-! ### Assertions (the `abort` branch is closed by `bc_step`) and `with` -/

crate Assert begin
  fn ex() -> u32 {
    let x: u32;
    let p: &'a mut u32;
    let b: bool;

    x = 0u32;
    p = &mut x;
    b = copy x == 0u32;
    assert_abort!(b);
    @out = move x;
    return;
  }
end

example : Assert.decls.BorrowChecks := by
  bc_borrow_checks
  bc_step
  bc_fresh 'a
  fail_if_success bc_step with 'a 'a 'a
  bc_step with 'a 'a
  bc_end 'a
  bc_clean
  bc_step
  fail_if_success bc_step with 'a 'a
  bc_step
  bc_run

/-! ### Reserved borrows: a shared borrow inside the reserved loan, activation -/

crate TwoPhase begin
  fn ex() -> u32 {
    let x: u32;
    let p0: &'a mut u32;
    let p1: &'a u32;

    x = 0u32;
    p0 = &two_phase x;
    p1 = &x;
    *p0 = 1u32;
    @out = move x;
    return;
  }
end

example : TwoPhase.decls.BorrowChecks := by
  bc_borrow_checks
  bc_step
  bc_fresh 'a
  bc_fresh 'b
  bc_constraint 'a 'b
  bc_step with 'a 'b
  bc_fresh 'c
  bc_step with 'c 'c
  bc_end 'a 'c
  bc_clean
  bc_step
  bc_end 'b
  bc_clean
  bc_run

/-! ### A match on an ADT, and a generic call -/

crate Match begin
  enum Opt<+T: Forget + Call> has Move if T: Move {
    None,
    Some(T),
  }

  fn drop<T: Move + Forget>(x: T) {
    @out = ();
    return;
  }

  fn ex(o: Opt<u32>) -> u32 {
    let u: ();

    match o {
      Opt::None => {
        @out = 0u32;
      }
      Opt::Some => {
        @out = copy o.0;
      }
    }
    u = drop::<Opt<u32>>(move o);
    return;
  }
end

example : Match.decls.WellFormed := by bc_wf

example : Match.decls.BorrowChecks := by
  bc_borrow_checks
  · bc_run
  · bc_step
    · bc_run
    · bc_run

/-! ### Reorg-CollapseLifetimes -/

crate Collapse begin
  fn id<'a>(x: &'a mut u32) -> &'a mut u32 {
    let y: &'a mut u32;

    y = &mut *x;
    @out = move y;
    return;
  }
end

example : Collapse.decls.BorrowChecks := by
  bc_borrow_checks
  bc_fresh 'b
  bc_constraint 'b 'a
  bc_step with 'b 'b
  bc_step
  bc_constraint 'a 'b
  bc_collapse 'b 'a
  bc_run

/-! ### A loop whose invariant is the state at its entry -/

crate Loop begin
  fn ex(n: u32) -> u32 {
    let c: bool;

    loop {
      c = copy n == 0u32;
      if c {
        break;
      } else {
        n = copy n - 1u32;
        continue;
      }
    }
    @out = move n;
    return;
  }
end

example : Loop.decls.BorrowChecks := by
  bc_borrow_checks
  bc_run

/-! ### Single-lifetime borrows: `with 'a` (the borrow gets the lifetime of its
loan; two distinct lifetimes are rejected for a mutable borrow, a fresh shared
borrow and a shared borrow of a loan) -/

crate OneLft begin
  fn ex() {
    let x: u32;
    let y: u32;
    let p: &'a mut u32;
    let q: &'a u32;
    let r: &'a u32;

    x = 0u32;
    y = 0u32;
    p = &mut x;
    q = &y;
    r = &y;
    @out = ();
    return;
  }
end

example : OneLft.decls.BorrowChecks := by
  bc_borrow_checks
  bc_step
  bc_step
  bc_fresh 'a
  bc_fresh 'b
  bc_constraint 'b 'a
  -- p = &mut x (Rv-MutableBorrow)
  fail_if_success bc_step with 'a 'b
  bc_step with 'a
  -- q = &y (Rv-SharedBorrow-Fresh)
  bc_fresh 'c
  fail_if_success bc_step with 'c 'b
  bc_step with 'c
  -- r = &y, with the two-lifetime form `'c 'c`
  fail_if_success bc_step with 'c 'b
  bc_step with 'c 'c
  bc_step
  bc_end 'a 'b 'c
  bc_clean
  bc_run

end TacticFeatureTests
