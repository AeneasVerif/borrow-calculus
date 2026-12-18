/-
  Regression tests of the borrow-checking tactics on existential lifetimes:
  well-formedness (`bc_wf`, `WfExists`), Reorg-Fold (`bc_fold`), Reorg-Unfold
  (`bc_reveal`), Reorg-Forget-MutableBorrow (`bc_forget_mut`) and the match
  revealing existential lifetimes (`bc_step with 'g…`).
-/
import BorrowCheck.BC
import BorrowCheck.BC.Syntax.Elab
import BorrowCheck.BC.Tactics.WellFormed

open BorrowCheck.BC.Tactics

namespace TacticTests

/-! ### A self-referential structure: fold, reveal, forget a mutable borrow -/

crate SelfRef begin
  struct S has Move { exists 'a, alloc: Box<mut_loan 'a u32>, s1: &'a mut u32, s2: &'a mut u32 }

  external fn split_at_mut<'a>(x: &'a mut u32) -> (&'a mut u32, &'a mut u32);

  fn new() -> S {
    let alloc: Box<u32>;
    let r: &'a mut u32;
    let p: (&'a mut u32, &'a mut u32);
    let s: S;

    alloc = Box::new(0u32);
    r = &mut *alloc;
    p = split_at_mut::<'a>(move r);
    s = S(move alloc, move p.0, move p.1);
    @out = move s;
    return;
  }

  fn reborrow<'b>(s: &'b mut S) -> &'b mut u32 {
    @out = &mut *(*s as S).1;
    return;
  }
end

example (ext : SelfRef.Externals) (h : ext.WellFormed) : (SelfRef.decls ext).WellFormed := by
  bc_wf h

-- the final `return` after Reorg-Forget-MutableBorrow needs more than the default heartbeats
set_option maxHeartbeats 400000 in
example (ext : SelfRef.Externals) (h_wf : ext.WellFormed) (h : ext.BorrowChecks) :
    (SelfRef.decls ext).BorrowChecks := by
  have hD : (SelfRef.decls ext).WellFormed := by bc_wf h_wf
  bc_borrow_checks h
  · bc_step
    bc_fresh 'a
    bc_step with 'a 'a
    bc_step
    bc_step
    bc_fold s with 'a
    bc_run
  · bc_reveal *s with 'a
    bc_step with 'b 'b
    -- folding `*s` would need `mut_loan 'b u32 ≤ u32` with `'b` live
    fail_if_success bc_fold *s with 'a
    bc_forget_mut s { fold *s with 'a }
    bc_step

/-! ### Errors of `bc_fold`, `bc_reveal` and `bc_forget_mut` -/

example (ext : SelfRef.Externals) (h_wf : ext.WellFormed) (h : ext.BorrowChecks) :
    (SelfRef.decls ext).BorrowChecks := by
  have hD : (SelfRef.decls ext).WellFormed := by bc_wf h_wf
  bc_borrow_checks h
  · bc_step
    bc_fresh 'a
    bc_step with 'a 'a
    bc_step
    bc_step
    bc_fresh 'c
    bc_constraint 'c 'a
    -- Reorg-Fold: the hidden `'a` is constrained (`'c ≤ 'a`)
    fail_if_success bc_fold s with 'a
    bc_end 'c
    bc_fold s with 'a
    bc_run
  · -- Reorg-Unfold: `'b` is not fresh
    fail_if_success bc_reveal *s with 'b
    bc_reveal *s with 'a
    bc_step with 'b 'b
    -- Reorg-Forget-MutableBorrow: the folded type of the hint is not the one of `*s`
    fail_if_success bc_forget_mut s { fold *s with 'a as u32 }
    -- without the fold, the current `S(mut_loan 'b u32, …)` is not a subtype of `S`
    fail_if_success bc_forget_mut s
    bc_forget_mut s { fold *s with 'a }
    bc_step

/-! ### A match revealing an existential lifetime -/

crate Poll begin
  struct Buf has Move { x: u32 }

  enum Fut has Move {
    Running { exists 'g, buf: Box<mut_loan 'g Buf>, cur: &'g mut Buf },
    Idle(Buf),
  }

  fn poll<'f>(f: &'f mut Fut) {
    let r: &'r mut Buf;

    match *f {
      Fut::Running => {
        r = &mut *(*f as Fut::Running).1;
        *r = Buf(1u32);
      }
      Fut::Idle => {
        abort;
      }
    }
    @out = ();
    return;
  }
end

example : Poll.decls.WellFormed := by bc_wf

-- The existential lifetime of `Running` is revealed as `'g`, and hidden again
-- by folding `*f` at the end of the branch
example : Poll.decls.BorrowChecks := by
  bc_borrow_checks
  -- Reorg-Unfold does not apply: `Fut` has two constructors
  fail_if_success bc_reveal *f with 'g
  bc_step with 'g
  bc_fresh 'r
  bc_step with 'r 'r
  bc_step
  bc_end 'r
  bc_clean
  bc_fold *f with 'g
  bc_run

/-! ### Errors of the match revealing existential lifetimes -/

crate PollShared begin
  struct Buf has Move { x: u32 }

  enum Fut has Move {
    Running { exists 'g, buf: Box<mut_loan 'g Buf>, cur: &'g mut Buf },
    Idle(Buf),
  }

  fn poll<'f>(f: &'f mut Fut) {
    let s: &'s Fut;
    let r: &'r mut Buf;

    s = &*f;
    match *f {
      Fut::Running => {
        r = &mut *(*f as Fut::Running).1;
        *r = Buf(1u32);
      }
      Fut::Idle => {
        abort;
      }
    }
    @out = ();
    return;
  }
end

example : PollShared.decls.BorrowChecks := by
  bc_borrow_checks
  bc_fresh 's
  bc_step with 's 's
  -- Eval-Match-Adt: `*f` is shared (`no_shared` fails)
  fail_if_success bc_step with 'g
  bc_end 's
  bc_clean
  bc_step with 'g
  bc_fresh 'r
  bc_step with 'r 'r
  bc_step
  bc_end 'r
  bc_clean
  bc_fold *f with 'g
  bc_run

end TacticTests
