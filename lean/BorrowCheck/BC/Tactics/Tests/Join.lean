/-
  Regression tests of the join hints of the borrow-checking tactics: `bc_join`
  (the branches of an `if` rejoin a given state), `bc_reorg` (reorganize into a
  given state) and `bc_loop` (a loop with a given invariant).
-/
import BorrowCheck.BC
import BorrowCheck.BC.Syntax.Elab
import BorrowCheck.BC.Tactics.WellFormed

open BorrowCheck.BC.Tactics

namespace TacticJoinTests

/-! ### A join: `p` borrows `x` or `y` -/

crate Choose begin
  fn main(b: bool) -> u32 {
    let x: u32;
    let y: u32;
    let p: &'a mut u32;

    x = 0u32;
    y = 1u32;
    if b {
      p = &mut x;
    } else {
      p = &mut y;
    }
    *p = 2u32;
    @out = move x;
    return;
  }
end

example : Choose.decls.BorrowChecks := by
  bc_borrow_checks
  bc_step
  bc_step
  bc_join with 'a 'b 'c where 'c <= 'a, 'c <= 'b
    { x : mut_loan 'a u32, y : mut_loan 'b u32, p : &'c mut u32 }
  · bc_fresh 'a
    bc_step with 'a 'a
    bc_step
  · bc_fresh 'b
    bc_step with 'b 'b
    bc_step
  · bc_step
    bc_end 'a 'b
    bc_clean
    bc_run

/-! ### A join retyping the output variable -/

crate OutJoin begin
  fn main(b: bool) -> u32 {
    let x: u32;

    if b {
      x = 0u32;
      @out = move x;
    } else {
      @out = 1u32;
    }
    return;
  }
end

example : OutJoin.decls.BorrowChecks := by
  bc_borrow_checks
  bc_join { x : ⊥(u32), @out : u32 }
  · bc_step
    bc_step
    bc_step
  · bc_step
    bc_step
  · bc_run

/-! ### Reorganizing into a given state -/

crate Weaken begin
  fn main() {
    let x: u32;
    let p: &'a mut u32;

    x = 0u32;
    p = &mut x;
    @out = ();
    return;
  }
end

example : Weaken.decls.BorrowChecks := by
  bc_borrow_checks
  bc_step
  bc_fresh 'a
  bc_step with 'a 'a
  -- shorten the borrow of `p` to a fresh 'b ≤ 'a
  bc_reorg with 'a 'b where 'b <= 'a { p : &'b mut u32 }
  bc_end 'a
  bc_clean
  bc_run

/-! ### A loop invariant -/

crate Loop begin
  fn main(b: bool) {
    let x: u32;
    let p: &'a mut u32;

    x = 0u32;
    p = &mut x;
    loop {
      *p = 1u32;
      if b { break; } else { continue; }
    }
    @out = ();
    return;
  }
end

example : Loop.decls.BorrowChecks := by
  bc_borrow_checks
  bc_step
  bc_fresh 'a
  bc_step with 'a 'a
  bc_loop with 'a { x : mut_loan 'a u32, p : &'a mut u32 }
  bc_step
  bc_step
  · -- break: after the loop
    bc_end 'a
    bc_clean
    bc_run
  · -- continue: back to the invariant
    bc_run

end TacticJoinTests
