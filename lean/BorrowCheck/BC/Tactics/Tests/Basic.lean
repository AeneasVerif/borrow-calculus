/-
  Regression tests of the borrow-checking tactics (`BorrowCheck.BC.Tactics`):
  well-formedness (`bc_wf`) and borrow-checking (`bc_borrow_checks`, `bc_step`,
  `bc_run`, reorganizations) of small crates.
-/
import BorrowCheck.BC
import BorrowCheck.BC.Syntax.Elab
import BorrowCheck.BC.Tactics.WellFormed

open BorrowCheck.BC.Tactics

namespace TacticTests

/-! ### Moves and literals -/

crate Lit begin
  fn ex() -> u32 {
    let x: u32;

    x = 3u32;
    @out = move x;
    return;
  }
end

example : Lit.decls.WellFormed := by bc_wf

example : Lit.decls.BorrowChecks := by
  bc_borrow_checks
  bc_run

/-! ### A mutable borrow: creation, write through, ending -/

crate MutBorrow begin
  fn ex() -> u32 {
    let x: u32;
    let p: &'a mut u32;

    x = 0u32;
    p = &mut x;
    *p = 1u32;
    @out = move x;
    return;
  }
end

example : MutBorrow.decls.WellFormed := by bc_wf

example : MutBorrow.decls.BorrowChecks := by
  bc_borrow_checks
  bc_step
  bc_fresh 'a
  bc_step with 'a 'a
  bc_step
  bc_end 'a
  bc_clean
  bc_run

/-! ### Declarations with parameters, variances and clauses -/

crate Decls begin
  enum List<+T: Forget + Call> has Move if T: Move { Nil, Cons(T, Box<List<T>>) }

  struct Pair<+'a, =T: Forget + Call>(&'a T, u32) where 'a <= 'a has Move if T: Move;

  fn f<'a, 'b, T: Move + Copy + Forget>(x: &'a mut T, y: &'b u32) -> u32 where 'b <= 'a {
    let z: u32;

    @out = 0u32;
    return;
  }
end

example : Decls.decls.WellFormed := by bc_wf

/-! ### Calls -/

crate Call begin
  fn id(x: u32) -> u32 {
    @out = move x;
    return;
  }

  fn main() -> u32 {
    let y: u32;

    y = 1u32;
    @out = id(move y);
    return;
  }
end

example : Call.decls.WellFormed := by bc_wf

example : Call.decls.BorrowChecks := by
  bc_borrow_checks
  · bc_run
  · bc_run

/- One lemma per function (`bc_function`), and the well-formedness of the
   declarations given to `bc_borrow_checks`. -/
theorem Call.wellFormed : Call.decls.WellFormed := by bc_wf

theorem Call.borrowChecks_main :
    ∀ hwf : Call.Fn.main.WellFormed Call.decls, Call.Fn.main.BorrowChecks Call.decls hwf := by
  bc_function
  bc_run

example : Call.decls.BorrowChecks := by
  bc_borrow_checks using Call.wellFormed, Call.borrowChecks_main
  bc_run

/-! ### Conditionals and loops -/

crate Ctrl begin
  fn ex(b: bool) -> u32 {
    if b { @out = 0u32; } else { @out = 1u32; }
    return;
  }

  fn lp() -> u32 {
    loop { break; }
    @out = 0u32;
    return;
  }
end

example : Ctrl.decls.WellFormed := by bc_wf

example : Ctrl.decls.BorrowChecks := by
  bc_borrow_checks
  · bc_run
  · bc_run

end TacticTests
