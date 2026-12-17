/- T3 B6, T2's `Knot2` ending in `@out = 0u32; return` instead of `abort`. BC accepts it (`borrowChecks`): after
   `end 'm`, `end 's` is Reorg-EndLifetimes with `x`, `y : ⌊∅ (N(Option<&∅ N<∅>>))⌋` (End-SharedLoan-Dead, End-Cons,
   End-Adt, End-SharedBorrow-Dead, End-Adt at `N<'s> ↦ N<∅>`); BC's `bc_end 's` fails only because its solver meets
   End-Adt's lifetime list as a metavariable (`[?m][i] = endLft …`), so the ended types of `x`, `y` are given
   (`t3_end_s`) and BC's solver proves every End premise. The fragment replays it to the `return` (closed theorem
   `frag_borrowChecks`; at T3 it refused `sx = &x` on the premise Fresh no longer has). -/
import BorrowCheck.BC.Syntax.Elab
import BorrowCheck.BC.Tactics.WellFormed
import BorrowCheck.BC.Tactics.Driver
import BorrowCheck.BL.Typing.FragTac.Tactic
import BorrowCheck.BL.Corpus.Ledger.T3Tac

crate BorrowCheck.BL.Corpus.Ledger.T3.B6 begin
  enum Option<+T: Forget + Call> has Move if T: Move {
    None,
    Some(T),
  }

  struct N<+'g> { r: Option<&'g N<'g>> }

  fn main(c: u32) -> u32 {
    let x: N<'g>;
    let y: N<'g>;
    let mx: &'m mut Option<&'g N<'g>>;
    let my: &'m mut Option<&'g N<'g>>;
    let sx: &'s N<'g>;
    let sy: &'s N<'g>;
    let tx: Option<&'s N<'g>>;
    let ty: Option<&'s N<'g>>;

    x = N(Option::<&'g N<'g>>::None);
    y = N(Option::<&'g N<'g>>::None);
    mx = &mut (x as N).0;
    my = &mut (y as N).0;
    sx = &x;
    sy = &y;
    ty = Option::<&'s N<'g>>::Some(move sy);
    *mx = move ty;
    tx = Option::<&'s N<'g>>::Some(move sx);
    *my = move tx;
    @out = 0u32;
    return;
  }
end

namespace BorrowCheck.BL.Corpus.Ledger.T3.B6

open BorrowCheck.BC.Tactics in
theorem wellFormed' : decls.WellFormed := by bc_wf

set_option maxHeartbeats 20000000 in
open BorrowCheck.BC.Tactics in
theorem borrowChecks : decls.BorrowChecks := by
  bc_borrow_checks using wellFormed'
  bc_fresh 's
  bc_step
  bc_step
  bc_reorg with 's { x : N<'s>, y : N<'s> }
  bc_unfold x y
  bc_fresh 'm
  bc_step with 'm 'm
  bc_step with 'm 'm
  bc_step with 's 's
  bc_step with 's 's
  bc_step
  bc_step
  bc_step
  bc_step
  bc_end 'm
  bc_clean
  t3_end_s
  · refine .cons ⟨rfl, ?_⟩ (.cons ⟨rfl, ?_⟩ (.cons ⟨rfl, ?_⟩ (.cons ⟨rfl, ?_⟩ (.cons ⟨rfl, ?_⟩ (.cons ⟨rfl, ?_⟩
      (.cons ⟨rfl, ?_⟩ (.cons ⟨rfl, ?_⟩ (.cons ⟨rfl, ?_⟩ (.cons ⟨rfl, ?_⟩ .nil)))))))))
    all_goals bc_solve
  bc_clean
  bc_step
  bc_run

set_option maxHeartbeats 20000000 in
open BorrowCheck.BC.Tactics.Frag in
theorem frag_borrowChecks : decls.FragChecks := by
  bcf_frag_checks using wellFormed'
  bcf_fresh 's
  bcf_step
  bcf_step
  bcf_reorg with 's { x : N<'s>, y : N<'s> }
  bcf_unfold x y
  bcf_fresh 'm
  bcf_step with 'm 'm
  bcf_step with 'm 'm
  bcf_step with 's 's
  bcf_step with 's 's
  bcf_step
  bcf_step
  bcf_step
  bcf_step
  bcf_end 'm
  bcf_clean
  t3f_end_s
  · refine .cons ⟨rfl, ?_⟩ (.cons ⟨rfl, ?_⟩ (.cons ⟨rfl, ?_⟩ (.cons ⟨rfl, ?_⟩ (.cons ⟨rfl, ?_⟩ (.cons ⟨rfl, ?_⟩
      (.cons ⟨rfl, ?_⟩ (.cons ⟨rfl, ?_⟩ (.cons ⟨rfl, ?_⟩ (.cons ⟨rfl, ?_⟩ .nil)))))))))
    all_goals bcf_solve
  bcf_clean
  bcf_step
  bcf_run

/--
info: 'BorrowCheck.BL.Corpus.Ledger.T3.B6.borrowChecks' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms borrowChecks

/--
info: 'BorrowCheck.BL.Corpus.Ledger.T3.B6.frag_borrowChecks' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms frag_borrowChecks

end BorrowCheck.BL.Corpus.Ledger.T3.B6
